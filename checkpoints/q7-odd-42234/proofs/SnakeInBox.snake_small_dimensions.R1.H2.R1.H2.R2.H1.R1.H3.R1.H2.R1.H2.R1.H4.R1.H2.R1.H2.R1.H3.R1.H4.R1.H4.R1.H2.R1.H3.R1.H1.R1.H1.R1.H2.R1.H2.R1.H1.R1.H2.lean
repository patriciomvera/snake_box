import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2442107 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9445818464107210014896) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 1736837) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705583) (lf 1549291054346977304)) (node (node (lf 1187977) (lf 3227907) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 139649252048936) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570650179) (lf 140202699612367)) (node (node (lf 88520954929301) (lf 3260715) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607917) (lf 15034171488) (lf 132504104607917) (lf 132504104607917)) (lf 114912455598217) (lf 130857454854310)) (node (node (lf 12819112095) (lf 3178845) (lf 12819112095) (lf 12819112095)) (lf 106115288703145) (lf 16040714439) (lf 131957301805228))) (node (node (node (lf 1089541) (lf 16712016089) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447494) (lf 12483354682) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 105015911309471) (lf 136904298930329)) (node (node (lf 84672462880915) (lf 3244301) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906218155) (lf 117659958689846) (lf 15906218155) (lf 15906218155)) (lf 954873085387358340) (lf 12986944728738332016672)) (node (node (lf 32437673631771) (lf 3424567) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538930286613) (lf 16644964464) (lf 33538930286613) (lf 33538930286613)) (lf 120410282221763) (lf 136905372803303)) (node (node (lf 87045020344130017658339344) (lf 3359079) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11584834534455804051482) (lf 123709085573321) (lf 69826438291535))) (node (node (node (lf 1368199) (lf 210015244632126) (lf 1368199) (lf 1368199)) (node (lf 128104447402121) (lf 12080783412) (lf 128104447402121) (lf 128104447402121)) (lf 11806208975238779502624) (lf 6510321693)) (node (node (lf 1237015) (lf 3211543) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 16644522042) (lf 4228243495) (lf 4228243495)) (lf 118211393167559) (lf 9445746396616225063072)) (node (node (lf 6241361947) (lf 3522881) (lf 6241361947) (lf 6241361947)) (lf 11437260579666835947542) (lf 7315628109) (lf 61030076801067)) (node (node (lf 2885984291) (lf 3424627) (lf 2885984291) (lf 2885984291)) (lf 4094124077) (lf 14832836821) (lf 140203773452495))) (node (node (node (lf 1679517) (lf 141304358969537) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 105563317338136) (lf 58827831894059) (lf 58827831894059)) (lf 141300197695649) (lf 69825498701855)) (node (node (lf 100615985488019) (lf 3424547) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446959) (lf 16644636744) (lf 62126769446959) (lf 62126769446959)) (lf 48933703852103) (lf 1603338648525766692)) (node (node (lf 14832345237) (lf 3195211) (lf 14832345237) (lf 14832345237)) (lf 35737953558553) (lf 6376005711) (lf 893035)) (node (node (lf 88253503491431971867082756) (lf 3441023) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 864795044787683500) (lf 12617996333166656798742) (lf 13577312604388730732592)))) (node (node (node (node (lf 548899) (lf 9445818463007429755056) (lf 548899) (lf 548899)) (node (lf 100616656707747) (lf 15436128358) (lf 100616656707747) (lf 100616656707747)) (lf 96111964126363120197550110) (lf 119311441764505)) (node (node (lf 1204243) (lf 3326211) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 109963242962996) (lf 1417261) (lf 1417261)) (lf 111063963566275) (lf 8265145767599913156766)) (node (node (lf 119307817394327) (lf 3211569) (lf 119307817394327) (lf 119307817394327)) (node (lf 8855301943827497320592) (lf 126458870415456) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262142083443769540) (lf 130857387475110)) (node (node (lf 14966579355) (lf 3375457) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 53331750412361) (lf 62129856929871))) (node (node (node (lf 565253) (lf 141303956185273) (lf 565253) (lf 565253)) (node (lf 57728186064937) (lf 1736711) (lf 57728186064937) (lf 57728186064937)) (lf 140200551833775) (lf 122610379350219)) (node (node (lf 29139004497941) (lf 3162383) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 128655075131446) (lf 12684992677) (lf 12684992677)) (lf 47833655337027) (lf 141302345490649)) (node (node (lf 120407194837147) (lf 3178809) (lf 120407194837147) (lf 120407194837147)) (lf 11363446580124630417428) (lf 129206509461699) (lf 136904835915945)) (node (node (lf 123708011454623) (lf 3359083) (lf 123708011454623) (lf 123708011454623)) (lf 105015911211163) (lf 132505178579145) (lf 132507192090831))) (node (node (node (lf 79790579942186610048679940) (lf 141304358887647) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 12885426193) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744829) (lf 123709890977949)) (node (node (lf 47832447000599) (lf 3408153) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702695) (lf 117660629778496) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 811043)) (node (node (lf 4093878293) (lf 3227973) (lf 4093878293) (lf 4093878293)) (lf 105015777091735) (lf 14832738507) (lf 131407546245323)) (node (node (lf 87650737709102135901454371) (lf 3187075) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4362575925) (lf 14832804037) (lf 8855513644349823500462))) (node (node (node (lf 9961593105864873607174) (lf 141303956250849) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736881380318609451) (lf 139648178307096) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933595545760) (lf 123710025195735)) (node (node (lf 6715326495144419672198) (lf 3162407) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 91880723694654925561987088) (lf 15034122336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 57730333745221) (lf 61029942616135)) (node (node (lf 2214846491) (lf 3490125) (lf 2214846491) (lf 2214846491)) (lf 31339638497305) (lf 7449731147) (lf 925805)) (node (node (lf 99517413531813) (lf 1105925) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 119311441649815) (lf 141303419363561)))) (node (node (node (node (lf 1597573) (lf 203416228479026) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 2031749) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405471) (lf 136903762043081)) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 126455917625396) (lf 3288703013) (lf 3288703013)) (lf 5167947843) (lf 53332690051161)) (node (node (lf 119307817394313) (lf 3375413) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557187619) (lf 139653010145376) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769480) (lf 7047274537)) (node (node (lf 8191210140627843104918) (lf 3490145) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084382990303170461848) (lf 62127843418185) (lf 62129856897071))) (node (node (node (lf 1613957) (lf 25502253148) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678565896) (lf 15436144742) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9371810785588751548574) (lf 122060556427466)) (node (node (lf 117108257235091) (lf 3293455) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 105565599039546) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 141302345474209)) (node (node (lf 102815008776339) (lf 3391803) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 1053955576194228418) (lf 132506789159081)) (node (node (lf 123708011454617) (lf 3285391) (lf 123708011454617) (lf 123708011454617)) (lf 103366643761306) (lf 8855378520966094717072) (lf 132507192058031))) (node (node (node (lf 7379382255801213173892) (lf 140754603065566) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 15435874321) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691323553) (lf 123709890928797)) (node (node (lf 84023517438318590189256710) (lf 3195163) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226795) (lf 128655746220096) (lf 12819226795) (lf 12819226795)) (lf 8486430125394151096454) (lf 7315726435)) (node (node (lf 10805813403) (lf 3211591) (lf 10805813403) (lf 10805813403)) (lf 101167352037526) (lf 15906513101) (lf 130857723322538)) (node (node (lf 93469629776035) (lf 3416479) (lf 93469629776035) (lf 93469629776035)) (lf 4094074909) (lf 990910679573102740) (lf 1974385))) (node (node (node (lf 1433759) (lf 1157564758855909600) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 105564391079976) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 123710025162959)) (node (node (lf 7896026205551422750854) (lf 3375401) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97318524526761) (lf 2031828) (lf 97318524526761) (lf 97318524526761)) (lf 99135754527527676485877768) (lf 13208364209916567371814)) (node (node (lf 2080595991) (lf 3227987) (lf 2080595991) (lf 2080595991)) (lf 101717107974313) (lf 14027448523) (lf 7584194605)) (node (node (lf 1368103) (lf 11275378728) (lf 1368103) (lf 1368103)) (lf 69823350956091) (lf 118761685827734) (lf 141303419347177)))) (node (node (node (node (lf 1335443) (lf 16644735156) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 12080701492) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117047) (lf 123709622493337)) (node (node (lf 82814444134824463330082835) (lf 3211529) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 139650057355316) (lf 7315234853) (lf 7315234853)) (lf 117111478853827) (lf 53332555735073)) (node (node (lf 7969822186296669536392) (lf 3506485) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 139653412798566) (lf 1482805) (lf 1482805)) (lf 1486230763086635074) (lf 7584161865)) (node (node (lf 35736342732825) (lf 3424613) (lf 35736342732825) (lf 35736342732825)) (lf 1531963) (lf 101553901283135817486237712) (lf 61030076833871))) (node (node (node (lf 319495) (lf 208914457788476) (lf 319495) (lf 319495)) (node (lf 101716705222823) (lf 2031751) (lf 101716705222823) (lf 101716705222823)) (lf 1581121) (lf 120960977551514)) (node (node (lf 117110136316053) (lf 3195157) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 123157785346106) (lf 7449485359) (lf 7449485359)) (lf 98531217785703672605851654) (lf 8302034753247350751392)) (node (node (lf 837756402579759250) (lf 3350935) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772698647) (lf 5436448837) (lf 1080992019110232232)) (node (node (lf 8265006124671624741008) (lf 3457393) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 4362575931) (lf 5839151171) (lf 131407411994831))) (node (node (node (lf 630813) (lf 1153061708313116862) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 92369177608216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557171361) (lf 53332690001999)) (node (node (lf 118207768879251) (lf 3178785) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 14228717640) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 7046996005)) (node (node (lf 10805813397) (lf 3408201) (lf 10805813397) (lf 10805813397)) (lf 35737953558581) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 29140078370853) (lf 3539325) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 52232641470487) (lf 13577312605488510992464))) (node (node (node (lf 139273) (lf 3162371) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 126455112319016) (lf 129204361715875) (lf 129204361715875)) (lf 6644342851) (lf 140202833862815)) (node (node (lf 18143619768329) (lf 3522857) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849705) (lf 128657222615126) (lf 132503030849705) (lf 132503030849705)) (lf 119311039013063) (lf 131407277777063)) (node (node (lf 6375596055) (lf 3408215) (lf 6375596055) (lf 6375596055)) (lf 136902151184567) (lf 13893198023) (lf 132507057873069)) (node (node (lf 56628540153895) (lf 12885426181) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956063) (lf 53332287348809) (lf 141303419314385))))) (node (node (node (node (node (lf 548871) (lf 8892402629997261095088) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 14362001413) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705567) (lf 123709622509781)) (node (node (lf 1319057) (lf 3260675) (lf 1319057) (lf 1319057)) (node (lf 1053944579064430763) (lf 100067638165556) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 140202699612319)) (node (node (lf 101715094462613) (lf 3309867) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607913) (lf 15705260138) (lf 132504104607913) (lf 132504104607913)) (lf 128107668906181) (lf 1071984270166769830)) (node (node (lf 14966595743) (lf 3277149) (lf 14966595743) (lf 14966595743)) (lf 136902151184565) (lf 16040845519) (lf 1957999))) (node (node (node (lf 73733) (lf 16712016057) (lf 73733) (lf 73733)) (node (lf 8486322024707295297670) (lf 12885426183) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866551) (lf 136903761928345)) (node (node (lf 1220629) (lf 3260685) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 14631223350) (lf 11879686309) (lf 11879686309)) (lf 954875284410613892) (lf 12986944727638820388896)) (node (node (lf 1270031589472165906) (lf 3473719) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 33538661720085) (lf 139654083887216) (lf 33538661720085) (lf 33538661720085)) (lf 129206375243971) (lf 132506789404873)) (node (node (lf 87046201075363972919820304) (lf 3408231) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 11584825526706189451290) (lf 132505178595529) (lf 69826438291503))) (node (node (node (lf 1630343) (lf 210015244501054) (lf 1630343) (lf 1630343)) (node (lf 101716705222821) (lf 12214255633) (lf 101716705222821) (lf 101716705222821)) (lf 11806208975238511067168) (lf 1567305453124812828)) (node (node (lf 47830433718291) (lf 3227927) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468967) (lf 139650460008506) (lf 7449468967) (lf 7449468967)) (lf 127007486189767) (lf 843875)) (node (node (lf 2214830101) (lf 3547567) (lf 2214830101) (lf 2214830101)) (lf 11437233557518980268054) (lf 100344827939109294114947140) (lf 13355938164705535475786)) (node (node (lf 2886000675) (lf 3473779) (lf 2886000675) (lf 2886000675)) (lf 4094124061) (lf 121510599237781) (lf 140203773452463))) (node (node (node (lf 1679533) (lf 141304358904033) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 14228324376) (lf 58827831861283) (lf 58827831861283)) (lf 141300197630113) (lf 69825364418639)) (node (node (lf 118208171532435) (lf 3227941) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695672361) (lf 139651399532616) (lf 62125695672361) (lf 62125695672361)) (lf 48933703852101) (lf 1603340847549022244)) (node (node (lf 14832607389) (lf 3244363) (lf 14832607389) (lf 14832607389)) (lf 31339772715033) (lf 7449747535) (lf 7315742765)) (node (node (lf 95119098552483) (lf 3473791) (lf 95119098552483) (lf 95119098552483)) (lf 864795044787683484) (lf 12617996332616565440534) (lf 132507192107241)))) (node (node (node (node (lf 9518817198302440767492) (lf 811091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 15704563818) (lf 127004935774371) (lf 127004935774371)) (lf 96114251527134608856825886) (lf 123709622509769)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 14228553780) (lf 3288703019) (lf 3288703019)) (lf 1613893) (lf 9371954918371161129118)) (node (node (lf 88520954912905) (lf 3244337) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855301943827497287824) (lf 128657893703776) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7969930299079227113608) (lf 1908841)) (node (node (lf 12819095703) (lf 3408225) (lf 12819095703) (lf 12819095703)) (lf 136902151184553) (lf 62127843434569) (lf 62129856929839))) (node (node (node (lf 1122437) (lf 141303956054201) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678582308) (lf 1736839) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551833759) (lf 122610379350171)) (node (node (lf 10182728842672787832836) (lf 3211535) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15906218149) (lf 131953610063926) (lf 15906218149) (lf 15906218149)) (lf 56629748359235) (lf 123710025113761)) (node (node (lf 102814874558611) (lf 3211577) (lf 102814874558611) (lf 102814874558611)) (lf 11363464594523139899412) (lf 129207314800843) (lf 128108608430249)) (node (node (lf 106113677893785) (lf 3391851) (lf 106113677893785) (lf 106113677893785)) (lf 104466222637226) (lf 132506252353741) (lf 132507192090799))) (node (node (node (lf 79791760605864921497911300) (lf 141304358887615) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 1736721) (lf 101716705222793) (lf 101716705222793)) (lf 106115691389105) (lf 121510733455565)) (node (node (lf 47832446984211) (lf 3424537) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819243183) (lf 14631305280) (lf 12819243183) (lf 12819243183)) (lf 127008023044291) (lf 7181492323)) (node (node (lf 6241361941) (lf 3293509) (lf 6241361941) (lf 6241361941)) (lf 105015642742935) (lf 15906480331) (lf 130307900137643)) (node (node (lf 11208532131) (lf 3219847) (lf 11208532131) (lf 11208532131)) (lf 4362575917) (lf 121510330671253) (lf 9372026984762365821102))) (node (node (node (lf 1302663) (lf 141303956250817) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 98967321215016) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595480224) (lf 123710025195727)) (node (node (lf 7895918115861830975622) (lf 3211559) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91882494582086001678942224) (lf 15436775526) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 99135754527527676485877828) (lf 61029942616103)) (node (node (lf 2214846487) (lf 3178833) (lf 2214846487) (lf 2214846487)) (lf 35737953443865) (lf 6375989319) (lf 7584194637)) (node (node (lf 810740302977712260) (lf 1089543) (lf 810740302977712260) (lf 810740302977712260)) (lf 35738356244535) (lf 122609976533143) (lf 132507192074449)))) (node (node (node (node (lf 1204359) (lf 2040021) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 17046741118) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117051) (lf 119311441666201)) (node (node (lf 1812127763) (lf 3547567) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 128654940913716) (lf 4094042157) (lf 4094042157)) (lf 5167980613) (lf 53332690051153)) (node (node (lf 6789122479188201341064) (lf 3391797) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 128658296356966) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443753096) (lf 62129454243913)) (node (node (lf 1318945) (lf 3514795) (lf 1318945) (lf 1318945)) (lf 9150449853405433594024) (lf 62128917192781) (lf 69826572574799))) (node (node (node (lf 1105927) (lf 25502253116) (lf 1105927) (lf 1105927)) (node (lf 97318121824421) (lf 15704580202) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751483038) (lf 999920078253801626)) (node (node (lf 117108525670547) (lf 3326223) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 109963645616186) (lf 3288719403) (lf 3288719403)) (lf 56630687883331) (lf 123709622460577)) (node (node (lf 120407194820755) (lf 3440955) (lf 120407194820755) (lf 120407194820755)) (lf 1499191) (lf 1679437) (lf 136904835670185)) (node (node (lf 7084274890716363292816) (lf 3375473) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 104466155389082) (lf 8855446076609906966672) (lf 140203907735759))) (node (node (node (lf 7379454313395251101828) (lf 140754603065534) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 2031633) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744817) (lf 995415378645057692)) (node (node (lf 84023517546408279781031942) (lf 3244315) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452267) (lf 131954281152576) (lf 16040452267) (lf 16040452267)) (lf 8486466154191170060422) (lf 7047241765)) (node (node (lf 10537361557) (lf 3227975) (lf 10537361557) (lf 10537361557)) (lf 855785096552431766) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 1351717) (lf 3441021) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 1761367) (lf 62129856946257))) (node (node (node (lf 1695903) (lf 1157564758855909568) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 109962437656616) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 140202833862871)) (node (node (lf 1253401) (lf 3408169) (lf 1253401) (lf 1253401)) (node (lf 106114751783085) (lf 17047388286) (lf 106114751783085) (lf 106114751783085)) (lf 99135754527527676485861384) (lf 13208337187768711561254)) (node (node (lf 4228112411) (lf 3277139) (lf 4228112411) (lf 4228112411)) (lf 136901614297269) (lf 14027448519) (lf 893005)) (node (node (lf 56627600613411) (lf 12080685108) (lf 56627600613411) (lf 56627600613411)) (lf 35738356211743) (lf 999917878962077846) (lf 132507057856689)))) (node (node (node (node (lf 1597587) (lf 17249018089) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 12214255623) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117039) (lf 119311307448473)) (node (node (lf 10134659219) (lf 3227913) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 102266795671606) (lf 11879686315) (lf 11879686315)) (lf 117111747289283) (lf 12986944728738600517712)) (node (node (lf 7969822190145161576584) (lf 3522869) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286643) (lf 131957099724906) (lf 33538930286643) (lf 33538930286643)) (lf 113813212455107) (lf 7584161833)) (node (node (lf 53328528777241) (lf 3457381) (lf 53328528777241) (lf 53328528777241)) (lf 34638710399019) (lf 101553901350691461298487312) (lf 61030076833839))) (node (node (node (lf 581639) (lf 2089087) (lf 581639) (lf 581639)) (node (lf 97318121824393) (lf 17046683655) (lf 97318121824393) (lf 97318121824393)) (lf 35738356260913) (lf 122060489179290)) (node (node (lf 6641530511650192507012) (lf 3227925) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 126456320278586) (lf 3154468903) (lf 3154468903)) (lf 113812943986883) (lf 9445746397716005191840)) (node (node (lf 1286173) (lf 3375425) (lf 1286173) (lf 1286173)) (lf 34638307680295) (lf 6241787981) (lf 1117020816129196200)) (node (node (lf 8265006124671490523280) (lf 3482023) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 33539064504365) (lf 5839151123) (lf 131407411994799))) (node (node (node (lf 630829) (lf 140203706269886) (lf 630829) (lf 630829)) (node (lf 8560118009301034107016) (lf 98966247473176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728441) (lf 69825498701911)) (node (node (lf 100615985504407) (lf 3211553) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651750) (lf 126457259802696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453701) (lf 7315431461)) (node (node (lf 12684894365) (lf 3424585) (lf 12684894365) (lf 12684894365)) (lf 31339772813353) (lf 1695823) (lf 7584194667)) (node (node (lf 3020234789) (lf 3359103) (lf 3020234789) (lf 3020234789)) (lf 103916399665309) (lf 47834326425623) (lf 13577312605488510992432))) (node (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 128654135607336) (lf 129205167055019) (lf 129205167055019)) (lf 5033746499) (lf 122610245099727)) (node (node (lf 84628054252200188107210772) (lf 3162411) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607919) (lf 131955757547606) (lf 132504104607919) (lf 132504104607919)) (lf 128107668906183) (lf 128108608413863)) (node (node (lf 6375858207) (lf 3424599) (lf 6375858207) (lf 6375858207)) (lf 101717107875993) (lf 14966972619) (lf 131957302051020)) (node (node (lf 30239724199971) (lf 12885991488) (lf 30239724199971) (lf 30239724199971)) (lf 34638576148527) (lf 53332287348761) (lf 141303419314353))))) (node (node (node (node (node (lf 286739) (lf 9445818464107209818288) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 14362386518) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216672815) (lf 119311441764553)) (node (node (lf 1450129) (lf 3285391) (lf 1450129) (lf 1450129)) (node (lf 1053944578930204834) (lf 102266661453876) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 140202699579599)) (node (node (lf 119307280507029) (lf 3326251) (lf 119307280507029) (lf 119307280507029)) (node (lf 7084346957107568115856) (lf 2031834) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128106595131529) (lf 127558852591782)) (node (node (lf 10671579287) (lf 3277151) (lf 10671579287) (lf 10671579287)) (lf 101716973658265) (lf 8781650092566125297862) (lf 62129856929895))) (node (node (node (lf 172037) (lf 16711884985) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 12886007872) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 8265118743802991411352)) (node (node (lf 29138736029715) (lf 3293453) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 123157516910646) (lf 12685025453) (lf 12685025453)) (lf 954875284611965060) (lf 141302345490653)) (node (node (lf 87421711769747) (lf 3506487) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608782372) (lf 17047683198) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129207314784459) (lf 132506789404841)) (node (node (lf 106113677910169) (lf 3424615) (lf 106113677910169) (lf 106113677910169)) (lf 105016045559963) (lf 132506252353743) (lf 132507192090855))) (node (node (node (lf 1122313) (lf 1720444884026638398) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 12215001142) (lf 128104984289445) (lf 128104984289445)) (lf 11806208974138999439392) (lf 123709890978005)) (node (node (lf 30238650343447) (lf 3277079) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449600047) (lf 109964048269376) (lf 7449600047) (lf 7449600047)) (lf 127008023060679) (lf 876643)) (node (node (lf 4093911069) (lf 3178821) (lf 4093911069) (lf 4093911069)) (lf 11437260579116744491030) (lf 14027432139) (lf 13355938164705535475754)) (node (node (lf 3422871587) (lf 3252619) (lf 3422871587) (lf 3422871587)) (lf 35738221977645) (lf 14564368581) (lf 9372026984762366017742))) (node (node (node (lf 918828892453732484) (lf 141304358904001) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994520702001000833058) (lf 128653061865496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7121298999747529801888) (lf 69825364418591)) (node (node (lf 118209782145171) (lf 3309861) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446957) (lf 14363033686) (lf 62126769446957) (lf 62126769446957)) (lf 57729796874309) (lf 1603340847951675428)) (node (node (lf 8117414157133615939732) (lf 3293515) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953542185) (lf 5302214727) (lf 7315742797)) (node (node (lf 99517145063587) (lf 3506559) (lf 99517145063587) (lf 99517145063587)) (lf 851282596235411612) (lf 122610110881991) (lf 141303419363565)))) (node (node (node (node (lf 1204357) (lf 811059) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 16107217008) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405495) (lf 136904298930391)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 117659824472116) (lf 3020251173) (lf 3020251173)) (lf 42336097181763) (lf 9371954918370892693662)) (node (node (lf 101715094446217) (lf 3309873) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691421747) (lf 131956428636256) (lf 3691421747) (lf 3691421747)) (lf 8560226109437932765320) (lf 7584161895)) (node (node (lf 14966579351) (lf 3440993) (lf 14966579351) (lf 14966579351)) (lf 136902151184537) (lf 62128917192783) (lf 69826572574823))) (node (node (node (lf 1220741) (lf 1153058409375531192) (lf 1220741) (lf 1220741)) (node (lf 89464347790445215167578120) (lf 14362402902) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7084410014100092207262) (lf 121510733373595)) (node (node (lf 86321931657363) (lf 3244303) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906349229) (lf 16644489270) (lf 15906349229) (lf 15906349229)) (lf 47834058006599) (lf 141302345490593)) (node (node (lf 120407060603027) (lf 3277113) (lf 120407060603027) (lf 120407060603027)) (lf 11363464596172608667668) (lf 129207314768067) (lf 136905372803273)) (node (node (lf 123705863938201) (lf 3441003) (lf 123705863938201) (lf 123705863938201)) (lf 104466222637210) (lf 132506252353737) (lf 140203907735783))) (node (node (node (lf 110512261243017) (lf 141304358756543) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 1736849) (lf 128105521225897) (lf 128105521225897)) (lf 106115691389089) (lf 121510733455517)) (node (node (lf 47832447049751) (lf 3490073) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040468655) (lf 123158187999296) (lf 16040468655) (lf 16040468655)) (lf 127008023109831) (lf 6913024067)) (node (node (lf 6241624093) (lf 3342661) (lf 6241624093) (lf 6241624093)) (lf 104465954168998) (lf 14027432133) (lf 131407411765419)) (node (node (lf 11476967587) (lf 3375485) (lf 11476967587) (lf 11476967587)) (lf 4362575901) (lf 14832803989) (lf 9372026984762097385646))) (node (node (node (lf 1433735) (lf 141303956119745) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 100066832859176) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933327044768) (lf 140202833862875)) (node (node (lf 7896026202252887867526) (lf 3227943) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 91882494649641645491191824) (lf 15705210986) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 99135164195684672269221896) (lf 61029808365607)) (node (node (lf 4228128799) (lf 3342673) (lf 4228128799) (lf 4228128799)) (lf 11511056563710617518104) (lf 7449731143) (lf 7584194605)) (node (node (lf 810742502000967812) (lf 1089553) (lf 810742502000967812) (lf 810742502000967812)) (lf 35738356244527) (lf 122060287959238) (lf 141303419363537)))) (node (node (node (node (lf 1335431) (lf 2039989) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 1105937) (lf 127005338427555) (lf 127005338427555)) (lf 106115691372719) (lf 136903762043033)) (node (node (lf 5570224147) (lf 3383707) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 131953475846196) (lf 7315267629) (lf 7315267629)) (lf 11953832472922519257092) (lf 53332690051105)) (node (node (lf 7969714099905612644488) (lf 3424565) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959873587) (lf 131956831289446) (lf 3959873587) (lf 3959873587)) (lf 1663051) (lf 62129454243881)) (node (node (lf 53328528793629) (lf 3375461) (lf 53328528793629) (lf 53328528793629)) (lf 9150449853405433594008) (lf 62128917192777) (lf 69826572574767))) (node (node (node (lf 73735) (lf 25502122044) (lf 73735) (lf 73735)) (node (lf 101716168335525) (lf 16107233392) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588483047582) (lf 122060556427418)) (node (node (lf 99516339658901) (lf 3391763) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 14228602938) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 141302345441441)) (node (node (lf 120409073901723) (lf 3522875) (lf 120409073901723) (lf 120409073901723)) (lf 34638441930791) (lf 5167996997) (lf 1117024664621465800)) (node (node (lf 8264866511433774596240) (lf 3408241) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1548349) (lf 8855446076609906933904) (lf 140203907735727))) (node (node (node (lf 630801) (lf 140754602934462) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 2031761) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744801) (lf 1008927826794610844)) (node (node (lf 87421443301523) (lf 3277083) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 16644571200) (lf 12819226791) (lf 12819226791)) (lf 8486466157489772093574) (lf 7315677221)) (node (node (lf 12684861595) (lf 3342663) (lf 12684861595) (lf 12684861595)) (lf 104465886920854) (lf 15906480325) (lf 129758144315562)) (node (node (lf 29139809902627) (lf 3473789) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187757) (lf 52232775721043) (lf 62129856913489))) (node (node (node (lf 1695919) (lf 1157564758855778496) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 14228455464) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 123710025162911)) (node (node (lf 18143619768341) (lf 3424553) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849709) (lf 14631485526) (lf 132503030849709) (lf 132503030849709)) (lf 128106595147973) (lf 13208364209366475784230)) (node (node (lf 6375596059) (lf 3342675) (lf 6375596059) (lf 6375596059)) (lf 106115288719529) (lf 14966989007) (lf 892973)) (node (node (lf 30239724216359) (lf 12214902838) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956087) (lf 122060220711062) (lf 141303419347153)))) (node (node (node (node (lf 1597603) (lf 17249018073) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 12214919222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200686117023) (lf 136904298930377)) (node (node (lf 10403094675) (lf 3178765) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 105565330604086) (lf 11611234469) (lf 11611234469)) (lf 117111747322053) (lf 12986944728738600517664)) (node (node (lf 7969822190145161560200) (lf 3359031) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834789) (lf 16644915306) (lf 33538661834789) (lf 33538661834789)) (lf 120410416455883) (lf 7047028777)) (node (node (lf 53330676293661) (lf 3506533) (lf 53330676293661) (lf 53330676293661)) (lf 34638576050203) (lf 114912858317001) (lf 69826438324303))) (node (node (node (lf 1122439) (lf 69826438225983) (lf 1122439) (lf 1122439)) (node (lf 128104984289447) (lf 17046757502) (lf 128104984289447) (lf 128104984289447)) (lf 11806208975238779568176) (lf 1810525)) (node (node (lf 7822230220957683957892) (lf 3277077) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243499) (lf 128655343566906) (lf 4228243499) (lf 4228243499)) (lf 118210990497987) (lf 9445746397716005126304)) (node (node (lf 2214830107) (lf 3408193) (lf 2214830107) (lf 2214830107)) (lf 34638307581975) (lf 6241755205) (lf 1117024664621220008)) (node (node (lf 1335331) (lf 3359091) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 1522263958621798418) (lf 140203773485263))) (node (node (node (lf 9887797121271134814212) (lf 141304358969585) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 100065759117336) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 53332690001951)) (node (node (lf 118208171548823) (lf 3277089) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 128656283091016) (lf 1450033) (lf 1450033)) (lf 48933166964805) (lf 1603340847951921220)) (node (node (lf 14832378013) (lf 3457353) (lf 14832378013) (lf 14832378013)) (lf 31339772813337) (lf 5436465227) (lf 7584194667)) (node (node (lf 3557105701) (lf 3383707) (lf 3557105701) (lf 3557105701)) (lf 106115557138605) (lf 12617996333166656897094) (lf 13577312605488510795824))) (node (node (node (lf 401425) (lf 3195139) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 131952670539816) (lf 129205167022243) (lf 129205167022243)) (lf 5570617411) (lf 140202699612375)) (node (node (lf 84628054252200188107210760) (lf 3195179) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106114751766697) (lf 16644751446) (lf 106114751766697) (lf 106114751766697)) (lf 119310502125705) (lf 131407143297191)) (node (node (lf 10805829787) (lf 3490135) (lf 10805829787) (lf 10805829787)) (lf 136901614297257) (lf 16040714443) (lf 131957302050988)) (node (node (lf 56628540137507) (lf 13422862408) (lf 56628540137507) (lf 56628540137507)) (lf 34638576148511) (lf 48934106505241) (lf 132506789224625))))) (node (node (node (node (node (lf 548883) (lf 9445818464106941382832) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 15033171973) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672799) (lf 136903762043093)) (node (node (lf 1712273) (lf 3293443) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 105565196386356) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624729795) (lf 140202699579551)) (node (node (lf 101715631349911) (lf 3178801) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855234388183685070992) (lf 17047437438) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119311039013001) (lf 1071984270166769830)) (node (node (lf 12819095707) (lf 3318163) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 1712209) (lf 69826572574827))) (node (node (node (lf 303109) (lf 141303956185305) (lf 303109) (lf 303109)) (node (lf 26940786663461) (lf 13422878792) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866527) (lf 9150593986187843141784)) (node (node (lf 29139004465171) (lf 3326221) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906250925) (lf 126456051843126) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 123710025179345)) (node (node (lf 102815008792731) (lf 3522871) (lf 102815008792731) (lf 102815008792731)) (lf 11363464596172608782356) (lf 120410416439491) (lf 136904835915977)) (node (node (lf 123705863954585) (lf 3457383) (lf 123705863954585) (lf 123705863954585)) (lf 103916399583387) (lf 123709085556937) (lf 140203907735787))) (node (node (node (lf 40134926082057) (lf 1720444884026638398) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 12482723857) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421873) (lf 123709890977997)) (node (node (lf 47830836387863) (lf 3375385) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702699) (lf 14228652096) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 811075)) (node (node (lf 6241394717) (lf 3195205) (lf 6241394717) (lf 6241394717)) (lf 105015777091751) (lf 13758980293) (lf 13355929156955920744490)) (node (node (lf 6644129827) (lf 3449251) (lf 6644129827) (lf 6644129827)) (lf 35738221977629) (lf 14564368533) (lf 9372026984762366017710))) (node (node (node (lf 385055) (lf 141304358772929) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 16644243480) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545776) (lf 12913153249393488019486)) (node (node (lf 118209782210711) (lf 3326245) (lf 118209782210711) (lf 118209782210711)) (node (lf 62126769446953) (lf 1786068) (lf 62126769446953) (lf 62126769446953)) (lf 44535120437257) (lf 1892455)) (node (node (lf 1302559) (lf 3342667) (lf 1302559) (lf 1302559)) (lf 35737953542169) (lf 6375989323) (lf 7315742765)) (node (node (lf 99517413499043) (lf 3539327) (lf 99517413499043) (lf 99517413499043)) (lf 864795044384964764) (lf 122610110881943) (lf 132507192107217)))) (node (node (node (node (lf 1335429) (lf 679987) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 2031621) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405487) (lf 123709622509721)) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 123157382692916) (lf 7315234859) (lf 7315234859)) (lf 4899512387) (lf 1843297)) (node (node (lf 101715631349897) (lf 3326257) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959857203) (lf 16644833376) (lf 3959857203) (lf 3959857203)) (lf 8560262138234951729288) (lf 7047274569)) (node (node (lf 14966841503) (lf 3473761) (lf 14966841503) (lf 14966841503)) (lf 136901614182553) (lf 53331750395977) (lf 62129856897103))) (node (node (node (lf 1351813) (lf 7315628093) (lf 1351813) (lf 1351813)) (node (lf 89464347826474012186542088) (lf 15435874311) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371810785588751548590) (lf 122610245001371)) (node (node (lf 99516071190675) (lf 3260687) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 139650191573046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151028807) (lf 123709890961569)) (node (node (lf 120409073885339) (lf 3359035) (lf 120409073885339) (lf 120409073885339)) (lf 12148056213) (lf 981897982156300482) (lf 136905372803241)) (node (node (lf 123708011454621) (lf 3457387) (lf 123708011454621) (lf 123708011454621)) (lf 855787295844155546) (lf 8265082710607389065360) (lf 132507192058063))) (node (node (node (lf 6198790635083801870468) (lf 140203773386943) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 14362001425) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744825) (lf 123709890928845)) (node (node (lf 84022336846697872777953286) (lf 3162395) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11745452199) (lf 126456722931776) (lf 11745452199) (lf 11745452199)) (lf 7896134315035445444742) (lf 7181459523)) (node (node (lf 85837127663781805736280084) (lf 3162439) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104465954168982) (lf 14832771277) (lf 130857723322570)) (node (node (lf 11476983971) (lf 3391869) (lf 11476983971) (lf 11476983971)) (lf 4094074925) (lf 14295802005) (lf 9372022478413690945710))) (node (node (node (lf 1695879) (lf 141303419248833) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 102265856147496) (lf 129204361732267) (lf 129204361732267)) (lf 9445602263833815416992) (lf 123710025195679)) (node (node (lf 7896026205551489900678) (lf 3309863) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 91882494649641645356941328) (lf 16107864176) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 99135754527523827993837576) (lf 13208364209916567371846)) (node (node (lf 6375612447) (lf 3162451) (lf 6375612447) (lf 6375612447)) (lf 106115288719541) (lf 7449862223) (lf 7584194637)) (node (node (lf 810742502202318980) (lf 10200743941) (lf 810742502202318980) (lf 810742502202318980)) (lf 35738356244511) (lf 122060287959190) (lf 141303419363505)))) (node (node (node (node (lf 1597575) (lf 1745077) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 11275395112) (lf 127005875298467) (lf 127005875298467)) (lf 106115691372703) (lf 123709622493385)) (node (node (lf 5570256915) (lf 3178761) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 16644472884) (lf 4094009381) (lf 4094009381)) (lf 112713432342723) (lf 53332555800609)) (node (node (lf 7969822190145161576596) (lf 3473717) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3691405347) (lf 16644882534) (lf 3691405347) (lf 3691405347)) (lf 58829040083011) (lf 57731273269289)) (node (node (lf 53330676293663) (lf 3391845) (lf 53330676293663) (lf 53330676293663)) (lf 9150449853405299277976) (lf 101553310987325458780586000) (lf 69826438324327))) (node (node (node (lf 188423) (lf 208914457788476) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 2031623) (lf 128104447402149) (lf 128104447402149)) (lf 9371806279240076607646) (lf 999920078253801626)) (node (node (lf 117108525703317) (lf 3178773) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 117660227125306) (lf 4228259887) (lf 4228259887)) (lf 98530627489893313900199942) (lf 9445746397716005191888)) (node (node (lf 120409073868947) (lf 3277119) (lf 120409073868947) (lf 120409073868947)) (lf 34638441930775) (lf 6241755211) (lf 1117024664621465768)) (node (node (lf 8265006124671624773776) (lf 3441009) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222026805) (lf 8855446076609772716176) (lf 140203773485287))) (node (node (node (lf 368669) (lf 1153061708313116862) (lf 368669) (lf 368669)) (node (lf 8560118005452542083208) (lf 17046683665) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171377) (lf 1826911)) (node (node (lf 100615582834835) (lf 3490077) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452263) (lf 139650862661696) (lf 16040452263) (lf 16040452263)) (lf 8486466157489704943750) (lf 7315726373)) (node (node (lf 14832345243) (lf 3375433) (lf 14832345243) (lf 14832345243)) (lf 1515577) (lf 15906611405) (lf 130857655943338)) (node (node (lf 3557072931) (lf 3506557) (lf 3557072931) (lf 3557072931)) (lf 106115557187741) (lf 52232641470535) (lf 62129856913457))) (node (node (node (lf 927837191354318982) (lf 1157561459784024256) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 123156577386536) (lf 102816082649251) (lf 102816082649251)) (lf 5570601027) (lf 140202833862863)) (node (node (lf 13745439023113) (lf 3457321) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751783081) (lf 126458199326806) (lf 106114751783081) (lf 106114751783081)) (lf 110514274869385) (lf 131407277777095)) (node (node (lf 4228112407) (lf 3359063) (lf 4228112407) (lf 4228112407)) (lf 106115288719513) (lf 16040730831) (lf 132507057873101)) (node (node (lf 56628003282983) (lf 12483338298) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956079) (lf 1777753) (lf 141303419347121)))) (node (node (node (node (lf 873787397950718084) (lf 17249018041) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322021408760414342) (lf 12482723847) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 105015911309487) (lf 123709622395033)) (node (node (lf 10403111059) (lf 3195149) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 14228570166) (lf 12684992683) (lf 12684992683)) (lf 918844288368394372) (lf 12986944728738600452128)) (node (node (lf 1269787) (lf 3408183) (lf 1269787) (lf 1269787)) (node (lf 33538930286629) (lf 139653681234026) (lf 33538930286629) (lf 33538930286629)) (lf 129206509478091) (lf 62129453998121)) (node (node (lf 53330676293657) (lf 3539301) (lf 53330676293657) (lf 53330676293657)) (lf 11584834534455804051498) (lf 132505178595533) (lf 69826438324271))) (node (node (node (lf 1237127) (lf 210015244632158) (lf 1237127) (lf 1237127)) (node (lf 128105521160359) (lf 12080021521) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238779568160) (lf 6510321741)) (node (node (lf 7822230220957885309060) (lf 3162391) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468971) (lf 131953878499386) (lf 7449468971) (lf 7449468971)) (lf 127007083520195) (lf 9445746397715736690848)) (node (node (lf 1946378261) (lf 3440961) (lf 1946378261) (lf 1946378261)) (lf 11437260579666835947558) (lf 7315497029) (lf 1925227)) (node (node (lf 2617548835) (lf 3391859) (lf 2617548835) (lf 2617548835)) (lf 4094124085) (lf 121510599237829) (lf 140203773485231))) (node (node (node (lf 1417373) (lf 141304358969569) (lf 1417373) (lf 1417373)) (node (lf 58827026554915) (lf 102264782405656) (lf 58827026554915) (lf 58827026554915)) (lf 141300197728417) (lf 69825498701903)) (node (node (lf 118209782161559) (lf 3391779) (lf 118209782161559) (lf 118209782161559)) (node (lf 62125695688745) (lf 131954818023496) (lf 62125695688745) (lf 62125695688745)) (lf 57729259987013) (lf 1603340847951921188)) (node (node (lf 12684861589) (lf 3162443) (lf 12684861589) (lf 12684861589)) (lf 35737953558569) (lf 5436465223) (lf 62129722712141)) (node (node (lf 3557138469) (lf 3408255) (lf 3557138469) (lf 3557138469)) (lf 106115557138589) (lf 12617996333166656897046) (lf 13577312605488242360368))) (node (node (node (lf 663569) (lf 3219847) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 16644374568) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644359235) (lf 122610245099679)) (node (node (lf 84628054252200188107194376) (lf 3244331) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132503030833321) (lf 139652339056726) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035269) (lf 130857454854342)) (node (node (lf 10805829783) (lf 3342681) (lf 10805829783) (lf 10805829783)) (lf 136901614297241) (lf 14966972615) (lf 130307833036972)) (node (node (lf 56628540203047) (lf 1736709) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705591) (lf 53332287234073) (lf 9445818464107210014928))))))
set_option maxRecDepth 524288 in
private def p2442107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x119268ac09f0759333e2fc8cce9a27331c41f4d1184161c02687c7830e9d34361f4834c9a171e1c6788cb69a1326ec4dc4d0787e22102682c75b1a071b1436f4d0186822ddc19f48ad915a01a24c8c993132133fe3ae883099fb006c09b8ca899f72e0c3a24cf9877e20d267bc1cf050133d65cc89cc99e7276448d832499e31f64677c9db19db27744d94ceb8f9a1d3a674cc431069339e4188ce5988620fa671c69d106a33865ed898a99bf1e1466ec6cb0ddd336e18683249973129c65c4cd981be314a66bc1dd172d33560ee86e099a71d6436e4cd183f21bc2667c5950d35333619f8ccb93c233264e38920998f2784662c9c71349330e06f811a92fb25f44c98924998302fc0504cbf92f227444df4cbd8192177a65dc2e70fb532e63c186ee996f1e1c41f4cb58f0620fa659cc270dbd32c63c18850995f085c3844cad842e1c12655c5310c6132a6298863a9283279c21f889391262502653c5310c7132963cb86ee9947196c41f4227844e1f6a598cb31133132862ca87d8993f16543f04c9d8f2e1bc264dc36f08dd326624986dc992f16e443c4c958192324e1f5834099231d844194c8f867e32365d189208333066405480fa9917002c475887d939621f25afcb5f00d132260648342969712c42ca87d9136627745a54c87861a0d02642c0a9064d320e1db843e913b227402e4b37949a204c52a487b966e227a43cc87b10f1320625885dc98ff0f2441a4b338dba2ccc4cc4c7d976e1b7a4afc9c912bd0f8e242854709450f861f1805f07c131ee36186c5162e1e9458e4895906a273444a89db168931e61ba8c778422096263ac7b118e708543804c7186ea0d32637c7d10e322c9c2628ae098db214442a841d16fd31262668c4898d7154c2514c6798ce1c6438d8a7298d31ec44034c6795be1c7453e4c6598c62b6c38e8a7898c71c3c3888a7298c305fc0c5846a98bf15f42b8880698bb106c42cc7b510b1316e3d985a3100d316620c885498af0e240d8811a98ab187c35f4c3d89861bfa489cc3d1225314e30485f097171ec45c54c518e461c02627c1e5189b081c12b4c4b84120d424aec9bb12b931263d786fe988f0ffc6094c459062310e5da89cc98831e9c5be4c3f93a620c261ec9d111e530ee1e4843c9873196c61bc3f510852ff64e3897a92ef27744bb498597322652204c069081224de45789b1126d22ce25886ee911715845fe488580d2222c4594667915e22144c28666986b0fa46094c33877e0e82618cc27107d30be24184d0985b04dc1d948f9912623e2615c7a1107d23d64e388f49853210c613cbb5132930966108834984713142f84baf8052009c5d74c219662245260fc78d0d861bba60ec6c30de5306e361878d0e1a1bc260cc7610dc5305e206834e982b08443804c138cb6210a608c685181f1f044284c0d898a1bfa5dec2111779302e41f8bb5131130260138025004603fc1968c0797f62322602c23d08cd300e16a80769803129c3774bff97f624f25fec563107d2fee4e8891297f319a42f74bf793a2265a478cb5111e12fd64c988cc97472e8c4204bf38ce621525f8c7970de924ee48e89dd1275233e4e488ce97df210c2b7884097db18f431a48d1939623425f5c7690e1a2e5a5f3cbe712212fa63c9883e97cf22544ed884297cb0c0c2364be386fa0d3a47bc3b91069224644888f697c319ec295863a97bf195c41f4bdd8f5a214a5edc9d1139d223644689cf10692f66108835097af195c4214bd596a224425e9c6570bdd2f461b7834e979f180c33985ee979b19fc2fa4bcb8f061c025e4c37d06a12f1e296863a978b191431a491b9126246a5e1cbad141d2f061c5830304b12efe44a89db10812ef61b88350977722344cb86e097732ed44ab4bb79336245a5dac9dd13b52ece33e85f4976312bc3774baf8d861b825d6c81313fd23b64e288ec97570e7c497c895125d2ea6013802506512e9e2628b9c90ff01a4455887f11a2048a5d2c97b1747271c4f04ba1898a1c124a9c9c512a52e7e2538704973b18142f84901936224025cdc30f077e0c925ccc9dd13412e5e36186de911f1dbc3b8805c81eb0c344ed89e1112a223c488893b12420c9c21f80f506810ace1598264972b257c4e4894496ff16045bf4b938f86160403b4b9184fa1d5a5c7c6c50eb61d125c6c20b0e521c125c5c7af00ed2e263d28756970f1b143b08742970b1b143b08b410e862e0e4e689a993ba26a25c0c57d16ff0b6403b4b7d90ba21425bdc12f026e04d45bd801f04e209dc032851d00ed2dee09781350a42149c032826d00ed2de62a5863896ef03340658b7296eb248c4d3c9bb134d2dce0fe81ff16732ce40054b71875218ea5b7c4270d0e216a5b6c1370c69266e448899a96d703241a04b698b0618c25b3c5570e9d2d96341868100ed2d4e00581df16a52d8e21283b296c31d443ab82ad0a9601925afc8ab16bb01745adc87f113d2d663c286f090f321e40054b578a5a1d525aac00b16a7017443c89c911392d464ee891c969f07c40e84b4d85420eaa5a5c9a10ddd2d262958b478d0218c25a2c3ff10812d0e3b48b41879220ca59fc4c50bd92cf625d8b3b8a4e122259cc06910fa272c4554b3790fe2cd64558068966720c4598c88f13a52cbe242874e965b0dec08d4b2b894e1bca594c20b0e092c9e58b870d1641) (q (ReplayFast.packedGroup 6 0xf4c5458dd515e1375e0648a629bab261454f830d140221ac6e68aef14c61da4064835d1066274c4e3891512420c946e8c34303a607c41294db395e237145268a0110da37346da4d159ba21174515894f0ba6261468a8db301e137466e2894f0ba637445784dd393a2273c4194dd18182261454f8a2b140221ac57787691b9a298c07680ef003205fc40a846515160ed41ea830d06ba20cc0f689d304a6373e4e381f112420d0a6e6c04d04b6096440a8dcc9b3b28046ce881514c6013412d82591b9b072c0f682a9053a0eaa6cfc78d0872292c4ff886d15d21da465189e113be278c6cf89c713a226ec4a48999134a273c4dc89c5172e361441987db121607fc14b82e89b9721845784dc98f6e216a6e3c78310b537163998af09b871e0c37f4dbf83e20d0a4a7cae5129e2bac2628dbf15e2370630885f09b7f29345158ae5129e2bac5788d958e56131430887050dfe17b41078d94926f169c35c440b8f1e1e4403489370815253e572894f1afe2bc26decd97075935fe39986111059253e6bf894f15e136ee3cb883e9b7309f41d54db78b0601da6dac3ad1b2e11925efc4bd0be1253e57284d913fe28a4308886110d62bcc577878d0ed217bc4a78bde9b6706141d64db18eba2bb26bfc985153e35fc5784daf8f1a1da43ed883305ba36b61da84669b572b9c1d583ad16f618c26d3c6570bd91df63be88549b4b19f442d4da385ba07c41284d7f81822b9426c82251456292c4ff8a29149a28043998611105a2054435886110da2a2c5778af315d21e343b48d7f14c60d744a78841107e101c20286570cbe01a42f688a9094e272460f8d2f112e268434a86910096277446380fc929f1e3436189e113c6367c4e389bb128a26644d289b913921b7460f87d9129e11cc2af84b69aff1e3436180dd009a03646bf883f0cae17b425384c1097a307c03b801f040e265a6bfc78d0d8627844f189c7137626644d289b90dba307c3ec848b094e35fa6cfc78d0d8627844f189c7137626644d289b90dba307c3ec853908e612526cbc17d02a206d26c1c1a9026a06426bfc5870a15265e4d189a113a227744cb89b30dbe1f6c0e982dd04a126161ba8a4d069a08445758af11b4a26143858d7f105a1c3c3868ad915de187431183031b3d35fe4c28375069a08445758da715e126166d2898515ca0dd460b8af1149a28ac1a6820d1b2e2bcc6bf821115d608240f880c11402360c6d18dab15de1cbc181882d08ce042440a815b07aa06d40f6861d00a2096a6d5cda306ea305c060834d03e208445758af1149a28ac1068d9715e635fc4c28ae51b0636946c289a313a2273c6d5882d021203ac04f8769075a0ed44194dab86ea0d3411e8467076a36a63b488329b4b0dd460b8af1069a0844575817f1b46369c23683031b49369e4358da58e1a2bba6d1c98515ca0dd460b8af1149a28ac1a6820d1b2e2bcc6bf821115d607c40608d8308da11a416e8303076a2bbc3c68d998ed236426c1c37510d621b46c18aef15d227843c6865b138e25ec4d285df10161bc24c2ca2b149a28041ba8c17069a07c41088aeb15e208346cb8af30412039c03b80e5003e26142638d990bce2b9c29386310912154c2524da18fb233b667689a09b3f11b4233815b036936662f6867b15cd261626387330c221b0c41685ed10d615ec57784890f1a1c343b4848b130935fe1ba834d04222bac104820d03e217dc6cc8ae51b3a298c6bf8ad90bf22ba443681b1105a08f42364d7f86ea366457285f70e6620b443586c31b062bbc4f0878d0e1a35fa6cec5f70bf617f45748ad910da366e399882c9b2f21846cb4d998bee0dd45158a4d1402037c07380e51b32298c03b801f15e6131c2f686710aea2ba42ff8ad90e661b0c416850910d6122c577878d0ed21c344c24d9981ce039403b801f0d0a131c2f64d9790a621546cac583031a01da6c9c86f0b5a201a6c8c7db1b1f20cc6c6cbdb1369362e1d983ab02aa2d826c4c0691a9e225a3bec67d15cd1dee3bd80630ef9361e36f86e50d8e12526c2c6c30f1a1bc26c1c86b10da21845778ae915e6328c609878d07d22bac6c0c211069935fe4e389a50de135f61088c709af70c541ff83a09af32d144208d7787e22a72218c21706a910be2188071085d05164e9898d0c8220d40a2869c9aeb101c6b9c665108535c66788b4497472e8c4d24d6f899e15cc2c088029adb1964350855f0bb935ae2ca87850e261d743ec4d69882e036c1a74d67957a0ee45684d658aa216ba6b1c7b5166e01da6b0c35f062a0fac19f49bf937e20426afc4dd09b61a6a601c041180535763da8d5b884a214a6acc2f90f6a201a6abc42b10a93556187830d153526164c286f09a9b07746a68cd69aa728e403b4d518d861b145894d4f939222a26a6cbb70649352e24285309a931bbc4c2c9850db932fe4088cbf0bb9351e42d8851082621da6a2c069019e22bc4d888c49a870c3c1924d4188460d5269fc761106134f638686dc9a770b9c38d87da9a731c644188d3796621b7a69ac9c7133134ce4e388ca9a3f347c4f14d31861a31fc1ac8d2299ab1b0c3888cd49a5f1da460f8cf5106134b62788d2b93a634a64e3895a9a4f181459f4d258d961e5c6684d2393a6348666483409a3f269c3774d1d8b8217b268dc01b013e32a268cc01b099603a42fa4d178712) (ReplayFast.packedGroup 6 0x6241d6432386462bc26f1c0a501f5223e3bb877900c921ee3c98795111e36ac43d8dce9a9f353c034488f9b56376c4474de18cda215266ec4b119b937762c386a09bb719041e888349b9f20cc41883d1079e18fc02e4daf858a0b0c19f4dab880e25f63308842911f21ec447491d81520f4419348cb82960c9a357c6af00ed199e3338068914b18c457346af8d5e0eb23bec05d130e2292357c131003d1a663ae883286471a645268a0107160c8c3be897d11962bcc48e8aef0606119c23683b507ae0f54032830312b62b941c58a2b149a20b435789df13a2273c4198c910eb22bb440487ab0f521acc03b81a50c491abe4ad8783107e328c32b8ae915ce1abc35986310a9620226b1c6b31011256e4008551100d24765008a4d07161df44658af312fa261454f832315ca1a6456c8a2b105a20543b48a8b061a256c6968ae90c42298c02880c906ba358c1da8d9105ba24726b1c46707560b7417e87db1b3e26dc6e782569a5b16546788ca292b7261454f897d07161df440a8a8b061a28045268769105a17dc4658af306462b9434c8ad91456292c4ff8a290f061e543c687930f0e2bac57686ff0e02362c25381f1041609d40f6895b15d21884531805101920d74463825b0686199416e891f124601a44e889bb1156273c4dc89cb10661f8444f83d1079e164402e495b8b2a196c69683b51066274c4ea89c71376256c4dc84f1193e011416e825a9a5b119c23482dd03261f8435089a1937226ec4c748cb8efa0c8c572838b0d322b64515885310aa160c4658aef0606358c4cbc18308d9232e42988550b061e0c5268a2b11961da457587c300ee060c6f0497d87161df41918ae50d322b64394872f15d62bbc25888cb15e6307c4d189a113a227744e789b31b5d232e25886c30ed2214c42a87830dde26844ee89b30fb21654574866d15cd1df61918ae50d322b64430886b10da2bcc5778ae90b2a1df465189e3137626e4454c7690fb11df64308af306462b944368ae90cb61a6456c85f910d62bbc4c28a9f071608943c187950f1a1e4c3c38aeb15da1ca437f8701094e07c4107820b102a2a2c4638a6311521df2463c30d01920d741a1897d0bc122a64368ae910d62bbc2ca85f9071628041da83d508ba07b43b4825b10660114696477d90da2ba44358aef0b2a17e45158a4b13fe28a45268a010efa007c1d6813715cd1df607984a70992121c03b874f02ce06943ac806908ca22a416e89c90fc2225c4db8049138e256c278432387161a645158a4d140236ac1918aef0e5e0c0c416846708da183430a881507aa365c19ec0510766367c12d4323871636ac5268ddd0d322b643be8af30ed2378c191882d0c1a2ba44638595076a363a191ca2b149a280434c8985153e2b646ee8dab0efa2bcc1c58de300a2298c3b48729102a2bac54586c306462ba43068ddb067a0ed441989d3138e26644d286dd09b6307a19ec6c308ce11a417b823d035201dc4cb8671183e129c2f643238b2a17fc1ae86c30ed21f644db89b51366271c4e889dd1332232c4d289cf13b61b7c6c288331062210441f83230d2a0cf407d4de387161854416872915d6376c3b4859515d206c46f0c46d08d20b741da8d908efb36ac3be4d8f9b1e1f626d5cddd0d322b64430886b10da2bcc5778ae90b2a36aa6efccb7188633fa6d5ca2b149a28043b487d9136a26cc4e889dd139e276c4198831107e0ed431e86571b55376e3b487d9136e26cc4e389dd134a276c60f84a71bb537761c58a4d14021e0c6ee8cc115de1cbc181880108ce201c1eb83d50aa20192660c78310a62bcc1c58a2b149a28043c6878715d62bb4394882d102a1bfc380860d0c2a17a46c584cb0416231c1d3801f07ae33026eec7830d322b644c28a9f087208945158a4b14522934500886110d621b45798aef15d21e543c687930b2a2bac39486ff0e021334265820f041601dc00f816701c604c440a806901420eb454588a901460ed418689c90ed2241c41989d313aa271c4dd891513720cac3f081df05d1376e6d3883e9bb319a42f6494b88e6252a43ec87d0015252e3ed87d905d214e44868495130e252a34cc6991b7f0e2c5784b5b85d201745ad89089293017424a88a1138a25226cec20f0e0934563c1878d181a2baa5b2c2b7056a0cfa4a7c27b0755251e1da83aa924b272c4a348c79b7a11a234ccdd914c62494578830315de0bdc4c28a9f129e345426c8a2b149a1ccc416861d15d21da434c8b6515e51a661818aef05ba1a6446387830f1a1c045754925929e376468a8af1119b261454f8a6308ce0f4c545835d061a11b40c983d5076a03245268a010e663674416891d0c3a01146cb80fd076623346cf899304a624946df4dd99a2a37345784b6596ca21526e6c7330c4620b26e2c7331b9936ce04e81530179367e0e681ec9b13073c1d54d159b6634544c28a9f129e3714578830315de118c16e84d9044a21844368af315d2367c3b48aeb17aa298c34c8bcb118f328c67787da8d3303242fd830315de0b741128a4b13fe28a40f8881515160c341ae8343123e248c46389d11376273c4dc88310d321f825eac04d0c46046a5b2cb6515cd2476186825b04b2074c0f8832517aa0d0a463c0c90cb6247449389dd1286262446389e70d4203f46518d750b1a012c3ca8d889b67253c6e28db3076a))) (q (ReplayFast.packedGroup 6 0x16ce04385b489af010c26b44cf8086133a269c04309a5135602184d489a3010c26844a180621282029c03d00a516c604385b68b5f021c2d7430b810e16ca183c0870b6102ee01680ba817b00b405e4305810a0c1a159c085060906ce042830a8107020c0d941b9810606e2027c03d009d06ee04181ba80a300f4028428b85160aca0dac08303692dee0218b7e81d300fc07440eb807e03aa077c03f01dd03b601f80ec84430104110421b8082086a078c03f01e102fe01680be8613021418441ef805e07ba0dbc083036d087e020821e84470104111421d80820872251c0310945127e018849e894b00c425241ed805e07b20f5c02f03d52da60418d9693b700b46d949cf8a8e352a1f1c03107c526ee30685ec924f0a6c18448a5833e0d9c21f487b82c6195431bc06307cd0cf6026811a86470c8c5158a4d081e104403b833d10f618dc1818b8b0e4a345440346379b7e18dc578489f899a1c2231bcaef10f60cf4191840d153e104c5798a2b149a103c208807707d21ca440a882d15161da4186863715d218843068a6315ca0d740648341123e249c4e88943139e279c4188841108618f46e186570af2229231bcaef07d2227c31b49b999de210243dcdbf10f52696295874e90f721ec578494b835611ba43dc32308262bcc43d8303067a28ac526840f082201dc1f4872f18be20544a5884113be27444e789850eb220c431e8ae70c6226662c18575100d261640085771011252e1818a2b149a0c8c207841100ee317c575841315e6103450087830f2e20045768779172207b4111825290f72bac5778af1067a0c8c2068a9f08262bcc1f48a4b13fe28a41c5894b15b235fc6e6873315ca298c41680c9102a18745458ae9061a21ec1ae8d2092971da4361870d0646104c579878d07d221044f089e3138e26ec4cc89a513721b7460f892189b61f62466c52b0c610cf619e8af0915714ac3dc874e90f7274c4f0887b1081227e2618dc312410cf64368ae90646104c579886b15de0cf43948a2b149a103c208807707d21da444f863795b21c642ca863719e2210231bcaef0f061e1c6e18aed0af215fc3ab874f075209d43c085570c6e2b9a44fc72907d228ac5268cc109862b9460989df13a2273c418863d15ce1bfc5c08b68867b0cf457846af8a56161219ecaeb0646103454f841315e60fa421c8225149627fc435886d15de2ba43c6884113c2277c4f189c713a226ec4cc89a5139e26e419e445786ba2daa19ec78d0e1a36143618769172e307c0ff87d90dba20cc14b859512950c8e191845715b20cf4181871915dd0cf6578889f08ae2b646e78aeb0d5e0c8c3858a2b149a28041c5846708da20541ea871915de2e2c0be81a50679227e22b8ad906461c6444f4457919a0c0c5778d9508ae0bdc1e98a8b076a2dec4ed86af11560c8c3858985153e28ac526876915e220b430e8ae912422bcc3e087b710aa01dc5768189076620cc12e89d5171e26be4dd89ae919b2dec4664d95949a2dec191870b15e20e2c234882d1b9a18746de4b7b96f62bc25cfc6570d712dee5bd83d31516117422d83b513b60c8c3858a2b149a36525bdcaf110c221ac4368af311562ba45268a2b13b633045728ca313be27444e78aef0d5e28043b48db505ee20c431e8ae7075a0eac5bd81351b6e18c24bdc04d0239248618685f70c22188c5728a630cb6328c064835d13c2271c490897b068617840f88b9e9b6b0e2c6e28db493b71abc4558323149a28045758df31b820ed41eb83d500ca2bc43858a2b149a0e2c3868aef060616a423688090a96155c3bb8aed192227344ee89db15ce18c432b8583030620fc03b87b515e537066f98af1071637c423346af864637043578ad91b9e2bac5788ad90e1629341c5882d0dfe1c6457783031002201c23686b30ae635926e7c70f06451abe6e083230e16261454f86af07a62a2c6e7830308ae37ac4298af315e235fc4168dcd15ca17dc30e8a630e021bfc57481f1094e37b26e7cdc1119b2bc41c58d7f11991abe191870b145629345008dcf06061abc6f54dcf9b9e37061918dc106060bdc22e8aef1bce37ca6facbb5196d37ce6e08df1860637ae57783230e1a2baa6f4c95f0a3137066e08af09bab0c9448ac9c712291abe380820f0d5d26ae4e889aa9b830c8c4358aef1bd221ac577838b10da0c8c3858a2b149a28043868aeb1b8a36d41da83d3151636566ea8ae5198336542628dc0915722ac6f5830315de33045784def82a211a2660c78306461c2c4c28a9f071633044298ae515e61e34575882d0e021bfc40a85f703e2129c545871915b2373430e8a6315d237b632d88c69bd722ac3c183230e1629345008deb07ae0f54032895b15de37a419188ab0f061c2c6f583d7149a28041ea806512b62bbc578838b198223365728dcd119937ae4558dcf9b7e119a68ac5730dfd22ae68a889f95de21ac57847679bb61e7403488ab1396227c6e787670eca01726e5c26d05b534563c183231a2a0bdc22e8dcb15e61e346f38aea8d5f1c0437f8d890d5d379e3858a2b149a280438086ff1b1237a4357c4c3097e1aba68acde706460f4c54583b51b962bcc22d871915e20c8c3858ad91a2a37545724de78f06372c579878d15d62bc4191870b145629341c584650e021bfc1078de71bd31c6456c4de7898601dc0be83ac9bcb) (q (ReplayFast.packedGroup 6 0x277c1a0884301822f4a71dc38d0c2a20b45c980df0bde17c41a783510cf61bec20a8015043938e656b83eb155d38de46f89950dbd308e06f8613184538d629587569c671e1c58e4e3186822ab2717c11f0c6936de23c89349b5f077453f40d1868236bc6db80d09c5b222c34d4e2b89b61a82714cad10f0e2b4a713c38d06f2297216fc7db0fb20b7c6c24e2584e61d42711c3b7032e10fa710c18308d5387e00b801300813876193813f0741234646888fd04ce0e8c04681229c3723f459a44f3808e13ca70cc76b0b261f62706c1dd0d862e2c3d18e0c9c2f068434f4e1583ba1b920b4c9e71126277c49889e1122a0c3c1f883b702d121fe15f887e9c2715ec4e74e0f9826383c1d04e118f4a1bfa707c8e113cd37fe1878dfe9c1b1b8459a853f16b9342e3ad85951a15382e3ad8e098b2a1e1c3ec4e078c12381606f85ee83e707dc0f98b389c07163c34d468b9a4e2e9c6068583031a1a2a700c0df069d37fe1dd81d9064937f658d859515b937ee4af889c9bf32ba46fbc5f915b137ce44989e69be316245af4169864e0e84452843f027a02340b48123015622ec4694ded87fe0d026f5c6cb0f2e24d46f3c9df107d373e2c084ce9b9b15cc2d74dc5880610045af48838156220c45e4dc3917622826e0c07f00f61a826dfc6c30d8a2aec3db8abc93630b9c4d84dbd861e24d26dbc8c311592f9e0d0888911b9258e4408962960f23640d04b0187e22f9c4e2c3b713892bd65838b010cb62bd26dac315067d36ce13787529b3f15d42bf85109b2f0fac1dc843c9b2b09f46c54d858b2616345af4d7f957a2b441f583a09aef03242f04d6f8ec22aa26b4c2d305ae07426b2c2150e11306658e8d51183135366488b1c9a9709f444787509a93223c3a74d3980ea15ec3ab89bf04fd34be39186fe9a4315fc2bd84889a33010c01f85f09a2b063407745b38aea16ca64ec57f09ad29663658c9c944f29645134cef87e20ffc54e4a59908628646bb4a31946228f63b08b1e947328645558cb7155128d63c287429467062409c4a3194422c7a516cd5114571d8436e4a27956230dc54d4a2592ca288636286dc943b1da43b08b1a94330ffc4214a1780e21a3250ac06f00d61a32509c7e90fe21d3a506c18d01d5282e5878a670bfe2b82504c49d0a1528160c680f0810302040284a01940229b41b08a5894030dac1af8a5c93fb284452a806493932cdc32589c893f703941a749f7860a0a9c4fac29b0ea127ce242849b13b927c6380870909f61cf2018cb0f15fa17ec533402d805a00c42e849ed877e1da44e58c21106527ae030813893d3010c02087088bb7176c1a149dd8e9e26fc3c049d1955a25bc0e7834c939707745cd49c98c5219344df8064938f05ac6a749c5861e0d940ee832493870fac1af843c938314b424449bf8e9e0a843ab49bd833e0dac22249b1862a0fac1af81f9067e24ec21e41db83b62e5a4d0c69f13421f824c9c7111a99007e506801e930f28144e14975940227024b9c9fb137d25c64fa89bc92df28444d849699426264a4b2ca0b130d24e64fe8974924f27cc4b94085941225c203cc9f112dd01de4fb8968807b27b44b2402b805600f2019c9eb006500860108938805f00bc4934053858e0212028c02b00a5013e015804e809700ac028403580f200d2024c079009500d601a8048809700d40254017802e01da00ac01500ed004e0098076803f28d400f49c3945a007a4e0ca2b003d26fe512801e937b287400f49b19472007a4c9ca3d003d261e519801e92eb289c00f49739432007a4b8ca31003d25be50b801e92d3288400f4965942a007a036c06d003d01ae035801e8087010c00f40418082007a01ec03d003d00ce019801e927327a400f406f80de007a01fc03f003d017649c805c801724e4005490f9272243a482c9391209239e49c88e680d3261c0344887930e221a4b0c98712c9228e4d888a2911326c444448839362220a457c9c5115d22064e2888091c7271447148c3938a230a45dc9c51175226e4e2889a9287272c4b048fd939623f245cc9cb117122d64e488b491f7272447d48e9939223a245fc9c9117d20464e38810914f271c453493593a226fa0e4c9d1039102664e880989263274449848df93ba237a470c9431269150e4c98542829f264c0a748119382204246fc9bd1021235e4e188108b7b25cc2de48b592de16f2458c9750b7922be4b885bc8a8725a42a141c991be0722453c8e10391053e46b814e813322d404c4069916201a2451c8af00d10176453805c9143228402e488991460172005c8890015221e443800a9107220c00548819102002a66bc70d1a5d03d61ae80f488171e342054cc18ed234e25bbc6c31a9100de01b8b7696e700e45b94c6d808635ba635c0171a3130be0218c6c83330d9c0cc4bf18d962fc260fc38f1b992f561c78bd497270ddc6b44b8b8e22335a5c0c86518b92dfe0218b9281a300dc06842ed80fa0bb2175c07d05d50bbe03e82ee834301ec0d041a380f6068a055c02501550ba603e82e883c3009c0f040d3806e034a067c037019d080e01c8202840300e410042058072081225bc03b096d12e601d84b8892b00a424a459780fe165a024c0230091166e03f859a8b3301fc2cc404b8046012a493c29d1b3d02160428926810f021c6b245b7808630ba2dac03118d5) (ReplayFast.packedGroup 6 0x298c30a8bd29adb28a452589ff061e395c60988431ada21fc71acddb1842247243fc65f0cc20c3c1df8e0313a6273448a892f176a0c9c1d0839f1082029443f4e038cbe198418783bf19f220cc31f8bab16ba2cd472a884113c2277c48a89311cc60e825d5c30f1755370e6e180aa9adb298c1998a4d1cd22b9432b8e3b108605a456340d381a6306653a881314fd23064eb89910d3922fe31f8e028adb230472d8b3517fa15b42afc5e10bba025406740d39832204c069836906ae0fc41ff83bf149a2a7c5638a631c762b942af85f71bee20b4385872d0e4e07745778aeb0ed22e5c2b1cb311065157e32d83f1158e292c4ff83ff1c9a100420183e9061e0efc1cc855f13a627344eb891517fa2ed44c8883f0ac618fc32088c503b20cac46d80ab116e22fc6a780cf0ada178246dc08b0b76177a462cb5d1cba2cd22afc65b07e20ffc52589ff1c9a100420183bf19f2376c419863f0eb21dd45ae88c111b6396c59a81a117fa23144f289910d4235b42af85bb019e1782462ca4b13fe20fc3b388c498330e64069836906ae0fc420083ff08060fa418783bf15e2283c5088a55146e294c5568ad514ce378c7378e4913a627344eb8d35122a24bc5da8991107e1e0c4e8863d0c9619347008c1900ca2bf402c85f915c239d4442894d12da077419581430d3e166438d87691b0d30661b48a6707e22b541ff8aad15e20d5c200840307d20e6473e8e7e93a317dc5568a551c022bf42fc8ae103ba0cac05185d1091612645c9834f069a035c4e8896f042e084c60c8e35002939fe6f18a53146e29545088a0f0c961934700806515fa0a242fc8b5d15c239d459a4e7d8a66016c57883ff155a0da45338de3107e24541f88ad514a628dc52a8a1106ae100420183e9061e0e6432680651c022bf42fc8ae11cea399c73dc1dd065539d641f879d0f262c7459087791ce9399e4518e67117a00140554e798602202273bc797162d392657883ff155a299c6f183f115aa294c51b8a0f0802100c1f4830f077e0e6467c8ddb106618fc3ac8e0115fa17e45708d4d03ba32443ba876916ba222444e8b21166a22f447d8e7513c2277c48a8931065602ac002808d1c9139d641f8c2b0f062c5c39188010e021d441648301042e09fa737c39901a62bc41ff8aad06d2299c6f183f115aa294c51b8a0f06ae100420183e9061e0efc7308d35122a2ff473289cd13ae2ed44c885630c7a18fc3208e6b1cde39ce578836914ce0d5c7008afd03ba0cac05185d109160d3c37180c11016177a732c35706d22bc47308bfd122a0ffc5568a671bc60fc4200840307d20c3c1df8cf91bb620cc31f8e6b13122ed4732883e9cdf186c5708e6f11722d747178e7183b20caa737c8db166a0684736c5890d4139ae1b48a6714a628dc50783571c022bf40ee877506562d7444488db166a22f40d080ab0b7635b2732c3bf106633e431f8ddb15e239845fe891507fe2ab45338de314a628dc507840108060fa41878e0115fa07743ba832b16ba222459a88bd0ada02ac04585e09cc30ffc5568a671bc6294c51b8a0f07e2100420183bf13a6051472d8cf9106618fc7304de38cae196c7038afc81a71b443b286d101a6392c4e989e119f21a445d683ff07e2393441f83bf10661d642008de281a7034c3b2c8131495034e72580d28a2f1004201830f077e197c41e88ad166a22045ae88d10a2e1d9436787429cbb197c716888b0c7e2f9c35040d39266274c4f08e6512322fd472e8e4d178633e431f83bf1066376c069883f077e20cc3ac83f108020ffc6f1c4030ece378c40988c5953e2b1c57683791189378e20084031cd62cd2462c7830ab630ac3c98aeb15de1c8437f87ff0e9e20b42a284f90b5d034e20083ff08060c3c32f865b0d2a228c59a8c0911aa23145ae828f0746048c0698de29cbb39344e98cf90c7e0efc4198ddb10263972735ccf90c7e0efc4198ddb1cc139761f883ff149a27fc54f8ac714c6397471d8ae49cd32a7c5318e5315c939964e9830f17523994726c81314511b4672686d09ccf228c59a88bd11a202ac048808d10221d041d146d194a6392c3684e2f95e202ac5338091011618242ef8afc8da3283c51b8e65122e224448889e112660efc4198cf90c7e18f46ed8401080638bc41f8767163a1dd44f0883f0f0624cc3ac83f108020ffc201830f111223543a8825d0746048c368809711bd38be2008403061e0efc32b865f166a2d741478e2f074539964f0893319f218fc6ed840108060c3c1df8d431bfe398c0ea8b5d0efa0e8c59a89030cbe099c3b3883e9cbb196c49983f10802100c1878e5d1cb62d746ff828f12220e8c4bb812311d716ec04985de8da32d7444488eb12122cd446a8c2b0f26048c176800503ba1b44102822a9cc70c3c6ff83271112023446a81229cc31dd45ae4e5f800a00242de4e5b93c2263446d8e5b166939764f0898d11aa233c45188d90cbe396e44581a10d4139664218e579c96278272ac30f077e0afc1cf8e4b12652eae6ff828f17562442729c6151c093946396882c9c9f33e4726c9d31c9724544e54e4984ce0e8a2b1c69d107e1a6c0c9856308d211b46a782a511b20f9409d81a09c5b197c7164e4795261e1c54a4e458e463032721c4c50e11390636486c710f938fe58687871615034e04980d29c7b073c13f4bd3923e)))) (q (q (ReplayFast.packedGroup 6 0x34c2b68007097221ac28b8ac706ca05a43a088431826392432b8e688a2f0da4563851702d2210a25cc4b90faa196c32b8e6906b61d0472447d5877e210c4ef8bdb11a112e625c851710851f4e6108cf88a2f0da4525830f1c6a27fc514887e89730da4525830f1c6a0efc4f089df122a2f6c4988d4d173637fc67c883307420e7c57781d50c7e1d7402cc77d1cc6240c457400787e22b1c1ff886b000e195c32d8e69149628a402c43bb98420c9a02cc30f06d238d41df805919f2274c4ea89cd122a26bc4978d4d17360c9c6ff851680b30c3c1b48e35107a197c31f869313fe2ea4577400787fe12e47138a29180e292c4e68bb5107e274c5fe891500b2015c1dd840107fe100c1f48a9f15de298c3c9878d1cb2221445c89551c0202ac57285bb000e17e446d4059980e275c4c88a4b139a2ed441f830f077e274c48a8d4d125e34d4730883f061e35341f8840107fe100c1f48a9f15de298c65b87931cb2228c47e892511ba38045728e17199e0164526869f0faa1f4c0ee8d869cc3190431f8dc50f262bba603c3bf11a320cc3b48aee8973100420183bf061e0da471a84b913a6273448a892f176a2e6c1938dff107e07545258a2915de32dc3c988d11cb112e618783691c6a10041df8cf9106618fc4ff8a4b14522bbc3ae87711b8a1df43c98903107e27844ef891512622e6c60384b89a3f1e842578d1f185538be2dc85dc9b0b2f6c5e94d4d804a009c1954ba99cb237144e882e30ee2245c68487dc8a2f02940ea8516960f33e4670869a94ab01fc6c24a4d80ae0c3c0a1813d065612e61d181d504cd11fe23f84b893fb184459f49d186d232146ff8b5c8da30fc4421456d9026000a1ddc30f077639c20ecce830c61000e5788b0514fe000c5878369077e0c3c0ec89e113be24545ed893119f2376c31f856d051e2ea41d0456d81a621d453f800306b60da4533835703b2277c5ed8cf90c7a2c3c31f83bf1066376c4f089151a6a294c5078871061e0fa473289d103ba31ec3ba832b126a228404888bb0155076653f80d310ea000c1ad8b0f06d223ac5568a6706ae294c51b88710fa210e41df830f108620fc1f4840308021e0c0ec8cf913a627344eb8d35122a24bc4c8856d13a2192c3268e0113fa2bf414485f903ba0cac3688d4f1cce25ac02c81430b321a7a368c301107e1e0c42183e914aa2844445879d0d3e2c740c9888f08ca0a7c3a8456d908610042018a37061e2c1c73d41d994fe034c43a800306b62c3c1b488eb107e1e0c42183e9155a299c1ab8871077e0c3c31e863f0c82293457e81d90bf22b842b689d31a6a24544e8456d94a628dc52a8a11141e20cc6a687590eea2d7472c855b18562c5c39187010ea2073c10c8b931c3d0766069887514fe000c1ad8aad06d2299c1ab863d149a2bf458786410c7e23ac421840108060fa441f8a53146e283c21c83bf061e3994730856d13ae34d448a8bfd11722d744c881d91cd60cac7178e7280072bc45878a7f160a1b443a086d100053a2e3628b1c9d130fc4743c3b711493a162fc8595199e051c350475f8b221d7c3ec40078156001c04584b90bc5033e06785e29d07062431c4e179b0a385a0d0c1a111462372740c2190e1139fe109834c9cfb054c04e80ba919724c449e43bd861e0ef44654e758a822d72642c30f077a3212737c3a31cbb09743a8428f878220cc147839e9cb7204c5454e598806100459a40d381a62a2c4098e5883b71dd40ed4ded862a37b272cc0d3152d395e05981649cab15142d74e3b8772067c21f4a419482004c00b8015124d38b64098ae681a7034c6e0cae710262c12583cdc11c5a1a746a78143160d38c662188429c3b05c4049812281a7034c6fb4e0390262bca6fbcaf310262c92276c589095a13b26f1c17b0cb22cd26b6c6c30e221b82603c1731cc5034e069847c97570c3c1df8cf9106615045d589130282052c1d08327122a24ca23ecae910262c3a07fc30f077e33e4419854108fa244c0a3814b123a301c07f49138c8622244c1447d83b237fc14a89130461034e069847d1831302600a8078915f019c133447d861e0efc23e88af06b60da4480884313c2277c48a893107420e7c5ed830f077e33e46ed88330c7e0a3c4098ba9941e294c45088bb03ba0cac04680aa949b29547038e010cfe19ec20a8d5293df00544b74901902623ae5568de314cd22be23e87411026000a3a0c30f077e3872001c30f077e1d04001830f077e33e431f8a53115e210c4f089df122a33244988ba90742398c0b88e30915f283c4754741861e0efc4f7800393a6273448a892f176a2ea46a18dff064e0e841cf8c131082210c0ea808d057e198409188d311aa22ec48080ab04ce1d0440888af0006294c43f49ef94a6396467c83bf0cae196c348869511d630245018e0713dd23ae51b8e0288fb0c3c1df8a4d13fe292c5148af11ada0d5c1ad836506d22a7c5638a631c762b9432d8c1313c2277c48a8bfd17b624c467c8ddb10660e8431f8775113a222445088cf117a11f42fb8df7105a1da43968aee88fb23ac0558123065605c40ea85e10bbe11f44404d6d861e0efc6b68a9f1c9238766ed89d3139a24544978e1c9c93292c4ff830f077e392442189e113be24546648bdb12620d0467c83a102e218fc7314e499452292c4ff830f0cb6380c43f8ae517b6) (q (ReplayFast.packedGroup 6 0x2fdc5ed89b7172e20cc73887d9029a0a5c44e888b0877353c19dce4d146d08b63c6822710822eac1f4883f0e1a1b0c3b4822d0ad610ec4db89b51a6a33145ed8b970dba2ebc60d8831106611cc0f8853d029a0a5c2cb88e512a212dc2eb833a91cb14f4492849486772044529833b063a290c51f869386e60d322cbc03b16b110ee3c68227107e15ac116803b10822eac0bd870d0d861da473887d91a9e22144b5895508761b744cd89d5106214ec3498596887715ac2398539096e196c2cb42278f1a1c34361876913c2277c4f18d35198a2f6c6848b970dba2ebc60d8227106220cc73887db052e06fc29e82b5029a2d743be890911ca0ba45a081e0845b1e3438686c30ed208b441f89e113c634d468489210db908b625884a70cae08b45278a4b14a6181c2f6422d8cae12c43c6870d0ed22ee43ec87db175a161c2ca8baf140e280c4ca899b176a27544208831106610ec507863d13f218341164bb980761e3438686c30ed226dc4da89b31a6a2f6c5da8b970dba2ebc418883310820a5c249814d17562d665ae8b58975b00ec3c6870d0d861da43ec87db0b22136c36e899513362ed44ea8841106220cc5d58b59029a0a4c5ae4bab8f1a1c343b482c1056e306c67687da975306140744b598ad627460bd8b34922f0d041608342912308441be82568ecb0294189832689cf0f241b389151a6a0cb419280a9014a203418886df0dc21dcc3ba848f16a912e6026850e88031b2c5ac402d840a22e40168d2b0fa21002028c015002e00fa016c20511720e6425c83e110de0ffc1f48b37155a01441cc84b907c2081445c802d15e101460288a66897308143e888b9097234ac200c3f108020da4578861709cd15b63d2870089730fc456a83ff07d2081445c886f103212e4016cb3707e210043e880f306d2013c01684e78ada272a016c0f310de2cdc1df85ad09ce274c4f08cf9106618f43ac86b70d8200b432b81af035220fc3c1880505f60c04032849d141217442bf8013017515b61b483bf061e245c488891b112224bc4ec8cf9106615045078a5315c2011c0ee8c910e3a1dd411782311752241c48488fb16ba050471a83a289cf0da472544b9955a3994533448d8bfa2bf2028c1b106ee11b415283e502c6057c360811d0b5a0142171c5ab0d810a3604d80ba84530c04402420580b230620e3c1c1051a099a02cc8b900b2081407f8229038d08ae5df89cc838f2eb43b28e4d077e0c3c347822b13be39ac5f781dd0e361da441989d3139a34d448a892f0dbe0cac1cf83a1038e1b1c0ba808d167108ae1df830f097108a607f820504561d94726883d077e0c3c0ee871b0ed220cc6c889d313aa27341718d35122a34245da86df1c2a35341958229111614e472c8b5d014e3902116c86d0d6d08ae4f680fe840b0efc07f856d01fe034c4e68bb5107e1e4c3c689d51a1227b41b4840107fe100c1df871b0ed23934102807f00fa1f82102c9d3139a24bc4ea8d091a6a1c6c0ee86df0d8e1b2470a8915061e0cac6a688f5166a22b44928e4111da029c1028e6700b60b8c24a87e109ce08b20eac1c3045503fe4098aee80b322e402c8b2117723a4407f8a53146e0efc18789d113a6273448a892f176a2e6c19383a11cd62fbc57881d502ea123459a49d181fe294c507868f175503fe74883bf061e03fc4e9891517360c9c0ea8af10c0627443318afc81ff17dc5298a0f0d1e2bc430b861915c2299c38f804701fd2ee65dc8b210cae0efc1878b0501a6273449783a1023e2f145784bb997722c841b48a6701a6275468483f115aa06c441e86571d2a2c12114c7d904521f7274acaf10c8a1ae42c3871b11512ee64f68b2080b30efc18788b91d2a2c845dc884313c2277c48a8bdb126233e441983c1073e0e843b7875d1d2201625dccbb91d230da4695ca670c322bc25dcc5f7077e0c3c7488b9b064e075457886170c0618645708afd14ce1c7c02389d10f26162c256883f177213c24e8c4010806294c51b8e59091b22b45298a37141e17dc1df86170c322b84533871f014a2744440876f0b2212344198d2b09e53a5645c8e95164115b62b688429d2b20641df830f0e3607743b4883313a634d448a8e150656122c58280a30c8a174202cc141061e0efc6a68b9b03aa294c02c4e9391c22762748c3bf061e244448d892f176a2764421883f196e33e441983c10f061e4c58e87590ede283c51b8a531b8a39be0a08e6e9d1f06c435d4e8d89ea120c24f4d058e363412741c4870af2133a682c1dd1a0939ee41f8cb70f1a2c4a739cc27196d235e4cd88d69ce301fc03e87de9cd71004734c795108139960d8837708d1398e118822f056a0bb2730c75b0db9396e3078e049c930d9456a4e358386099a59fc60b167d38be2fc84b11c4f1bbc40585dc9c2f0f0446e889d0c7e1dbc41848dd8c820f0c41a48b99172396c46e4dff931a051445f889c87830f046d4c7711065089e60d8769044e2e5a603cce110612ea61768295149b0f0441948dd91722a5a46dc1f91b6923062428547093d22e60018df6915f338434f487f918233e23eac89b11411d060cf80aa8a7f164c29f87d8895312a4717456d93be2f6c6d44517922a0c9a25ccbdb126233e4419828f07421dbc0b4c1411225000e001856d15d1034e1df8da88007000c2b68a74800f2f6c48f40038006) (ReplayFast.packedGroup 6 0x36862ca87130f0a36847504fcb8cb632da7e4c42306992e962f08ba51825382638f8e089f8f0efc76b4fc58cbe30aa594c4cf16513f0e1df8832997b0fd47a845db8bb632f27e0c35b03ba38545db8d429f7f09f43a84fbd84120d321c2c3850c3602e44bd440b8ed2102a7ddc62f07593ee621f8445056e0baa7dbc30d06853ed620c8d7c9f671b240df86de9917322c1004c51883231c2478c7ad18a108be1a188f1045d115e186845691eb006c05d44f399d221021b5c483094508c638e804706d6067c17385950d4226344c788f51a52342411884f30db6327a7d8cd4d19ae14427d7c29305d539b632f8e6c9f5b1b0c3784fab842e3ea60f781d09a770dfc075476d8eda22725d1c3f50d861c440fc8ba30de126e63c389b91a753e9e12d8259039607b27d2c48709a13e8e30485ee9f430c3419349b785c226da7cfc9e1107d3e761dc88329f3715842b787d89f330fd45b54f978a5a18c27cac7090dfe08fc39e4f938a2a18c27c8c355047e0d3a7c7c13707613e363b086de9f171da45994f89998a1bba7c3c9a713c6328a7c2c1370c713e0e1ad89929f030c3c1b489929eff362410d4f7d880a1e544224f7b976a2fa27bcc0a30ba13dde08e811b013603c27bac51119ae144a7b9c4d7090e1d3a7b8c303100131f638e81dd18fa27127b7c75b0e85176e40785da9df30d4477c834e9edb09f43aa43db87b20f6c03245dd856e39a20f9cb9912ee389c2ee85e10f42202c2dc85bb03e5389e5cc89771c4d3dae16c843700e61f2a7b4c67f026618d27b3c55702c601927b2c5ad0c2e1ada7b1c7251ec3083c3804c998ee632627afc41d10a93d763e18f5b8836214a522ca45002a004c00b89709eb321045f7816f05722cd27abc5ad10de1b027aac029004e1b927a9c4bf0085399673286349ea30c341ac833e9e9f057c05d4b5f94d62a445418a95150e26c454249b785ca2d7a006c00d136d014600680509c3f003470f4d4b801a352a6cac00d1b2901b6006806c942b003450a4d49801a35224e4c00d139101ae006806a807f003401f406f801a01ba020c00d008134660068d188087003402149e9801a27a26c5c00d1b15223e006888e80cb00340324b61801a2d827a6c16302ae0eba205c35b081525265ed89351062376c23b863f12913d2e2aa849e9e93152c2984f478c3604527a2c15502713d0e14382ae9e8305642354f3f82ba06d24e8c56113a13cf632d869a9e770f2441c4f3986ea10346c04f37801a010401f830d061e25c46a080769e6b075c18883289e670dd41a94f3181ce0d3a797c72f10591f4e3e98b9a9d571eec7554f2d8f6e214a795c7a50e9d3ca60c280ea9e4f1f9c35e4f258e4a30521e2c3c503be0cb2791c67f0bdd3c8626885f49e3f0edc18789929dc33b8410e4f1d827218d2770c2d71dc13c6e2e086349e3311a423287fb10e13c5e3cb88409e2b123c36386e09e2707c412b4f118b4a1ffa2cbc3f70b2d3c3e44b80349e1b089c00f4f0b8a561ea43a748918e522242784c6311e0f160c3a74f058f7a1a0442d416f82da05bc4214f0385960c22780c4231dff216c3f488549dfb0ddc06f8c169df7108c42d4ef985aa087277bc2e70792364277acbdb12793bce10e83549ddb21947764ef182f61022777c1a90d713bb620c88529dd70b0477541c5838a06fc1924eeb856a10f25aac08b16a93ba62ca87de9dcf0f14192829108791c1e10787069dcb09ec1d947d58faa00d2771c56b0ddd3b8616787509dbf23b41014edd84f61d5a76dc2d908692d8e13d8b629db30a041d843f3861a0d641f980cd0681320e431885094230d641f58c828ccf1e1c42046598cce210a008c9d318fd003e32c8e6c801b003c00680111d962842728c86b1ca13b5e1dd88329dab086c3804ed384361c22768c79d1a9d3b3e2bc870882f3101c1a0817910853b363b98e150a7a20c26d4c3cf1b51031620380c506813b2e40989748ad315a4764c4750a313b1e22686ba9d8b03342ef4ebf826a3afc31d4ec38d0618c2760c1350c693afe3a683b29d7b25d4409896e9d77104c42a4eb98c1203a275bc2cd0609388e1f78e229d6b100c4be4eb3841e3ac617b82da9d5f083420a83529d5b077c1924eab84f61d42333cbef0ccd3aa61fa833e9d4f1e947224ea58dfe1c143d8821a9d471b1c364887893870b9c4e14ea18962337a74fc1dd0e360b9c51f893f08793a7608e811902fe06da74dc727099d3a661e486a319c220e274bc41310c22152603cc07199d07ce37980c703e53a560c3863a9d231da400f4e6791be2732732c57b0c7139360c3842c9c97060c0db4d0383be340a71ac06100be1dfa6a6c72d0a2534ae25984b51671348e09786389a1b16b42884cd78906135a60dc5ad0d812efe1d9829f07cd2ee61d6829f0765102e186870d0d862e2c4c981f9132a0f245cc8b510de20d0c19f817708152ebe1dc89b0975b05f435c42bb8576070c1324bab87920d940ee8a3e96b30fd41868d2316812d4e38d86c50f0e1b74527cd3b14872fdc4da453b8a76244a51fcd35122a1b7c503c80d0649280e0c1808293f314d424a48d791ae1b724dbc6350c76058c2a4806492a31b2418888109243075c5a948e5908207c4686422d879e1dd441942278ed21b0c386878d044e210441f817b175608b43778b7719ae268c66280290a7a))) (q (ReplayFast.packedGroup 6 0x42ce68290b1976e272a689c7971a2629626e7c7011b9e1c12857c279002942b63e18852a1571fe435d50a987ae0f5403250a78d8a32443b08cfaa14b10341a650a384e20eaa7b3c7a90f56004a59bcb371ecd003659b800c80a32cdc0284d4b966e352a6cacb371b29352659b8d48802b2cdc00a4013966e004a00bcb37002d362e59b8d8a911f2cdc4474c2f966e30ba5bfcb3716fd013e59b804e80972cdc0254b7b966e2dea032cb3700c92d8659b8b60a1432cdc1d583ad04ea04bc032509f89861c0a84ecb371a06004c00b801500861c0a84dc7ad11e21bfc2618c0299870dec6615099966e19343258064820f0d340838354a12f228409088ac9f1b1b147c65095855207b2849c37b1c0142461b3876493df2cdc00b89ee9aa72cdc34086831aa5423e59183f515a542362f58d14a1172e645a8906d101a0d0a844c6bb0d7e153c18343db966e0f6a843cb370e4e14342848623009d3c9e3f28f2698132cdc00b8c089fc72cdc1a887051fc61c02842cd8d0fb1420e2be90818c762ecc318907f82ae403a83ec42507560b4c42d4de5831e379283dc01b0032128c03181eca0f32cdc327865100c941de2fc8c80a0eb2114839ccc71f5941c6325863884ff1d543a782d304fd01de59b80150026005c03b506f934e278c3c68ca2a0db07e438b86f29e5f0e2c4358f2e8a5f15e4243852ea0d700742948280a0d32cdc29280650c9204a431a50678e521c025d0c72b174141960728354a0c71f0c42d500f830a403a830c6bb0fea1ae282fc6c519221d8469f879f0dbe32640a6829711122d744c18b350cc2190a82ec12f07613e663988f98a0b702c406c8116a0b3063c0c38634a0af21bc7b8496384c6258a21ec1f903fa07821e5c3cb05ca10f282ac1b10d7d414e3d98850a0a31cc4404504fa0322a5a826c0e300d5412e0c580a09f633ec459b824b009d41262b88e54a08f277c5a2504581aa01aa821c82110361ada820c133086201aa81fc379207b06340c7834ea0770a6c1595039841a31c2814c721205140de4128258a06b18447d250339a0e310c7ce50318416095a817c0e302660282816c2190e0140ae6728d3ea053063c38086ff0afe300a813c2a90755409625890238f2e2dda810cf9d203f310c368501d8f2e2e8a80dc21503a140664098815151528ae3628a2aa02f14ac80ac52d099d404e59b872d0b5a187472886b7071a0e2c0278d4d0a22120c2da50118e5a18742845009950a0c545414fe18a9214c2649c3591925291e7338830943f2afc5378abb148e2a6c50f840a9c3f0d641b28a6c96bf2a1c54283b916bd37460c5842c958b18ec318815702712a26284848709ad0c2640988150bda17bc806881b1c5a3ff48018a890af23e9424385130612216c0c58c031fc2343c16882cb158a03640268d1903a207bc03182ab201214c2562cb370bda121c2bc85ef201a207c40d8813102a2b140278ba90032094c31a81ed0a9230fe02f865486132cdc40985ed0bde40347168ffd1036400c5448fa50a26121c2bc881f10c203042e988151096404403880e701ba06143e4804f0c6a14943a6863d0caa0ecc02f8309187e37443b48a949ba3404c4098d551c3e33e44e98dd10ed22b4a809c769157d30fe61f8a8b1aaa387c5638dd1999224541e483591ba2336a808cd0f0f7e0b4c298806100c615241f386350756403e04f8138a01b2cdc42a8fe310a1402e5438a8314b62a141b083eb1c75402642d875103160b4468750078e1e1c3456f4d0f966e004c0284cdf8d8634f2562cb3700a234640748fe11cfd2a2659b85ef1036218440988151ffa400c31d8631030a027c0ab863d10f6195409c85571512144c26084bd200e0142544c81f103621842538813102a2bbc57587690d861c345448a8b15d22b1c79d89d313aa34d46628bab1a122fac3798a75193e074c0f882dd04a52a265448ac51e76274c6628cdf0dde343c56e500780561094802c2770755400e7ff863b0c62055c800c54f0ca93ffe2b8854506153ff61f1863b0c62055c2a986549ff708341a64ff9836e06e40ac804d02313fde59b827b1b153fd613a8ff382be0f9a7f8c4291fd93fbe34287bd10a13fb63df88529fd70b643e44fe9898217b27f3c4d717e7143c288854d094519ce42f867317e53f9616582588ce72cdc30686730bde21442f68fe383162dea7f0cb37085610a46018015002e004c68c8051104a0d427efc04d04b53e6602682589edf0b5c6814e9f81ce17ba70fcae50bde039c54f4d03966e387a016c31900590166112805896a71d6c5a9420590760812001c319000528b61b08f988f8f1cfc51647638ec6340a3e2c7c500ea1f1a016c225005934ae1b28e9e80b320ec02c403b807634aa102c3190409000e41d800296b30d645ac41a180f606827b1c6c51edd3c7e1b28f1e801f17e400744ed8bf213b269cc5831a7132963658ca483b71c440ed4ea18e263a824e8c7b11ec501fe03f89d09fbb1edc3844eaf86ea3aba4fcc47513f138f61678e3c9f4b15e47d24ba9813e2ea27edc50f0ae6144a7eccb37002a004c00b80849faf0d944f64973966e0054009801712e530f661e8fd49e53027c7944fd5966e004c00b801513d13f4e53f8211162d3f4605880a098072cdc6014e1f802a387a6dac3ff1b693f3e1e48cdb86b2336a7e6c9cf0c61) (q (ReplayFast.packedGroup 6 0x2c343c68a56a2cb0b641688750a2c724c46195161803a128c1f1914580c24512173ca8116322b0c58f8ad716460b9c3c283b91b31457e4378804a2a326545da8843164945168a29147831e061c31951458032451289bc42b08520052123c48b048e451c89b915122be14ac3a790d30c61457e0398075086e00641f4870b1cca04e402f8283102e204c89d8fab8e563eaa8aec8b915862aec1138abea2b7054c09c515595c22bf42fc8b0ea2a301cc123801d0032127c03081391cc944de8a3824700ea01cc00c83e909161c2c3408b490c62399428e85790afa15c409c805f02a605448a885030a0a17b435c88171026413c42891551aa244dc8a488770e6e113c4bd912317ee456650e86dca26f0a0c1f4870b0e6221940f7842d03a20d2c7a39137127a29fc5608b0f14ce2b547248e3aa26f2fdc89b5157861e30ca8aac0190e161c8c3958caf01e23d1c8918bf717b6454e50e8fc31c2a29ba8a8c01d093d33b67508ced1ad5453e35b84550d71056608c811b02b202f28a6c6cb0de1452e57686cb15d5452620c90baa28f091c03983e3003200742518061228b04e431c513187c618e2123d1311026091a845cae315022c7c57f8b19155e29a425887c703f203241b1908b132944f689e89e11085450e4f0913d9a6a44de6a886e18dc21f1c54981dd14f5091e898913d0af6091c89b8b250cae0fa442189e11a6a1c2c2458f6d228328ac58e513f889e112c402513d848e44c489b801d0e1618c428e852b093e1c8c89e513ba2762c9289ec48b164a0fa489dcb1d162e3c5c61387c69cef39dc58e51379cca04bc03a8073003a1c2c2118681168e2d2428e85790ae2127c28185050e461cc42f68d51044244dc89cc8630d6d44de00c842301e2007424f841307520fa424581b7102e173c82781d11e8e2eee0e98bbb224544c6123801d22621cb42505131848e0074245870b07c612843918f6d07d218c432b8681164a210c4f0911f9a6a1f1c58e4a77856621d4402424794ee204c123502383f2344a73dcd51143a2bec52191331cf52c2669a86dc94872c445718b1f163228c45218d6a95f728745918b1516362bec88f902295ef089c52bcb090cb62bda51dca5714762a0458c8a9908162aba586cb2315f6196c586511f962a12c456f424794ee091c00e84a307c61284031854d09ea1c9c399911f1eda18e41d49131102a07ba898c0750cae0744110840d2032448457789df225739ec579511f9eda1f142c24a77848e007473291310a3a18bc2b8849f0a0629dc35b86b908aa447a53bc24715e239941d483a5226215e4317801d0a3a127c09780650a0617b4295848b22761cac40b8a769c672bf432d8b0e94ef287459083e90e1638cc50e8b2107d21c2c895904f14622bf432d86e503ba29da898caf11cca0e9409783a9048e0fa42458f6d0c6244c424e806507d2195c3858a1d227244da89dc73703c60abc11e81d0a273287432b83e90e1638ce71981d322561b92719c2af05ba44ac518884313c6342471987daa26f2c8c58d86c5226b210c899cc270db944c638587350e7a082c0e881d3164244ac897ca1d0dc944b63c38d2ca25726545da8b1d0cce2c92894cd0514e9091e12388130d02449e1f18630a24b2b9453185fb15d1091e12383a51cc9091e12386810c6215f44285121943a4482891c91f155a299c22b8afca2432f6c126cb41158d091e3408413084601cc00e801910ee18c428e85790ae20f8c24f8e650c2e17b440b85cf0a0a0ea409786b901e2019404181190726093412382aea23f206c43942938fb61f6441988310b2205341498912a23b04bc0af83b0a2372dcc19f51198aa6122288bc0650a4a352288ac7510eee223c1ed905ca227062c0c283b2a2230b5421a510f830a027c078510d80c2018c1f2505590de4152885c9ab134507de0fb91098f361bc286ac01521a90b8e43782e2a20f1054236510586061c9412c45db92f2247c2ed51039cca273c31c51018f521eac68750ff892e14342a28488a06307948184c558b5a3152071c0e30be943f60f483308fab06740cf87d4a187131486146858d0e1a1468150fb885619e442d50f98eba3bda527cd050eb6293a87bc1890766379414f8280a0cb004c10c9064a1eb0efc7e190f39d260e82878c6051fd143be1068354a1db10a42158016a1d70bdc128509f8f82427a874c0db06a5439e296874ea1cb132c02150e3879210fa870c37b0102045286fcf6f0e09437638487af0f62005286dc9910d41436620683aca1af08441ba87251fc635f286ac013002e25a2869c583031e0b6400a50d181ca17d2867c7bb0f72343a866c8070ffe0a9c15950cb8a5a09fa864c2e71b21431e26584cd0026010a028c7b50f660142862c3711ff5430e3958702a18315cc26750bf843210a41a650bd8f821f0c68750bb90ee214235ac119022605440db86b510a141a63379068a1730e240d881169817302c34f50b785920c1285ac38b08ce11a417e815d00c93b463cf8ed09eb30ddc60b4ee78ff61fc415743dd87be0f7403246ed8c6a18c4097852500c907161fa86ed0d9a071273ac3c9127e274c4f08c3b087e2d0463f82951eb2051c73a4b5586fe0df40274a038d82280c35b41c587920d64186884113c2277c4f3891519922f6c449833f068231fc5a08ee7064e07140a5854116a9) (ReplayFast.packedGroup 6 0x113c763515995822c745908a97061e1d7487a514f95822c941028a96a26b2b0454b830f07412a3655b8205151944be18783b707412e7608a83490239181e45c8ac2868f01d421642e7848e0fa438582e7068e440c09b842f0c62181c20988130cae44d2303c2e7068e091c8818137085e18c432b83a5025e0ea482c83e909161c2c3038b9d086a3b6c88882cb00da120c24c849b00ca0abc8a78709225e1ce40f4917ca25f1cbc89751518f2e211a8a7c65714ad44be40b81ea9f9b21d44028734973b1c2c2128b47002e25cc4b286c50ec21b744cd89d516822b8e40b8a408c0f108c409865722a110be4e7848500dd0d1e1739059048e0fa41a3842f225e181c21b8fcd1026195c2458a569487290c59146078c0e195c1f4848b1026295e38591308c0f181c52b850315c5295e31889cf0ae2453a303c41520b20fa4245870b231e181c4098d51164a456452b4607973a140c3038734a31f463c3938ae2a31f2b0431888c10e5645fe40b88b8a2ef2b0458e8b2122ee2a5a897c2e7102641641a3912f086e3f3432b870b22a145b658e8ae115fa2c5c812c761204945461f49135891644c2897d12f085e0d1c82c824707d2122c385841522a2195c33590d5002e004c4b286c50ec244d28a8c2e7085e44bc4378f6515c723043184a3d95fe2b8c51e8b1909622dda897c347225e0b9a89fc67b002e004c68c512f90260fa4245870b22761c94890c81722cd2e762f785ed1a1e039435ac4c7008510be1a382e720b2091c1f48433085e0b6416a8fcd0cae448435a866900ea2034245870b0e12354440b917e901b13d479b46b580ea1a3440686b509ea12645ce80e500d9203640991030e1213d4406512185ce204c1739059068e10cc16c82cb1f9a01d4890866905aa122c897916ca24f1a9c893512f8e463cdc38451278d522012890c449100a204c43a4fcd80ea3f3279bc483099d2ef604f80ea901b047c245870b0e6a1cf438484830086027c5de8a1d1582114c4cd86dd1442203487a8a9288a727547ce8ad4868f0b9c12383e909161c2c881811f030e0d1c340884f109a19b42248453002e004c03b89650ec21b1436e8995125e205c8278f371865114e1f482cb0852201422946b590261cd2229c813023e205c54b8d551582287487a444989fe15342d7434785ce440c0c39153048e0fa4245870b0c62273c2a3857d090a15c403a8579093e01bc14385030a0a027c09685ed00ca205c409904f10a244841a3842d08a6113c22a8449055e04740e9912317ee44ba1a3c18722a610648a486b901061ad41a3918ea2431fec398886503d60f84157508b83d60aba5ddcd1914290b9e8a882e707c6451c5dd824707d2122c385919115e2422c8938657224244fc00b858322e2456e3948ed2a27f195c245870b22b61282890d19115e2449c32b83e909161c2c20688152032448451889df108544f631c8137104600fc77c508b848e0b9c8a88af123220f8c8a3918107d2122c385872d0e5e1c8425084a50102005c03186390c6219ec2c18657103620141598451081a205489f910f13b6044c89e908aa327004c4f7519187c6451c245870b08462d1c5228017002612844b28761144a26545cc89ef0e5a1c9c399801f18123f640fc8400a2a30b9c1f183e905b20b5420784250596107c8a88630a31b2ab41ac8ad4a2e733246438aaca2a346045dd848b0cae1c2c8a091510e1220548be51519d1639828a0c6570e16201440d91309403280456a5131a2a24502173c2e707c6451c8b99131230627ac318866b15e21cb48c4c7270e6620548ae517387c62d1c8b4c63913d7005c00989eb09453986592884313c234d458e8e6116412d4e5a98b2485cf0f8c31c863123120b9a8adc7270e6645ca8a9c09d22b50b9e1f186390c62463403891830cae0b5416c83e909161c2c8b487270e660b9c42189e113be34d45ed91532031463e1bd87090e6d45a65dd83e909161c248b4518d80e2460c1f4842915e21c9c399811f143a406450f8d5521e9462e36e899b156a27547ce518980e2460c16582d92302122c40287230e5a1c2c1f4884d227545c66a8917115e5461e50e8832a30b089c59051838942129400d89eaa30313fc2a684a4a1a715344024bbb89ea120c2504247848e416400a916521a6204c5dd517d9aa21c2c8be872f22ff287489a8a3195322c8c56b8a3116622d0a8bed13d22f72a645578a8116322b5c51e830d06b60f244c9517583c60aba5ddcbbb048e416400a8425139e18c432b83e90e1645d40e98b25163a210c6138f8c9777091c82c8bbb002945162f284ce97774594869881317750b9e173841522d52eee8a28bbb07d2122c8b45179835e01928bbc75d1f85451616c914509ea35928a2c247139e00748a2849e97774594123913705a20b5416c807121a6007400c83e909161c2c4e791030c6204e48ad81510cfa0184078849f0a06141427a81151aca205c409904f1aa22eec0e8517585aa45be13b81d0a2c310942138014a1a74584123801d07d2122c38583e309423db427a8631031e434c00a8425083e35948b787330e5a195c8b9cd5122d645c6421915993c234d48ac516f831e00542128f6d22db0fa48b44b53964229fc58e8b5315a945ae5408b19163e2c8c5578a3103f226545cc8400a2d31c2c89d516791722b0252bc8431082))))) (q (q (q (ReplayFast.packedGroup 6 0x21cc1bd8a02984f309c51551219afa2b52761d18d152d2a3e7e18a8e95c715f44e7493f95620fd454d48db91b62782083d1cb127e041c5718ec303b214941f188c12382140c890917983523d5a761cae31d861eac7b387a9201300548d04ec3927e041c571874f0a4a0f8c46091c10b8a205c27f8ac11d8622e2795c3bf07453b0e4378f57045245e25d1d0af0ea124fe8e58ae3127e4704398806100c6151c8eb86391466006413f493f820e2b8c001893f09fe1c8c5d181d907c6205c2e78ec30fd23cac33791669e57478c8b34ec383b214940388eed0c6a063433780a11d8629da776c12902663b0c0324ba39dda1e0c3d58f670f523dbc88090d518123f644b9835517462912776c74f0ea214ac29283e3215e205c2e783e1232601b4163826f100a019443a812d0c6a1ab40b24c3195ae2b246518acc942318c46188638927f2304795873a820f472c57187a70006041c4328852820f041c0018ae32012140c27a91b709fe46d439885050f4e1d3c77f83e30d0618bc40b85cf07c20e4c49f8f7702ca345488b80a11c4a25ba49fc393032606e408c80c1158229fc5568ad5152e0fac1af8a1122e624fa761ce2500d5041e0018ae323d2402428184ff236a1cc45a487a71dda3bfc429868314261d441f1862f102e173c1f08107222e38941378ee11d85041e02f81651c7a041c0dc500995c61e9c460874e9aab355480451e98e463cb44608a12a3a72be458591d3182547661a7834d007e084c6874d7f87fe2a7a618c18922a52b8e571870b23b235fc391848b164a195c58e8b170f8e1e5c6184d7f95c647646bf900b0006122c24f806123d2195c38591ed964a47ae5608b1d155a1d8450c8c27144147a633589cf0cde47a439d8639201e43bc8e751e98c72403c8e791e584320d526bfd1d915c6000c3858d7f0a0613d427f87230e62479424591e0a3cb44848f251e7a01e18e28f2c5b509460f8c31c806100c628cc8078189003217c434680750b06087453b835306de459a6bfc48b0e16230424f84a1164a0184838900f03124484392916d0cf6473c8778d7ea3c335fc5924a2ba3c20ffc51551d995c647648eb873123ca21bc80591e2a3cb44847fe51e38a0613fc35b4a2b94562af28f0caa91ade28828efcac1163a2b8453f8ad5152e1b143b08c7ca3bb180c5fc51db8266004a8ecd1d70e462b8c89dc48b0e1644ec59251d79182127c8eac5530c6144ee5608ad507e244ea8e9cabd07e22b426bfcac1155a0ffc89d4ae395c613fc0018d7f10ca3bfc6a987b523a30bec40251cf802604e28dac66d10c61adc805c6450b693b0e68783549aff35fc385848b163a1d843e3899b08a62b02571c0031afe122c38588c1093e128439d806100c615342a99071168e3b0c318811f22a604e4807866d0032004c14287b505f20b6c402823f0482083443288171c96044c88f8ae29aff1c8c39287ad1182127c250808110a6369442d806100c641c43fd886310ca1a0c7258681023e04e400c8013050a0b6c10c8817072617147bb8a0115c624545608a7f13962a5a571c933127e274c5718d5520162aa46b38d7ea0172b048d28c90965f20d469f8d6695c7402c547484f909e1e343c38b12909f2c543cb8b1a8007000c2e48ae3236a2cbc42751cd8cd616128e5c5530b92128a8e4c72d093d471e16882cb055d3b663ae8ad29a73107c76c4b2f890a1d548b28b2f075218ec0c78d3896132c743628b08a38b10943408016a38709d43aa51b5800617248da51c18e62127a599c18f166546fe00a913ea37b19f48db8b7b10a146ee34087bd0d5d46e60648d30a36f19f42f651b58b6a000a8d9c18b1a1d46c66518ab6a34f46948d38cf8a35f2b0467c8a96848f006c2968246a35b1924032519b95da466c57951ab952a33fc54951a9939a2ed44208b24a3373c5c575518580e646126c6cd8d1ad51136226844f0d7d466655a8af3040a2a2a69cc583002d2b8e8cd800315c618a48cc818f0b9216d400e8d39002d2b8e00185c915c5469e749839ea34b0efc1dc8a86a3471b0c7c548db99922b0453f8b1711b62ab28cdc0030b92213a8c2c075086d2cce0398187139e18ea584cf8b1641213e0018553094a18f4245870b15e21cb43938a1d109d2b8e1f185b50036091e123863a909f354459942e79612274a123c157030e04e2001c84f23464164001919b230a465c173824715c61264037896923421cb4393801f044e3f628d0c06f13dd2b8e46091a0909f468c82c8003233646148cb839905ce091c211884f0cfa1a045228b2f0e9e203460188c11fba3f64019803d12de1cb4399801f00f2102c5714a3b94762c8a8cdd1a3048e0b9c0018b6d1f2e01b482c919aa347000c17383e323431d541d48638a33f1cb439387cca28f004c4b748cd919a004a001d185048e0b9c8a39059233e205c2e2904f0006468469c8012800710dc21986310a56300c03b8d0f21aa0d441ba8ec7000546868c2824705ce451c82c91a10932466e037919aa343230431c813900be09fa8cfd185048e0b9c8a3905916924676009919b902627ba8c2d16505cd45a65929185162d451e1f19147233245a469c8630a2d30f8c8b4519985b21d3a217cb6d085e18c28cbc0130af63e128cacaed0d322bba8c8c30f21e9463e2fa85ed0c2a2ea28bec7cb1fa9391e7238a989d8f) (q (ReplayFast.packedGroup 6 0x440c09a8137244a25bc5a9872b23ae195c1058b25244e00549118277048a0eac16d83b50f063392913c57f0b061c22672cce5230d2d4e881812f09161cf424e806504e20eac1ea8b52a44b44c433e8681101a25bc00a87c313d5488e57b82150029488613881d099f71d7467d8698a43f215442986811ad21f2211bc23705b54876036806f00d645f2847d08f15552a9e56783f5154d486e4d58744a43309f41d951f9902e47e290bca770e79483e1038af6a3f3205457851e79aa2287436e916f933644e64ea9186a23f1f1c5988c90a1f300541098af6a03b09dc73dc3ab19d70ed4666cb1d223e274c6484baf95d629d45638aed203a2a7a57bd16f00292b0e336913895231e9c88b4a6fa3f203aa50bc075142d290e5218afb15ee39ea102c06d00de01ac786407780ee204c10249b1a42e16d610c834c840b483c03b84a10e5a1ccc3938a6f22ba29bc03b84a10e4e1ccc3968503094601841f191810b6a483c00189b110da1b040d88a9115e635541028a1e95230de454849b194de01dc25087270e661cb428184a300c20f8c8c085b5241e000c675870b1362485c548d1e7069d29be40a807686c7324c5384205840a2a545488a6b14b62a0c0fc878d06c60ffc6668b4493632ebc5378205234a2a545488a6b150e26c45414abb9422440c4e7807322a529be5378abb15862afc5428ab1157a1e3487c4ceb84fe3c246754baf95862c645918a8115ae2ebc557521790520dfc501520f80ee483c90ac7272427204c250520f80ee204c9074a1f943e2a12908ca79159e2714548520f800601dc6f084a309420184031872d0e66483c430881510aa214c88686831d6e119c235838d0369468e57591a315dd483e55a881515d62bbc906ca75158e2a2c3b48f1e9bf337e45724de190be378280fd01f11ed35860fc8d60a41720d48d28a8518fe2ac2904c0db1a1d481e41a88311ace1d7455f88f715a548163348630a40703246f647fd8ffa11b2081c34d02060d528d8cd031a1e0d4a51cca3923622af2900cabf040a2a528ffcabd040a2a4a71cce39158547e60c691f8a3fb38cc59251fb830a17d28fcc1850c6546c665b8abe986330c468391b1157147de33786351dda05f43f487eb0d793c262958f0885e70bcc15751f5a15e07428f9c03f00823cca783c52b1e0d47c615283e4a3df14ac3358630a3d318d431c8681139d478e025839504a10a563ef82950fb147061d183a1057a099a8dac013025a295a6f7c1551bdd44ce424846aa243084c1aa4a2b94562ad27a0c15f1e812eb65608a7f162e2c8456a8baf155928ae1df8a8a820f041c54f49eb9faa13fe6b289e888c3026c01f410787d62b1a03bc9eb201601dc33791d70c6a140c27f8bac80ef041c23089eb224201dc8b4427f8e9e0b4c3aa407788c227ac89091330cd219ac406810704fe28ac8da8013002a01dc86a8205102e249a8dac7bb0ea246861678708a267041c23089eb2242402c8eb86310c6a140c27f852b0a4a1ae40a88065239e09bc3a887bb22d14486805866d1692475c31886350a0613fc29286b902fa05448e78a579f8201924f5c10708c227ac5158a5722d13c360098fd9002a3c3486a50c584de43140364a5794ae041c23089eb14561cd427f84f50a0a140c00191bb236e1a0c8e591210b9e205c6a98fc10d061efc5d1874f0ea2214c03681ed0c5e38f416388770142094463883891a29448625183e300c218e43a787bf239d431610381d0a0e32e8c0364a57820e11844f58a2b14ae45a2832cf4702320e240db4a579ffa172452b4fc18f7e3e5613787509cc304cc0354dd3962e468c5904a5788c227ac51581070e6a13d427f91bb1ffa1274001870b0c6218d442d88550f061efc3a6887714ae04a4099806500d60bf40f182af03a20ed40f88b1716423eb43b48dd31345295e46689ee94571cac455827f1182127c8eb874f20e201843dd8189239d27ae23081070e7a1cdc27a827f000627ac5158817229d28ae4558f2d0d0621247ee8751059e3f524f5c461020e1cdc13f8003102e37248a7427f915616d425183e300c61d540ec90af04fd11860838a1d0006122c38591cb08c246848da865714ae19bc33589cf0c7227ac2e28a2b0e5635445928c27909e44cc41f4a2b893e01842a68a2a93d7122c38584a1103227ac3958b25218a35444278e61184e20fa52bc48b234246d48e5870b15e2205c8818a570e563f02602cb311f85295e0c488710916195c24f8735164a01848868a3320ca295c3468ac10afe160c1f883ff0e123e548908c051539419632b870b0cf641948f551b5a396122c38591d70c621cac1f188171f8146868e5848b0e162bc489888170d0219f46a9880d1f563f068bb911f13a52ef6106834d06aa0dec5de4fab8f86083c3844461820e1cf427a87370006122c3858fc115e2205c88184610cae06248b3866b23da45f410c91e50e12403c04f82d300be3eac01f44618e7a13fc27a85030e6e18c48b389cf15c6478c35c807300ea1c2443981af08c2403c09c834f0032086a7e0c48b15e2205c24e9103226228746a987c30e12359416782c9043201b40f5812d00ca0abc1da8ac114fe2ab47e08a96a263216c571863094571cd4460848b0e1618c432b866f0cd619a48be880d041e1c243c191a1164a20fc4f08d35145644c28d0cd7d1b02) (ReplayFast.packedGroup 6 0xd5c3858f090e4a2c945608b1d14fe47ac3b0836f144242c454b4fbb90de19ac23582fb002d3c26385873b060611941ba91ec847f0bdc232823f05b5249e24586570e16249a765c2811c130b3c16987089bd32a2c5a9c1dd14e90f6603b848503b2120c1ec8681002e2d4c57884990e6a33ae7d5873c96a701dc2428639025e10bc1ec867d0cda076434080170892120c001922b0f6a392c675870903e20b3c10c8af10e461c94040870b09360eac1ed83930b9e17145a94ceb95e21ed4245870b0932126c39d806505e233ac3534b1b85920aba1ecc077090a10bc32b848b0e160f64493ca1d164a2c745908e7314411ab61ea82f28d53210c27f8cb7211d0bce13682f287b301dc242842f03b218e4001848b07b21fe43f487fb1c12249c1d386a907a621d4592866b002e0b6c10c8dff22811aa639287230ff61fa458d84850c720e9c04081d90e1642a425288750cd619a435486ad002e0b6c0f882190726173c5a9c11d16a5249e70487250e461fec3f4812f09060074001870b1bd20eac493806323420a026ffcaad07ea2b526f4cb1b003a07ac32b84710916019414482af04ba09b400b855b0cf619ac8aa8a0f14a62a5c58e8ae114fe2c3c3b086c51c2a26544ce8d35135226446ff8747117e37a2704c48b0e1633ac7044e7b841a0b6a704c003164a0eac12e8d5109161c2c58e8b170f8e1d843cb899513521d1256ecae515b240945754927902e1292353c26d046e0aba1ecc077090a10bc31c812f03b2120c00189270e4a1a9c56e83db07b20f4c2a68cb50f62339640282c90e1132d600b82b30ae92b761d58add09430b1c2504add803a2b7414046a7924e1c9403b84850c720764097800319ca32d400b87b10d4e018c2a691d107cd1a9e4938077090a07643858639025e1c8c392800319ca32d400b87b1074e020403284a521520a9440282db08921a9c0f882190cd2443c1c985cf02322d4a65ac575054a32d2672c01d03d632d456e82f509420aba56ece09002d249e03b84850c720764217812f00062b74493849700ca0f6c1d5826d053615d400b49278006122c385873b19ca249c00b4add80ee121431c81d9085e04bc001848b0e162b7424b873100ca33ac00e81eb1c12005c13682f5055d38262ba8d6d85360eaa56ec077090a18e40ec842f09161c2c6758adc99cb2bc42ba849b05fe019256ec73b025e000c56e8cb580ca2c6e24d881895bb0bfc2ba8017144b09b41d545758aea160c402492785f2128473d44ff95a230dc55444a184da0b4c8698064885f0764784827f002d091617b901c80ef091403b8cb50c610a4e5898b1f15ba2be45858b1b109e41bc459407780ee10bc27f8e1303b20ed412291f900060a4c4938681002a261c90a881b243e204c15484a10e6607ba4c3c85d1ab9249e122842f09fe0ed490a865709161c2c4938547a466213c672445993be2f6c8c342939c263e14245870b12ca0a4c33e89871c12007c8c3875d16622892149ce130cae35b4149442f89fe091403b91f90006151c21790a308b1151e7098f8503b2151c3408ecb200a0052704c70b0e5a1c8442e8939010a214c3b084b10f062dda2a3ce130c7204bc0ec865709161c2c2a382931b120eac138827700ca00542bf85830cf619ac3848a431aa21ccc24e8aef0dc226545da912a8527384c7c2848b0e162594010803d003e25a43c3875d040a2894393872913362fdc49c807913aa26d470482929adb1c843978f850e1625944b4808500f244f4811897089ff13fc03b9231048a32d640983e2924f09142a3c72d242513fe03b800309fe48d431844ff800601dc6dc824509fe48b476544ff89fe000c03b8db9048a3eec7c29215040913fe00180771b72091403b872d11823e1439780790e42021424591f9124e07746b68995176a01bc03691d70cae07648e4806300c232d2122c24500ee000c91284ff2462151c91752379eda18bc90c44ff848a01dc0018db909fd32d65489117196a435227fc24500ee000c27f92358a8e4282917d2310c5e48641d9827504f601940af896f245e465a918c639074e1d52917c18d014148b6341813716c6465a912c24500ee1bb413a8635026a18c4295800307562db4154896f1b2a35a400a516d8f4e216a80ec20705b5091603b922f1c2607649168245203a4894001848b0e1648c43989235075609dc00a867b22da2c9291ac24509161c2c6755233a23e2c7a918c077245e384c31c812f048a4894001870b0e7648c41d5827100ca12745785231891633aa917c245203a01dc91291f9000618c422c851504e20eac1ea8b25152e2c7456a8b170f2e2e12916c245203a45a2914c84f107d407603b9225048a000c3859229091640746a9522b8f6a21948e85229800644c2912c077085e384c27f44598c6218d42a3812f00c9091603b8003048a22ac755845904fa005490bc135076513fe7c2896e88b3091403b8eab08b225bc09b8f85232e0f8c0c685cf014111665b6896e848b01dc122872323ae23040ec870b23f21c942508f85000613fc4b7849f00c607bc911866b0f5e01d42a692170cf615fc46081d91f0a02049138caf03e236242e285cf01e22d4c08c845902292d4e5568afd152e29fc5708a67061a0774117c35b008e032411744ff8e4623047c28b470f5a19f440684ff1aa5091603b800315e2))) (q (ReplayFast.packedGroup 6 0x47ae06b803ea3d31b3437751e7801622c28f0c5f509f617ba8e8c1570c754726442896d09dd46b68b291928b370efc187839e89df13bc27885390b35468e40b8af09287250c72c5197823e44d28c4d0a921b1460e85486390e960ec28b8c84f10812d361ea8b4c9bff37fc592516fa13218d28b5c5311f09459e09783e6a2bb18bc244806ca287465c5b64eb79d6e2d1a829c68120a54506210841f002944f61d982db026a005289dd165031e464a3e6cf6d04fa0744295875105ae1f32622cc45108144ce25e8488a25b18d4318812f0a4201927c9c63d1f2544ae09b8b6d17720eb431d909920de058c2a48654a1a704d4855cbb9215542c61ea8d89244142ae00683ac967b2cf403750a3a0de1bb2847d165129d41be32391aca0ab183c82a5025a2ca3c827ddcfa50be93c863d58ff69e33005c6878f209e131e8c6a742ed9a9e241c1764eb78a4e01ba6d6c527002d30fe0318c3e99df220447f4cd58452019265ac2a907cd309e31d813704e209b402184c715f52c6e58b8ca516392bee00b81350c752ace58b8a7f19aa2a5a546cccd14df2b541e48a968a07196c572421d8a060872527ccef1c71246e574859515b107e653a81f9153d1a4e5498c7f15a1181e36188b28737010c01f85f286df42a41d742e794ea2bb45638a4f1515000e1b7839b0006154c31e848b0e160b9c25287272345151e235882908c90e6e1b780030aa61cb41cd4503859e2c6a250ca9715820efc66644859756274a1b7caf105cf172400142938c562ee484c407784e20eca001c077090a18c42508077090a10bc1b7801b0006122c38582e7052647a43418a331e8a017c0a8850309321ccc3938547102a354450e86dd133e246c55a921114ea2a2c78f8ac68a8f21842358eb710a5140e8f48a3300c20e6e40984a485270b9c2508077090a10bc1b780030526204c28191890735140e4098293090a006c8c0839b0a0618e4519815110361b021cdc0711e310a4e32b848b0e160bcc4d888131486181c399872915e63544427922915f6151c55a829322e2277c1cd89ab171d181e385801d1b5a181c393821d0d264572303c8150c0d290e33d867f002d181e50e860711722a348ff9201156644b455c49b18b061f2a179c66b0cde005a173c077090a18e409781d9094210bc1b7800309161c2c17989b10d02005c4098a430e5240646a88a1d05ce0932521c48b0e1629bc39c8a31903642b24d8c2f3136201dc2428639025e07642508657085e0dbc001848b0e1628c44098a430e52309c1be8ffa984f2bcc8b88aa7a11e089c5534a4380ea1a3472584830036122c3858a4314df125c393806523ce09b44a34a43894a02040318821104620542f880bd07ce04741d580e9059e0d32518c48503b2122c38580170cf6290c32b848503b2005c2c1867b0c7204bc4098e4b003a006c6d68821104620541a7834d017a29bc10e811d0e4e0202179c077090a18e409781d909420dbc0018a310d02218400b8c27215a204c191801d03d61ce424b82f2946326c403b848503b2128432b842f06de000c245870b204a3c2450e8cb50e5228c265ac48b0e16206c411881515ba0ed450e8cb49e13195c245870b002e160c33d8f0914871ccc3948a429e130074245870b1b5a0de41a68815043a287439384a500c60a041d583b5196b461c65a89d29b5b120c00e848b0e16456c8b5848b0e1648a44f08d35143a354436e4c2787a60e0c56e49b180ee12140ec866b002e10bc001836f1bc2128432b848b0e1636b440989b10e522874518cd51184e2bca4d8c48503b219ac00b8de10c7204bc32b848b0e16460441088151e1228c491489b10d513c2650e89e1196b34d465a8a21152536b632b848b0e1621b4784872907160bdc6d685469e132874436848b0e16208c80c8add076a45bc65aca211c2a29ea56ec3ab058e119a179d0a905e6019251ec26d00c9128603b848509420dbc396801b204a1294370c061146618e2250c36f0e5a4094252806300ee12140ec8fbb0c7204bc51e80030dc22b7433d8017103620542508f0895bb1cbc3468075103632d2370c36f0e421cb403b8485085e40940ec8fbb15e61cbc8c08d510cae122c385886b102a2b7433d801705f620143c1883f13c234d43704add95ba2bca812c81306dd3eee3408987002d28f603b836f147a1214337872d10263c668c1863895bb2b745764ce5861a264a51ec0770cde19ac00b836f10d2121431c812f0942000c6f0827f0e4219a4397872d0cae122c3858ce50d56204c2528063147a2054784c3e7075528f643482fb102a20143c18a3d228620fa672c8691026460441086c089ff20fc3cb84fe86df01dc242836f0c613226181837508c9112685586b887b30e5c1a7436f87b201dc242800303b210bc1b786810cda005c2248c8910ee42b439a849915e1322624281d90d02005c00e801b0c7228cc02f828502a23d146448af109321cf2644c23f05ee44ca493ca9f1912298a224c36f0cda1a042248077090a076400b842f07b248ac245870b15822c743b08453133628821b7c077090a10bc493848b000601dc1ec848503b210bc31c801b1e8a28cc0a8836f00be120c385913b0e4a2c947848875196a01d43d8844919c93c2632b866b002e1ec474091ea86df195c3858fbb1e323c24391873122ce0dbc8f04f099e32) (q (ReplayFast.packedGroup 6 0x243458d893d12b225e42778c810bc203e407b880f1f721dd476b4b1b8d1e2fdc5ed8c9918fe2d04321875902762dc458d806499ab307406081f11e652c6e17f91268fc748643f181351c6528be13e8b911a961d44295805f0eb249245cb867f03a6300c57b496b8a5a32e4097864d0c71250e32286690c063e02475c0031182348c44746b3860621bc854846b0d6606bc66a48958ba242846c590a91fe915ae1ba83030e62053c437846d08ce06bc0d481b100ca335402582a90b4a09441068d028943075c8e04279949a25aa0a7c5ab2471038e0fb87310e1628dc5298b1715c21b0c0718b1d0ec21e5c5788817152e053c56084a11f86124c24789d313aa273466289af176a2c6c3a188410ad6250c28c414f963a066c58b87970d862b845298a37141e0e6451789a313be2c6c52c88410ad60b040bd80691a9e240c0a7419b8ec62cc4116414f8ec20aec853874507a226b444e8d351931038e58b86c30cae07dc57891a3152e3e8c560830f01c642648b78f970c62047c292852b00ca04a4096919312de1eac17c8279203a38cc1f4875921e9038e5608a97162e1b0c0fb873115c2294c51b8a0f0cae1c2c144805f0ef20bfc6fd8003161e197c330916313a634d46628c991972038c32090ca81c7273449789d3122a275c58786610cbe47f4144830f077e1cfc58b8a53146e283c32b90cb112a2ab44758e07123a02a40cd804b06ae0cac0a781d3023e094431d8be1041a08246818fa501c625ba44ac30f077e0ffc44a8d7b0b361e8c09f80690656240c0e351638cbe2a5c560830f14a628dc5078657235e18f431f863512d63c2408f916313bd3e8e54b8a53146e283c32b873124921de417f8b710d5e3e5455683d505520c3456a8dff231a39d48b98cc9102203042ec8f5115fa07c47d191e2a19722746e28d4f0f4646a282fc63f0ee620c2825cfad05822102784c65f0cc223744b5889d1e1221027cac2751f1e326c4b74a51a49618ea526c775149928be5ed8bf70cae1d847c98f550f2e1e745288a2f20be2b6a7c0d2051f4a17b2779c06f0a613bc6116889c9c673c2c71980149d9b00748654e338f562e8a65cc52d091232e46a44dfb80be018c3228bc51f2e47dc09c8f671f2a233264dc1e304e60aba580c389036211ba53bc52d137d236e2928f6c8fe744ac82580128d5f14b4785902515f50f7e097863a83ef1abc3f8873b0e1607dc56083df1566195c578921f22fd0f7e0fb8ac10d5e1fcc3f887590e761de44478a7707be468c45c43df9582408456a8a7f162e41bc0d78f570c3e299c1ef8a97077e3e021efcac107be326c237846b155a0d5c1f488db143129de560865715e2205c91f88b883ef29fc39d870b14ee2bc4580843903ed29de357875914fe2c5c3bc888f0eee2bc484c8817152e460c5c58a7715a91abe53f873b0e161abc559865715e22c0421c81f71582205c91088b883ef2acc32b8b17163a1e5c36183991f26268c69281f696031c2c5598657163a2c5c3cb8f931346484458d8e33094e4802559cb17163a1e5c5298a0f1bf620fc6638b1a83ef2c7458b8a53146e268c4ef8b1b03ee3c5c2b58ef094ef2cc45a046af800629fc39d91a3152e077492c86af14ee2acc56088b9077e0c3c30b8645248217444f080a3122a0caa559ca770e76468c53f8a9703ba49643579243162e1b0c5298a0f09b21c2c92f90a9161e491c4f089df1a6a2f6c55981db1bb63b3402e894d092a11dc408830d214210345564a778e76468c53f8a9703ba49643578ad514de392458092571582497c91e8b71142e29dc346818f031a48dc7794a7790ea14ac3d485a30aea1d4c14d8a7696e32dc489590e70f521eac8c9925d826a2ee48b750e79b2a439c4b74b718842107c8c9852b0f522dc43a9523d8c0a48f433f867b24b9497e322923f23de19bc92ed02523251abe9218a97000629fc32b923f117247f456086050d5e48f4556835b24be42a49278db924b9497e54b8a6f24ad48f68f080e7220248f292ed13312de496e09b912b17c20ecc33f827b002549668d18818a483210c920802d158149062d6923921524904421525795aa294c51b8a0f155a37fc66d9255922a39d2929c7a1096a1bba928cfad03e20d32927c40f0822464a357c7a90b461304357524d8842107c8c9524b9eda04dc4b75249a1321bb2899c52d2265460e0979182a48f210c1f49243248b42a485052438eee14942d4849d0c961562920c3e9214148fe30b8645178a3d9422491ef1f2e1fc43f4886f02a205f4001920101062e8c2e880b1008530260098c0892d723746e2459992d616624a7d0a9129d33564478cd4a4731ddc0019238a47b17b42f784c1097a03945d1839aa477150436e52398eee14943238558a46b14942ac4cd38e16122c6698002a467159c7644dfb907e277c4d58bdb13c234d48158f8d0f8e32445c3853d052e05342b28dfb1d9148c643781b118a90f1e1e3843ea45f05f4914c151010548962d6860b0d6d4886437921f8c8a3d92908c7971346277c652883f094e195c9084e0d8f42383290ac40d0755484e0ee8f8ca42318142f64f9393562f6c69f8f93170d48065e285ad0c2e19147b284490fe205f40a880030106142c08585d0a3ff0394897c4bd0085024e18a912f192605c40498b72a3f319bc31a51ed935e278a864c3b92191) (ReplayFast.packedGroup 6 0x2b041dc8a53146e283c84c8289172e2ab418a8093074210f44719096972f08941f48ac114a628dc50783330402205c4769097226921e6071884d07d22b548c18ac0846f2b040718b1d0f4e08dc7ca887910a525b61dc8bdb12623e741cf87591cb921e60718d530d02195c2b48afd0f4e2c3c56a8b1714a628dc507870b08520b2c1688aad1d9a247c49e89791316268c6b08a7f0e622b844b69155096232042548759111e22fc60e85e10b76114c09d81fd0672266c43c8d97172e0a4444e4ecd81c61a045ed8f9d0eb244ea11bc0e3163a1e9c58b87f121ce268c8b686830cfa21346a98e33046e1cec40b87f10d0638cc00187a707c207ac4e4842f1f9908de57e87fb0fe21c2c3988ae1096230740f882db04de42647668236a2db038c58e916d15aa2c3c58e87f101c6439c8f189a3123e000c3fc87a715822c5c8d691a714fe3c2c6b08aad085647be2149192a34f2bf4361870b0e622b842588607183a0b0c40b91a6a35b10bc91a8b490c6a3bb48d651a795822a5c18783e9163a28dc507863d2132091c8d791a7051238944b789d30386022440882670b7233ba8f1c0e30f4e2b046d283e92307225449e891f1d0e0c3c53386091c0e17bc55680c11925439e3f887a715822b541dc8bdb17f624c447b863d085e460c8738683109a354c7198237235329fc4e28894846f1fe43f88003246a1cc440b83e1046d439e31a8817023e439c89a51838cfa369431a881707d2465a8b9c4131dfd15a633e918322e500a669f87c719221d847c680290a7a0ed40a682970756227412e895f0e8a15a43a34eb9a1d617b477d8eb8a3073da48f090531dfe1ed48d9517f95d62b943038ad89953473c00b8ca8a2e719f47b490531dfe1ed478c91638cfa062c0c390eb0c75449e55a8aed0ec23e7456350eba3c23eea873c3e91dfd432e0d786bca03b0e242364ff5884a36540364fa3a34a20ca7adc8651eb508de036823700ca04b405985d102ca189c08480a0846f1fec7d1826f046d3f36921806d1f46019409680b30ba2059430d81b89f4709bc7734f958f4e2142217c52d085d3e064299053226d3da633e88509d83107434188569cdf109c8b080171c43004c4ba4dfb81b200fa15ac9a71a121e447d682b50fb5379e7648961121925064a08f169b7b09d47c74db3859e073c1114d4b9b7a379a691c13700dd33566628a5899a70c2c28540e381c645a265cc9bf249125265ed8833063a25225b8c20721d52c6e13e81d095673b6c4ee4a4d8c8e169c35b4a2f844e2bba071c0e31649282e1ba840d06a5260e04880aa92db201472a875292d718f42e849438eee236a0f3c27103ce3b9a46ec12f0c7215ec46e48eb831e388246ed24f07591f8e82e812f0d670b441d644ef861e237a246cae10c8a2c5c36186311286145457e8743221633720fbc88f0f5636ca0b8d0a9081e11aa07bc3751f7a27ec8f940e38e16038c55980e303ee1cc43858af1141e28dc5298b1715c21b0c68f80f7161e123456084ef15fa455425886b313c2277c69a8bfd198a2f6c498856b193238bc2f08a4d11ba205c3d18b5d152e2cd40b891568d6712c43618d1f14a628dc50788430da228641f4856b15aa2ab44bc89a319aa1782277c48d158203dc587870b03ee1cc457080e3162e1b0c68f8a53146e283c578873f0ba613bc35989e113be34d45ed89310ad6326452688dd0efa222448187e3112b205c54b47e391aa0c3c8ab859b1022025c09185bd00ce002413346b3961e1c2c3988ae1162e1b0c68f8a53146e283c42186d114320fa456a8aad06ea27ec7008a0b0ad6262c4d188bf04f2274c69a8fbd12de14b450986391bde334c65c456b97ee2f6c64c827889df2b0431e90990c9a407c56a84ef13be2f6c40b91ae89df1de441f884314321e0c1f48aad1c4a0dd44fd896f0a5a3522246c0f7161e1c2c0fb873115c2038c58b86c31a3e294c51b8a0f15e212344f089df1a6a2ff46628bdb19a632644b584ef0ad62bf48aa88171c5e41dc2548a970f4616ec6ed822d114222744408d4f037a059c4b79143142e2db22b5c70b15e22c5c361848d13c2331469a8cd312d615ac92d896f0fc6053a2b5c1f715e212344ef8bdb0e162c5c36189e1198a34d4669896b09de15ac3d487ab2326063c760456b83ee2bc424689df17b61c2c58b86c313c2331469a8cd312d613bc07b8731145e25bc09b8f691f0a2f848a385250b5e493c17c881715aa3f3454b8759168113be31e9099106a1de417f83b51f29123607b8af101c607dc398883f10861e0c1f4814f026e44ac92d8bb9142e42648a188eb1f0a063440b85251fa2189c44a414f9b2a439c4b78779111e14b484c8d2281ef1c2c0fb873115c2038c58b86c315e2250c57e80f71582053c4f089df1a6a33145ed8931193222cc3c18ac10d1e294c50791a3152e0efc18791af045a3f0c48987591cdd053e41f88430da228643c183e915aa15ac55640f783ee1cc45708b1715e2250c57e84b10c8a47bc0a7870b01c61b0c68f8a53141e23ac40b80f713c22ff46628c1d116625ac3c1848d095217840608037155a49347c8448d8bee12342e88a67016202dc6a5806b00da27ba07bca970962191434786c31a3e294c51b82250fa220fc42187830f460fa444a85f70c321acc5338ad514de37fc1b383f911462214034898312da)))) (q (q (ReplayFast.packedGroup 6 0x2b6457986990cb6328c68f89df0ad61cd264dc3ef193535fe4e9883299372b1c55a8aed15e61a643b0903298032ad45768a9f14ea2a2c3b0848c96cf0fbc090872f0e5a1c2c584881315ca2bac56c8d510d3222cc4d18bf715da2d9c53a4b759afe2ad25b3c76117164062584c60d17f2239e2f68fa505691d367c989de8e6b354445989a713c6466a34ccaed0f2e2bca2b4cb831f390fbe09088130242217442887b520a615a442a918307de10ac89b8475a1da38821f7cd510e5e1cb45728aeb156a0e7e5638ad9153e2dd453a42e590a20b9442a4381a3c63b021b8c35b152d0b968418fea856b18c483f863a82432c5c0f380e30e161cdc09083810242038c17287bd0f7e464c20e81670f062c5c36181e70e6e2b045908a53141e1c2c3b483711f2e18d4318813302520614292874912de43ac7c88065037a2bf455682fd062a326c1da883313a6275466282b510210dc60f38ac105ca038c3de87bf23261e0c39a863d06e2468c54b43718e16079c590876910622c5c4e98d3517d633140b386c3061e075c1cf837115e10e7e3b4883113a633144ea8b170d86294c5078afd148e0ad615a86ef0b7600ea1b8c0e30e1630048b6412183ce0dc43858b2115821cdc112812086e30b9407187bf0f7a464c39f8ad5162e1b0c0f387350e6e2b04590870b0ed23e741dc89d3139a0b8469a892f17d61b741cf842b10aa21dc3a680e30f7e1ef48c9842b162e33143c1870b10320dc492842e583ce1cdc071870b16ce0b9458b838188722c8458e875b0f0a2b041128f93136a1f6c16e83ef0c7a18d43188515170e26b44d78d3513aa2fac8bb869903a60e041da833122a610740be846487df2c8458e87850eb61f6c3ec8b0919fe14e44e989d51a6a26bc5f58a35171e0a446f342e583ce2b043858b210e6e08945b3812182422b520f0c9a91365048658e875b162e1e143618a53146e283c7ce83b91b32274c4ea8ccd19f60b841728d351a1226bc1318beb0fb228d429c84750aba3b244b388e700ba221400581e107de048418990f496cf079c59087691582038c385885b16ce2d2431a8cef023e061c55690f32326106c56a4b6790b62c843b48ac10e7e2c5c361863d16ce20c46e9913b13a627544e68cef1a6a24bc5f582b521f62b548f7c41b083a464a87dc3b9073d43ce18a83b91f3a0fac8794cefa29243ec8f7885a873f28dc5078aad062a0fac1d0839f102207040e38477012e33ba170c2e10f22366291ac57d0a614886585819f14c9379e2ae82611bce0ba2680caeb1452292c5728d01153d0d1e0398346a42310a442d520580e6006c29381390c75480629e923a8f9315f43e451f78b0215f4244806ea3c701cc03887c8a3a3219c7af51b7a34e46b68378630934b1ef44d25069a0de41a431841ad835a1ae2841c5812105346e04f8d1b0c76152431a51a9974646d40364a358d9628d28d3c52b137d45268a4885aa32f0b648c1c41d22e7005c00a8e20a2db18148db513b8a562772873c1810316046a748c013002a3a425b3c52516cd3e2620d885a8e9b19143188f97178a1d243a680031f1241a4099881700d60f840f181d1047a326a7e6c18710b53e5617e84649f1319145e286171f07454c2e84d978aae18c26b0cd97162d2dd62588d6116ea41b2780c427225601aa766c7b523613ae631a86bd197305f40a891ce972f152431d492795d607e449342378c562ee20f3c23701c6079c6a98b9710ca35725cbc0e3046e079c6a98cb9056219f4336865723462b5458e8761162e1c2c54b8a6f168233344e98d3517fa33145d58b9714fd32e6812888f025e2d8a0a7cd530f6a10940a782932459079e11b80e322e6038c0f38efe80532fdc5ed89ab005132c67c489d283cf038c11b8425084e464c0f3905294a314ac21e91d1169121e62958cb883cf2bc43f880e3046e109421391930f660fa47808aad162e21e458e8a5115fa079c186889483cf109421391930fe221e458e87610ab60fa47808cb116da18d43188eb7025e0e941d4851d00ca3b9c0f381e3152e29bc53f918d132532c63b086c30c7a34fc52389d313b216e448a8cc91126205c6584a518ab62ab458b80e30e1643c45708a510c7a34fc4e989d91a6a245466488930f8e123c40b8a97061a32c656a8aad14a6283c54b8a6f231a34c47a8843f064e022c0b58b7294a32db43188fa51d7121e629586af14a108de071823710ca3b34071823710ca1fa620e841b10f1123618a83bf1f0510f64478f0a846f2bc4071823710c619b4385921f1f2a2c743b08cb1091908de5788ac115aa0ee458b80e30e1608dc88f8c9113a6273449787e90ad210f4766ceff1aa639763da88529b2f3584556443d998a2ff46648d350ec22b041dc83e919ba2ab418a8d61073e29fc130843d0cae2e5a66ec42b085221e68299192887b33146648d3508791fa611b870b15822b541dc8c9113a634d46628bfd122a447c3b08b1701c61fa443c8da51dfe195c6a982b123522e5e57e8a53146e283c38582250e622b848aa84b119ba123c6408c1d0bc21e642dd8fb311c700dc6454879846e1c2c5608ad5077232444e98d35139a24bc6628cc9122a2f6c88f8b0f162e038c4268879235210f657e83e90e163e343b08ac107721cc457084b119ba124c2478c1d0f361e647d9843d0c6a205c8cb443d87d2) (q (ReplayFast.packedGroup 6 0x22365318b6b111a247a62ecac707722bac1ab868f0c3a183431088d106e60df4545891914ea0c3c4c98af30ec231045764a61956a15ac0908869105a18345308c5d0c421874025868f102a358c57588150bee03ee6318ad915ca2bcc25880fa9ac70c0c12c825b039642540f6846f0556358a789c6c3123e248c6648935134e27842dc85bb24a630746ba8b7298bb21a46f0905318ba460a530c56b14c20484434882d0c42183430e8815203237bc575804b13fe292c5148ac714c62b645728af306ce12c4387891907e239d466284e7183a074c7894def90d237846208b7d20a610a42158f0894c315ac347812110d220b430e860d0c42234247bc35906ba2982468caeb13fe292c5638a63020e2a7c56c8ae50d860ee418a83610e1e2dac48f8bf717b624c464c88f702d30a3c0b483a08ad72ad42b58def20323e441df907f139a234283fc861203221541f48851125e455c08f863b0afa465a6f7c8151f2237bc5758a6d956a2ba45638a8b15de468c5a1837d071e27640838a6d14c537be575907f0ba63e4455a89ff14522b1c5458aef234646943b486c30e1a2d0c1878def13a6298c69a891510220d9c3b28beb0dba0d8e23b8362a0ff2ba45758f9102422ad44ff8a4b14522b945638a8b15de468c8d286c30e1a2d0c18782e118b2274c4eb89d9193634d448a88111322224c8928a6317d616e42dd8367114a32140cf81df03ae21f47118a551bc61a827ddc6111e32061c0c58fbb0c753e462b58b7d0f6a1e0c620885d20a621547848187083a18ec78ec515224e27544d78b8715d93c260098017158a48d403085491e39383e8648aea8ad72bac579856b145d37be090861511ce326e311804d1ffa400c2894c33902239d22b5c56b15d1145e28b8e748ad715ac57548e186b22f4a2b5caf3102a15ac64d8ab513fe292c5148ac715160c3c1f88635023e30cc87a893111c21dcc3ba89df13b23c24368456b902a420c5748c9b1bde15ac5754def824221ac41686110c6a18c48b18fa50bea039c807806100be37bc20a8d0f0a5615f42b8877f0ffd15ae090886b105a326c40a90190c6a18c408f8ae50ad6188c5b48ab5061e0efc5798c31060611b41f48e0e8ad72b643878c310ad60c0c292852b0b5e20243a4880699372ba464d886b0c7a3e4440a881d103e239c2f782b50a9219540b0815d156a22e44bd907e9f23326c435863d1f21326e64d881522da0484416863d15d22ad4618838f20fd45b640a863d22da1854574907f156945b631e8ae91f233e4455a4c9b902a048464d9083871630c264dcd250606326a83fcaf314c62b1c545920b1dea3a227c8caf315ca2b1c32d901e873f2ad457286c3073d34965b38d250ca92d9e2ab8b669a4b058c0ae846e96cf153c4044b5f93b6044a536c8931d0d07ce00d92350c750486090881303e5287e1f4845683e707cc57549219b6234921f7cd0f002605620f9c121102607ca1b1c1d723cd024e1f5809283e72d9c0f9812122da0fbc4908f910e66478430880c10bda40344308b5f1aaa287c57787691f46274c69a8cc917160d8c5364f919f220482490cb6707de07cc49081210e662bbc3b48bf5956a2a2c53a848d153d24861f78b6703e61c2c5fa8aef156a1b0c8d287691aaa27fc5258a2915162b1c54f8ad916860d6487989d3231628fc7e3808d027e123c249892097eb2ad438581f316ce45b4090886110a21e0c577876910aa106c5fa8e210afa18c431e8fef951645fc1df89a317b620da5facaef17ea41fa1f7d16d02422d9c0f9870b07de3fbc8cd885f10a2474c3c18ec115dd3fbe0908fef23c2184407280e70bda130425e900d1a1e0e6c41484291cfd3fbe090908311ce209c42a8ff11fde10ac78c519ba336474e39991a395de483455a519b8e161ce41be8c599bf22b9462c8ab4a2db07cc86451638c6a18c47d2918ea1f70d6c4f650ed85aa088a875c5570f0143265178af2a10b01ac037806d1951334e021806f19a5420e09088e7104e0b9283fcaed15b233b65748ced15c938be6628bfd15d22b9432d8e2e9f23239c413885505ca21448b18fef05b23c62760c769156a2b1c8bf8cf51f3938868e891729bcf089c5794dd38a4a191c3184da3a10a20c2692ca7521922b1a62ccae915de2b6456385950ed212c47ce89d313aa34d46948cc51a122fac2788c1d193e074c0228da297eb218442a8851083610743de917287df218462c41f38242204c5758121102604841f78c4115e6048440981f2889311243fe41f3824234940f98b67156a1cbc48cc9ff149628a453a8a8b158e27141b283f124a907ce55a81210e5a2c2440a8ad903e635543fe8ae50e5e1c2c117ca75153e07e45458de9045e298a3fec8690e5a1cbc040838d0362188408d86bf1eee062c3fe41f38d1e1124572872f0e1612c42fe80fb8d8627fc5258a2914ea2a2c6f48a63061e0efc1b489931a861f4c3ba87731222246448981f311be2fd405481470bb203ea224c3790e5a1cbc04081b10c42046c08e844901ae192405e45fd8bfa298a6ccc1cb0081239e47385ee9a4b04841f78c410e5e326e40a8c3191722ad25b3c815024123968e9879718610fbe090881315d6326c38581210e5e0fbc5b38ab515da29d4579869911720e0c7c989a313be349452c88e5153d15ae6a88ae915ca2ad44ff8a4b1452) (ReplayFast.packedGroup 6 0x1a3c02580fb0e5e2f8a07dcad915ca17f407d4be38716358c797499785f621b4396861d1b2620b479787ab06f230020b4c68f02d111d617c847482d30c3c5638a4b13fe2bcc1db901f07e24084368854113be2f6c49881688127024c3618aea91cb21ac1c5830313321a340c78996810f201c04388008127024c57548cf93be1b42049cf0d01262b9446788e50cae0c6455a8aef15e61e3441f89e113be324c5ed8ad917ea4664346884917c52fd61df8fc3232a1d647834be3831e063418c919917c63232467c6830d0223944674a5d88363fb2467c861156a45cc20d88530f061efc576830f145227fc5728aef077e33ec3ae8ced232a098c4e989d51a6a20444d78c95119e28d2472cab50632239452e4a6d871a188c72848e5871a21ac47288b906061cbc4cc868d031e3dea52ec31911ca21ac5728c5511720c0c3978999207e1a32472c6810d0645cc20d888390ba3972424c623009a1ccc6cf868d031a060c5ea439f86ce2972147c35919b60c9c0eb888281273c3455a828f0d02024c18c8aef11ca0e7c5778ac714da468c3b4870d18b2462c8e98623183e013424588490a1e144c7b98a618aa20c2a1cfcac70632469432b8a6306ce2d0c3b4870d05c2274c4eb89d9147e24544c8889303be0e7a472ca2913fe2ba45728aef0632469453091951b1a2bb44e989d50eba1e1469a89af146a33ec1318c95119f25144fc8d3c873f28a44ff8ae9224a298c1b3819f190a388c52a86a081272ad4049828f861e195c5638af314962b9457489ff203e1b4481083f10c7a150432089e113be20445ed89310b76455c147811f113a18e4467857b0246059c346409381261a043418319073d11d63978800873f21743d3885308ea1f3c21682cb11ca1cbc396839e91cb20044038759010e307c5fa44758f4e3fc47c084748127024c472912681271a043418092991716e42598cbe81270c3c89389d3139a276469a8915199233144088893125e217418c91a5158e292c5728ae913fe28a457689c50b7216ec53a8df3183e2b64258870f0c0e30747c687990586024c0df8c8a9be72b1c42e8df314c60df445283e91d9a214a809c61f034e1aea66eccdd10a93dee0d2846c9e1b0e0c5784949804e2522706c7111c191d9e3cf8766838b01340e249b98eb626e24d2c133134908c62ff823080f719fc89f402380f6008a608c18f2025181e38786068d0f1edc7b48f2d182221443438f0c8cef1edc42f88510cda19dc429818f1e1b300c3848fd505a21d5c8b2854b0a5d39c61a080cd0196446a16fce7105bd08be387822e9a0327fc68048dd87ae23726b1c86f1ac51aa641d86a88fe704dc3f941c58c36419201cc0390389361e7aa8d8699a700ac66949a5934a46d23fec6631ef500b641d802c85c31c3417042ed8ffa234203ec07d05d92b762078adc977b01c45de47d5802e3c32011c0230fa9404e03890f68ce721ac80943098ce60c2202cc31900b13a4600b8e9094a31a045284abb8b962aea81ad0e1022d404633e9080a0171c8c84d4fc7861e3f1a0fbc05f03ed3fd63df8ff48cf319e48e85007a45a2db2795c30f1e5537663018dd8848f091c7cb4fef831e47127efc60920b53ec62d69010949f0e645274a5b8872296a226c669089914d629a92329f2315fc8a24ec980ea41aa763c817209d3b0629a8ec8966f0ab459b4e8987123f7a733c65d032e1a72422c3f70f46211271dc65b1b75023604691c09c5f399c9054e218bde40d42fa4df395ca2b1c5318919153d37be30885ef23fe17b26ebc809130a16ba665cdd715c92b7e6658dec94fb067c4a04a7390a2215482987b51f751c5638a87170e2629f238acadf0e2a29ca6c6caef15da36348ca4c979ede096264ac5bb192d324e3c687131c5d32365758af315162a7c5778b7514c61e34646845698bb2d145524c5595e62ba45458a9f16ea298c6238ccb08ad30be3108c2e98831af49148632985f0e3c4164a5b91ee0d8452d48e5939a2ed44728af296132ba45728ac715e62a2c53183f11d1237cc6094a6195162b1c1dc914b232a13bc4e6488d868e216a3e7c107153e2b1c531836115d22b945638a9f14c638ec49d89188ad721a42d6888d10590e1e434861d105a1f3c1c3444d8c1a17bc4dd885f20190e0e575844d0ad60e0c33990c8889b2ad42268aea91a321b4310838d105911362b588d107061134803886d15de089c3b48af31bc2214420d87831c4215f4318863d102a3fba226c56b11a20e0c09090c910da1874416838d0716013c6f08c2f23a2106c763844d0a1e168400b900a92330c541b08c9491a30e0c2b58121156a2bac5778a2f158e1c34361876915e60ee442f885110661e0c4e989d51d8234d46628d090c3a1b7437787d90916129c2c38508870715ac1c18a60911b1f3c35f86b702ba05fc04147cf90d216b462a86b7021e3534288848320150e1e43485ad0d7e1adc0ae906f010601cc0388fb11012201c3bc87ce870721a4575838706f2404c1c1838b071a355456c8c63045e2c2457243879452292c4ff8ab506ae2b1c62e83870bde030440a90190ce60c3c57983f1123239d41be8cc919262a7a1c3cab5070e0dcc1be89191bde2bca1c3caeb15ca2ad462e8ac707720d5c434868f153e041c18a838711a216b435b863d11190e1e55a8387071e24646008c4115e5))) (q (ReplayFast.packedGroup 6 0xe3c02683ef05f2324c7cc8bd5023a0b3c06c911d017913fe3088815145e3fa42f685ef071e321425e80d91a1e346417c82071f3103d65758ac7153e13fc1fa80f49d331d845494d8d83b6383c03d8611102a406435a894119db33b47f485ef190a343a35ac61106fa179c35a8ef91fd236160738d0e97bf34640748bde80f72bcc40a807a99f720cc53ec76115d90d868c7863a80f701ec70781db19f60d8430a9019158e2bb454f83c919220fd418683591b090d865758ae9158e2bb45318a9f15160d841e48a7c99f7076c80c85971283195c33d867f11932b1c54f917307ea40943a6c7591b19165e676874c833307b45fa407b95d6076c35a80c11c1e0df477c88150bce1d3480c807b13fe292c5748ac715da1a645318ad90bfe067c3b08f9306ce1c3c1e48cfb1d3223244d18941033640ac2c781990b2e329235ac5e706fa2f242fa8e21069e082431d8421180604dc35a45e786fa3be42f38f0a8e9b0f7c6428f188bcf0df477c85e680f70df43a6807a81eb298c54583c901e93dce2f685ef1be613047b945ff95b217fc5314dfd8bda17bc7d28d009bcf1444287854d06152b6e58c8de716450d865638a6306c22a7a38fcdfd15a11c5638a8b1514f21c7c56d4f7397523c4e31d8fe10c6928be2f78fe91a3628ba6fecb0b244237f435045e78cf619fc2f38d0317910b9e1738aee9e1719ec33f91be9df3107c7fd4ebf86b20d7c5354c8786b2321a706c1370702039420f80a1075a057c05f4a7d87ea29f26f9c5ed0bde121c680cba90c7533de3e6908f19a30aa40f74c4b855607ba60dc5ed1f4a18c2517c5ef1fd2321407449278756248e15683e691b70ab45bc474d81be312a03dc6151ca6380420f807a8703394c06f837f1c0219ec8a08ef885c300fc020835083b7076c57241f9877620d20edc381145e306c57581db05c228bc3a6832315d22bb453a8af303f21c446f9474d83b60b841c08a2f081a0de41a681f10e9a0c8c5748aed15e631946f9474d881a0de41a7834d14da3ca485583b31772285c67b41db85c20e04517874d15d6406446d89ff149628a40ed8ae891b721ac181872f0716239469283df0dda18d4031805f0ef20f5409a9025101211bc68185af1f3206d20edca7515e62a7c361871106b6196c18688db14da4494493891f124633245fb89a713c205140ed8cd11b56383246dca9f061a2ba432d835b0e221b0c5148a4b13fe37e456c8c8b0962347c789906d1a02268c4d38cc5080e2fdc4f1814503b63834651474d85c228bc2068379069a0d3c922806100c61ddc46d91171dc2440439788e51d7d0e0640a82e1145e1d347078861082621541c088530d023dbc7858f4187322bac5258a2906462a2c5778a7508162a7a6f9c65b1a251d361708a2f1c1e21843a68b631be5326e4248c9a9e1b07e46894f0b86f23f22170c81505c13c1e4fc86e292872b1c5778af315da26e453a43db84fa3c1c88a87a9002a04d41d8894307b53c1e3d5827b22293ba65b1801522c2366a5bcc78121d62de26a0c7131dd129166818d0f1a822912782cbb905013b3625991e89d53443c08c4479896611e43774e6f825e0eca01cc30d06b200e46194e5d8d06109c42a49b795d228a452589ff1bf22b6448d8c9f136e065c32e86a09c6329d41b28a9f03f20c347544e238c8218fc4db4df38e1a45cc341885485c30b845454beb884e366a5b1cbeb026e2d8a6cdc135243201c43418f011ac714b457d4beb8f7e09ec7fa852d0ead1d363408f050a561ef45a3863b187e43ac1d487528e1b109473742e18e9a383c3a68a2f15ca2bac1708aee880330fc87542e18e1a1da456383c90d8628a452589ff05c22d0c4e98d35198a2eac5f58a7503ae358c54f842306fa3f241a781f1041a10046cd8f0515d9366e68786831909358e6628cc9061a0fcc40885b90b7600ec44086ef0f1e22b262ccde517723fcc050428f922a0a3a62ac843107e0fa43c18d9498670c341fa835918651d36572901918aa1d3462c8af30af6195c5178d63087a3c2c09787590c7221ec1d683e91b1b38c41264d6395d62ba4563869915da0f246518d3d988632423a6cae518aa316451783df0e9a2bca67dc63d15da18c43cb851517090f7e29583df0879316662a8a2f19f61a3450b8de5031206340c7887b07662ee431c83e700c2057c0508c5899f731545178c8515e645cc6768ae50e9b2bac574869915da1d34651473595ca2bac5638a9f0d322b641fa870f0e6933b68128779111e1bb443d87e2992706dc0ad87e2991b2b5c5578359061a0f2458c8a8122f6264c3ac9024990b01c409a86350c76152443d8c3f0caa0ec40b087f318b33164298801d05013166296827d00d530e65728ae9158e2a7c5798c39188631fa62aca2f1837261c42e905318361a0c8b94c1b90ba261c7378854980318847bb47e990ca1fa48298d5323de39723f4c8650fd22152517ca2f15e12fd612d82570592088a517d01901262bc24cbc38b1b3500e601c8ea881272bac0498ab481f7187460d40939e1a03ec04941698bfa1cb44cb40fb863219bc335866d0cae03ec0b449978c3a16b4797804f1ee917f643688d103620e343108a6d0e5e02047bb811d0236035c68780bd05f610547a040fba2e62bcc51782fb10da265c07d88d103620e34310872f08da020420a8f7681f7) (q (ReplayFast.packedGroup 6 0x45c44ef8bdb0d2620c48d58c7f1db12c562d084bb1b5a4732589c66f06111ad67378cb4845f2a7c545830d15ca2bac1178ad885db0bb433786b495ef21a43978be3185e012a53ccaeb158e38c45454a73876a28ee4218c43106528be41a89d3198a2bac34c917e944b21a438b906f04da0bd44028b3707551c5e38b86210d6d25c6279896987922b1a4a0c66b0cde45ca49cc2b305360a941d548c9855607b2427d06f225920be4918a248eab01c403a82d31ede0ecc1d58255025e32d23a6c2a112460ec239cc2cb100d1c5e35e922f0c691c565b6827704da44b4036424f8e72093c23646b5871a06c460046af86fa2f24601834e8bd3442c3a144338a5a3e5c8378b37238505be0b7843e87b70c341ac81f88613088409a912b243201aa110c07100e6358a0edc13508422ee483791f880f3076c006867d07063a5c40a807900f6217453991bd10a901e633e8309010a20747b48855084a108c5bd80791f75087e5638d31151502160398b6f084e366c8f1407b80e6321203cc57d06c100360ed807b001a205403c86111c1e3cbc6184079902a076c00683830cfe19ec03d8e0f186221ac1c58f2f06061cbc30a80870096325a006c07b03b610cc417800d0c2201e433d867f102a3d044358a6d0e5a013c0428bdf002a09dc20782fb075642a41ea88c912b5021633f867b003604dc0098bf30d6617ac3a6407983b6003430883db105e10cc1cc807b1ee617b42f78a6d01ba129c26084bd1a36343c6a88a1d040a103c13b83ab076a0f4c1ea81ef20322bdc0f88a3b1066213c4e98d35198a1bd458a8a791a0a2c4a006c3db105e10cc03d81db0102003432b867b0cfe08844358815010a087c03c801b1486103c17d85e905b6021c410882315ba11b485483d7074e06d429080bd023218e42f591188bd31e0c16984c7075501e626885e900f1021600a840f04ee0eac1da80850d322baa2f4c86b026e004c359840f05f60f5c1d982d3010e208441185f108da03640da44c7876a021657986b5107d01e64b4893900f2259404289710e2e408a110c71515e62bac7868aec801b20bc219807b03b6458c61f881503de003400c84c70822103c11081d1075218ec7108fa501d218542f644c7801a00741ed8d51086601ec707886b03b6458c855812f231e195425384d10b0215cc2ab87ff0e162bac5258af315da00a44d18ca4801b076c2199163187e0f6c03d85e90822103c78c8281001a165c6d684c706c1003609b800d1f1d17a61ed8d51086601ec707886b03b6458c61f912b0de242ac2cb812f231e195425384c70aae153c00b82fb16ce2014385878315d6292c57686ef0bcf00a44d14597808600fc2fa43db886601ec0ed83db0c221d5453686af0cf619fc2cb85e70bd23462357c5ef1fd237cc5d486af2156006420880e88eab076c1ed8611105e01ec4a0867b0cfe179c40a87d5081e09ec7fb92451ede018c29281ef0eaa2bdc2aa91331775250630885ed0bde130425e86af04fa444c40a87d5081e33dc7fb8b4d119307bc6b446af8736118492d840f0fe50f6e417843300f6076c70783db0cf619fc2cb85e712ea17a600a840f1e41179e33f867b24b6103c00943db83b6458c61f85e90bce007413e83db07be07bc26881d1231e088400686b28bcf076c2f385250eee0d8435780428bcf076c2f39162905f0c8c03d474d81420f5c05f46f180e601c409a806b15f60a042a4836e8bd3496c09b8411081e2f8478c45e78caa04bc31d8e210a5a00fa219c07b081a076c1bc8c1701ce0d3470084330cf646c416482cf07662da4236886b1c1d10ce219807b081a0de40ed8e01182e039c3a6834d0bce35448558b6903e2383c435846d08d20bec1da90a91a0633ec28e859f13a63314575882f0bd216143c18c630de120be41685ed0e162caa3a6c6111bde3fa473f80148bcf491403185250dda155c7b68ee08867076c03d8379182e039c20689fb069a179c77c8fbd1a0647cc29384c70c7618c409786550a9e154c2ab858513821f1443583030e5e202203dc1db00f60e0c32b88150866406433f8e0f0e9a449c4e68bb5105d1d363a689df105f289c579474d97b624c4126920b0eb218f455a8e33085e293c2cd897504ba3d9c3a84433902a01ec618901903b601ec1c1867f0cf6195c1be8433041a0d343a68af31dba449a3a6c3e908662bcc3a69164886710cc8d8438185f20b86106825880f7383c0ed807b203220541c082e10cf619fc27f8941175d0b861c0881503b60b84308807b1c1e33b45d7917a8703205480c8e0f05c21cb40ed861100f60e040278a2f191a195c785841f1c1a363425e850f091620bc58c8ad715022c7c1e488c8905f3b7467d824d079220bc69f8ad09dbb27345da8aeb1b762bb26c6cbf31a3217ac8904c8d902a18446f78fe9190a450487c802f204e07ba517c3ef1e1633b2464c711223d1ad66218cfa8d671acc1d845978a5a290c3d58edc85c301ec70781db203220541708597175e2bca2cbc5970cae19ec33f88c909ff323486a42e180f6383c0ed838105c22b1c80c83c915b233ec4e984e7902a40644ff8a4b1452298c6328de909cd0b8640a81db0b2e19ec33f83ef1e16290c00a8013104a0b821f7c41f1e4103d640487ff059a0aca03dcaf303b6383c03d88151b1a1ad427f86570cf619fc07a8611102a) (ReplayFast.packedGroup 6 0x19ce89583091d56005c00a85968bcf2db431886350bce133426a857d231e32bc2cb45e796da18d440a812f026a179c8be8715075632d491185fda1ca17b4410840a8bcf18d409781350c622db47cb85250b2e42842b5ccb5244513fe0b4863087bf0f7c03a8011102a13fc2738c3f10f60eac14081cf01261ca410244ff87be2054895801108921354318806f0af22e3410244e7880222aa26ac07500e636b4318444996da1ee47cb8d9500dd0f7e008881522563214224872707be100443d8475075645f420582771ea5112640a8c8500220f7c200887b08920eac8be82cf05a6419c10243df902a3214855812f225600441ef863122fa1c541d58cb52446487424383ef040911d689583091d56005c00a80430721113661c8a8a889344ac00883091d56110600b838688171c1437f82d70f950fbe3948d9c87bf44ac00883091f2e0e1c393839100860e7e6ca87bb00290e4686f89ea870f133c4f583838f7645ca176c7cb22b5093e3c38aec849738fc588422f8e0208540e792172139087e38489eb039e485a102c2e715da2bbc3c38af283b71c147b786fe807b1ca42678b8d007905a62be85790dfd024e38085810e0900f626780410e09004603c801110be19b46f08383007a414c386403d8022205480c80790cda0e0c1cc8de1084e217c4288b7b0846109474b844d007a1874526870d0b421ef42be86b70d7e1dec31d863d20de04dc1d4910f074a48bc56d81b3055e074c0f5801d094614243858093159e288c5248a71153a102c56940938792024a01ec011102a406403c866d10be21441c18de108460fa474b844d0e1a00f43de857d0aee188450e877b0c6218ec35f8ac70c7a191c837813707520e940c983c9094a47dc79d89d91126438c2208e1f05ba45d2049ca1d1aa234dc41c403d884619b4428842707d21c342be8577188218f4019ca9f1996087a010ca5b073d004603c90190022024c33483828023205403c80210cd218344dd85ef00660044436803d1fd219cc5268d0f081e092a01ec6690bde00cc60d8fa50c8e41bc8548c27075610342078dfd1e3206c42b986be802301e401086690c1a17bc0088e0f0e5a15aa019c135031642aa008c02100f219a44dd860d0bde205480c8c1b1f4a18f4323864920de18ec6138135002237f40198baf154e25a48bd883513a6332453c40338c7604d43498ab30409004603c80210cd226ec7d2863b026a183460d86490c7a406472980831c1e21a435f85a500662b1c56c84e70021008640a8079004200f40ed866b0cde08bc0b48e0e845f20547078af70bfa08ba0edc02100f2076c3398e0e849742a4855912b04960eac09a812f0f8a1dec3ea41db804200f440a807903b6020470782ed045d092e58a924483b70c8c010403d80f221b42068379182e0d340ed803d0cd619bc8d8403d86f2103403c886d17be00f40d8861f149a08de854846883b70b3c16483b308da06c4794403d86f2103403c886d102a42ac5ef89db11a206c43108449049e0472010c81500f2383c43480210cd619bc0ed803d0c3a1cb42d6882d1eea1ce41258391021e03ec11b906e84971cb439c8b67049500f60ed8079004219bc33586571c1e205480c803d128213fc39a8f21204a0fa43ac888f14760ed43f1403d83b601e4010866f0cd6195c70788690e5e2ebc025917305f20e1c01e873922223b6c2d5825508ea0aac3bf403d85f21cbc40a8755007a38d423a43879e42409413d83e90eb2223c5798a7320b9076e03c80210cd6383c43481db0c3a1cb42d6882d16aa3dd20edc079004219ac33780331c1e25041f7841f18ca35445758a4b15da1a642f3917e80671f3435740219c1e205403c83df006600840ed873522f5076e01080791c1e00cc1ef8869102a40643978baf0096076c1f48af3070e18f4324906f05fe25c43c188010556248c1508255076204d48884387975e1cbc4348635026a48bc21a91110d760be481b41db975e1cbc4348815215604d4097922f007a45cc2d287170d7e41bc41282ff04b60aac4c2403d85f21d54400895b105e1dfa010c0791c1e00cc0108bc907be31942d288690e2e18f480c8ac7079228ba019c72d070d008680c83df00f2076c5e48021083e44ac8558e0f10d213540198bdf245e3ca441286bf0d760d542d5862d042612942448040806713545e4901907be01e40ed8021083e44ac70788690c420dfc41691d9069a3dbc51291810912145480c8aeb158e2bb434c8b848043005c6878973002a435468180131fb230241e48965004200cc01e83550e2207741b2876107d228fc73a4bc980f2076c70788690e5e1f345d783870d5e16945f18137245e3ca435e8bc90c8e41bc10484a505fe47dc4034be38c6a18ec83782ff18bd2f7e8558f29069d1abe68786ae87bf383c03c90a30ef240941ef4baf90d21cbc61743df87be45cc09a830920d218d41f482750ef218f41d8875115e60ed43c184f28f9b0df477c44338af21422102cb15215644ac09790a10866248c65a87cd04092c5603186470dd92b6e026838f02b12a9e880888f0ea5202689e83ab07660a948b3469395b62a9c34947d5805e019485886ad040a2c543ea424b8e5a092c8b9880710120b4c493ce35124d1ce676d873908692d9e396824b22e61eac4034b2b85423e3a58fc6cb0e892c6608086b88d27)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x441c3877b0e5220540dd81eb243a0e0c14f884f00c61ab41ea917d026a46241764383a1ca26ea14fc29f070d0bb60dd921d0e5220540f5877b0c7618d4243906f05da09b48e383ae853f0a7c00888150e4e1ca4040800700f6206c410882321120e0c1cf89db1d5248ba1cfd0ab0d6606048be4383873e111c855429f80221c9c03d88150c6e0c1c1da80070e52206c41088232086422431e906f053e0e0c1cf83b3088f0d342da81351a050e7e224841f03023f521c3c00700f6004420588150376010c2738487097e18f4323906f15f601c42fe83870ef60e7c43686ad215242d40f5439f80f641bc1368649075600443808783102a32d417382cd0eaa094c1c7804a870f09b440a82c90432083c3bd81eb055e1ab41da838385ce20d4184c9cd176a250c102caf3107a1aa2003c07b0022001c10287270612428c40d88212112060400a922305563aaa184c309073d0816003827d00f60044851805f203208141f485fd082204d431a83b10c7a0ed45b082a90f0607441058386840b0c2423a82ab2445001e00880070e4e01ec58a90a3060e081422383830441111e5b68dbd00262cdc755422193d214b44ee4205a146017c40a807104422c4c03587f3030202fc40d86210d7d001e03d8011162a428c40a805f040a01c41108b1300d61fcc0c58411017e001c30a8bf8840b17f489585470a5a005c3dd89dc800f004403d8b15102a428c02f820504ea01c41108b1300d641643f983e9031606046de863d017e0ed45b090190f06001c38284cf17aa0e1e2798b2315ae2a043b48d2a800f40640f884f316462b5c55787691ea2001c79d4205840a17f423a8923214108162108b12837704dc1028b6c80f7004403d8721037619cc00c801d18ea0e1c03987af1892024c61e86ff0416085c0e790c1010210d4078881510d6201c228844b088e20b41d88b5f0c4918de03086368ce7004403d8721070e1ebc0b486ff0c761324691438780f606ec0088721070d152661f86550502058c7c745038a561c5a03dc1bb0e721034339807b07d2400c2a48a1d0a062bcc38a851515de2bb4362878707bd1c5600887290e2a1bec37c85848a0700440b486310c7618f428184cd231d140e50e8af3106227345da88411086140c12547398ce601ec03a80730376004421a82170d26024c39487148e2f1ee45c84715902a18c431d8c3f07523ea2349c57d0af232ba339c07b00ea06ec0088673081a1a4c2be81690de315e48ad469380f6152431d81370d251abe26484888a9315240084673802206ec03d881500ea01cc21a85490d2604dc5b68c3f10f634e22a4c8ab0a5610043184205972e33f203dc1bb00f60814208840f0029081600885490e5201ec339801d00222054102922303de018c61f8caa8ce700442a4872900f6004440a8205002a488c6258eaa8a9306ec00883878bfa1044102c815190901ee0dd801100f6104420785fd070e45f203dc01100f60e1c394881504090e1e00887270376152409a813707520e1c7cb840116ad15260088727037618ec31a85490a5a100432a916502c21fcc03583878b2e0e1a03dc1bb002217f440a807a8bfb076c6018b7b0e01112616c87ca87bf1d0c8f68840871b0b5438441bb80220e3439083df189206ea1efc38d2256004439083df00e601d43d7809302d230f437f84c90ae601bc10581cf1b120ecc097844910d642a46cb87fe88931c8449c8c6d102a248a1efc0110e4206ee1ef81bb10d644ac00887210892151c2738c3f0de2076c00b84bf05f61ec404343df80221c841ef81bb98ea434c00a40ed81da06ec0c843dfa256004439084490a8e139c1ef848715f618ec3d8812f0e02195416485570a9e200a2a3c04100861c12273c6310c6a04d40ed84870085112689584750f4a223c4f4812f178d0f7e61f80110e421c1437f87b11ede0a0409a881507a721ec1d7438d80220f7c895838d07a601cc26685ed0bea18540748379069a208410b8ffd23ee1bfa1e9c01107be0e3440a83d3089242ac09a917d244609dc1d583d50d5d1126008838d225617f41e9d12b002219cc20086311f2e1d246ca8596871b00441ef912b089230fc1e9807300ea139c349871701261ca418287150a8e3cfc1c687359036119a38bcd890e2b1bb45794693802248742f3cffd0883132459d43d3889200441ef912b0882179c00e83d30e4e2bcc26786ed043e0eac16987ca87a7004461f822f0f9635a416983ab07a61aba2f3c44100220f7c8958449187e287431e921d0de2005c40a85e70e4e37e4579883113ae26445728ae915de246c79e45e7881612fc5768d3f13a634d40f684d518ce37a47c644d58716083c17b825288831124008912b0612100423a8eab0e4e1102224c3df00222db42f3844909aa487434986308ddb0ed467d89cd176a2b945748aef1f962bb2349c0750afa05a428e8579195e1ca48548f7f0e11179e1ef8b6d002218c431a81350bce45f4349921d0a62205491180630d5f0c8c0f74699935e44e2349c715225a0f541d545e78c6a04d41ef8b6d00223e5c37683d51b72010402189e900da1c148cf838687bf00441ef85e7225610047fe869900e6133445585ed0bea1a4c30a80e9104232b234cc01107be44ac7fe85e7080219cc3498815190a21ec802917c8d2730fc90e90e50912152432a8ecb1e99) (q (ReplayFast.packedGroup 6 0xe1e23a8729244e15ec2c188ab234e086c3ab89f716f210341bc83a70e690b9e01985fd03b61a3426585e524b6346423a8014849b0044335847522e501ee008824d0e52007c0038657102a01ec40d901910460b9c03a92270cd619ec10b8af30dda3dfc1f48c2915de29d46828aec85cf45f49118cd115b901ee008824d0ef6000c394801f000e195c1c38af305ce487409b838d0cf645f435983b500f50e36579868d142e1bb491390d904350b9e00d8441002e0b9c872868c870f00441268729102a07ac3bd8727003e001c334866b22fa103c3568387243a133c7048c2c870f41bc00f8011000e19ac8be824d0ef6000c17384870c7204bc03285590d56007c00880070cd645f4207886d049a2874385882315de2b7423683b505ba2bcc1278d9085cf103c7048489050318bc290836e849b004400380330bfa45f402a83ab000e195c1da8af300f72bbc8c389cd1bea2bb200fc0070022007c390803300f6007463a80150cde04d40c78de52432205443d8637194d01ee0088007003e1c84019881500f61e94708821f222e04bc126866f086909362fe82e7213901ee0088007003e01ec038838680f71c8440a80330bfa01ec2a38013039b0154616407b8e4200cc2fe801b002e0e7c3d8805504e221a44938800806715fc2c186fe803f00cc00386570022205400f81cd0e52208c03d8135031e40f490c824c80f700440038033102a007c0e687292032195c00a922304ee11d466883ab228201ea0e6c1cd00e204d40c792190f9608ba0e6c5fd002a488c13b84750d6a073200fc011102a00cc00382810e161ca4223838d08ea007c09a83d500d614b40ec84010e9e000c37b89c0803f004c00b801e871b111c14080070ef6000c60880110e4e1ca404088150066001c346917d071a179487285eb026e02844118c930d66057c08d80be871b0e34008444780220a04394870b102a00cc0038447089611d675587bb04f61d5c31788db0d65112e33782f30026007e4b98a411faa302400f87831d223bda223c0070cde00441408729102a00cc32b917d088e1bec1268823083e0d32126c07b152a2a645498a83150e29ac1fa89b880f701ec50e824c888f0a04008877b00060e3601980071c120e34616915d07650e36224838c873f1a3487281da85030a04019800700220e7c223868d03b617f492d90e4888f0e7c1408011102a001c09a8435831e0f542a3852d03b221ec1d643d5831a063c62c43af8d1a431c0ed439f850200cc003801108160e7c0388a1700aa17f461690e4873f0044019800722fa0e1e09a818f05db3c141d94281802200cc003866f03b617f4164828105cf1eec13d8757185a14b402142c98cde0bcc00985468503004401980070cde17f4334917d00aa30b414085b51a764792140c0070cae01ec4a3918684e30b34164870080f727345da86a915e5015616782d30e0100ce00880070b0615fc37f8729244e01d403988150066140c10b843500a900ce0088815000e15fc2c186ff0af619ac03a8073104200cc45589dd080215548a18441177500ce33d866b00ea01cc3bd8003088228548a18c3f10f60a047c7400780f6004400380330e4221a43d785a502d2201c3ff82a72359081657f8a99155e115c53440559b120ed450e8943106627345da820505cd00ce003807b075e0e1c00882ed00f6001c0198055143a18f4323906f215209c41cf83aa875f01ec1768011000e00cc02a8a1d012605a40e586310c7a41bc858839f87d22bcc622824f849e2bba176c00700f60e7c17683878c6215c482142ed800e00441cf872900f6015440a80330c7a41bc13882ed03a233441c383aa85db085c176439f802201ec0038055102a00cc04981690416085c318863d05d90c2626689ba85db2874173830910610156008807b000e00cc03a805505da1dec0018441243a04dc895863b081a15f437842ed802205a4318863b0c8e04dc03784c909121bfc2bb84a5053f2344436861d0a22265c02740558022001c03d803300aa1dec0018441243a004439483872255015603d8011000e2054019855b0732024c0b486310c7641bc09b806f08e2132424486ff0f060b9c37f8783051218f4245901912d22874108883513a627544e68d35135e2ed45768b870d8a429c37181d715e613cc35482bd02f6099448188fd12c2146402a829f14462cd214fc3f507f2286c03440338a561ee48db400780f600440038721053e00cc00e8c75002a04d47894033802201ec003829f10d21c840dd854709ce213c323803321520c041cf8017082231846c1403380f600440038721053e06ec2a3884f05da0e7c57d848700650e7e390807104da17f41d5403385da0044003872100f60a7c0dd84e70c7a0e0c40a86ff03b61c143d88135075a0fa4210821b175e00ca176c011000e1c8403d829f0376139c31e8547109e21a41da82a5166e20043c187b1002e04d485583e909e62bca14fc7a52146087e13a87790ea107be00e801900e210443e5821e839b072c0e6870108920eaa003c29f003a01ec0038011102a3c4c09a8015244609dc17687291036208c0f782a907562b741c3c3e912850bb600e8f13026a005410a82772446205420585fd045e0b341d582ed055221b446881ef0716096441684fd00950bb600e86370a6218c431d8649026a15aa14fc07b000e) (ReplayFast.packedGroup 6 0x2ae211fc8130cae19b411f86fb8c7a13fe50e8ae115fa2c3c6038b20847f08fc220c8131aa508fe13688130f8619b43408683039a1cf47d584cf090e205c00d8639023e04e47a2805f02a20a1411f83e922b1104e5ed8b4123222ac211fc853047e21da136c26d0f6e2d8c1d288791b92109c7ea43a58d021a0c7ea426d84da1eb427f83a708263bfc213885110260e9431e8725102e1fca1d4c441002d0e96318863516da04bc1d283a91b5a3f544f485790a3a43740328d991dcd13fe40984ff0ab3354c149c425052513fe3418681039a09b43d684ff1faa35740368865026e3e143598531102e18da27fc26d08261eb47f786b517ba1fec3f887f909fe18bc24391a1076513fe00184890c72156437d812f1b960192136c41310261cf413683a709fe19145e2863116da04d4353cdad12de073410587c11d9d13fe409826d09fe18f46a385b38f0620e227fc81304da0e9c31a81351a8e1f048c9436f87a2244a136c6810826204c39e826d101a000c7a58fab0d6909b64098d530826204c39e86810f86083c13684cf0e1109b6409866d084a42b413684130e7a1f0c2d98fab090e18e4097877b10ee156485482f70d4e0192136d0990c9618ac136836f10ed104e20984ff02e30e9c8eb88c102e22bea27fc4130d021a0c79b81da8827204c3e683a7109e104c3d6885b084e42740b884ff213a18f484c88210e02205c10587f395c22c7453f88290d8a34fc38e87f313a5208603781370c7615c42bc870304360bfc40182ad1655104e3e688210825213e1d383331df6108c3e0925d148920861d38645178a18c409a8dad02d20e1a209c7cd1042104c3e688131a8e1f040dd83a721a627ba426c1a51a2d20e650e8ae1161e2c8438c838c9043204c6a387c1074e21dc72e91928f9b1a04341866d10421eb43e6909d10ca213440b805504e20ecc1d5812f124618dc417c5af100520a63b08b1c90472ab454b8ebf14de3b5a410c8211046104c33685b30d061dec3ea86b5046201542ac90a90755208e20982929043204c3408683045e19b443b87cd0f861ad48a347f39a6a1b7c0ee8a968fc70ad42988f1300c2403a3eac6810d060e1a3e6cd5b21391f1642d81871e2618ec3aac4870dfd1ce6038885b030e3c4c31d801d090e456a39ac7c111191c5e1ae8fc68b871eb45be40ef803604dc78080ef16da170c05040ed884e04d407643bb861a0f241dd471588524792386c28721151bc65628dad0d263bca376ccd71bcd1ad63408683002d1ab634087bd10f11aae009801700550eee1dd8f3a801f16544c589b5001e1a843518c9f0cba388a339c7851b1d179e44e85db83ae32522bdc71b1f1515ae6aa8ab71536297c54280c9033e112a2a4c347085a300c7f2426f84de0bc416d428f86b20ee47e18ed721e6274c09f828e8a8f274c5ed8bfd0bb635da281c0c90895131e064819f094b0fac225447591821d5a225c3411276438a223c681181d0f5643086831ebd0f4e01981690c750ebe3dd8f60873f1ee489d4387899e076a173c21106fa3f8c6c0423182d2121c0ed41598e5208441be90670e0a2dec6c041158f761d5a03dc63b0c62055c902401f800e007c341842721a5007e0038011003e1c8442e898720a61eb484e401f800e00440ac807b022a0ccc21182e70462006c09b83af075a1a0452290bf16c60dcc00f42e7884610c410b90bd1f921c0441488528463001c0ac811508460ccc008823107aa1a0452290bf105242b2118c159022a0ccc003801105ce1a0452287c320590566003801110c2104c74b90ad0d0245ca08ac00700220e1c340811502b2004c2128a30839b007400a84cf0f8635920acc007070e19f40788011022a1c9c39480810d02195c03d9173084a42b44138829102a05645778ae9158e29d456c823114c5045600383870d0200441178115002610940e6422f802a45843e1822e822b01ec00383870cfa112c6fc80f10d02195c00884470f86109403686ff10a6129c243870100aa20540f8820f01020e7c08a901915ca2a7c4638a62873f0f4c31c4115825e276c08a8e4b073d112e00383870d02004421a8447802e151a21ac7c300da12fc37f438780f6001c00883a7075e0e1c1ea80151036303a1eac07b075e004400383a722e600442f3806e875f004400383a7003204dc5b680130c7614ac28e8548874f1094831438785ce005400880930416140c0b48386873f20ac0894115825e276c0db8114870f287480c86310c7a2bbc576883113a634d489442e7800e00442a381710bfa418c00b41718f82132437f407b800e004442f866d1bc2303c386401f8c6e21ec8b54007800e05c4337801100f61c8400f867f11ca063c09a8071207e0b9c3d292191da90b9e008807b02e2001c09a818f0e4200cc32b82c9045e37943c184c6859301c417641718022001c03d8721006605c40f7cc75002905c600f801100f61c8443580070066076c0b8868d099617f41d781cd12e905c60198171002a0b220b8c7b105f631a44ad86ab02e101ee003807b003e063c09a81ef0cae37949228bb9076a14945bc81d90e9e18f43c18af3049b33a441f41ef800e01ec0c781350cfe01c400f801105da01c403987cb003a07bc74d822e80f701ec003801108ea09342818014849b0044003801f00f609341738475070e45ca1c6c5951b45))) (q (ReplayFast.packedGroup 6 0x2ab43cd826507e6386a172c87705c9108e211878a810b204c43b8d47010a21542118feb16f646f42be85f50c1234022b8c2ff03d2096a0f9c137037607cc31d857110060a6c1528f8e8fab012c12a478b86663bec5dc87b50f6604d452246f790ca2152370c8651d751a1e3da842510b5189e17a882e84db09b433686830d0219f432b81711026079c8c982b10b662c3c57e8ae122aa205c2b445b38f6a219417d80868ad32b5458b870f105212c458e86cb14a628dc5078a9714de2d0466689d3139a123c69a8bfd198a2eac7138f8d20ee17843798799037e16ec47144ff85fe096c155880289cf005413b916107550e4623491f108d909b640981710cfa19b411fca1d15c22bf458e8b0f1642368458b41cda1520eb20b8c1cd02e21a1c136886514a2218c33e8dc9047e091c3db8813072218f432690990c96223c2d787511c4a459414d85971faa200c40b842b03021c941c98fdf140229fc5608e4f152d0e465288dc9048e1edc31886350ad214940c387f123523f52136c171039a19f46e4823f048e475c110864523ba2f14301818b1f0508fe3db867d074e21e45b78fd483c307843ec4171839a19f40b887ad1b4a08fc03889470e4a13fa11fc1cd04da05c43d683910c963da4432823f08ab19f403a84cd0e6a4344378423f9b4a300c33e823f0e110e460b8826d039a1eb46d2867d102615a439287f884db05c40e687ad0cfa0e9c4278b6f1faa13342fa85ed0c122ea478d422f82663c4a0b8c17110260734136822f0c7a16ca11fc4cb0fc617042f74171845e1f0c3e0878302e20734136867d102618d47848185179a205c4638c6f164108be0e6826d047e08bc1c6c4cd0dfd08be33e89470bfa36920b8c1cd04da08fc33e83a702e20e343e081bb045e42641c88427026a2ee21c8c7c107522dfc1c8422f8c6a139c09a822e871b19f44098d4684db19f48ee8bc51bb2027c0c284cd09962dfc02187e322c2369211fc70b102608fc31e8a1d04da1e0c1c6426d9026073433e87fb1b4a3da443b841d1faa133468e423f90261cf40e6867d0c6218d4460823f10f609b43e086f723f63c22136c67d0c6a369431381870832454c7ea85d1099a18245d485f4847f19f431a863110260e9c5b681351b5a165c00a87c11a8d073611f81cd0c8a19b45e28b491f2e37240c384cf18063f720e6c23f0f6e09b40e68dc910a2091c1108a51099e3f7437f8c0305aa1c943f8818708561d448b7827304350886110844f8f6e21446e488132132469c3fd8877083a3f52110cdc90f6e2d2431a887b030e3f520e6c23f0f6e09b440986810d060e944e481cd104227443ea87b7044214b42678fdd18060b3c79687f10ea1088608a8a1305a23cb20e6c6810d06073411f87b713920e941368813089e133c00d852d0dc20882227cceb03b508fe227823f04da204c22a8645178a18c408f85150ad22154831885b10c6219c3c187c1143a236c78489b502661e2c6338b2114fe32ec56a478b8f16121c3828211158220e656a90f31559115640984550c7a24e43c187ad107124e6409844f047e09b4428893910ca250c3fc496590b61cd42fe4943847e113c4a3826d1282250a4a3c0730f89250642d89410852084484e85790e05250e11f885b089e09b431d8187182a25063f9842c9273216c1f4885110261fec43b841d213a05a449c493b95c2330459049398c76047c40b915888ab204c227823f04da205c2b4885b0f061eb4463845518cd15a631881690ad11156136823f089e204c40b87fb08aa1e0c463892795c21c64590478b965201aa353c2fd08ca08d415745698c6a061c2fe44558c62216c313841d02d23f521c6cae1161e0e34590444f84da113c392845489ff01cc0c3842b1e2618ec00e84871da5115640987f8889f204c227863d0c8a16cc409823f089e19143fd870b04da18f427f8a1d0c964264144864d0e7a0894428885b10ee107421c8ca90ab628dc5298ae115fa2c745878b21107219743c588311a9e27544838d0905d2327a227c8130e7a08fc13686310c6a1454460844f143a115435388670c4e1e0c58e8b2115822b542b48f6291b72f6c4d59187170e359a313c6350c62216c0c3842d04223b3c7ea4455902618d408f807120c6454c1f4841b08523b1c2e884130c32448a227c23f0c62230431a88130e7a1c2c136881710f61a9c43b88c70f06216c8a4841d089e115488791530ba23f5431385790226090438448c7943a2b845878b2115822a5c2ca888d877e363a353c73d088e21540c380130d4d21ee40987fb8f86418c428841b10ed08fe11f87ad102619b434186810cae09b43fd909d0fe6223431e9099051221ec570871d14fd223611f86830d021eb43fd909d1042204c33687f304da1f563ea8081003608c437f8701142218e424182190ba204e488788170726189c0a8811290f745541588821141e28dc5298ae115fa2c745878ad50d8a2cbc4e989d71a6a264464c869d0d36399c0ce8df0904321947ae480d97b62cba3fdc813047e1c9413687f9902e1fa48ef46fb8006440c71a8138847f204c33686570df608fa3f9c7c31ec11ad653f8ac1155a43ec54b423f847e204c33686830d0209b43ea81db0bfa006c35a823116fe214c1388639102e1c0409c8f45041e21dc0a88b2108ca0d5c58e8a7f158242cc54b47cd951e) (q (ReplayFast.packedGroup 6 0xed47668fad1c32447c8538495057624144a6403790262c843ad8d53084a16cc01b8b2700a2204c58b87850eb6354c21285b30d8a294c34186810b6225bc014827709ce09144d18cd1169e3eb2028c81300a116c658b87850eb61b1452988dd0052268c4da8fad0dde1f6c0f884a705ba122416d8521147900de4098d53084a1a0c340802310a616c401b88768b671b146168f85026e097428a83ad0e8e0ed44d789d5192116c64b784fb09ce334491145af93f22e5476045698d8a176c277453d890e327229cc53d0a721a6a27dc72b1ec1114e011881306aa314479480f91ffe18e2225ca110ba20a041e1c06d13d608541d1c4fb0e010a0625f848882e33274284850b009a1cda07cc737009e143203dc0b10c361742028c87710a500de24c84bf0e1212241678280804700dc028807b0f4e008c641403790260144011807b0f4e112c5608171024200dc03983ed102e18f432690990c962a5c8d7888f0b5e274c3ff8803122a219417f8ad5138a29fa01bc81300a2008c03d87a7089605c409080370c9a4264325888f14a2189c8c9403790260144011807b0f4e112c560817102422d2431a9193023e205c01b885b152e1d641f4919080f7008c03d80510896374c3228b49060e0f0c0388eb910ce204c0b880f915fa2b8458b8b2115820e8c3b4878308a6269c30343c380f601443228b491026464c3df83a39026014403d86451692008c6778aad178a047c590844b15821da442890f310ce2b5203dc07b02ce204c5708b21161e16540b88b170e26112c5608a53146e283c01180510e7e1b0c2b4863d21320a243b48f8b127620c46d18493139a275c3c1878f0f2224bc4c883c122922cd48aa8aad11fa2d743518315038e0f0c09e83a28ad305c44098b170d8601ec0398ae116422c3c389802300a203e457e85690f061da45a5456980463f3431a407b90262c842258ac1004601442b487bd0a5601ec31d88171b4a047c54b83e90b131da48c845699026008c028919309a71efc7c490ba889701444098b630d5a2fac8c943ed9f2e18c431a85250252223c77643cb8f4e087c92443c19b4a214420e887681f33e5c31a84d1030a2eca03dc02300a205c45a4852b00f6192c26985b12375008e011866d0d0205c44098d5301f22c840f385b281f3204c570866d161e16540b88b170e2601446a98b63158219f457e84b10562008c5298a37141e10e48aa8657078203e444a43c192b2255c4ae8bdb12ee389c4c78e170bc21e3c4e386a081f3165458386410e2612c427880d313a627344eb8bfd1c4e26442f0878f01f109b63668c8a81f31a840b580f90341008e40980510d0219b401187a702e2354c0a7867d0cae205c0f38b1715822a5c1878ae115fa12c45298a37141e4554361870f197e00dc3ac826d08a6266c64c426d8eb2223c229813b13361b7c0ef85e6847f1d4c14d8802806f09fc3a88e55058e200a011c8130cfa19b48aa81710cae01445078a3714a62b846a98b0f162e2bf456a8b2105622d8c25887130b2a2b0401b84f110ee3fc45d68225102e2ab418a8ad507d6294c5078a97160e463431f8641047e2d7401188990896032401a423f87823bd41e540378b2a1c4c258895712ba2e644bb8e27131e320425485e10f1e1a8440585bb02d6067c37980371a890146136817100a219143188fa51bb209b402886450c6214540b88813047e2b8458e8b1715fa0fb43f48b208ab7186474742e590ce3aea11fc26d00a219143188515178a047c0b8881315c22c7458b8afd15aa0fb45908863047e0b9466e85a515822ab41dc831507d621441d087b5126632e466486bb1232186453343ed8d961e143ae85e91d410f6e8f18fcc86c741f43e442e5978a04d4322863110c608fc2d585a50a6236b42128858847f218c5e2864515861af430c922e810b23042e8405184da05c44098ae1163a2c3c58b80510fd22c842ca87850e261d746b589b5135628d428a86310c7a368a028c23f10262c3c136817115aa02144738ac105ca0ee42e0881302e2239c3048a670c6218d47d2811f0bea061404f80511b4a0fa440b8261952e44d446588a4810b08fc2e9881302e22c5c58e8ae104da0214130863d2132108c414870f102e2ab456a8b170d9628dc5078a9714de31fc4e9918d1a6a245418683db064a291c3e3809106c509860b886310c6a2db460d8fa5026a18242fa8ba900a23bea11fc81302e208fc3f488171026156c5608ad502e22bf48aa8b1d162e1b2c5878ae114a628dc5078a97061e098431e91af1c5e274c4eb85b90b7634d466289911cce1c3c7c6860703ae1e6c3cc8b3884c3204c2ad8ac102e22bf48aa8b1d162e1b2c5878ae104da18d408f82610c7e190454b8ad5162e2c745298a37141e20a4387919103360fb45ae8de30ad109865608a97061e2b541dc8b0f14a628dc50791af1c5e27344eb85b90b7624bc4c88f2b226a399c130826310fa378c59a85890d35156e4098171047e2bf458b8ae104da156c31e909908462ab440b8ad5163a1b2c5298a0f152e29bc63f830d07b6274c4088091199233142dc83f309621c3c3038c1d0f322dca2adc39910262b540b8823f15fa2c7458b86cb15c2294c51b826d0c6218d45b68515026a205c4148a970d0e1c3c5a091930336274c4ea855b0f663adc6648cc5135e3bec0de88b30e8e) (ReplayFast.packedGroup 6 0x8c0a985c10b9a05c400d826f024209043de830b0026142481784d6848300a440990bb10b6469c20e801282e3204c014809b01f2113c2e081530c9618f40118171024208841858509094e09cc899839b002a09041e0427381f21704014809b089e192c0a981710242008c110830b0a12129c40990990c7a135c53b82418f060902137c6ad17d6004a120cb27162e46bc3618cb0844301cc2958ac483c71ad459041718052008c3568ee917d60d8a0a9c0291026134a07cc81701f104a60388b63027103e604d86350052204c26980f90266233207cc023013618d40a98e7d0ba21814409802909a618c47ff85251f2e2d240b8822102422c9c26b850d01f200ac00a8129030e019442d81e304e61e0c0e881f116422a5c5608b170ed23eb467a8fc282e3026c31a88130052134c5a481352325054e01186350c623ffc01485251f2e2d2430d807b0ba2334c05b8ee9201e08842f7812109ae142204dc813013600a46a987bf1391026e40b88131aa6204c01180290cfa054c04d81710d061a043df824104de006400d8c9d04fe10a47f882e510ee03e42298a611dc10b961068ff118a221da13fc0290f7e204c33e8d150142047c317827f0eae1d6412e8a9715823f0c7498f2a84df098c51982490c721cdc0278fff0a7a1432131c06100be27743c0852d20e1092651986390a5a1494036806503c6081c8fa424180521efc409867d0046054c04d81710d061a0405185c7142214b42928fff0a7a142c28480f9049209048fa846100da02ec05980651f8209bc3ac83e9209e106c891918d17b63f1c3e6856b156105c630d85d1142214b47ff8170817710a4877409b902e008c01487b7074a0b940a986830d0219f4409826305e218bc292839d0ba2028c05d80b3013601947e087590e2a2a5c5608aad0e2e299a05dc0bb13d2017c5bc8ba2873b171c1e180a11a2a3a0410c83a285e328443ab85d1059e015439589f085cb14b414042638c3601ec2e8844b016e14b429289e900ca42bc5d182ab2035054e014881302172d8c6a94051902e39f2014c023102600a4322866d0c2e18c43bd80510916273c00185a10d6e219c40b8169164e2a32028c0290cda19143188813004628745e286170ba2205c05181531cfa01448a9900f034e19e41ed81870d72216c2d39235097e042c6aa8a9714de463476b410b82060d3c37c810d0a1d014601486450cda18c440b85151026287402882e51aa22c745908b1714de1e1416940518cda2f1409a80230c2e19142e888171cfa18c41d383a900a214c42d084c30d72042c28540518cda0e9c28e85a700a23f52014c81705e200a40118813073a122c24c8b1d16422a5c362875b22ee274c69a86dd19be341459387fb04c645247e987c123261f8c599835484c7204c0118029073a2a5c2458b1d16421d6c36282f122ee274c69a86dd164e349c57e8d050dc6077c4e6892f13aa3424560830f161e2ab440885bb0b72098c08f85c90c690fee27b8704873b0bc401184d91026156431e8a1d163a2c8454b8ac122ee0efc4ea89af073a2c9c58b8785146a19cc2ae8478873b204c54b8b1d16420bc48bb89d31a6a341453f89d5135e1b1450e80290dce1fec1ce91491fa61e0c3e087432326145421582b510aa3ccc43b439d9026008c0148d2715fa2a5c58e8b210ab20bc48bb89d31a6a341453f872b139a24bc4ea89af1a1233243628ac1161e287484c8289155a13bc2dd85b904c6047c31d857b0a2a3ffc28487470c360e7422b8a6684c72b0454b8b21163a294c51b8a0f22b23cac87983e907f60ff4131885b11021e0c48588ad05d216343ee457b8af2121c789455985e200a440986310c6a145408f8a1d163a2a5c56091590d8a0efc1f48dc705a50cf61c4833c8a7f2cf427d80651de604a400b44fb80c21484035813886c7005c66940ef8046181430d801901dd0bc6014802309b2204c58e8b21161e1b143ad82f1164e2c5c3c28f93136a1f642c684790c7a18c428a82d3076a0d8c6a344798d8a33fc7c589d5135e16bc5c342f190262c841d38d470f061f048c981350c6a18ec31e851519fe2e0c5c342d38d321d0a028c3a716fe0054355850a806f067c43f4029902e204c58e8b210eb61b146a980230052122c01b863d21321dec7c58831000615ec59389d314fe1f0c69a82f1041e1b8c38181d309ee095201bc0291c26008c24e84990916204c54b8b1d16421d6c362867d15fa2c3c51b8a0f220600dc560830f00a22c9c58b86dd11ae1e145bb899517ee16ec2dc84b5135226d451a8b1f1c32258c28c405190262c74014848b0046126424e8e13220600dc560811f152e2c846a987c322ee45644e989cd07d234d449790ad1a0a3cac43b8a7f04ba3aca01bc6830d023e14097896f00ca139c1da82a924462c9c88f402990262a5c58e8b0f1642354c33e802309b200a431e8d3f13a627544e68d35198a34246828a7f006e2b0402887c309f500de40985588053204c54b8b1d16422c3c6a9867d004613640148ac122ee274c4ea89cd1a6a33146848d0514fe01443e1803680a30efc590875b0d8a2bf451b8a0f164e2c5c88f86df0f0a14fc23c84950ad2251201bc8131aa613ec011402990262a5c58e8b210d8a19f457e8b0f1aa6294c01184d90732109401b87830f860b4c5938b17033600a41d589a3136a)))) (q (q (ReplayFast.packedGroup 6 0x8c014881302e2000c03d81e70c0a048477d885b043b0fa4827918d161e2bf456a8a67155a067c186850284332bf456a8a6723722ab2090c0031026008c01481710c36084c0908135084e07ac31d88550af61fb42844213837604dc094863a8243000c0148023102605c403d861b03ce4264211864d0c7a04820f5c42710b5048630d81b713de168c289804d024243c41c980a301e2045a0f3c6310c6a2db409a8dad0252005429880430d5616a450441298b4610ca03dc8130052000c03a87b5170204a4908807b00363c4c0f1c11f03c5054e01186051ee504e60db861b02a501ee4098023005205c43da807b00e2000c0948ac50c9a04e42bd86ff242218f45c08037038a03a45d98150838b186c25c41298052000c3434121952e20a456a8aad231a0eea03dc00300522e043da807100ea204c01181710c6218d442d82cb0852109480591530ba2186c1ca80370252152409c850700363d2440140379052042a001c8170006172403d400380521a04341800300261ed47ad80290d021a0c0018013004601ec881812d006e027c08f8e131422204c3da8e4b0b8a048405d81e282e31c8c0f34121893a019417a8f47022e071428284f70a020e4c74088030eb2042e54b8ac115aa2c5c78f8a7e80f7205c01486810d06000c00987b51eb600a434086830006004c03d801b052618ac31e88130cfa195c01185c10b9a028408580311a2a04840f38c9d0a12161c5878a97160e2b02090c21911e1042e001807b0c56173405080c10b821a04341801300360a4c014863d102619f401180d7021623c40f8880d152e247c8c68fb71559042e0f38c9d0a1e0134406891f15822b546b08a7e80f700a434086830006004c3da8f5b0d02000c3418013006e008c03d80290f6a006c00c867d1026042c21480bb1e52118431c85d10a620e7403185a903ce3274142850d0136013a05dc4290175042e34080030d06004c01b802300f619f440980779aaa2c3c54b8ac115fa2b545568a67231a131a01bc01b0052008c09b8f85084a0eb429885a90a9648ac31b4003902e204c6a98023006e126440980290cfa1ed403680030c7a193484c862b0b960bd4135812100ee042c4108865083609140f388010eb22a5c5608aad14fe123458b410b9c96042c0a8c80d123e2b0457e8ad502e22ab203bc42500ed0486214821305b5000e01487b51eb600dc881811f0046126403688130cfa000c506812102a2078e56088291071054621491208243204c33e803100521ed434186810cae10942738277076a20240f88213040e280458e8afd155a299c2a38c90800700dc8818023093201b401487b50916204c341867d00062aec37d8a3318e60544085819914fe29bc58b87111999042e30d8a05013b045c7a3804d0725000e011861b00521ed434186810cfa204c21284e7025e09dc49183e71c96202400182f50426081c40183930a023dda01bc8131aa600a43da8f5b004600a40858629013a354440981e70cfa18f432b8121141e28dc58e8b0f152e2b0457e882915aa2c5c69f830f1c5e16e42dd8f1f13a629fc66481e3155a0664018803714cd078e1878919051d06661bd804d0701054e0e28393022d0486149810b80521ed47ad80291026008c09081e70cfa042c0a98a9715822bf44148ad5155a46347e38fc30146274c2e88cc90c3605c648c8a6682a700a41f087b50cfa008c409842910a6054c50680bb81760f620a9c61b0ba2284405b81030a7a084c020820d0a1207ac29087f5043a0192094c2f900be38d440185070332081c12c412191e21c8c10a843482170ac440980290d061a0433e86570046042c2e885f70c3628340908a0f14a62c7454b8afd10522b545378b1714ce32444e98d35122a33245fe8b8b212229fc05d8aad19b60fcc6bb81d7007504863da83c31a5e121c04e410b821639f47a786b28217109405b810b177e1aca085c029004618bc04e88130cfa10940518b1d152e20a45378b171922274c69a8b8b14fe2ef4556918d061a3b5a04ec28111e20854036409b85f239ea015c82315a900a6014802b0cda191431885251026008c5e28b490c2e026c0969007013a04cc2e891cf102e122c3df824910b61d6408581528137205c014802b0cda2f143228b490136204c090848b23262fac82c8dc902e10486014802b0cda2f14011864516923e5c04d88130c2e174473e919317d6061c0c28dc9179e048426b850f009a04341a781e2813701c43df8263025100ae40b809b0052204c01582210b92134c5a491db0c6909264d28fc122dd088601580230136127401488130d021a0c0098b630f7e08842458170848301347ba4221821608843c082a705420b6c107821903c5088600180550ea1042e60185fd1d1a1c22015c09b091600a4409802b02160884269919317d605c2110c6ad044105c6590876902a5042e011849d093200a42278dc90f6e2d2482c85fd1d1a27aa015c0230136126401488130cfa1a0434180f90b921714085802b1aa61efc13182490e6e013c376402b902600a404d848b0046126407c810b0b9e171434186810cfa05c4376802b002a42bc3df87510eb2054a0b8c49d0932000c39b87810556017c8628d0f0389054e5908a9715822c5c6028cde81f31a0c34087b713d60e944f484f518e5026e40b8029013603e4227864b2132) (q (ReplayFast.packedGroup 6 0x486590810b8e3629fa07cc71915c103be001802b002200dc00f80ee817702ec55c40ef80e21f0c83188510852106c40d896481772a945858acd0ec243ca03bc65d1d8900de00186810d0645cc01b802b0006004407680bb1e5a21844418b63156a2bbc5638a7501de01dc7eb8a8a81df000c0158011006e02ec7968861158e220c57780ed14ea2d8c55a83b90f7e2a7c0838315138625b449e40ed8e520eba05dc00300221efc34186810cfa0b5416885fd1fba1d5c3939014806f000c01b802b002221847ae409d88ce11b485483dd055a056c1f24037800600dc3da802b002240a4441407b8f9e2ad201bc00315de000c015801f00222bb455a8815006d01de1b990be806f2a2c56387c30d8a1d6c01b8ad90e4e40b45638a8b076e041c6958a7500db083c833403798fa29d439487f28057000c57840298e561c1a011c91b15dd000e0118029000619b4431921e800700a400187a70046204c0b8807b0c9a4264447802b10ca01b2015c81700f6426401480030f4e19344478e2514ee18f401b802b1026008c03b80bb00d6216c1f48181085637440f1861b0162027205dc0031026008c0148171006e01ec3d390990c9a223c8c985a30a5608fa03dc003169200dc01580290f4e0fb48ce4077879600a201bc0230052000c92180370c9a01da01bc817005618d408f80031f2e00a43d3921117022d8c03880750046490c4098a9715822b5455683eb23221d648d4402b9026000c01580371aa501b61808800806f00a44328a5c8057205c0018029088200ac84c862903ed00ae014802b07c2008c40981710006490c3d380bb1fe235540768037016e214c1f482d1209e1d5c8c6862f02ca064c5608ad512da24f487140378052000c3d380232486204c0b880bb01da3fc401583e1006e126434181b9072a01ec07c806d1c661d640858d5905f2081c280825881db223c03282f5100102ee014802b07c2008c01b84990d061a0400192430f4e173c03b80bb037201ec0b2806d0c5e42bc3ab40bb8052000c011924300ee00dc2e785c500560f8424c88130d061a0433e81710f4e2a5c5608ad5061e02ec71991a900da05947e881930182035c8c684a5155902ee3ac87f51f3a274c48a89c514fe0ebc1204037902600a40018037213218a40fb8d52806f204c6a980290046000c921803700ef223c52b40378d06000c01b81b900560f8433e881300f603ac05d807680f704b472b40378052008c30d85d1016e223c7e08a908057204c014814f0007205c0018813004600a40b8807b093a00ac01b85c90c6100de4328ae3139e168c62d87ff06021dfa015c02300f6127424c80030052204c0158abb01da1eb457187b50f6618c431d82b5197218f432691cf006e0484599908501de0544104835481df01347a340ed8056204c00180ed0c7a03bc109885a81df01ec07685bf0c9a00ac55d8023093a12640018813005205c442d8b33036e03bc2148b9d195213dc280804d0b0a00dc316909f0de20d2c7e840ef868e1f8c09c40ed80f600ac40980030c6a047c0768129226103b6011800300f618c44e780290b4601d403985790056204c0b8861b0a22013461e80368057008c03d8499000600a4409802b15c61ed43d9863b037604d4804402b804601ec24e88130052000c0b88efb005618f432690990b9607ac076813902a6086442d40ed9df600a401180ed084a343c878910f01e21d340f940ed9df644ac6d280f08057000c77d802300f6204c01481710c6218d44e78579026a04bc2d190f1221e00ac10e91308057186c09c85110146013454b8829155a0c34015407b800600a403d80ed01de219411087b3048a19343258f5f1951091601487b30c6a1bdc0c38f08844300a44328850824308bc65440ef824203bc84c82890c96193431e80ed00f6000c01487d10046204c0a8822110b61e0c3d687b3195209143028e9e848b00dc1128a0f146e2c745878a9715822bf456a8a6f14ce46bc7c98367033e273449e87d31f7215a4483422181da03bc31e81211026084e1f481e3961e2a5c5608ad514ce46bc77a8e8682a3204c001815302a10486011861b01de192c32680ed00f6000c409802902e2048470381e3195210ac42d88550f5a1fb4120803683c7168c2898509009a130c01b41218046186c077864b0c9a03b403d8003102600a40b881210f5a1ecc01b8ca9038a013428987ed10aa40340c085cd1e8d048601180ed00f6000c409802902e204844a38037038a078c0c381e78af618ea0f1c00310b50486216885a81df03b401483e100f6000c409802302e218c431a80ef1cfa17443028f290242078c3d98f090266061c42a8355069e1f943f78397041208d47a1853e83c7000c31a80230052204c0b880ed0c6203bc08f885b02530fa45878ad514de09845334121800618d440980ed03c503be30d85d1025202dc8a9900f030e17bc42a885b0fda1eb454440ed800600a4370807b0006204c011802902e204840f3864d2132108c0a980ef04261ecc07689ee8427204c011802902e2000c0f39099084603bc090815300f607ac11040ef8052008c077821284434264326863d02e227bc2d1822105fe200c49182a1075608661f48219209d0886027850d0986280454b882914de2ab458b8ce514fd079e03d8003102618c431a8b6d026a079c2be89ee83cf) (ReplayFast.packedGroup 6 0x3406a80af016a096474481cb008207a425d90ff00c9042605a804d0e56130c288859d00ca07a417e8e88820b0c6480c8b0481c701340828d9f0e56038a082c06b067a06940268389023202bc62b80f1002a44bc026806b067a069462b8104802b07945b88014820b17c4078c68900061a3205ac389016a027e0d5897a80d701ac04f80e38e662c1406ac00301c5027e035809f009a035403980dd034a0e14078801d1fcd03c604f838901aa06944bd806b01b6013406bc32f17e90356035809f0712013406a897b039e20540788d0f0982367c25d85810366006406b822304b20c0c231845110ae45a2078c09f039e01ac1c4804d05ee3a2412c81e5041a05c406c84bd0bd6165a06ac06b013e0e2402680b9015e02d4080810508c2035428784bb097a343c07882f705c1041600e81e5189a00540d984c117e50356230849707ba019417e81e080d7027c1c4804d0e5608740358d0f0986073c28880af0aee305460680f080d71cac1c4804d2062027c06a818b034a01ac4bd84bf016a1444287854d07ba3e54032409f871201340dc872b2062027c039821904360f7204fc04d071206e4395821d03e6041408486130c36187c3118d0f0986027c1ee81f704260cc20fbc3dd0e56087468784c318f203c400d84a308de14342d18870813f06e4395804d013e07da10ec20f05ee096210dc0d500d612fc87f4219820a06e43958389009a40c4084833103b2343c06a818b00d6119425f821384661c120fbc4c30b3a143204fc1b90e560e2402690310c36188c24b8553007e027c1f18639160906e60dc81f38006188c58241eb80062c120dcc62322d204241c4804d06061cc47cc8e89039607841ee81e50c4607ac01f849722d2013439885a9037214320f5c6230712013406b91690e6216a40dc81e50a1a15548b483031006096416b822283c3076412c84650696088a0ecc07500e20bdc12c8c0308c9073e1c4804d12f6144428781ab0a9a0f7487e806483730e2402681b901b2130425e80dd007e313c68741b9871201340dc82591d12072c0b88b9301ae083468784bb036505c6111807500e205c20dcc815060645a20d9c03f01e20794104825682e3135c00d80f082db2fdc3b18bdb0d8a34fc648920106dd05ae2bb85830d7d054e1b383f5145a04e66648e74806f2b047e38a968057000c33d85e50815003e001800e802705b40b58340801f19ec262840a800705c4015800f0cda217c0018011088e04e400f867702a600dc00941718056003c336885f0006004422381390cee007c1ea801282a7003c001802b003e19b4008867702a6378442f81391c9a21443c183e9088e170c789863b03ce18d400e85150e0a18f446d81f10436481c48f8815185e27546aa89af203205c447b833e82a7003c0158de10006007c336885f002204e4726815310a21e0c33b85c30e161ca44908aee82a7000c015801f001e19b442f88511b7e00442e187830cee2af455f875d156218ec28a82d3102a0f2407741518ef227d44004013801e19b400941398f862142077d1a5150901be0d2901c806f1a0c6ab400f805600dc0018011001e1edc42888611b92170c00f80ef027239346e8806f0c6a17bc0a888270e0101be001802b003e03bc01b8011001e37243db885110c2170c09c8e4d00de1c9c380863502a330fc2008e3d0ea104e60a8852b1156365c1cf406f800600ac01b8011001e1edc428801f1b92091c03784cf10361bfa037c003003e004422388610e69003e001802b002200dc007813900de1eb450e878313fa06e4001802b002200dc007813900de1eb450e89fd02a504e60158003002206cc393801f001e0f5401b813910aa10ac42887ad030e2ccc80181e70a1a421c026807a8367003c01b813910aa061c5f680030056004401b813910a21eb40e741398272212c0d9802b10ba003c001801f002200dc7fe900303c207620f1c9db022d078603981e10fc6410478941e18e4e12fc173908683b300ac42e80370006400c7fe81b3001e0f54039801f002207643f18f1302fa205440f881d13b6045c03d41d98e4e12fc40e8508839f1e0c50e812c83771ca417341b382721e0c015885d143a003c00181b3037318f40ec8515037106ce001802b10ba287409c81538f0604b65778023025a2b6209cc02b001e00dc037c85b085601cc00180110e721f12007c0030056007c00880ef037601bc430884b001e054c7ea406f8056000c00f801101de00dc6078013802e0054009400f837600ac001801101de212c00787271879003e001802b003e03bc0dd8861085a212c42e8011006e3ff41d4800f0c7a18c40378693226d003e015885d143a2184001801f15de008c56c800f025b1c646d1401380263c4c0e78ac480df1dec001801f0c6a18c40e7806f0a3a04b40328139102a0f840d941398006007c0088729027106ce0d9870c839f004c27d8530801f37e450e89ff149628a45748ae515da2b1c5778ad9240e1b143c4871913aa275c5ed8f8b1a1226440078493033a26da0ddc02b00060044077803710b61f048b941b995da2bbc0118ad90e3207847b141b797b6449a0a9c073099a115428e9010820f041c0a9417195523d8c555415b839e086a0a9cae9158e2a2c7438a6282a337243db842b1fa9053e74481cb044504e642d842b12822d1a094c20b0125))) (q (ReplayFast.packedGroup 6 0x443948003000e06ec019803c8083287400884cd02d21bfc8c787830c6618f409640338032010411090c7006603a2020c67f003500ae17b838b001e00443948003000e20b40dd80410056189412583b501c23ff4801801b0442130c049823b0a1900ae00c802b0036088486380e982d20d8200dc01b00e608ba070c0330d1a063c0c1846880830e2c394882d0036000c0f4860d008200cc7c8840a80830bf483781e900361ca411a863502d204cc1c34021a12a0bc2007c003000e003c00e801101de419c107828701c201ec17980e90e521bfc5798483075201043bd8a1d102a041c010820510da06a411a8e9508d9008640a8a1d0ef60044394800f0082000c070807b003a03a40779067000e1bfc25f8af3041e0bcc14381070096391c0ac825b05ba08d40a78e291682008477a8c3a846b0bf48d641599c8e355439481d3212a0564714886d05e105665a083c9004233ca083c003000e0e2c11a823907c2053c157906f0c66047c55a83852322391a077c0030022003c070807b01d2001c40a8a1d0e521e0c08383ef041e09c425f804b15e609641c580e313be2f6c5639187168203ba083c0110e520104001800705e61f2c0398ac481d30044394800302b2305403980710f95038600e872921ca0f2c1f787050422038203dc0030022205400381bb007b28ac125400f8022287440a87290006001c75e812904162e3438087cb059a1124038800f007a03a426280eb0862092c1da807b071611945b48f1281d3000c00887290252082c38087cb059a2054003804b04b2095417383570716074c083403d80223af41058729007a18345d08bf9009603a41be8258807b00443948ebd04161c043c181290006001c01e80eb03d210c45798205829e21044ef8bdb0785003e00887291d7a04a4001820b0e021f2c03884490f06287440a80070cae003c334803d01d607a4218814f040a0f0e7d18ab4801f195c00887290252000c10587010f9601c422482cd0d1a003c0fb8af3009610c412c838b0785010600185210081092e5798a1d0496116451c424b906627345da8ae50cb6092c62e8ab880472b646d8871900450f0e57786a913c62794684899115d217fc56c871f0e32382a011caef15e6008c54f824f1ae101061e1875500810f2e26586fe878715f43e5923500e208c21e0c36516860f2405a89d2876f082c5d040e181c21f2c0398c6a820f2b1c5458ab5076e041c5ff8d4281c31a144d840a181423af201fc0e1007d0eee1ff91508617184439384c513fa160c18543b984ca240c4b08534876306c4437846e874f1d8453d41578aae2cdc0ab43a588ca35b41d1d0b706990e7e17d9106873b15fc0c6822087370dec8744397803a373a0c0c7a90f5608820bfc18102fe0d521cac87d09222d721c9c9df17b62d021c2c84118863e8a102c9d3139a33245da884704090dce3dc889e86df0dd460b4363883e3b920abc3ad169a055c03240b381663af21a3c27d07610cc643790ca85b712fc24c8508842b088410a90af0f760b6a197c6751ddd0c5626585ed0ce20c2e2f881f70bd9076e01981da85ab152c29782d4860b1ee43dd822085eb104411042f185e20bd423382f704661c0404987ca85eb06048c285fc85e311bc23482331ed61c02172c78716410b86392830304a50b563a486fe85a71e943bb88030a8a1d3a162c7770b561ffa14ed0a9082211aa14dc1b10c3e0cf2149c2110e4a15b2147c7b10f5e0882142c7831e4909fe5f0852b0cf618c40ab87b9115626fc21e90ea849b0934592427785360c12139cbb516a228642ec8dec8293075c0028f35064a05246e1426f809a381406f8cc303063fe2135c83f058a210a131c38917c90986436882c84932f4445c424786061cc46c942458e5e2f0210dc61d043508fe1fa8359061a01aa110d193102645ca10dc72d1a1908662dc86cf1269084e327893681b3037406c81ef007d07de2f5818d03b507ce30884c50e4e17b401981db031a17c2041c6b70d7e057404141e990da18744cb41e58cb62abc0018aa283c33e1c45941cf947e35fa0dcc2170e01010e57c8761008506ce2418ea482e3000c573414f9c72293c49f41138ec22c0a084c27118d104165dc8ff30759038e6bc893f1081035e4208acb07ea2a8a05ec76b0ed902e61088ba0816b077438d8769147d02be25584af167101ae1e4851680872a8455b90f3159101060b48530802f0634078400d809a0e2410e800d060644147448d03034a005c02f82ab053a0aa4353846f21ce062c30d8113017a41ec02086fd09f213fa020c50d0fda34ba00bc04d001a0c0c1c491051d12082c0f6400d801a186c3118af0802b0e24026814f04b100360358389009a046462b80b5067a02e405781a501c6010400a81050086005c0848003001a035406b401780860104035833d034a01341c4811901721cac10e801717e504260b880d79eea143c6f3854d0ae20192021c06b009a0e2408c80af01c60cf40d28041002a041405c80b518ae010c25f84870212035c0b8c7331609035e035833d009a0e2408c80af0082069400a8043097e005c75780d68213000c00680d50c6240047ba41058be612f41cd40418212038c026838900d6046405c80b518ae0414001800d01aa010417e80650b3a14748ea851280830424035804d18ae0e2408c80b90006) (q (ReplayFast.packedGroup 6 0x204c0154021816e1742007cae700f218f4010872913a23124007838504421e941f640218c7a2b9c00f81e315e601e40dd8a9f07fe2bbc01080ed070a18d480c811f0b1100860108ae687fb1e943a843f38f561d421f7c075241d0fae3c38f6287471cac63b42a588320ddc0d8822b08d20a941d1408d9cfa0412002c0ab000a023202ac0552076200a1f1c2d9236505c6409817082bb057467c43e193a627846d5876687bb277c71d43a9875229f21edc44505ba20121ecc3f912f90b0e37982c30ddd05be1fc816e87ab01842d5855314050f260588118838b12f424c81c4878721bc18185ad20a10ebe83c855a8753204c41443a7851e1bfc266830a872f204c00f43958ce219d4110438f8e4a08443814387884204da0b0c1610ca90e1633f867b04410e0e45c81e286fb0c0483c435f90de0a3c788835e86c321bc338867506bf0a3c11082fb10010b9e1bd82e686b717c42f680dd03b50c2e4e8822081b3132c26680d885e30a3c40142e781be2f62089c11310510b3630f8f5682270bc41d382e7059a28743ac8e9906b635bc414886b02261c845c9828f0ffe40b437f85730441044e41488130022044a179c415082e0882178c31920310b9e1d3876115a20d9417342cd859a0e9c1b482e7a03220a2166c76114c90b2639185a30ffd0abe3018287899a17b205ec89d017a077c372428398561e84771427f9fc60d32138c7a1176109be2b681511c79098639283031ee2200c4379048849706c44378262848716b44378109051e30f211dc2111afa0dd47f1423986f2098211ac1af201d08ce3318be8845f12145a0422b83620ddc2364205976a35d20f7c56f0572353a0f6c3f91ae5079e3ca83f71081079656081e390262ad20e8c37b0c2609ba0dbc8ef040506d672086df0dba075c1ca41b382ea05ec89a41699f860576749859a824b0634867403f807e049405040e986b203a20acc65b1749054e00e81b2826f04c4164412b82563af2092c1251d7904c60988ebc81cb039475e40ad815a3af2058c0b11d7903ae09b8ebc8113022475e4019803203aa0a7c04d165904e61d78128826727ec7de8ebc822b42bc08a412984421ee461e41078aae11a4233815d054e0192077c0c11f6d03a609c8f5081270d7c186809281c30c340ee8e3681773094192409383ba01ee73a83c91ba901b600880e1004209fc07682208087158c3724041851e1c0a01ec8c903da018c6eb4023954a079455040219026001a00dc5fb0a8d001e008800f0046001c3c1806d0035001e008800303760084003809280371ca40198003187a1c0437f820b097e3af400d866f1091008e0088729007a01b460a8003000e0044394800f0042010c110807b0046000c62483d3023e010203dc729071e1884617866b02d20f4c31882b522a61ac408b4043801e0e3c0088729000601cc0218621175e069c33788150816079c0c281e28087000c008800f01c200f40108729000e205457980430cae01ec513404380e6000c37f84cf090e010408f86330c7a1132020caf3029e02ec0db89df1826010a01ec021001e004400180070f0600f414780410125038630a80dd1e45024e57980e300f706dc4ef4041871e036c5ec403d802206ec010800f00221ca40018007004630bc5798003029e287480c80e313be236c2098515023e18ec35286388047000c00380228043003c00887290006001c46880210c2a2bcc80c8f2f03762874019803d0cae17b42f7804109961f8a01eca3913be2ad45ed8fc280670c2c606402180221ca400788d10006008464d800f0042004439488d10022000c00381bb00472bbc0118ab48043004439488d1071e000c003886b0606349447286310c6a274462f8cb90442061c131400f80221ca40018815001e00841c5886b06062744019803d03d2239469286350c622da462f846d030e088201ecf2f15ee1892019c01113a206ec181886b07163cbc394860d0c223124692804b0442021c122867f0dfa463c31a4021801e004401e8093004227f4861867f051d0086008803d0376003c394802105f200cc010804b00f6090c00782f90006001c17f828301260742010c04b01262054008803d0376003c394825904aa008400e812903de19fc0018007104a1f8c2f74021802207b4464806301c218343348bf900420e0a070c3570006001c0a78d5515e6449c6eb8a9f17b620ac5e94093802200f40dd800f0e52082c107803280f7004401e81bb001e1ca417c807b04ae082c019c0110006001c0198c4921ca3af41108bcd0dfe290c15a87831e3901ee0018007002206ec0a7823320ce1e0c579822b224d00f640a80110e52000c003803d009601ec1be8211112231dc1cb82a303d901ee6aa8ac713fe292c5148af315ca298c5458153153d00f640a802b001e00443948003000e00f430e88690b5a20b40dd807b0f060a3c071866f13be1adc5ed863d241501ee3808239100d00f65848ab48057000c579400f801e287440a8003000e2b1c5798ab5049e0fc41c240218612346a007c00f0032205400887290006001c1c5802b004201ec01e809304b6135402582210cfe27f2049c38b003220540088729212a07b402f80bf205e17f40da846480430e2c394886d03d2012c0dd802104b500f600780110e5219ec26689fd06124344020402b85ee00ac436800f102a) (ReplayFast.packedGroup 6 0xac0f481710376003c40990191c061ca401186ff0f0600f2011c72901ae0e2c416802b183e07a40b881bb001e204c80c8e0309fa04b43c18ae7003e078c011802513bd04b640980d700da1ca41c588150e02082c127825b05fa03fc3c0854b01c7038c3ab40ff8e521c0440980d70ea2038e1918e3c80db00ac06b838b0e521e94728886b1c220c0c27c88068057035c40a872900561e944358e1106062bdc0438573100d00ae39480d7005623440b881bb001e204c80c8e0300da078c012891f14c62b9454f8b7508ad01b606b8813064500ae00781bb102640640b88e030e5201b43c186ff0056195c41e8af5161a1da400f81e32322047c5e383d3099d00ae0b88e030376035c409802b153e2864071402b9026035c80c89df0056038e19181e280db204c80c803d95ce007c019c1e3004600ac4ef4023968a008c41f400f9026003c0368ae6801f1ca401980d7102620540b880ed0096038c26584cd044200f4716867f05320aa400787830e02082c730863b0c6a02842928160801f03fc409800f02590aa640a80d70e5200cc025803d01c613340768221037638b433f829901fe132c5d4904d0c6a082c31e90670f0604b214cc1a9053100f657b803c853318344369088825b204c3b4812c84df117412c825b04164252071c729102606ec0768b8d0dfe1ee41108ae7179a19fc5d48bc72099035e0dd81710e52035c38081f11026380c56388132032038c48f8cbd153d038e40990190056078c1cb8ae681af204c80c8e030f061e9457780d713be2f6c071801f0056078a071cb431595035e06b801f01c5093e01788c90ea1072e437846b100e06a40e542458b4a266435b41cb8b4a08820e0c64f05c505ce1818172836701341c481b105363ddc0c6818b075e0bf4037417387123e62095c12b00c9054e1a6815306a9052e0f8856c824b132c38485ed024a17c2091c709219e0d42072c5dd05d100f61c5886b06061cbc122881504b6072c01e40d58056093c0028b24818b122c2e840278c2e3d5a002cbdb0056009c7e183bf106a0014498830f15aa0fc42cd9157038205040624027804a00144988bdb077e20d406a80270b3607045ed8fc3000a0c3c062c6d5018a24d2013c005004e2f6c7e183bf106a150414c8243004a0354444892d117a00ac079843917f60c3c1ff802d0daa0db4193898312690356015836b164224c45fd83bf061e0c641cc813b0c8205041de8b0f07420d5c43781b107d20e42062c00517b63f0c14c83bf106a150412180270efa240c44488d512620c3c64891c1012e048c0338173069d00961b5802b16422f6c01580251f860efc41a85410c7a001414c8759004e074c127824312620c3c5338b05161e03546ed877d1206031453f86d5060624d40a58aad06ea094c104882903ae324421791c1011203920a5c005004e2f6c7e183bf106a150414c824311122354015893106320e646bd8097024638740d9826e818b0c6411288b8804b00940ee8004804b00ac53382a902960c641cc8a7f004a2ab41ae80c4804b21bc1ba8024818b0efc187802b000a052c1548bfb14ce24743b28af112622ab46bd83ff0b36070408f8a7f0606074c18c8399160a0dfc46988ff0246059c03381b3018a08840e38cc913c2211c1dd8783162e364c10787d486ff28dc01388810d8e24d45e285b90cd22bf2154c00500560aa20a5c0050056052c154cb0501ab03546d7414b8b4a21bc5ed8fc30eb21ffc3d483a8801306c400483b0804b0c0c179846d055206a41e1822100960e02004c5a5130a201c4cc8b371e4d00165fd830f077e0cac5ed883502963f0c2a0875906fe00946a1824f0056090c49883a90e7e001404883fd01560d741b38369146e2c945568ad514fe08b4149877d162e240c07283a11e5647046e2800903861e8444e880b122622d47e284b513c2331437a40e59112235431e811f1226048c582868f02ce10bc31a8e651c6603c411080e51d5d0ff65ed83bf106a3f0c2a08243117a08b4444400597f60c3c1df832b17b620d40a58fc30a8200940158243126a00140528a371d463bc2002c30f17b63f0c1d4873f17f60efc1958bdb077e20d40a58fc30a8200941218931061e08b4444877d117a240c002437f86d600ac590436b97b6034a1a7c1c70b350aa6233910d01390a7e51b8a0f1671093e0018b050057204c573802b1026093a137c35d15be2862127c24f15ce00445ed83bf07323f0c3ac80d319f62bbc3d2886b0e4209bc3a8429d94c60a741b48a74849f093c563429d96a62e6a127c93117b62d041f887590b36097412783a907fa0fb2127cbdb10262d0c57742439496204c529421b8e4a3dc20afc4771b6d054e1bd8f2881ab1c9406a410f8b6a48241a741098552057c03240fb83520a72063c7270c3a031c2d68a6d053e013c12184bf0a26472c8bc40f58842107c11040c78e5a21a42d68109018e018c2aa80f4818f042440980c70c3a1cb4434882d02a603ec087836b0435054e08488130c3a1cb4434882d018e0dfc8e5815307a9042640980c70c3a1cb4434882d0b5a3ec46a6810f0d821afc2bf824f07da042486682210f4a19bc329805f1c6a03d21f6c81307ab0044573424f80c6155c07a40c78b5a21a4396861d009e086c289848307aa204c25140c3818e030c59c407982e2380c409824e8057))))) (q (q (q (ReplayFast.packedGroup 6 0x13f60018ec286e3000c1b84121800604820f5c00303d5090e001824289f7000c745424d8006093227cc003124d00de001803681f3000c07c410b8006042a27bc0031bfd13d60018a6e89df000c8c644e7800645a2270c00322691356001914e89a7000c8aa44cf80063f4a263c0031c9100b6001802c8063000c01844c3800631ea25dc00310e512be0018ad48877000c58e442780062ab21f6c00316410f560018870879b000c43a439780062b821c1c00315f90de60018af0862b000c533430980061cf214ec0030e75092612a8389009509067578415049108e61ec826b04ed07ce1e6819d19c5011e0238e6283d31cc412041e38e62013430f8f7482e30dec398804d0305056e0018a8c8257000c8538b1c818f04ac3a8409b8c1e17ba00fc0031031001e13d841f0135000e40a8397102605c4001815b2331000e6e08813000e204c1bc83ed0e42000c468839703c62a2c43580c709b229d400f842715da37a414e871d176e3e3200fc00307da1c841bc886b1026031c26c83970c1a0c243348bf9105a0c5400f87e28007000c40980070705031e4098ad90922204c06383d5102a0de439381e915d207cc5728e03072e078c54588b901aa08444ef8c3518e107a61bc861d0471031e40981f306f20e5c21d83d5095e07a40638815233112be4098ae51c060e5c0f18ae9188e277c06a901883e707cc1ea437986f212ba25cc0d5119d0e0e1cb8382896b197c68f44af872e078c0b88e0310262b1c1f889ff14ea2054545830f06ca37a403d44ab93c20f8465144a5858e0992251c4911bed125e3268dc08923000c6e040eb81d637021f3c16307cd12367399212890f13842f143f9832e0fe421f42b381560caa047c2931d56087c3a782b30852200439190488117023c045400b801622c2242c5390929120e0eb82ae88f30c4c157446387d235f2230c4090d411176108837307030bcc6be4041899a010213ac2771e1e0e02087c377021d04ae3a7802584f609d401282210a3e3b2409542f5881e0bd222cc76f0815068e3b981268027004c0d1414f96d23222081c61b013e040c0d2814e88ab1b7c229c31f1065114618183b0889f3b7c14c43179f660c5c19f444d9f66080a225c48b12d5112648382ea86970d2c7f144478f4a200a220c6c3183a0b0c100443d856a0cf424786dc8877204c54f443587da2c5a219c30d122d10c6034890c885f0e244a5442d86062c02215c4650fee11a21bcc81302b7001c57340e987ea03a200fc7a50e420de42b6815b0ea2223c0d78779003e41bc21388250cd24182045c08b068110a63a8903b1009046e0d380db02350c263388308884f1e942b68e1102a238f480b8b8880230c341fa88e0800f001c008413182620eb20fac2091635003e3ca81f5191d001e0078006884b222c13b859887e7063c60143c9a0f21742167c1a10d41056e167815a858f23f415441b7858e06da1cbc3971c590b2e19c8c1c823302c46fd8118813f02dc04f41db9a4e131433f81da813f0e2404f425986f647ac1a84223844636cc1f941858986168c288417d82fa061408d4103809a0dec1518221041a096417b82cb02063a720a7c0db029d0a8e026837b084a01947ed849904ae08248f583c884af095c1518258884b12742ce85128307367c00b80f10306046a07dd15f0b4a16ac07d822088471e4c1544035806a226c14c441da0e6210220dc7a3108110662028e6884030a64476820083ef39146938ba70e461ebc0fb401d80e601c4268801d0445104e320869c85cb02dc0b2407980f20b920a6c14d05c50b961728b1c83d707ac8fe437194fe0dc4556435984d60a6201cc35906fe332401c440b84ee045a14fd0a908cd090e121829e8813090c5f3433b848614ea061c33b0486030a05ec2430179100619d82430cb10f8619d824307c106d6121833b036907be121833b03dd0ff619d82430811024e121833b012503a619d824301d101ee121833b00f505261218148815f0cec12180ae847f0cec121823e80d70cec121806a82db090c0b643d3848639c21ddc33b19290e861218b5a8723090c19d8c3280730cec121803884f3090c19d82788717090c4a4407d867601f21c0c243067647221bfc243067639d21b5c33b04863b421a7c2430676425a03fc33b00fd00ee121803a867b0cec72042df86760b7a191c33b0486396218cc24306763712171c24312250b5619d82431189068619d81a0859b0cec52a40d18676090c06842c78676221a005c33b00150ad619d887c855f0cec44042a98676090c59a42998676090c4564277848610ea0ddc33b048622120b0c33b0486228a034c33b048601a209cc243111104b6121877c80bb090c02e412984862282093c24316b9045e121889c81ff090c19d876681db331c30340e38e62142206bc72b027102fe0d280dd022d01b6163827680bf06c4166403d91d61afa019c671055d00ae39584c50c260d6a012c27d04ea04c4093852300c9008e3988f70801f05c407687292032205440981bb01ae003c01581e9025201b4011881d004a1e0c37f8701097e082c019803d017e017c096806301fe0b54071412d8a5e277202fc01f1cc2028484682b50c6a149432a403d81ae00ac0b89019102606ec007806d004a1e0c030805f0f0203fa019c1a5208a0cf2012c1e91c060c8c019402381ae) (q (ReplayFast.packedGroup 6 0xdc411284fd087201d440586c3086a05d423e8595056210646d58287136a328403887e10f26274c13b8d35120e0594372428797ee0a1a158c9e113be34d4143cbdb08a61b920bac73f006a17dc02184911bee02641f6904f084e0dc427e8357036208542b1817521d6142c35c42158ce20a1a08ac1b10e7e04541f64075806a17dc02184911bee026427c8397084e413c18683ed0eb20dc411284fd06ae1b744ca899b17ee2ed44ea89b5083201c423e81b109ce235c1bc80330ac601d2038c3ed209e2f0c21c85950fc208b482f8ddb074100d6038880b008612446fb809909f20e5c1f6904f0eb2109c1b884fd06ae1dec273834713be00d40d8860f06f200cc2b1807509161414092c0330c1e06c419786b90ba2088432b82f7041e210c09283e9042a02c203ac80b0dba3e2c4cd863d13aa0cbc0698833044207941da82f705ea1192038c043092237dc04c84f9072e413c213837109fa0d5c1638035806a18241bc403587da11f42ca904f01e608943bd84e707aa01c403a822105fa0ac410787bb03261c24253803501aa0794243c2f51fed00d64ac898b13be13c47368dab006901d603a84cd070a17b217ed04f0eb2088417b856913be15aa038c07101ba1292163c3ed0362183c3bd873f09ce0de408ac0330ac605d48758781065e152c2aa82210a7e174408a80b082eb1d64144806305fa0ab4232855905ea079406a83bf01a646440b489df1476274c20c8bef02ea2544163826688ab03340658242808713f42488df708720dc41128427209e02640218382868b162c3c98cf1046505960ef80e4808713e41cb830d07da2f0c3ac822702ca2ed45a889771aea08cc20c827705320aa448388ed00860c7c0eb81df1066080c07289d313aa364468487e1068a20442dc85bb04850d16405833d01960d1441e84870bbd010e1f6823304ee241c15484f9072e2f0c3ac845500861b941e783d117ee039409389b50b221f8222ac277130213e41cb83ed01e61d6424583790926123c2a88057045a11540d0864313ae16542fc865b21b5154613b8bc3022e0f4441989d31a6a245436f832b0d922f0c13b8243014e045a22ac7591062275c4c889d3122a0fb414483cf21d61e04195854b0146140c2e886570c32333c23e4165932a27344d9822d106220cc18f83d10dca124c0a681271a5a327c484879505d10266248837109fa0d5c04c816509cd02666fb842706e2026427e424f83ae0ee204cc47d009a1364827830d07da2f0c3ac83570ef6139c395802b070607ac04c83790c3611fc4ef883f188e304c3c181e507d23654127825b05fa1e042a8845488ff2fdc5ed8935045a20cc82f8ddb0b72017418f894d06431254371409983d60e0c113847d09b20c345e1835710161b1c364847f17b608b4418883320be376c1bc81290c7a0c8430d82af0306147c065811f013111fe405897913be08cc6d58c131efa0a6419b895308fe178a22ac5550a250d1e5fb8bdb08a90596015804d0362187c14d8f7721ce06340b28b371f2a43aa0b2c72b0d761ae413785a71f2a1e02056c12f068e059405684150a4115ae237846d166e0ab41f482f510860f9432b81550a3d15a65ed80d5106607941da840f08c9097e82780d504be07922b1c551060d0b3e17e82ad160101de347838309a601dc167455d891a140a2acc3e907fe119485481e485cb1a3c0f588431476277c1da83bf17b607944188379025e18f41724557891a154e28685028a9b3de419542958cc2197c41e87df052a17742a4c43101c910060ba84008a8f12343a742d782e61cc418182d7002a1ebc00642f18e620c0c03a85a305e200522a2c43b07da07ac6ef453d8b6a14f22a0c0eb0a3d14fe26584888a13141c28480648a7b3cc4110453b83520a3a29cc1350a1e147a298c5a50a1a1af2297c40504ed0d761ae83148a5b17b42fa860f01820c541ae834085c3195c28f424986060924170452b870a147a252c3850bdd0af615e84a48a4f03ac29045258a2a140a1e3c4af209e2f0c4208bef0a4a1e0c3cf8197022e148c1e3452587b20dac420425f826a0eb20fdc6c504be075c0fd88a688170da418a419da09e109c27e8fa081db10ec21a800301da38ea0cbc19d032e102a291d04f09de131c7928c18874b1b2c775910884ff085c13f40418e4a084402042ef8a0a140a072c0e505dd0006188800083e719040f9434b881a0e92063cfbf018d0d261a4834a8a4318e46e0451f8c6a370228ec5271b81145e3258dc0825f04bc6e04135826a3702288c67f1b81143e3378dc08a1b19ac6e0450b8cd23702284c6491b81141e3238dc08a0b19146e0448d8a56370222dc67b1b8110562968dc087eb14946e041498e36123201cc3f5007100060008148801f101400741b38c3606ca137c45b04dd06d67aa81b4874b0ddc1d24279a0be09e20edc1db0d150a8e30d82a2801321bc00440c39786030a152c86705490036395800c87df105481c410f85e6043a04fc61b013d0616391818484771cac11d42c980e20fba13ec7af0591041e59b81068427185c10941998e620662012c27d00490fce1478f2484af0134395825686a3424c1f983508a0718c46e045018c6637021c2c3851b810e8e31d8dc084af08441d182571e06360227fce5b072a08341a8c0df06f60d42002ca19000a277a001c0031ced) (ReplayFast.packedGroup 6 0x1022033c3d508fa0e5c1f680f30872044408a89df13c627945ed8d091b5226441f6839708fa2f0c079822509f2019a08ac4191b5620fc3c981a08223064c07984390bee1a5c6ef843b022210d408a8835049a27343ca8793176a36ac0d04115876a0efc234846f03ca0bd42668373047a0d6a088c78d049a20fc1da89e308de342416e8d4082030fb41cb8bc301e6089427c865b022217e42ca81010d42262c4c48bdb176a1ff41028da9083201a4154890d024e03943b7863f134104467428ce11bb5040632d85f9020227344c489b31b52019e45f81270812242403382e90ed2327a080cbb50ffa081420c81a0813b1ee42a340738e4a0e9a006c00d00e60bc2042c335108101c63a7821f07ea0192031cf77031a062c1098065036609bc7ca4035826a0604063402189220de427e8371008600d46fb8063209e0d5c18180990eb2109c0108777111e06ac05b855900e228ec1da83bf03ca125c05640718cae125c0428502804313f41b88043006a01c46fb806308fa00841ab830301320e5c8278bc30eb203cc2138439087613ec022809d132a26744cd8d35176a26444ea83e1107e08b4418905f1bb61a4442080d9880a101c16a409d94421b8c385870f03a610d4129835b0416083c26590c7016202fa022c47d072e0c345e18357070607ac26980ed09561c9469a8d2917fa204437184a90b760112031c07108fa008427e8371008600d41ab830301320e5c213904f061a2f0c3ac806310ca1fc46fb83790c120e0c0f5809d087613ec25588111a6a34a42dc85bb0dc601160e9831f03ae096c51d82b5008a101420384ed055102763ac83570eee223c0d5855905c9018e27e8371008600d41818759084e0d5c03184910eee223c6fb81ab085e05542ac83b5166e0b8451d4063804213f41b88043006a0d5c181843b01b2098c04e84670222018c1da8fa70e161c9488f40d989f610ec038847d0042010c8278bc30eb2109c1f483790c120e0c0f584911bee12ac51d8d35063e1b8a03ac53105e901c6021835709fa0dc401a83030132092c1d8886f059e0de459b81b110de18640e083af0d8201943bf90a9031e1f9c05b8491086e1744168847480430d5c1b88043006a13f4181848b06f201c443781b10762186416781c1166e0084032407189220d5c27e8371008600d4213904f060602641bc807508fa0e5c249848b17861d6407984391bee04543f881250c1204a40ac8101111e10ec27d80d903360d1c03889df09b6357c6d586a10c82102206cc6090e1e10d44e8838501b105661ab8371008600d427e830301320de40928609022a1fc41cb865701b210d43878159094e3e94038888f092e140a0acc6090bd903661ad80d90bdd04a61ab8371008600d427e830301320de409286091bee109c827847d072e124c2458bc30eb2262c4c48bdb13562ed411688311bb636ac02e863d12ce174405b888f087613ec07f883f0a6a1d0a092cdf706ae13f41b88043006a109c8278303013201d423e839709262f0c1c181eb024a26344c5898917fa2f6c5da8205045a376c609826b024e0cdc15484ad0bc104960f583831bee0d5c27e8371008600d4213904f061a0c0c04c807508fa0e5c247849317861d6409281930356104c350888f09ca10ec27d84ab0336204469a81290b76120c36f412589fa010c01a8371209e0d5c1818099072e11f403a8427061a37dc0f5812502ca0e0c247849317861d64079843908560fa451d8c1302b20f3c1e889e105ca03340658129022e223c20482af087639b40fd827682cb0e0c3ac835709be136c350819308560fa460982e513be223c27d8346824b07ac1c181151bee0d5c27e8371008600d4213904f0606026403a847d072e124c5e1875901e610e41da845f106628ec2ac89d3139a275c19b8405080e1ddc69a8bfd176a26442f0843b09be357c3b1864105a904566fb835709fa0dc40218035084e0c0c04c807508fa0e5c3ac8115076a20cc4e989cd13ae2ff45da8991024a0e0c0f58c1307d20cdc13185e1032638aa092c371008600d4213904f061a0de43ac83b51066274c48a82ad166e122c30485d1014602dc195888f00ca0f940e986d90a9601c425385ed18a612241c282c91bf504561ab84fd06e2010c01a904f0606026403a83970eb211bc233842f032606941f4888f087613ec08a8125086a3c5c387834713bd04963928c490bf9045623e838303d603b46098725051e279440389911bb901d6021803509160d5c1b884fd060602641bc85f700ea223c080c0b7092e174204cc04d0e623e9c155825a80eb17dc1cb837909a613a426e849100e3010c01a84fb0876413c3ac837109fa0d5c6fb83471346277c65284350e4a0d6c62489d10996036411085ef017e195c058883f04162f2a021c42706ba413a01ac77b09fa0dc404c8491006a17dc0218df709f20e5c8278759084e0d5c03a848b06f2138c273811508fa0f540388bdb01aa20c441981e50c7a0ed42e88add070a17b42f784cd0202037417e40718bee413c18683ed0eb2089421c89b513be32843f084191b561e4c038827713a6241c48a80e505120f3c0ef90eb0a9904562fb85d309f20fb40798759044a10e41ab868f022a0854300880b0ac625fc1a3890f136a277c3f0812501ca0a248754075892237dc04c84f9072e0fb48278759084e))) (q (ReplayFast.packedGroup 6 0x1cc00481eb08fa37dc1c1904f1786008402180f3084e10e41b884b100c21c2c06e8075131a274c4f08145045a0364609407597fa331416585e080e7002400e81eb092237dc0158427209e0c34010804306e213f4039880b001a0b5c0b984351b6637ac3a8843a80e700ac010837109fa13ec36184c300df10d4130874e803b00742828378803b13f4015835706e2010c22881b10922092c827801d2152079406a89a312f225648c2802107860e5c437868f1bee00241c187d101e6109c112806f0436415c21a870b09623074361860705860ce413880030202127c03985f70d760de428785d1174602c2039c2750cca1782037c4fd00560d5c1b8804308a206c4248824b209e007485481e501aa277c8c283e91bee1e0c16c88470442195c0c3851e80470ce437a401d90de141c03a910c80131244011837109fa00ac1818427209e0c34010804306ae01cc004806f08a2092c1f4801d22be16ac2d290a903ca035448f81010a161344296401d8c1e092c228830303021ea41f18675082202fc2f99055221a042400e87eb04a501be1ab84fd06e2010c010802b004601cc00484351bee0e5c8278bc3084e11f403780610e161b0c25a80dd014e03e408a8dab0552049c116877503be34da08ac0210202413c02189df01aa07947df8dfb01d602840588378820310543a740f9880a1e8c0ff841c814f376c4e68bb5014e101420d40a79bb627345da8dab061a1b0c4e98811122a34d432083d1027612d42e982a902c203e478a832b014e16f207cc8fd0e7e071c03881e507fe057206ed05f1662326204ec1fd0391018618180611005026e208884c80df1e0c0c087a900ae069406e81e505ea14440a340618606413c824809b00c2167c03781e500ae1e0c6a4406f86060bd46a481810fda01ba04dd0491bae1fb43a7400986061c9400480859c220b4c6e6844680e700ac021837109fa021404d8073013a0a3c3d880dd08220e140a3409d89fa0dc4015808501361c941e5838d05ea0c2c688813680e70694039409b86ae13f41b88043004200ac0428009075237dc011842703ca0ffc3928303209e015c1df919114761e0c08f86571006098437f85010a9e3732004c7250606092c82b8009051e0f8c33a809a810b37dc0018435075210ec0118397209e109c365870f068e268c4ef80852299008e1b884fd00560c0c82780210086109c006873105ae05cc01180151d1236cc10390ed10ca37dc84a87510006015c1d581e480af0354823402b8946015c26c8427209e0c345e1804306e213f41ab883b013a0ea403c84e709f600ac1c1837900c611f465180ad88fe277a031c61b013e00ac395804d0362018c14d409d813a195c41d805700860dc427e84e7005607ac14d910f06f2141428f409d9076015c0218371013a00ac273409d9076010c1b88057009a109c27e8357013a06c430f829b1eee062c0c680f90c7a404c35c85a709ce1cac1378f9500ca097c4ef8a19015a079207cc3ed0ed20fb4213802109fa20c467389cd0f061e345da80f9086902761f6883b00860dc402b804d084e008427e835706f2186c27387690e5608740c1809d1062339c4e68783176a03e60988a1903c9027631e809d0a3e05f411040bd891a0bd202bc49107da109c827802109fa37dc02b878300f21e3421a83ed0ed21d4412e813103ca019e1ff816880af13e402b804309fa019c0d8868f1bee0e5c1f68427209e2f0c1b8822508721da405e8d8f0fb20f3c4da82870926053205ec7690c7a1a3c1cb8bc30b0e162c05e80f907a20cea07cc8331b2227345da8419108203942038430817b36a44e68bb506f220fc30c8b9e80af019c6fb839707da109c827830d1786010c1b8822509fa10e4080858b0b2203e43b48831188a274c4ea8405080e34d448a8d0900d209dc3ed890d05d2015c14483cf052202f4195848b06f2028c30c83c882030fb427c87691b45019e6fb83ed084e413c010804309fa10e41b8835708fa04041c18067022a198432f813d02aa0aa420c89e31a120fb41cb859509f222a20aac4fd0042413c6fb847d06e2109c021843902020e0c1ab8067022a04f41f683970b2a2f0c0aa86410c7e049c1e7877109f2363a0aac4fd0042413c6fb847d06e2109c021843902020e0c1ab8067022a04f41f683970b2a2f0c11284f91b461dbc3b8812707a2376c27989d5139a34245da8294828f04d40c841319d563efc3a7848d082a0fd417a8221215204c209ec6610cae0fb43c18079107a04a43a78751091a0fd412e813d02ba079406382f5039904f65e1863d0c8218fc28f8127023e031c3b8919103c904561f6839708fa16545e18111022a18f431f813d024e0f3c6d48771139a28ec5da83ff196e20fc0f2843b0f061e3421a8eab018e14aa09ec3ed072e11f42ca812513be278c06a8d0903ca13e4454878300f21e34094843502ce3aac2a3822082531e542114125883236ac211883e822b044434f8c0b131626243ca879317b62ed46d488311b561162088cddb0c8222ba033c38307aa11f411284390326019c02b83d11bb606540a3813d13aa27346848bb5125e35ec0f28111049a210c3c1807907d211a43a783f5215104461f68bb508320e5c32f8069121a03943b484f9193d019e23e83ed178603cc21c80670d2a198432f81a10f2a1014622876f0ee2) (q (ReplayFast.packedGroup 6 0x4b4093890303b2195c32f86610a060aa428a83df170e0b0466a89ac83b336ec68989df0576486a0e3c6c3061e03541df80571326268c4ef81cf050629640978eb503ae08020e2cdf708fa1cfc09f8133830a00d417a845b026504fe361904f1786079418780d5077e268c4ef8283025e3ad414c8069055222ec48181b9038a20cc01b81cf13a627340e38811125e3cac09f8982838b0efc18787750346376c32089cd03f202ec497813f094106e682781e5077e2f0c0b981a3106600dc0e789d3014a077c69a81b483471dd40d14173877e0c3c32080a903f103ee43780fa817b00d40c280bd0a410436282886f0c06043428586bb0d6e156c7b281af0b4a16dc26888f50ba100563028303009a0e240b98103038a00520d4c115006a46220c8c3e9030b00d40e681158a2e1ddc08a4133891a0e8a08cc375081a369c25e8132802b0054103811881f7457c07d85ab129d05fe3ba8833052e1b7a09ec86f085a01cc85440e3803e185c2d682470786093407185d10b0238d447a84d6821b180c0b240ef90de06043ff88010b4a095a073c6571ec9035e2dc85bb0a0a0ad47b2832317ad017e918805f00de41e41798779060215d2063c1f1049100f630b87230b5a06141319079055a0a9c403828f035200f2059cba701de390a043c01f0a0a021a058c7bb081e3fda055c2f516990156108805506e60c1409e40a19d061c2204ac1f1012a3eda043c53901ad01c63ff90490e9d0106392821100aa0a3c02080870441005e08f87a504fa01c40638fbf092e147c05980170141015609a80e70a2210840bf8190809f141429c83f2807f14142d682db009e00fc28280ab009d00fe3d2856d205a01542e78217187a00fc44740ab815604d4075828f037101563d280550ea1013e39186170b5a0b6c0ec85d1009e043413f80b084eb0ffc6da8bef062e113a138c1d7057909be0eb86d3043b0c741dd8934813f17b42f786b70ab61aec26585ab035e127c14685d080c7007c1c4809f05360134031821d01b60a8c11040858eb202141d442618e4a1d641d487a520ad00a639286170b5a0b6c1db82610051031614481df078a41e450380a3018a1b8a131c86f0e4606142d68e7920f1076639185ad03b109865d3904d051d097e013853b048d05462d281af02a1096e05885d080ab16b4391805482631d6409883a8830b1c8c30b805f22f2013c14781851b26095e17d822084a7079c0b7814e840b0f3c0ef8a3e829f0aa4094888b115102660a790d8801b08ec04c800c80970814025821107e6105c1cd41318f4a04c2128c327184220da126c099078508f6437840d0786091c181837518e2041c0fe82451edd026618183890131088e1e781df039d04be3d1904a806b04bc4478034843f142c30585ad244a1ae428f886f245d024e2138df7178613dc04984ae842b142c2f741fb842630620a8c3d703f5051e43787a50e4616b46c982c502a20bec0328509035e0cc42988146842721bc181837503fa0fca102c3030e4a31e20ffc7110e3a10d40fb839683fb06a420b846c83f70bd423541d98c2e144a0e4c2f30a790706395810283670e140a2c55d028906ae39581da834b16ec15a41a1867a1b720cac121017213e20c9ccb707d6195c29240ef83e203ba0c7c1d70649063601f80f082bb197c3308069032e24340ae418b89ee21020c3c7250851060e30584c502c905f681686ff187a12fc1c34175895e0d9c263831509fe30620b2c50b0bd905762218faf087d0566257836709de131c18a80cd183100a62628029072a2cfa0aac3630441051e2878220828b088409a851e827b088413d841f1b1502b665b86670f0e3e6c0bd80ac82770c4423c408785f2021a09bceeb036d010e2948042823f1054021411587ea00d429040d989f20e5c1f6843b08fa07ac68540cd86f6095a056c2bd171d02ae2908e130a3d029e28e8552813736045ec872b069101d600186070869014602885d080e706c430c81c080df017c1be822a80c3022c05540458e7e0fb46fb80791f96352c4f081e51a6a2044682830d18323ce4213404389320a02015c40d042e0d341aa83770031008e3a387450f3a1462010c25104a61cc4025401d8f060fb403c878d026210d2004c4fd06e2109c02180211786413c186802b060600241c184911bee007423e8073004617e4269800d0e6205cc00a8435040e088c21d83a9015a38ea011c009003a07ac23e84911bee0dc427e802b0606413c0108043084e0d5c011804d001a1cc416b8173002a200c10385870b5201141118002808b20fc02b89e503ca264485486a103260762011c073001200740f584911bee0e0c0158427072e01143c180610f4a008c21a4061808a1e0c004801d03d612446fb837109fa00ac181904f0086109c1d48061086a0a3c41f89df17b6015c41981e5076a026a030c4911bee01143c1839700e6002400e81eb0706008c2134045872e01cc004801d03d612446fb83830056008402180f3084e0dc427e80610876011421a8003004712c47cf8bfd198a008c2f0404587520c0c82784390e4a200c2c38383061a11f45e184ab102216ec0f5839717fa12a469a8045092601bc2f084ad09be1b7c1a381d713be0abc6d5835880df0cdc0668c13147627941e783d113221182030c02b00420dc427e806f003a124427e802b072e) (ReplayFast.packedGroup 6 0x2141f684e70122000421d84fb00f202fc7e5400187da1da41ea838303d610e46fb847d1786003c4e989d5139a275c69a891519922ff41028d09176a2644421826b107e08cc62a83e90f060094213830d024a35d400081dd016a1b7c19483d110160cf416680a50112047c03b4001846635d414c88ed04ee241c18682270ed2039422687e10686164c16680c901961904000833d055e16e4523402587da3ce460c8d8b016a01b41da846708d643641bb8b68801f0fb4113876908722f0c116905f1bb620cc4188117024e01741da863d11d2253405989e113be278c69a8cc917fa34240128427061a026c0ee8e15001e1b7c6c3815f10161b241a285f908aa177a04dc90901361f6c5b282e881371e54094844d080e0cfa012c40d21b236e41d58135004a03ac13d83050136140a059c3ed0ed220c431e8833076a08b45e1905f1bb6049c1cc8439024a210c135883f0466315421383e907fa1e0c86c81671fee03ac0a2809b844227cc690409187da0e0c0f58df708fa413c0f284d501aa00144bc89df084e3ad4735883f046608441ba82a905321e0c384809b0372230c25384d30abd0216005838303d637dc23e904f1786007c04880b103ca04c404e843b09f6008c4e989cd1a6a2ed47c6921304d620fc0eb8c190f3a435c213830d1aea237c15485b90349008e827801f070604c404e843b033613ec5e18c9120be376c08b802313c2277c69a8f8d03ae0872011d05f209e007c098809d0876066c5e18ddb022e257c64883b509f6210c41f808507d203fc213816721ae43640158c19075603ac909825d08e226544d48022816337dc82780051172435c2134091a09e2f0c21a80370732024404e843b000638ec4ef8bdb03b1027604e88310c7a02f2048c3a9012202764e68bb5012b064442140918ee61dd43b083a907321b0c5e18ddb022e23ec0d48427061a03e4134809113c2277c40883bb03ae0272048cfc51aea09da01bd04f03ca04fc3b08797038d002e00f800b09ce00dc38581db09f100de00583ed0ed20f542738df708fa413c5e1801f006e079404a8c1903ba073c1da83cf07a2024421d84fb00f234146598bf7016226d42138dab05bd02466fb83ed0ed230640ee81cf07a20f3c1da847d006e07941ea8bc30122274c4ea89cd1a6a33246848bb51c2a02c421384191b560b7c0a78783024e02cc24983968163103477e90d907562da4036846a812302c4048409588fa139c01b81e507da1da46fb8bc31e72109c04a843b09f601e40cd80bf1b5632dc32b865f1a4e04641cb859501ba363c1e88116817f066c3b489e113be278c6598d351a122884650838a812b3ce4213830d044a1da421c8df708fa06ac1cb80470122274c4ea89cd199208146848bb502f2328464f84190f261522048c8310c7a06ca023c20f0f76103c13d8eb0806f0fb43b48df701a603544f689d3123e26d44ef8c191a6a00dc22e80b900f232841cb40379bee089c3b484271d6a39ac13a400b803e011c005801583fe3062005c01f008e002c21a847d1bee1c2c00a803703ca04cc27d843b209e435c21381f7072e0c345e1809113a627344eb8d35122a33244088bb502f2025405f80c7079e3ab205fc3d10c82247412880bb062a028c0e983890c12092405f835b041e082c86340c7818e045c32f8118812b18fc249858f0dc6150c0e981d70902025208cc36b04ee101442040c7908620fc1f4878306d60f2c688811701d614cc0e64091861a174c5e1822d20be34fc6ed863d022e08c404289e113be34d448a88110dc60ca4048815f116902166d580ff107e210432f852e806f413c00f80d5123e3f0c4e989151736272c0e98c1921ae109c6da81f7018d00561d48ea703fe021460c400b8e1637dc23e904f0dce1b0c3878711072e30643028015006e0ea421d800300160e6408c89d313aa273469a89af176a2c7c5c38fc51b763c5c2d786610dc6077c138411987320e5c2e98bc3045a417c6ed812d00ba049c4818955023227844ef8cc513562c7c5c382bb17e2159423d84b682333f146dd8f170cc204641548405084d00de18a904f02e604cc005c3150e223064181870f072e1b0c8278bc303ca00dc1878fc3014a274c48a88111736074c0eb824f084e0dd4010820d0ba6002c1c284710499093e06a891f00ae1bac6da424d81ee43c41794173978605cc09981e4838b0dbc1f78d8482e71dcc3ba80d502e6277c0d18fc51d6a0c6420d82a8808f174c6fb847d003e071421a824d075210ec27d824f209e2f0c00f804713a6273469a8cc924263e345108c1903a6075c86b8427061a237c23b80958e4a174c0fb800b012a0922023d04f03362f0c00f905f1a7e376c096805d0c7a24344b382311f1a26544cf8d35176a26a447c81f7072e011c213830d07c2237c41f8b870cbe120428c40478fa210e486b8efd1832011c18a423183a6077460c872503ee0924107820b070a147c2818541026a08c2127d04f1786079401b830f077e3f0c0e789d303ae34d44088a21012211dc005424d803e04cc00f81c5086a37dc82781e501aa247c45c872521ae15b4103c42703e236d2042c3030e4a02120e2cdf708fa413c5e186e70d8607141d4843b0006066c0e381d913a627544e68d35198a26bc5da87c70dbe2e1c58f812f049e20fa0ecc19b0d86417c69f8ddb0c7a)))) (q (q (ReplayFast.packedGroup 6 0x1e426781530e120d541b18bb9075a0e741f38144801f37dc3b481cf03ae2d0c4e98205139a2ed40f3847d13b2224c1fc89d5135e342469a83c11832089c5e185d3006e0794056843b03560e5c6508793053223b422680e900aa109a005c00f00020f3427a8df7209e007c005801513be2f6c06a8c911066079421d8759008a005a00ac01f1bee00041e6800f00161c2c27a84af08fa413c5e183d9002a07ac1c18c370da209ac41f842703ca1e0c0238b4113a627544ec8d35122a2ff44d78893008210ec27d879d06d60aa414c894511fa230c02d8c1903ba1c74371832513f2203c188831302761d1c1458473137a033a02dc70b1829010641f878310860fa462a902d007500562578df708fa0f641e684f5209e174c01b81e5008a2d044e989d9122a332444980150cae197c69383970e3a3064020842709ee06740c5830d01162294068401580ba0052022c75907523a9c022400b8fa213d4257847d209e2f0c21a8711001627844ef89e7122a2f6c449822d20be376c419802b02721b5c48488bd064a0cb47dc83130e81002e21a8711183212bc00581eb186e1b44421883f084e07941f4878300063654003803b822a00d40828bb9075a01940b181450a421054246818c801712bc23e83d9086a3f14388870f0d861c2c27a904f0ba600dc0058b4113a634d401d843b00063c5c5c290a707ee16bc15486e311fa077c0eb82648077413c23e84af0ba600dc0f28c190fa200ec32b8115006a147c24b888f00ca2ee417f83e910021e0c420403ba09e12bc5a089d91126275c4c889d31a6a11f42e9803703ca0e5c30283d9183213d461b884304d608e421383e9120e074418a808d033e3ee402d81df084a1b8c225869e8017174c01b81e517860ea436b800b0cae045401a851f074618f424b848d017601941868bb901ea109a007c001079a13d42578df708fa413c5e1801f001e07ac1c1803b086a01844ef8bdb01aa324441981e508761d6400bc0170089018621a838303d60f342578df708fa328c60986d10f060fa427b81e5008e08bc5a08c19099e274c6c0838f06aa2ff41bd84a7018200c42f040478eb2023c1d4403b8d8600ec4f089df13ce33145ed889324a600ac1fc82a907ee1e8c775907480771b0c3e88fc507b230dc135800b04720a641178b41039e241c4e989d903be075c1758cc51126110422284b30076065c09d85bb0c7e291a007c001079a13d46fb847d209e003c02389df00c1011e5ed80d519220794023843a80c311f400083cd001e174c2578df7209e007c01b81e5008e0ea421d84fb045e2d040cd8c1913b2224c02e86571a4e0e5c02080dd09ee0f1a02ecc37107e0a142134047895e2f0c75380450eb208bc60c8725052615b421381f101d101163d28eab0e9e01c48248186806f0f645e1830f01aa341c1f886d1123e24f42b78e8700d6240404580d0801f13d42578df7209e007c21a80370732003c1d4843b0006056c5a081cf03362e1485389d3139a075c6628bb5025e00761dc8dba801f13d4257904f1786003c4f089df13ce24546648bdb112608b482f8ddb18fe04e431e88bd036600d41b1842709ee06744528060801f1f442578df71f8a0f64007822f1682073c60c89d313b2077c6628893025e09dc48382eb1f7230ec0cf83e909ee424c18a400f8fa212bc6fb8bc30eea1dcc0058657022a00d428f83a30c7a125c2468c7f00ca274c4ec8bb9198a224c1f480f5025e024c0ae400b8ee61dd43ac83d91f8a211441f8239032e0aa43c18117005604444ec858711260f6a000cdf708fa413c5e1801f001607ac1c18001001e0fb4273812109f21da438c801b03ca3ce4213801d087613ec2a28fcb008a12ac31f864113be16e469a8bdb192208b402e8117129a09bc190401d89ce0fb43b481eb1bee011c08f801d13be2f6c4198831076a18f40a28de501e20c142468b910a4d0076421883f18aa0fa43c18d8b003a047c3a581570a4d00ae116905f1bb6049a00dc3bf000a28ec2318426801f0004005838303d637dc23e904f1786007c00780b103ca04c404e843b09f6006c4f089df1a6a24545fe8bdb13563244116905f1bb60ed402e8139022e253445e826f0dc600ac213830d126a08641948983092a17ec26f8d768057435c2068c1907561c7412e89f90e8d006e00f847d1bee002c0f58383209e000400780b103ca04c404e84fb08762f0c421826b107e1e0c3ce807713a6275469a8915135e00ac213830d1aea204408c8299037601a42dc85bb116e259c48182af03ae3cd437183251d820f3c1e8874713060aec00d402b83ca1c2c21c833321ae0ff460c81670e3a00ac03640779bee07ac41f8783003e11f41c180b103ca413c098809d08761c2c5e180ff02ce35d421390d70056306438e806d82fa0e5a007c38303d637dc23e8bc3086a1b0c387800f075210ec0018e3b205627844ef863f0c8234d45ed89ab192208b45c3811700ba09bc4a68f06801f003c0f286c3070607ac6fb847d178602743ba87730dae02544f089df122a33245ed8ddb027222f40128427061a24d41948983143e0612012c1a903c9003e3888c190e1e0e5c385838303d637dc23e8bc3061e0354127897913be109c7e2884304d620fc08182790dd20c5401889d30bc209b448a80c303ae2e6a000c00b070637dc23e904f003e) (q (ReplayFast.packedGroup 6 0x37dc0078435003a109c12781e50016007c38783970e223064437804100410076005801f001e10d438783970c2e1c4460c870b1bee413c00e81e5007212bc27a804b075210ec001812b16822e144e989cd13b234d448a8bb5112603140b7883f1e2e159c15e8311031d012e8278df71832185c00e8035806a079201cc617047900762d687d1178603541df89df005a12bc437824707860dd43c1883f1082195c1f481070d6d003e6fb904f001e12bc27a801d07da139c25d87691686088c4e989d5139a276469a8915199234245da889304a600e421384f7033a022c8718143036900e600f904f001612bc27a83ed0ed2073c0eb8b4313a634d448a89cd176a276444989d51a12094c02585050071012e5e186190c2e0c541cb9091087900e6005904f095e0fb43b4822309ea073c0eb8b43139a2ed44ec889313aa342412988fd007207944d780ad0876074c1e08c1903ea089c26789d3122a34d45e1804b062a424415a81a1091e021c1cb404b819a0dec12c804b1df2088426481228073079c1f881690cce099a00ec00f09ea12bc6fb800b0d1e413c5e1801d0dce00e421384f701260c34074823f06fe306403d8d3519921c940eb808b009e0ea421d84fb0dba05b41c8893d08ee04da027cbc3029603a201ccbc3209e37dc00784af09ea1f4401681e50016007c01c8c19045e00d41d440398016003c5e1904f1bee12bc27a87d1005a079400e8037809e007a00ec00f095e37dc8278bc3086a1b0c01b8383003a109c27b830d00720dfc2dc8cc9198a494c1e9401d9bee003c5e1904f095e13d43e8802d003a07940058035003d01362d68731009a07a41518d9f0359012e21080db034e40d435d8189020900d62828034803b10d427a84af00161a3c8278bc3075210ec001815b0446073c0b68b850256075c49e89a313be0e9400e40358a7200d42ab8154806f413c007800b003e00dc30185050a16059472d8503043e3e9201bc4af1bee2f0c21384f706fe332464380c10c060852016c30f01aa0fc449e89df108630ec420807b02de07bc15c81dd03be1122013c40d036201cc1bb8236801b413c06a891f24060c54005801f001a009a014d04f01aa247c00f800b0c061c9486b8029084e37b46da80c103e217bc124839506c231d44644015801600541c1801f0a0a413c181872521ae097c213802703ca14e4147835f12b6201c3bf85a505420bd47598220804f0c34392830301aa0ffc48f833f06822dac0f880c1062a092430c80731602042485c4021802a007c28280271eca0f0c07181af0a1a12740558064802f007c09e85050a720c0c00a840d06ea119c0168a0b002e0082016c539041a082411082ed014e03aa00ac015003d0066181837505e608ac010835308ce07f400bc0192129003e21c8df700161a3c8278bc3003e003c1c18017075210ec111816d136a277c01683ed00f232dc11987db0a0a19942ee8277120e039468289951352064a016c00b10de1f4400f904f17861a3c21d816d13be268c48f88f30752088c27d84390a0a00dc01681e50a720a3c0258c1903ba484c0e7899513360ed44d489d51a7e053429b87430e8e1e7c3ce825d242a109c0708d750b7216ec03e81d50485012e005886f209e007c09e83030e4a435c10d831512b6109c3bf845721520a841f48eb3039500b6437904f061e0efc7e1802d039e274c4e6865703ba20447b28c1904e6012c2134037887610d403a8dbb01ce0e5a00bc00f1bee002c00f801709ce00dc028c5050a72155c1828487044100de8278df7001e005c1f68769044e139c005801f03ca135418780d301aa01644e9891f13be34d47358037084e011e2828557070100de0bc8274802f00dc00b40458f4a21bc18187250436201c0a8888e805b413c1df80051476109c01681fa806f002c827801f028e01040f280d5077e247c01b81cf03a6077460c872521ae081c12440378f4a1d641308751183209744e5802d122224bc2cd4017801621bc39f8383209e007c21a8017006e0794020c505017900de11186c317860c3c06a83bf1f86268c4ef81cf13a62734929812f03ae34d4408892f01ae1b742dc85bb072e124c15788ff069e470200bc43507061dcc3ba86c300161a3c827801f0a0a02f40f2830f01aa268c4ef9253025e00dc60c81dd139600b43e989111086005c46f85d70de500de827801f0016141405e81e501aa268c4ef812f0d86494c4ac83bf061e1dcc3ba87590d1e0c0c1e183970c0e12c43c186f30202457c2c385ab093e005c3e981f90db6028c27585f70ba1005e82781e5077e0c3c5e182e3077a0504488892f11be3cac27085b90b76070c2018242801f10e46fb800b0d1e413c5e1801f001e0ea421d822302da26d44ef801707da139c03c8cb70cce1f6c45486570ac205ec15b807f1a4e09dc1cb89070ebe039409381dd07a2073a00bc01f00160056086886f003e180c282850b0306027a007c01f0016003c27380330c06141428582ef0306085428f83f511820c1c2e88b1900a1003e00f800b10de180c282850b02661aec28f82350bdd002e2488001800212bc827800b07da2d0c4e68bb5078230642738df7003e003c38584f903b607ac61b883f084e1e0c60a400f895e37dc27a904f07da2d0c4e68bb507823064113800f03d630dc3688843107e109c0f283e90f06) (ReplayFast.packedGroup 6 0xefc21c843b00f2066c0728d90802f007c001800100120014009835701e606c400b84d50696043c8528c172152085c8f5849b0a361aba00bc00307da1da400883831bee001400080090666413c21c82251e7208ec1b681e5072e13e449480d5068a277c735800704ed00460008009000a004c1ab80108027124400183ed0ed200040048005209e37dc00981eb002e005460c8f390036079200bc01303d60e0c6fb800307da1da40008009000a11f41ab904f087203cc00b839709f2134c06c83451a5a1e0c3ca80190612135437f840d182e043c6ca84c923d500661998bc3044a08441b68709094e00a200bc01303d637dc00f800100120014001835707da413c0e08c1909aa05248528c17021e10ec10b804323d5004e6fb800307da1da4002847d000200248278013072e13e42ca8017002a306479c845d03ca01e44464017800a000c000800905ce3bf426a40138002002405c8c23002a3062002c491002d00062488bc300060fb4007810b003e00046fb8017209e13e411d84270d1e1c2c0318315000a079418687190e361b9c21c81830a0a01441c1843b00f213ec0648019046620fc6ba81190326225c46c89ad009234cc48a8cc91022247400985d501f9006618689e113be332440889ab043210cc7db85bb171e070c0db40178006139a008c01f00660722006c1bf0405001e33284031085000e006800900061b9c003904f095e148c26383670f061e943d6828f1832133c18a83a91bee0e6c210903303c9001e0038003001a00241098c1900220056205904e802300340048003000e084c43783570362007c1cf803d0c3201cc040811d023602dc147822100ca169418082290d822cdc1d8400780061b9c0068009000e12bc27a8523209e0d941b387a50f5a0a3c60c84cf062a0ea46fb839b05ce0fa40f58a3a800f12446fb800d0006002486b8c19209e0da418a847d06660d5c00f890103ba02c40f28efd021e42947ac87af042e47ac09884c9013a1bfc21d870b1f1a2cc401140038922001c827800d00060c541b384af10de0da460c8011070610d46fb8009002a0e5c00c80751346005c06a81e4803300341ab886f00120c0c0fe8383209e060400c80d503ca1034012877701f50066258870f003e21bc00680091346307428281f10aae006200ac01f209e003418a8367095e21bc1b48c190606091c30b8731002a14141224015801a0d5c4378009060607f40104003a09e003400184c7183200441c184351bee2f0c003868f0012007c00a83970e1e007421d807502da268a00ec43500220e0c0068009000e413c00184c71832007c00a839709621c3c2578df7066600d430c80d50972268c32b86650cc614141778441118210540de825a8007001c0d8801d10de00441c18df7209e00340048357003e186401381e501aa268c4ef8003072e020414e80750236047407780b7111d000e437806f246200ac1f486570006211a00ac619002a1cc41518651009900ae437805e804b103414f401d90de0c0c0068009049610b40d882f30b4a007c30c816b0d822cdc8af4007802237dc23e838303d6001c18a8031209e00341b384af06d2306421a8009003e007438784b101da00ac06a8024805725e44d189df0bc2307442180c103e20fa4799401d8d860d9c2578bc3003a07940d4843b075238ec4ef8bdb08fe0c6c648401d8d860c3c06a83bf04da262c4ef884318560c8c13c892513a6121469a8915102216ec15a81d70dc60cac05481a2800f03cc00881eb070611f421a8df7209e2f0c0068009003e1b0c00e839709a61c3c25880dd01da12d40f087830f4600a401584c7095e13d460c84b903e60794003802d13c2277c69a891517fa33145ed817f1902307409c8117101e16ec1dd81bf117a0aca015c00d00120ccc21c836d044a22e40124029925224ac13b802b13a627345fe8bb50bc205dc421401d803e07ac1c1847d1bee413c00680090c3600a426384af09ea30640cc81710972079400e843b1a7a38ea00ec02d13be2f6c00e402d801a00244218c5507d200ea014c6c3003e11f46fb904f001a00240148c1911721c440f281a9022610ec1a383dc80531cc40814011801a0024008904f02ea043400f4011886a37dc827800d0012007c016904f001a0c541b384af06d2306423e8bc30ba600241998029072e00dc0f2840d038a004407b845b0a3a42a428b8502806f1b0c38784b5061e03541df89a313be04bc75a82a902c223f401589d3139a2454408892f1cbe110410080af14b2029404b832b03be4702014c0290c0a17b41f78384805b381c66c857f070a00b42638351183100b606f8efd04820792014c4bd09820bcc07b401d98fe18f40a240158b5a078a008c40d1dfa0262006c491001900163b480d500ce015c00283ff123e277c15f919124061002006c01d0fa2003c3858df70016413c5e1801f001a12bc27a802d03ca004400a8c190e3a0e5c30b803e80232f0c6fb84af084e13dc186804f06fe0ea427d881116822d6451d8bdb0bb20e0c3018010802b2f0c827800d095e1f4427a802d03ca00dc005400d8016007c4378039001a07940228014801b435c213800b10de00340148382807321bc60c803d0e3a0e5a010cf6f0031007621a800f1bee413c5e1801d084e0c3401084af09ee03a403d86eb0dae0e4c4204021a09e))) (q (ReplayFast.packedGroup 3 0x3a40068fce80270004001801f0c2e20ec25d80050dce0334267801301ea108428685a10105004e00280030002033400f808d02a60eb41d98bb907ce014c01785d107f60952003c001095e000c1f6904f1686276444987691076003c1f880072065004641d8001095e413c5e180110026109c27b837f1992321c06080050006007c5d384f88027004400280030329004641d800e800f1f5c61d4001800600040048013000a001c7da8c19054a0052003c00500260004004801f002e005460c80470022000c1f680050002002400b801518323ce40f28df7209e03544ef8e6b07061da411d84f9072e0d140038277120e) (q (ReplayFast.packedGroup 2 0x155c03c400b83ca124482780d513be000400384c71832002400284af06ce0c5417386e7099e000c0ac8df70972341c00f865703d61e0c05082ee800f128c00883831076000c1f68001095e413c5e180050dce002c00784f90e362d0c385812113a6273448a8bb503da08cc0f3829911da001c0f28013084e) (ReplayFast.packedGroup 1 0xde440b80030002001482784af09ea0fb400383570012131c1b38c19062a0b9c00584911b0237dc1f480f5003e1da45a18a3b139a07ac5da85051082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2442107 : (runProg 6 (evenMask 217) (s2442107,get4 s2442107 0) p2442107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h42 h45 h50 h58 h59 h60 h61 h62 h64 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442107 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2907,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z919,(R Z3918 u42 42),Z919,Z919⟩,Z1549,(R (R Z2246 u42 42) u60 60)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3321,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z4047,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1658 1),Z2422⟩,⟨⟨Z554,Z3522,Z554,Z554⟩,⟨Z1204,(R Z4132 u45 45),Z1204,Z1204⟩,Z1838,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z720 71),Z3742,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1412,(R u71 Z2003 71),(R (R Z2805 u114 114) u126 126)⟩⟩,⟨⟨⟨Z35,(R u122 Z3092 122),Z35,Z35⟩,⟨Z949,Z3952,Z949,Z949⟩,Z1572,Z2268⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3375,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1093 70),Z4067,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1743 u114 114),(R Z2460 u64 64)⟩,⟨⟨Z583,Z3575,Z583,Z583⟩,⟨Z1281,(R Z4162 u60 60),Z1281,Z1281⟩,Z1883,Z2678⟩,⟨⟨Z760,Z3784,Z760,Z760⟩,(R Z1451 u61 61),Z2042,Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z987,Z3984,Z987,Z987⟩,(R Z1611 u64 64),(R u62 Z2345 62)⟩,⟨⟨Z474,Z3424,Z474,Z474⟩,⟨(R u7 Z1127 7),(R Z4087 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1777,Z2487⟩,⟨⟨(R u6 Z642 6),Z3619,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1345 u59 59),(R u6 Z1925 6),Z2713⟩,⟨⟨(R u1 Z798 1),Z3837,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u62 Z1490 62),(R u122 Z2155 122),Z2849⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3297,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z4019,Z1019,Z1019⟩,Z1632,Z2392⟩,⟨⟨Z512,Z3481,Z512,Z512⟩,⟨Z1172,(R Z4110 u60 60),Z1172,Z1172⟩,Z1804,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u70 Z677 70),Z3663,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1381,(R u7 Z1967 7),(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨Z866,Z3883,Z866,Z866⟩,(R Z1529 u126 126),(R Z2195 u59 59),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2911,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,Z3928,Z926,Z926⟩,Z1555,Z2253⟩,⟨⟨Z368,Z3327,Z368,Z368⟩,⟨Z1057,Z4051,Z1057,Z1057⟩,(R (R Z1687 u105 105) u113 113),Z2430⟩,⟨⟨Z560,Z3546,Z560,Z560⟩,⟨Z1213,Z4141,Z1213,Z1213⟩,Z1846,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z727 71),Z3758,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,Z2016,Z2809⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3096,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z969,(R Z3957 u42 42),Z969,Z969⟩,Z1578,Z2304⟩,⟨⟨Z433,Z3382,Z433,Z433⟩,⟨(R u70 Z1100 70),Z4072,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1748,Z2467⟩,⟨⟨Z610,Z3581,Z610,Z610⟩,(R Z1293 u58 58),Z1890,Z2682⟩,⟨⟨Z775,Z3801,Z775,Z775⟩,Z1468,Z2049,Z2835⟩⟩,⟨⟨⟨Z162,Z3245,Z162,Z162⟩,⟨Z993,Z3989,Z993,Z993⟩,Z1617,Z2359⟩,⟨⟨Z484,Z3433,Z484,Z484⟩,⟨(R u71 Z1142 71),Z4092,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u6 Z650 6),Z3635,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1354,(R u70 Z1940 70),Z2729⟩,⟨⟨Z814,Z3866,Z814,Z814⟩,(R u62 Z1494 62),(R u122 Z2160 122),Z2855⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3307,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1028 u5 5),Z4031,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1636,Z2409⟩,⟨⟨Z521,Z3498,Z521,Z521⟩,⟨Z1184,(R Z4115 u42 42),Z1184,Z1184⟩,Z1813,Z2600⟩,⟨⟨(R u7 Z688 7),Z3677,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1389,(R u7 Z1974 7),(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨Z882,Z3896,Z882,Z882⟩,Z1534,Z2205,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,(R Z3934 u60 60),Z933,Z933⟩,Z1563,Z2257⟩,⟨⟨(R u1 Z377 1),Z3335,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z4057,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u50 Z1699 50),Z2436⟩,⟨⟨Z571,Z3563,Z571,Z571⟩,⟨(R u57 Z1225 57),Z4146,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1850,(R u50 Z2651 50)⟩,⟨⟨Z735,Z3762,Z735,Z735⟩,Z1422,Z2023,Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z977,Z3968,Z977,Z977⟩,Z1583,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z451,Z3388,Z451,Z451⟩,⟨Z1110,Z4077,Z1110,Z1110⟩,Z1754,Z2477⟩,⟨⟨Z618,Z3591,Z618,Z618⟩,(R Z1316 u89 89),(R Z1901 u69 69),Z2692⟩,⟨⟨Z784,Z3823,Z784,Z784⟩,(R (R Z1479 u89 89) u125 125),Z2060,Z2839⟩⟩,⟨⟨⟨Z189,(R (R Z3258 u123 123) u125 125),Z189,Z189⟩,⟨Z998,Z4003,Z998,Z998⟩,Z1621,Z2368⟩,⟨⟨Z496,Z3443,Z496,Z496⟩,⟨(R u71 Z1150 71),Z4097,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1795,(R u50 Z2542 50)⟩,⟨⟨(R u70 Z661 70),Z3644,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1947 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3875,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u62 Z1500 62),(R Z2165 u105 105),Z2859⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3311 u126 126),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z4035,Z1035,Z1035⟩,Z1640,Z2413⟩,⟨⟨Z526,Z3508,Z526,Z526⟩,⟨Z1190,(R (R Z4120 u42 42) u60 60),Z1190,Z1190⟩,Z1824,(R Z2616 u59 59)⟩,⟨⟨(R u7 Z697 7),Z3701,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1403,(R u71 Z1988 71),(R u62 Z2768 62)⟩,⟨⟨Z898,Z3906,Z898,Z898⟩,Z1538,(R (R Z2220 u105 105) u123 123),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u122 (R Z2998 u114 114) 122) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z3948,Z942,Z942⟩,Z1567,Z2262⟩,⟨⟨Z391,Z3352,Z391,Z391⟩,⟨(R u6 Z1076 6),Z4062,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1721,Z2450⟩,⟨⟨Z577,Z3569,Z577,Z577⟩,⟨Z1269,Z4157,Z1269,Z1269⟩,(R (R Z1874 u5 5) u45 45),(R u50 Z2659 50)⟩,⟨⟨Z751,Z3778,Z751,Z751⟩,Z1428,Z2034,Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R Z3974 u60 60),Z982,Z982⟩,Z1587,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z463,Z3413,Z463,Z463⟩,⟨(R u7 Z1120 7),Z4082,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1769,Z2483⟩,⟨⟨(R Z627 u69 69),Z3613,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1330,(R u6 Z1918 6),(R Z2696 u114 114)⟩,⟨⟨Z790,Z3829,Z790,Z790⟩,(R u62 Z1485 62),(R u57 Z2078 57),Z2844⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3262 u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,Z4015,Z1002,Z1002⟩,Z1625,Z2387⟩,⟨⟨Z504,Z3469,Z504,Z504⟩,⟨(R u71 Z1156 71),(R Z4102 u42 42),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,(R u50 Z2557 50)⟩,⟨⟨(R u70 Z670 70),Z3653,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1376,Z1952,Z2753⟩,⟨⟨Z856,Z3879,Z856,Z856⟩,Z1512,Z2183,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3317,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z4042,Z1043,Z1043⟩,(R u1 Z1650 1),Z2418⟩,⟨⟨Z532,Z3515,Z532,Z532⟩,⟨Z1196,Z4127,Z1196,Z1196⟩,Z1830,Z2627⟩,⟨⟨(R u7 Z704 7),Z3718,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1408,(R u71 Z1997 71),Z2783⟩,⟨⟨Z907,Z3913,Z907,Z907⟩,Z1544,Z2228,Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2908,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z921,Z3919,Z921,Z921⟩,Z1550,Z2250⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3323,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1054 u69 69),Z4048,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),Z2424⟩,⟨⟨Z556,Z3524,Z556,Z556⟩,⟨Z1207,(R Z4135 u45 45),Z1207,Z1207⟩,Z1839,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z721 71),Z3746,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1414,(R u71 Z2004 71),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 Z3093 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z950,Z3953,Z950,Z950⟩,Z1573,Z2269⟩,⟨⟨Z421,Z3376,Z421,Z421⟩,⟨(R u70 Z1095 70),(R Z4068 u45 45),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1744 u114 114),(R Z2461 u64 64)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3577,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1286,Z4164,Z1286,Z1286⟩,Z1884,Z2679⟩,⟨⟨Z763,Z3786,Z763,Z763⟩,(R Z1453 u61 61),Z2043,Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z988,Z3985,Z988,Z988⟩,(R Z1612 u64 64),(R (R Z2351 u42 42) u45 45)⟩,⟨⟨Z478,Z3425,Z478,Z478⟩,⟨(R u7 Z1129 7),Z4089,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1778,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u6 Z644 6),Z3620,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1346 u59 59),Z1926,(R Z2721 u61 61)⟩,⟨⟨(R u1 Z804 1),Z3839,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u62 Z1491 62),Z2156,Z2850⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3298,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,(R Z4021 u42 42),Z1022,Z1022⟩,Z1633,Z2399⟩,⟨⟨Z513,Z3491,Z513,Z513⟩,⟨Z1176,Z4112,Z1176,Z1176⟩,Z1810,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u70 Z679 70),Z3665,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1383,(R u7 Z1968 7),(R u50 Z2760 50)⟩,⟨⟨Z872,Z3884,Z872,Z872⟩,(R Z1530 u126 126),(R Z2196 u59 59),Z2886⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2926 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z3930,Z928,Z928⟩,Z1558,Z2254⟩,⟨⟨(R u1 Z370 1),Z3328,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),(R Z4052 u42 42),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1693,Z2432⟩,⟨⟨Z564,Z3547,Z564,Z564⟩,⟨Z1214,Z4142,Z1214,Z1214⟩,Z1847,Z2647⟩,⟨⟨(R u71 Z729 71),Z3759,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1419,Z2017,Z2810⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3097,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z973,(R Z3958 u42 42),Z973,Z973⟩,Z1579,Z2306⟩,⟨⟨(R Z443 u42 42),Z3384,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u70 Z1102 70),Z4073,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1749,Z2470⟩,⟨⟨Z612,Z3582,Z612,Z612⟩,(R Z1294 u58 58),Z1892,Z2683⟩,⟨⟨Z777,Z3803,Z777,Z777⟩,(R (R Z1476 u89 89) u125 125),Z2051,Z2836⟩⟩,⟨⟨⟨Z164,Z3246,Z164,Z164⟩,⟨Z994,(R Z3993 u42 42),Z994,Z994⟩,Z1618,Z2360⟩,⟨⟨Z490,Z3434,Z490,Z490⟩,⟨(R u71 Z1144 71),(R Z4093 u45 45),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1786,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z651 6),Z3639,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1365,(R u70 Z1941 70),Z2736⟩,⟨⟨(R u65 Z821 65),Z3868,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u62 Z1496 62),Z2161,Z2856⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3308,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1031,Z4032,Z1031,Z1031⟩,Z1637,Z2410⟩,⟨⟨Z522,Z3500,Z522,Z522⟩,⟨Z1186,(R Z4117 u42 42),Z1186,Z1186⟩,Z1820,Z2601⟩,⟨⟨(R u7 Z691 7),Z3689,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1392,(R u7 Z1976 7),(R u50 Z2765 50)⟩,⟨⟨(R Z895 u114 114),Z3897,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1535,Z2214,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 (R u121 Z2975 121) 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z3938,Z935,Z935⟩,Z1564,Z2258⟩,⟨⟨(R u1 Z379 1),Z3339,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4058,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u50 Z1705 50),Z2437⟩,⟨⟨Z574,Z3564,Z574,Z574⟩,⟨(R u57 Z1226 57),Z4153,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1851,Z2653⟩,⟨⟨Z739,Z3763,Z739,Z739⟩,Z1423,Z2025,Z2814⟩⟩,⟨⟨⟨Z88,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z88,Z88⟩,⟨Z978,Z3970,Z978,Z978⟩,Z1584,(R Z2324 u105 105)⟩,⟨⟨Z454,Z3390,Z454,Z454⟩,⟨(R u7 Z1113 7),Z4078,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1760,Z2479⟩,⟨⟨Z619,Z3593,Z619,Z619⟩,Z1322,Z1905,Z2693⟩,⟨⟨Z786,Z3826,Z786,Z786⟩,(R (R Z1480 u89 89) u125 125),Z2061,Z2840⟩⟩,⟨⟨⟨Z190,(R (R Z3259 u123 123) u125 125),Z190,Z190⟩,⟨Z999,(R Z4009 u60 60),Z999,Z999⟩,Z1622,(R Z2380 u126 126)⟩,⟨⟨Z500,Z3445,Z500,Z500⟩,⟨(R u71 Z1152 71),Z4098,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1796,(R u50 Z2545 50)⟩,⟨⟨(R u70 Z664 70),Z3645,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1373 u123 123),(R u70 Z1949 70),(R Z2750 u125 125)⟩,⟨⟨Z845,Z3876,Z845,Z845⟩,Z1508,Z2170,Z2862⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3312 u126 126),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z4036,Z1037,Z1037⟩,(R u1 Z1644 1),Z2414⟩,⟨⟨Z527,Z3509,Z527,Z527⟩,⟨Z1191,(R Z4122 u42 42),Z1191,Z1191⟩,Z1825,(R Z2618 u59 59)⟩,⟨⟨(R u7 Z700 7),Z3703,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1405,(R u71 Z1991 71),(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨Z902,Z3908,Z902,Z902⟩,Z1540,(R Z2221 u123 123),Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 Z3089 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z3949,Z945,Z945⟩,Z1569,Z2264⟩,⟨⟨(R u65 Z396 65),Z3353,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z4063,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1724,(R Z2456 u64 64)⟩,⟨⟨Z578,Z3570,Z578,Z578⟩,⟨Z1270,Z4158,Z1270,Z1270⟩,Z1879,(R u50 Z2660 50)⟩,⟨⟨Z752,Z3780,Z752,Z752⟩,Z1430,Z2035,Z2819⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3211,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,Z3977,Z983,Z983⟩,Z1589,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z468,Z3415,Z468,Z468⟩,⟨(R u7 Z1122 7),Z4084,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1773,Z2484⟩,⟨⟨Z633,Z3614,Z633,Z633⟩,Z1333,(R u6 Z1920 6),(R Z2697 u114 114)⟩,⟨⟨Z791,Z3830,Z791,Z791⟩,Z1486,(R u57 Z2080 57),Z2845⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3263 u123 123) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1003,Z4016,Z1003,Z1003⟩,Z1626,Z2388⟩,⟨⟨Z506,Z3470,Z506,Z506⟩,⟨Z1158,Z4107,Z1158,Z1158⟩,Z1800,(R u50 Z2560 50)⟩,⟨⟨(R u70 Z673 70),Z3654,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1377,Z1958,(R u50 Z2754 50)⟩,⟨⟨(R u50 Z858 50),Z3880,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1513,Z2185,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3318,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z4043,Z1045,Z1045⟩,(R u1 Z1653 1),Z2419⟩,⟨⟨Z550,Z3517,Z550,Z550⟩,⟨Z1198,Z4128,Z1198,Z1198⟩,Z1833,Z2630⟩,⟨⟨(R u7 Z706 7),Z3719,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1409,(R u71 Z1999 71),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z909,Z3914,Z909,Z909⟩,Z1545,Z2230,Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2909,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,Z3920,Z924,Z924⟩,Z1552,Z2251⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3324,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1055 u69 69),Z4049,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),Z2425⟩,⟨⟨Z557,Z3525,Z557,Z557⟩,⟨Z1210,(R (R Z4137 u45 45) u60 60),Z1210,Z1210⟩,Z1841,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z723 71),Z3754,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1415,Z2005,Z2807⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 Z3094 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z951,Z3954,Z951,Z951⟩,Z1575,Z2271⟩,⟨⟨Z424,Z3378,Z424,Z424⟩,⟨(R u70 Z1097 70),Z4069,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1745 u114 114),Z2464⟩,⟨⟨Z607,Z3578,Z607,Z607⟩,⟨(R Z1291 u58 58),(R Z4166 u60 60),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1886,Z2680⟩,⟨⟨Z771,Z3787,Z771,Z771⟩,Z1457,Z2045,Z2833⟩⟩,⟨⟨⟨Z141,(R (R Z3236 u59 59) u64 64),Z141,Z141⟩,⟨Z990,Z3986,Z990,Z990⟩,(R Z1613 u64 64),Z2356⟩,⟨⟨Z480,Z3427,Z480,Z480⟩,⟨(R u7 Z1130 7),Z4090,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1780,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u6 Z647 6),Z3632,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1348 u59 59),(R u70 Z1935 70),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z806 1),Z3854,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1492,(R u122 Z2157 122),Z2853⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3299,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1025 u5 5),Z4027,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1634,Z2401⟩,⟨⟨Z516,Z3495,Z516,Z516⟩,⟨Z1178,(R Z4113 u42 42),Z1178,Z1178⟩,Z1811,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z682,Z3668,Z682,Z682⟩,Z1386,(R u7 Z1971 7),(R u62 Z2761 62)⟩,⟨⟨Z873,Z3885,Z873,Z873⟩,(R Z1532 u126 126),Z2201,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2927 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z3932,Z929,Z929⟩,Z1561,Z2255⟩,⟨⟨(R u1 Z373 1),Z3331,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z4053,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1694,Z2433⟩,⟨⟨Z567,Z3550,Z567,Z567⟩,⟨(R u57 Z1220 57),Z4143,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1848,(R u50 Z2648 50)⟩,⟨⟨(R u71 Z730 71),Z3760,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1420,Z2019,Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3103 u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z974,Z3960,Z974,Z974⟩,Z1581,Z2311⟩,⟨⟨Z448,Z3385,Z448,Z448⟩,⟨(R u70 Z1103 70),(R Z4074 u60 60),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1751,Z2471⟩,⟨⟨Z613,Z3585,Z613,Z613⟩,(R Z1295 u58 58),Z1895,Z2690⟩,⟨⟨Z778,Z3805,Z778,Z778⟩,(R (R Z1477 u89 89) u125 125),Z2054,Z2837⟩⟩,⟨⟨⟨Z187,Z3247,Z187,Z187⟩,⟨Z995,(R Z3994 u42 42),Z995,Z995⟩,Z1619,Z2362⟩,⟨⟨Z493,Z3437,Z493,Z493⟩,⟨(R u71 Z1146 71),Z4094,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1789,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z653 6),Z3641,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1944 70),Z2742⟩,⟨⟨(R u65 Z824 65),Z3873,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u62 Z1497 62),(R u122 Z2162 122),Z2857⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3309,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z4033,Z1032,Z1032⟩,Z1638,Z2411⟩,⟨⟨Z524,Z3501,Z524,Z524⟩,⟨Z1187,(R Z4118 u42 42),Z1187,Z1187⟩,Z1821,Z2607⟩,⟨⟨(R u7 Z694 7),Z3696,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1400 u60 60),(R u7 Z1977 7),(R u50 Z2766 50)⟩,⟨⟨(R Z896 u114 114),Z3901,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1536,(R (R Z2217 u105 105) u123 123),Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 (R u121 Z2976 121) 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z3941,Z937,Z937⟩,Z1565,Z2259⟩,⟨⟨(R u1 Z383 1),Z3341,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z4059,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1715 u42 42),Z2439⟩,⟨⟨Z575,Z3566,Z575,Z575⟩,⟨(R u57 Z1229 57),Z4154,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1852,Z2654⟩,⟨⟨Z743,Z3775,Z743,Z743⟩,Z1424,Z2028,Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z979,Z3972,Z979,Z979⟩,Z1585,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z459,Z3403,Z459,Z459⟩,⟨(R u7 Z1116 7),(R Z4079 u42 42),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,Z2480⟩,⟨⟨Z622,Z3596,Z622,Z622⟩,Z1327,(R u6 Z1912 6),(R Z2694 u114 114)⟩,⟨⟨Z787,Z3827,Z787,Z787⟩,Z1481,Z2062,Z2841⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3260 u123 123) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,(R Z4010 u60 60),Z1000,Z1000⟩,Z1623,(R Z2381 u126 126)⟩,⟨⟨Z501,Z3446,Z501,Z501⟩,⟨(R u71 Z1153 71),(R Z4099 u60 60),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1797,(R u50 Z2548 50)⟩,⟨⟨(R u70 Z667 70),Z3651,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1950 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z847,Z3877,Z847,Z847⟩,Z1509,Z2171,Z2865⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3313 u126 126),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,(R Z4037 u42 42),Z1039,Z1039⟩,(R u1 Z1647 1),Z2415⟩,⟨⟨Z528,Z3510,Z528,Z528⟩,⟨Z1193,(R Z4123 u45 45),Z1193,Z1193⟩,Z1828,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z701 7),Z3706,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1406,(R u71 Z1993 71),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨Z903,Z3910,Z903,Z903⟩,Z1541,(R (R Z2222 u105 105) u123 123),Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u122 Z3090 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z3950,Z947,Z947⟩,Z1570,Z2266⟩,⟨⟨(R u65 Z399 65),Z3372,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4064,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1730,(R Z2458 u64 64)⟩,⟨⟨Z579,Z3572,Z579,Z579⟩,⟨Z1274,(R Z4159 u60 60),Z1274,Z1274⟩,Z1880,(R u50 Z2663 50)⟩,⟨⟨Z755,Z3782,Z755,Z755⟩,Z1442,Z2038,Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3231,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z984,Z3978,Z984,Z984⟩,(R Z1609 u64 64),Z2329⟩,⟨⟨Z472,Z3417,Z472,Z472⟩,⟨(R u7 Z1124 7),Z4085,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1774,Z2485⟩,⟨⟨(R u6 Z635 6),Z3615,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1339,(R u6 Z1923 6),(R Z2699 u114 114)⟩,⟨⟨Z792,Z3833,Z792,Z792⟩,Z1487,(R (R Z2086 u42 42) u45 45),Z2846⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3295,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z4017,Z1004,Z1004⟩,Z1628,Z2389⟩,⟨⟨Z507,Z3472,Z507,Z507⟩,⟨Z1163,Z4108,Z1163,Z1163⟩,Z1801,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u70 Z674 70),Z3656,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1378,(R u7 Z1962 7),(R u62 Z2755 62)⟩,⟨⟨(R u50 Z860 50),Z3881,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1518,(R Z2191 u59 59),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3319,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z4044,Z1048,Z1048⟩,(R u1 Z1655 1),Z2420⟩,⟨⟨Z552,Z3519,Z552,Z552⟩,⟨Z1200,(R Z4129 u60 60),Z1200,Z1200⟩,Z1834,Z2639⟩,⟨⟨(R u71 Z714 71),Z3722,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1410,(R u71 Z2000 71),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z913,Z3916,Z913,Z913⟩,Z1546,Z2232,Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2910,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z925,Z3923,Z925,Z925⟩,Z1553,Z2252⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3325,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),Z4050,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1679 65),Z2427⟩,⟨⟨Z559,Z3545,Z559,Z559⟩,⟨Z1212,(R Z4139 u45 45),Z1212,Z1212⟩,Z1843,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z726 71),Z3756,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,Z2011,Z2808⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3095,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z952,Z3956,Z952,Z952⟩,Z1576,Z2274⟩,⟨⟨Z427,Z3380,Z427,Z427⟩,⟨(R u70 Z1099 70),Z4071,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,Z2466⟩,⟨⟨Z609,Z3579,Z609,Z609⟩,(R Z1292 u58 58),Z1889,Z2681⟩,⟨⟨Z772,Z3789,Z772,Z772⟩,Z1462,Z2048,Z2834⟩⟩,⟨⟨⟨Z161,(R (R Z3237 u59 59) u61 61),Z161,Z161⟩,⟨Z992,Z3987,Z992,Z992⟩,Z1615,Z2357⟩,⟨⟨Z481,Z3432,Z481,Z481⟩,⟨(R u71 Z1139 71),(R Z4091 u42 42),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u6 Z648 6),Z3633,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1353,(R u70 Z1938 70),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3861,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1493,(R u122 Z2159 122),Z2854⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3300,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),(R Z4029 u60 60),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1635,(R Z2404 u45 45)⟩,⟨⟨Z519,Z3496,Z519,Z519⟩,⟨Z1181,(R (R Z4114 u42 42) u45 45),Z1181,Z1181⟩,Z1812,Z2594⟩,⟨⟨Z686,Z3670,Z686,Z686⟩,Z1387,(R u7 Z1973 7),(R u62 Z2762 62)⟩,⟨⟨Z876,Z3886,Z876,Z876⟩,(R Z1533 u126 126),Z2203,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2928 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,(R Z3933 u60 60),Z931,Z931⟩,Z1562,Z2256⟩,⟨⟨(R u1 Z376 1),Z3333,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),Z4055,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u50 Z1696 50),Z2435⟩,⟨⟨Z570,Z3551,Z570,Z570⟩,⟨(R u57 Z1223 57),(R Z4144 u60 60),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1849,(R u50 Z2650 50)⟩,⟨⟨(R u71 Z732 71),Z3761,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1421,Z2022,Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u62 Z3178 62),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z975,Z3967,Z975,Z975⟩,Z1582,Z2317⟩,⟨⟨Z450,Z3386,Z450,Z450⟩,⟨Z1105,Z4076,Z1105,Z1105⟩,Z1752,Z2474⟩,⟨⟨Z616,Z3589,Z616,Z616⟩,(R u122 Z1315 122),(R Z1900 u69 69),Z2691⟩,⟨⟨Z781,Z3806,Z781,Z781⟩,(R Z1478 u125 125),Z2059,Z2838⟩⟩,⟨⟨⟨Z188,Z3257,Z188,Z188⟩,⟨Z996,Z3995,Z996,Z996⟩,Z1620,Z2366⟩,⟨⟨Z495,Z3441,Z495,Z495⟩,⟨(R u71 Z1148 71),Z4096,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1794,(R u57 Z2505 57)⟩,⟨⟨Z656,Z3642,Z656,Z656⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1946 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3874,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u62 Z1499 62),(R u122 Z2163 122),Z2858⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3310,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z4034,Z1034,Z1034⟩,Z1639,Z2412⟩,⟨⟨Z525,Z3505,Z525,Z525⟩,⟨Z1189,(R Z4119 u42 42),Z1189,Z1189⟩,Z1823,(R Z2615 u59 59)⟩,⟨⟨(R u7 Z695 7),Z3697,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1402,(R u7 Z1978 7),(R u62 Z2767 62)⟩,⟨⟨(R Z897 u114 114),Z3903,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1537,(R (R Z2219 u105 105) u123 123),Z2894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 (R u121 Z2982 121) 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,Z3946,Z939,Z939⟩,Z1566,Z2260⟩,⟨⟨(R u1 Z386 1),Z3351,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),(R Z4060 u60 60),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1720,Z2448⟩,⟨⟨Z576,Z3568,Z576,Z576⟩,⟨(R u57 Z1231 57),(R Z4155 u60 60),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1858,Z2657⟩,⟨⟨Z749,Z3776,Z749,Z749⟩,Z1427,Z2033,Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,(R Z3973 u60 60),Z981,Z981⟩,Z1586,(R Z2326 u125 125)⟩,⟨⟨Z460,Z3412,Z460,Z460⟩,⟨(R u7 Z1118 7),Z4080,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1768,Z2482⟩,⟨⟨Z625,Z3610,Z625,Z625⟩,Z1328,(R u6 Z1914 6),(R Z2695 u114 114)⟩,⟨⟨Z789,Z3828,Z789,Z789⟩,Z1482,Z2063,Z2843⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3261 u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1001,Z4013,Z1001,Z1001⟩,Z1624,Z2382⟩,⟨⟨Z503,Z3456,Z503,Z503⟩,⟨(R u71 Z1155 71),Z4101,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1798,(R u50 Z2554 50)⟩,⟨⟨(R u70 Z668 70),Z3652,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1375,(R u70 Z1951 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u50 Z854 50),Z3878,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1510,Z2181,Z2866⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3316 u126 126),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z4040,Z1041,Z1041⟩,(R u1 Z1649 1),Z2416⟩,⟨⟨Z529,Z3512,Z529,Z529⟩,⟨Z1194,Z4126,Z1194,Z1194⟩,Z1829,Z2626⟩,⟨⟨(R u7 Z703 7),Z3716,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1407,(R u71 Z1994 71),Z2782⟩,⟨⟨Z905,Z3912,Z905,Z905⟩,Z1543,Z2223,Z2900⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 Z3091 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z948,Z3951,Z948,Z948⟩,Z1571,Z2267⟩,⟨⟨(R u65 Z405 65),Z3373,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),(R Z4066 u42 42),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1742 u114 114),(R Z2459 u64 64)⟩,⟨⟨Z580,Z3574,Z580,Z580⟩,⟨Z1280,Z4161,Z1280,Z1280⟩,Z1881,Z2666⟩,⟨⟨Z758,Z3783,Z758,Z758⟩,(R Z1450 u61 61),Z2040,Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,Z3983,Z986,Z986⟩,(R Z1610 u64 64),(R u62 Z2343 62)⟩,⟨⟨Z473,Z3422,Z473,Z473⟩,⟨(R u7 Z1126 7),Z4086,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1775,Z2486⟩,⟨⟨(R u6 Z638 6),Z3616,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1344 u59 59),(R u6 Z1924 6),Z2700⟩,⟨⟨(R u1 Z795 1),Z3835,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u62 Z1488 62),Z2154,Z2847⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3296,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1017,Z4018,Z1017,Z1017⟩,Z1629,Z2390⟩,⟨⟨Z510,Z3479,Z510,Z510⟩,⟨Z1170,Z4109,Z1170,Z1170⟩,Z1802,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u70 Z676 70),Z3661,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1380,(R u7 Z1965 7),Z2756⟩,⟨⟨(R u50 Z863 50),Z3882,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1519,(R Z2193 u59 59),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3320,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),(R Z4045 u60 60),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1656 1),Z2421⟩,⟨⟨Z553,Z3521,Z553,Z553⟩,⟨Z1202,Z4131,Z1202,Z1202⟩,Z1837,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3732,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1411,(R u71 Z2002 71),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z916,(R Z3917 u42 42),Z916,Z916⟩,Z1547,Z2241,Z2906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2442107 ok2442107)
