import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3441009) (lf 286739) (lf 286739)) (lf 1433647) (lf 15906480331) (lf 62129856929895)) (node (node (lf 117110136348821) (lf 15435874321) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136309) (lf 999917878962077846) (lf 1040509)) (node (node (lf 12684861589) (lf 109963645616186) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 69825498701911) (lf 3162383)) (node (node (lf 56627600613411) (lf 128658296356966) (lf 56627600613411) (lf 56627600613411)) (lf 14295867589) (lf 15638257863) (lf 3440961))) (node (node (node (lf 92369178460297) (lf 3416479) (lf 92369178460297) (lf 92369178460297)) (lf 16040583343) (lf 14027448519) (lf 132507192090831)) (node (node (lf 117659959230615) (lf 116558433779736) (lf 117659959230615) (lf 117659959230615)) (lf 106115288719541) (lf 136903761928345) (lf 8523604031)) (node (node (lf 12819095707) (lf 123158187999296) (lf 12819095707) (lf 12819095707)) (lf 69823216672815) (lf 140202833862871) (lf 3408153)) (node (lf 26940786663433) (lf 14430052551) (lf 128108474212521) (lf 3211601))) (node (node (node (lf 1695889) (lf 1015813) (lf 1695889) (lf 1695889)) (lf 132503030833321) (lf 101553310987325458780586000) (lf 1657386792662171696)) (node (node (lf 119307817394325) (lf 11275305000) (lf 119307817394325) (lf 119307817394325)) (lf 9150449853405433495704) (lf 122060489179290) (lf 16711950529)) (node (node (lf 106113677910173) (lf 126458065109076) (lf 106113677910173) (lf 106113677910173)) (lf 140200551866527) (lf 1585320401457348640) (lf 3227941)) (node (lf 8560118005452542083208) (lf 114912455614601) (lf 1071986469458493610) (lf 3277149))) (node (node (node (lf 1234000593027235859) (lf 12482723857) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 101167217803412) (lf 1531274456545656852) (lf 2089175)) (node (node (lf 120409073901723) (lf 139650057355316) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311931) (lf 105181121531399715726917660) (lf 3416479)) (node (node (lf 29140078370853) (lf 128657491050586) (lf 29140078370853) (lf 29140078370853)) (lf 12953460897) (lf 1603340847750348836) (lf 3424565)) (node (lf 3288703013) (lf 15772262603) (lf 68726792429613) (lf 3506533)))) (node (node (node (node (lf 303109) (lf 3539313) (lf 303109) (lf 303109)) (lf 4228243495) (lf 14832738501) (lf 69826572574799)) (node (node (lf 1237015) (lf 16107044881) (lf 1237015) (lf 1237015)) (lf 31339772715033) (lf 119311441764505) (lf 1040491)) (node (node (lf 2214846487) (lf 123157785346106) (lf 2214846487) (lf 2214846487)) (lf 864795044787617948) (lf 52232909938767) (lf 3293455)) (node (node (lf 56628540137507) (lf 131957099724906) (lf 56628540137507) (lf 56628540137507)) (lf 125907840344261) (lf 136904835916005) (lf 3195205))) (node (node (node (lf 630829) (lf 3441023) (lf 630829) (lf 630829)) (lf 62126769446959) (lf 16040714443) (lf 140203907735727)) (node (node (lf 18143619768341) (lf 10201563160) (lf 18143619768341) (lf 18143619768341)) (lf 101717107875993) (lf 9150593986187843141784) (lf 2089183)) (node (node (lf 14966841503) (lf 12885917760) (lf 14966841503) (lf 14966841503)) (lf 106115691405495) (lf 140202699612375) (lf 3195163)) (node (lf 10920724719606218129416) (lf 15503843527) (lf 136904835670185) (lf 3424597))) (node (node (node (lf 113261375897744) (lf 14227767303) (lf 113261375897744) (lf 113261375897744)) (lf 8855301943827497320592) (lf 132505178595529) (lf 16175177961)) (node (node (lf 7969822190145161576596) (lf 105565196386356) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105016045559963) (lf 53332555816989) (lf 139654621561024)) (node (node (lf 123708011454617) (lf 14228095060) (lf 123708011454617) (lf 123708011454617)) (lf 1581121) (lf 15101321437) (lf 3408169)) (node (lf 58826892337187) (lf 128107668906181) (lf 62129722712165) (lf 3277151))) (node (node (node (lf 29139004465171) (lf 13422362641) (lf 29139004465171) (lf 29139004465171)) (lf 34638307581975) (lf 120960776315076) (lf 1761463)) (node (node (lf 2214830107) (lf 116560447045686) (lf 2214830107) (lf 2214830107)) (lf 35738221977629) (lf 121510733455565) (lf 3547567)) (node (node (lf 88253503491431971867082756) (lf 139652607492186) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1663175) (lf 129757943210180) (lf 3359031)) (node (lf 7315365933) (lf 129207314800843) (lf 132507057873125) (lf 3457383)))) (node (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (lf 11879702699) (lf 1695823) (lf 61030076833839)) (node (node (lf 47832447000599) (lf 1187964) (lf 47832447000599) (lf 47832447000599)) (lf 35737953542169) (lf 123709622493385) (lf 876603)) (node (node (lf 4228112407) (lf 131953878499386) (lf 4228112407) (lf 4228112407)) (lf 69823350956091) (lf 69825364418591) (lf 3522835)) (node (node (lf 100617059377319) (lf 16107143280) (lf 100617059377319) (lf 100617059377319)) (lf 1630279) (lf 132506789404841) (lf 3227975))) (node (node (node (lf 1679505) (lf 10200743941) (lf 1679505) (lf 1679505)) (lf 91880723694654925561987088) (lf 8781650092566125297862) (lf 140203773485263)) (node (node (lf 10330428896601853558792) (lf 102265856147496) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 101716973658265) (lf 122610379350219) (lf 17114800369)) (node (node (lf 53330676293663) (lf 128656283091016) (lf 53330676293663) (lf 53330676293663)) (lf 106115691372719) (lf 8265145767599913156766) (lf 3244321)) (node (lf 128105521160359) (lf 44535120453701) (lf 9150666052579047833768) (lf 3359063))) (node (node (node (lf 401425) (lf 1015815) (lf 401425) (lf 401425)) (lf 1387141674337476644) (lf 132506252353737) (lf 132506789224625)) (node (node (lf 1269787) (lf 119858847760436) (lf 1269787) (lf 1269787)) (lf 104466222637226) (lf 53332555767885) (lf 3162371)) (node (node (lf 2617548835) (lf 128657222615126) (lf 2617548835) (lf 2617548835)) (lf 11806208975238779568160) (lf 15101272273) (lf 3309867)) (node (lf 129205167038635) (lf 8560226109437932765320) (lf 59930565189677) (lf 3408225))) (node (node (node (lf 46731190542357) (lf 14362001425) (lf 46731190542357) (lf 46731190542357)) (lf 11437260579666835849238) (lf 120960574849172) (lf 25233924152)) (node (node (lf 6241361941) (lf 125356540198966) (lf 6241361941) (lf 6241361941)) (lf 68723570810925) (lf 1008927827197329612) (lf 3227913)) (node (node (lf 125906229469349) (lf 136354475212896) (lf 125906229469349) (lf 125906229469349)) (lf 55530505183301) (lf 1062977070777794724) (lf 3506487)) (node (lf 15906218155) (lf 6241787981) (lf 130307900350637) (lf 3309933)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3539321) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819226795) (lf 6375989319) (lf 110621361578709332567638062)) (node (node (lf 100615985504407) (lf 98966247473176) (lf 100615985504407) (lf 100615985504407)) (lf 35737953443865) (lf 119311307448473) (lf 8389369917)) (node (node (lf 10805829783) (lf 109964048269376) (lf 10805829783) (lf 10805829783)) (lf 69823350956079) (lf 123710025195735) (lf 3277077)) (node (node (lf 126456052433063) (lf 17046683772) (lf 126456052433063) (lf 126456052433063)) (lf 56630687948871) (lf 132506789388489) (lf 3457353))) (node (node (node (lf 112161730035856) (lf 14227767301) (lf 112161730035856) (lf 112161730035856)) (lf 132503030849709) (lf 62128917192783) (lf 62129856946257)) (node (node (lf 84122774184073) (lf 119858042454056) (lf 84122774184073) (lf 84122774184073)) (lf 136902151184553) (lf 122060556427466) (lf 17114734785)) (node (node (lf 53330676293657) (lf 117661971955796) (lf 53330676293657) (lf 53330676293657)) (lf 105015911309487) (lf 53332690051153) (lf 3457315)) (node (lf 128105521160357) (lf 1477224663142137864) (lf 130307900137643) (lf 3490135))) (node (node (node (lf 1450129) (lf 12080021521) (lf 1450129) (lf 1450129)) (lf 103916265447589) (lf 51132995510293) (lf 2040039)) (node (node (lf 10404369013426501156891) (lf 128654940913716) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 104466155389082) (lf 68725987057693) (lf 3227907)) (node (node (lf 55528088969251) (lf 139652339056726) (lf 55528088969251) (lf 55528088969251)) (lf 12953575601) (lf 1876069) (lf 3309873)) (node (lf 128655344107691) (lf 1486246156383649867) (lf 62129722662957) (lf 3375461))) (node (node (node (lf 83418980732527781374738436) (lf 15033171985) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1515577) (lf 188022797295686) (lf 2040041)) (node (node (lf 12684861595) (lf 136351656640566) (lf 12684861595) (lf 12684861595)) (lf 95509714816837451367415836) (lf 1826911) (lf 3244301)) (node (node (lf 125356406538405) (lf 131956697071716) (lf 125356406538405) (lf 125356406538405)) (lf 11953940561512800755716) (lf 196819964190758) (lf 3277119)) (node (lf 12684992677) (lf 7315628109) (lf 1080994218402152620) (lf 3309935))))) (node (node (node (node (node (lf 1161947396767268868) (lf 3457393) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 3288719399) (lf 14027432133) (lf 69826572574823)) (node (node (lf 98966516727957) (lf 15436226662) (lf 98966516727957) (lf 98966516727957)) (lf 35737953558569) (lf 123709622509781) (lf 1024107)) (node (node (lf 14832345237) (lf 116560715481146) (lf 14832345237) (lf 14832345237)) (lf 103916399665309) (lf 53332690001951) (lf 3211535)) (node (node (lf 56628003282983) (lf 136354877866086) (lf 56628003282983) (lf 56628003282983)) (lf 15369609413) (lf 15503777959) (lf 3522881))) (node (node (node (lf 109961364504713) (lf 3441021) (lf 109961364504713) (lf 109961364504713)) (lf 8781505959783715651750) (lf 14966989007) (lf 132507192090799)) (node (node (lf 963870386419859607) (lf 119856968712216) (lf 963870386419859607) (lf 963870386419859607)) (lf 101717107974313) (lf 9150593986187843240136) (lf 69826438225983)) (node (node (lf 14966579355) (lf 125357211287616) (lf 14966579355) (lf 14966579355)) (lf 69823216672799) (lf 140202833862863) (lf 3490073)) (node (lf 10920724719606218145828) (lf 15503794375) (lf 136905372803273) (lf 3342673))) (node (node (node (lf 1433759) (lf 17046683653) (lf 1433759) (lf 1433759)) (lf 132504104607917) (lf 101553901283135817486237712) (lf 1657386792661942320)) (node (node (lf 119309428007061) (lf 139649252048936) (lf 119309428007061) (lf 119309428007061)) (lf 1531963) (lf 1810525) (lf 16175079617)) (node (node (lf 106113677910169) (lf 128657088397396) (lf 106113677910169) (lf 106113677910169)) (lf 140200551833775) (lf 12986944728738600452128) (lf 3326245)) (node (lf 8560118009301034123400) (lf 128107668906183) (lf 129758144315562) (lf 3342685))) (node (node (node (lf 1220629) (lf 12483436602) (lf 1220629) (lf 1220629)) (lf 103366241058964) (lf 121510599237829) (lf 2089143)) (node (node (lf 102265185861787) (lf 102266795671606) (lf 102265185861787) (lf 102265185861787)) (lf 33539064504365) (lf 123709890978005) (lf 3449251)) (node (node (lf 55528357437477) (lf 131956025983066) (lf 55528357437477) (lf 55528357437477)) (lf 7121298999747529801888) (lf 130307766132933) (lf 3473717)) (node (lf 7315267629) (lf 129207314784459) (lf 110016382146554406048989228) (lf 3359079)))) (node (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (lf 7449468967) (lf 15906480325) (lf 69826572574767)) (node (node (lf 47830433718291) (lf 16107315312) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136297) (lf 123709622509769) (lf 1040475)) (node (node (lf 4228128799) (lf 125356808634426) (lf 4228128799) (lf 4228128799)) (lf 864795044384964764) (lf 69825364451415) (lf 3326223)) (node (node (lf 56628540203047) (lf 136355146301546) (lf 56628540203047) (lf 56628540203047)) (lf 125908377215173) (lf 128108608659657) (lf 3227973))) (node (node (node (lf 9887797121271134814212) (lf 3473791) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62125695672361) (lf 14966972615) (lf 140203773485287)) (node (node (lf 18143619768329) (lf 139648178307096) (lf 18143619768329) (lf 18143619768329)) (lf 106115288703145) (lf 1794139) (lf 2089151)) (node (node (lf 8191210140627843104918) (lf 139650862661696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405487) (lf 122610245099679) (lf 3277083)) (node (lf 101716168335525) (lf 15503909063) (lf 9150666052579048063176) (lf 3473749))) (node (node (node (lf 1187857) (lf 14362001415) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 123709085556937) (lf 16175177937)) (node (node (lf 7969822186296669536392) (lf 109963242962996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399583387) (lf 51133398294605) (lf 139654084690112)) (node (node (lf 8264866511433774596240) (lf 139652204838996) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356260913) (lf 15101321425) (lf 3424553)) (node (lf 10994736881380318609451) (lf 119311039013001) (lf 68727060930667) (lf 3318163))) (node (node (node (lf 46731190509587) (lf 13422960712) (lf 46731190509587) (lf 46731190509587)) (lf 1396149973103861798) (lf 990910679573102740) (lf 1144050660230742198)) (node (node (lf 2214830101) (lf 117659958689846) (lf 2214830101) (lf 2214830101)) (lf 68723839311925) (lf 121510733455517) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 126458870415456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13557612740) (lf 129757943210148) (lf 3408183)) (node (lf 11879686315) (lf 15772377291) (lf 132507057873101) (lf 3506535)))) (node (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (lf 11879702695) (lf 5436465223) (lf 69826438291535)) (node (node (lf 47832446984211) (lf 17046683665) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023605) (lf 136904298930389) (lf 745531)) (node (node (lf 6375596055) (lf 136351925076026) (lf 6375596055) (lf 6375596055)) (lf 35738356211759) (lf 105784551419033653416149022) (lf 3178773)) (node (node (lf 127005338443943) (lf 139654083887216) (lf 127005338443943) (lf 127005338443943)) (lf 47834058006599) (lf 136904835915977) (lf 3375433))) (node (node (node (lf 1417373) (lf 12214255621) (lf 1417373) (lf 1417373)) (lf 91882494582086001678942224) (lf 1712209) (lf 140203773485231)) (node (node (lf 10330428900450345598984) (lf 105564391079976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136901614280873) (lf 122610379350171) (lf 17114800353)) (node (node (lf 35736342732825) (lf 136352864600136) (lf 35736342732825) (lf 35736342732825)) (lf 106115691372703) (lf 9371954918371161129118) (lf 3277089)) (node (lf 128104447402121) (lf 44535120437257) (lf 1925227) (lf 3408215))) (node (node (node (lf 663569) (lf 17046683655) (lf 663569) (lf 663569)) (lf 1387141674337476628) (lf 8265082710607389065360) (lf 16174948529)) (node (node (lf 32437539397651) (lf 123157382692916) (lf 32437539397651) (lf 32437539397651)) (lf 104466222637210) (lf 68725987057749) (lf 3187075)) (node (node (lf 1306066984232058915) (lf 131955757547606) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 11806208975238511067168) (lf 15101272225) (lf 3440943)) (node (lf 129205167055019) (lf 8560262138234951729288) (lf 68726792478797) (lf 3440993))) (node (node (node (lf 46732801155093) (lf 14362484822) (lf 46732801155093) (lf 46732801155093)) (lf 105015642742935) (lf 990910679573102740) (lf 25233924152)) (node (node (lf 6241624093) (lf 126456051843126) (lf 6241624093) (lf 6241624093)) (lf 68723570810909) (lf 1008927827197329564) (lf 3326217)) (node (node (lf 125906229502117) (lf 15033401440) (lf 125906229502117) (lf 125906229502117)) (lf 55531042054213) (lf 1892455) (lf 3522871)) (node (lf 11879686309) (lf 7315529805) (lf 132507057823949) (lf 3342701)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452267) (lf 7449731143) (lf 110621361574202983892762670)) (node (node (lf 118208171548823) (lf 100065759117336) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023593) (lf 136903762026649) (lf 1711436585126035516)) (node (node (lf 12819112095) (lf 116561118134336) (lf 12819112095) (lf 12819112095)) (lf 69823350956063) (lf 123710025195727) (lf 3211543)) (node (lf 1384489) (lf 12027664488512367419398) (lf 132506789388457) (lf 3490121))) (node (node (node (lf 9961593105864873607174) (lf 14362001413) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783081) (lf 53331750395977) (lf 62129856716849)) (node (node (lf 119307280507029) (lf 128654135607336) (lf 119307280507029) (lf 119307280507029)) (lf 136901614182553) (lf 122060556427418) (lf 17114603713)) (node (node (lf 87045020344130017658339344) (lf 119860995244116) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105015911309471) (lf 53332690051105) (lf 3522851)) (node (lf 6789194545579406164104) (lf 114912455614661) (lf 131407411765419) (lf 3539287))) (node (node (node (lf 1712273) (lf 12080783412) (lf 1712273) (lf 1712273)) (lf 103915996881045) (lf 186923151433796) (lf 2040023)) (node (node (lf 102815008792731) (lf 131953475846196) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 68725718556749) (lf 3260675)) (node (node (lf 29140078338083) (lf 123159932829786) (lf 29140078338083) (lf 29140078338083)) (lf 12953559225) (lf 195720318328900) (lf 3326257)) (node (lf 1417261) (lf 13893214411) (lf 68727060930637) (lf 3391845))) (node (node (node (lf 99516339658901) (lf 15033573472) (lf 99516339658901) (lf 99516339658901)) (lf 35737953558581) (lf 188022797295638) (lf 2040025)) (node (node (lf 14832345243) (lf 12214829110) (lf 14832345243) (lf 14832345243)) (lf 106115557187765) (lf 53332690034775) (lf 3260685)) (node (node (lf 125356406571173) (lf 136354743648356) (lf 125356406571173) (lf 125356406571173)) (lf 13758963909) (lf 196819494158374) (lf 3309887)) (node (lf 15906218149) (lf 14027432139) (lf 1080994218401956012) (lf 3342703))))) (node (node (node (node (node (lf 73733) (lf 3482023) (lf 73733) (lf 73733)) (lf 4228259887) (lf 14832771277) (lf 62129856897103)) (node (node (lf 116558702772373) (lf 15704342545) (lf 116558702772373) (lf 116558702772373)) (lf 35737953558553) (lf 119311441764553) (lf 1024091)) (node (node (lf 14832607389) (lf 117660227125306) (lf 14832607389) (lf 14832607389)) (lf 106115557138605) (lf 69825498701903) (lf 3244303)) (node (node (lf 56628540153895) (lf 15436054630) (lf 56628540153895) (lf 56628540153895)) (lf 15369674949) (lf 1071984270166769830) (lf 3547567))) (node (node (node (lf 109962438246537) (lf 3359103) (lf 109962438246537) (lf 109962438246537)) (lf 1450033) (lf 13893198023) (lf 140203907735783)) (node (node (lf 117659959279767) (lf 128653061865496) (lf 117659959279767) (lf 117659959279767)) (lf 101717107974297) (lf 8265118743802991411352) (lf 1720444884026638398)) (node (node (lf 12819095703) (lf 128655746220096) (lf 12819095703) (lf 12819095703)) (lf 96114251527134608856825886) (lf 140202833862815) (lf 3522841)) (node (lf 10920724715757726105608) (lf 118211393167559) (lf 136905372803241) (lf 3375445))) (node (node (node (lf 1695903) (lf 1187847) (lf 1695903) (lf 1695903)) (lf 132504104607913) (lf 114912858317001) (lf 1657386792527724592)) (node (node (lf 6789122479188201341064) (lf 100067638165556) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228358203) (lf 53332555817045) (lf 139654621692128)) (node (node (lf 106113677893785) (lf 131955623329876) (lf 106113677893785) (lf 106113677893785)) (lf 9371810785588483047582) (lf 1585320401457250336) (lf 3211559)) (node (lf 8560118009301034107016) (lf 119310502125705) (lf 130857655943338) (lf 3162463))) (node (node (node (lf 29138736029715) (lf 12885426193) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163456660) (lf 121510599237781) (lf 1892567)) (node (node (lf 119857371906203) (lf 105565330604086) (lf 119857371906203) (lf 119857371906203)) (lf 68723570860085) (lf 123709890977997) (lf 3482023)) (node (node (lf 55528894308389) (lf 136354072559706) (lf 55528894308389) (lf 55528894308389)) (lf 1630405) (lf 130307766132901) (lf 3506485)) (node (lf 4094009381) (lf 14698537163) (lf 110016824881924623630434348) (lf 3408231)))) (node (node (node (node (lf 73735) (lf 3375481) (lf 73735) (lf 73735)) (lf 7449600047) (lf 15906611405) (lf 69826438324327)) (node (node (lf 30238650343447) (lf 16644186232) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136281) (lf 123709622509721) (lf 1040443)) (node (node (lf 6375612447) (lf 126456320278586) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 52232909938719) (lf 3358995)) (node (node (lf 88858040197222780681601030) (lf 15704490090) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 125908377247941) (lf 128108608659625) (lf 3342661))) (node (node (node (lf 1286289) (lf 3506559) (lf 1286289) (lf 1286289)) (lf 62126769446957) (lf 16040714439) (lf 131407411994831)) (node (node (lf 18143619751945) (lf 98967321215016) (lf 18143619751945) (lf 18143619751945)) (lf 106115288703129) (lf 6376104027) (lf 17114587327)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (lf 106115691405471) (lf 140202699612367) (lf 3178785)) (node (lf 92919941079177) (lf 1035945575865450695) (lf 9150666052579048063144) (lf 3490133))) (node (node (node (lf 139273) (lf 14630469639) (lf 139273) (lf 139273)) (lf 33538930286629) (lf 132505178579145) (lf 16175177905)) (node (node (lf 7969822190145161576584) (lf 116560312827956) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015911211163) (lf 68725718605909) (lf 1144050660901912768)) (node (node (lf 8265006124671624773776) (lf 119861129461846) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356162593) (lf 15101305049) (lf 3457321)) (node (lf 102816082665643) (lf 8560262142083443769540) (lf 68726792478821) (lf 3342687))) (node (node (node (lf 46732801122323) (lf 14227767313) (lf 46732801122323) (lf 46732801122323)) (lf 1396149973103861782) (lf 120960776315028) (lf 2039929)) (node (node (lf 6241394717) (lf 119858981978166) (lf 6241394717) (lf 6241394717)) (lf 68723839311917) (lf 123709890928845) (lf 3178761)) (node (node (lf 99517413531813) (lf 128657893703776) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 127558718357668) (lf 3424567)) (node (lf 11611234469) (lf 1679437) (lf 132507057873069) (lf 3539303)))) (node (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 6376005711) (lf 69826438291503)) (node (node (lf 47832447049751) (lf 17046839422) (lf 47832447049751) (lf 47832447049751)) (lf 66524279119913) (lf 123709622493337) (lf 8389501021)) (node (node (lf 6375858207) (lf 12483264570) (lf 6375858207) (lf 6375858207)) (lf 35738356211743) (lf 105785658228184424664121374) (lf 3195157)) (node (node (lf 127005875314855) (lf 16644014200) (lf 127005875314855) (lf 127005875314855)) (lf 56630151028807) (lf 128108608430249) (lf 3408201))) (node (node (node (lf 1679517) (lf 12482723845) (lf 1679517) (lf 1679517)) (lf 91882494649641645491191824) (lf 53331750412361) (lf 9372026984762097385646)) (node (node (lf 10330428900450345582600) (lf 109962437656616) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 136901614280857) (lf 121510733373595) (lf 17114800321)) (node (node (lf 53328528777241) (lf 13422788680) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117039) (lf 9371954918370892693662) (lf 3359011)) (node (lf 97318121808009) (lf 1477224663142154308) (lf 7315742763) (lf 3424599))) (node (node (node (lf 1187977) (lf 10201735192) (lf 1187977) (lf 1187977)) (lf 1387139475112755220) (lf 8855446076609906966672) (lf 8892402629997261095088)) (node (node (lf 10404224882845128286226) (lf 125356405981236) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855787295844155546) (lf 53332555767837) (lf 3195139)) (node (node (lf 1351717) (lf 136353804124246) (lf 1351717) (lf 1351717)) (lf 11806208974138999439392) (lf 15101206689) (lf 3178801)) (node (lf 102266259734699) (lf 8560262142083443769480) (lf 68727060930661) (lf 3490145))) (node (node (node (lf 46732801187861) (lf 14630469649) (lf 46732801187861) (lf 46732801187861)) (lf 12282290327) (lf 1761367) (lf 25233924152)) (node (node (lf 10805813403) (lf 128655075131446) (lf 10805813403) (lf 10805813403)) (lf 95507501207548606221221916) (lf 1008927827197264028) (lf 3178765)) (node (node (lf 98967590600869) (lf 139653010145376) (lf 98967590600869) (lf 98967590600869)) (lf 55531042086981) (lf 61029808136231) (lf 3391803)) (node (lf 12685025453) (lf 6241755205) (lf 132507057823917) (lf 3162479)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226791) (lf 7449862223) (lf 132507192090855)) (node (node (lf 118209782161559) (lf 102264782405656) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023577) (lf 136904298930377) (lf 2089087)) (node (node (lf 14966595743) (lf 117660629778496) (lf 14966595743) (lf 14966595743)) (lf 34638576148527) (lf 140202833862875) (lf 3277079)) (node (lf 26940786663461) (lf 12027736546106405347334) (lf 136904835899593) (lf 3195211))) (node (node (node (lf 1302673) (lf 14630469637) (lf 1302673) (lf 1302673)) (lf 132503030849705) (lf 62128917192781) (lf 62129722499121)) (node (node (lf 88520954929289) (lf 131952670539816) (lf 88520954929289) (lf 88520954929289)) (lf 9150449853405433594024) (lf 999920078253801626) (lf 16712081633)) (node (node (lf 87046200935750735069642768) (lf 123159530176596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866551) (lf 53332555735073) (lf 3178789)) (node (lf 8560118009301034123428) (lf 128106595147973) (lf 130857723322570) (lf 3391835))) (node (node (node (lf 1543675923) (lf 12214255633) (lf 1543675923) (lf 1543675923)) (lf 103366442524836) (lf 186923151433748) (lf 2039991)) (node (node (lf 120407194837147) (lf 136351522422836) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026805) (lf 68725718556701) (lf 3326211)) (node (node (lf 55528357404707) (lf 125358956118106) (lf 55528357404707) (lf 55528357404707)) (lf 12953559217) (lf 195720318328868) (lf 3375413)) (node (lf 3288703019) (lf 120410416455883) (lf 68727060930605) (lf 3424613))) (node (node (node (lf 117108525703317) (lf 15301640209) (lf 117108525703317) (lf 117108525703317)) (lf 31339772813353) (lf 188022327394326) (lf 2039993)) (node (node (lf 10805813397) (lf 139650191573046) (lf 10805813397) (lf 10805813397)) (lf 106115557187757) (lf 69825498701915) (lf 3293453)) (node (node (lf 1368103) (lf 15301836900) (lf 1368103) (lf 1368103)) (lf 14295834821) (lf 1612349146650951718) (lf 3350935)) (node (lf 15906349229) (lf 13758980293) (lf 1080994217999302828) (lf 3375473))))) (node (node (node (node (node (lf 172037) (lf 3506545) (lf 172037) (lf 172037)) (lf 7449485359) (lf 15906513101) (lf 62129856897071)) (node (node (lf 116560313417877) (lf 15704662122) (lf 116560313417877) (lf 116560313417877)) (lf 66524816023607) (lf 136903762043093) (lf 1024059)) (node (node (lf 1302559) (lf 119859250413626) (lf 1302559) (lf 1302559)) (lf 106115557138589) (lf 69825498701855) (lf 3260687)) (node (node (lf 56628003266595) (lf 139653412798566) (lf 56628003266595) (lf 56628003266595)) (lf 117111747322053) (lf 132506789404901) (lf 3178821))) (node (node (node (lf 368669) (lf 3383707) (lf 368669) (lf 368669)) (lf 62125695688745) (lf 14966972619) (lf 140203907735759)) (node (node (lf 1253401) (lf 136349643374616) (lf 1253401) (lf 1253401)) (lf 106115288719529) (lf 9150593986187843240088) (lf 2089199)) (node (node (lf 14966579351) (lf 136352327729216) (lf 14966579351) (lf 14966579351)) (lf 96114251522628260181950494) (lf 122610245099727) (lf 3162395)) (node (lf 10920724719606218145800) (lf 127007486189767) (lf 132506789159081) (lf 3391829))) (node (node (node (lf 1695919) (lf 12482723847) (lf 1695919) (lf 1695919)) (lf 8855234388183685070992) (lf 123709085573321) (lf 16175194345)) (node (node (lf 7969714099905612644488) (lf 102266661453876) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455803985946) (lf 68725987057755) (lf 139654621692096)) (node (node (lf 123705863938201) (lf 136353669906516) (lf 123705863938201) (lf 123705863938201)) (lf 9371806279240076607646) (lf 1585320401323032608) (lf 3309863)) (node (lf 1400875) (lf 128107132035269) (lf 1941613) (lf 3211615))) (node (node (node (lf 46730922074131) (lf 12886089792) (lf 46730922074131) (lf 46730922074131)) (lf 1499191) (lf 121510330671253) (lf 1892535)) (node (node (lf 1286173) (lf 109963377180726) (lf 1286173) (lf 1286173)) (lf 35738221977645) (lf 123709890977949) (lf 3514795)) (node (node (lf 55528894341157) (lf 14630748250) (lf 55528894341157) (lf 55528894341157)) (lf 1663173) (lf 128108474179749) (lf 3522869)) (node (lf 7315234853) (lf 15772278987) (lf 110016824868412175078228012) (lf 3424615)))) (node (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (lf 91277957943850287122169894) (lf 8707854109071898132676) (lf 61030076833871)) (node (node (lf 47830836387863) (lf 1015825) (lf 47830836387863) (lf 47830836387863)) (lf 35737953542185) (lf 119311441666201) (lf 876635)) (node (node (lf 2080595991) (lf 128655343566906) (lf 2080595991) (lf 2080595991)) (lf 35738356244535) (lf 69825364418639) (lf 3391763)) (node (node (lf 88859811084653856798556166) (lf 139653681234026) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1026937276964864197) (lf 132506789404873) (lf 3162439))) (node (node (node (lf 1417361) (lf 1187845) (lf 1417361) (lf 1417361)) (lf 62126769446953) (lf 16040845519) (lf 131407411994799)) (node (node (lf 10330428900450345598996) (lf 100066832859176) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 136902151184565) (lf 12765570287955624935450) (lf 17114718399)) (node (node (lf 53328528793625) (lf 119860189937736) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117051) (lf 140202699612319) (lf 3211553)) (node (lf 128104447402149) (lf 1646665) (lf 9150634525732254580904) (lf 3539285))) (node (node (node (lf 270353) (lf 15704342535) (lf 270353) (lf 270353)) (lf 33538661720085) (lf 132506252353741) (lf 16175145169)) (node (node (lf 7969822190145161560200) (lf 117659824472116) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855787295844155546) (lf 68725718605901) (lf 136355549806784)) (node (node (lf 8265006124671490523280) (lf 123159664394326) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 11806208975238779568176) (lf 15101305041) (lf 3522857)) (node (lf 129204361732267) (lf 7969930299079227113608) (lf 59930565189709) (lf 3375457))) (node (node (node (lf 29139004497941) (lf 14228267092) (lf 29139004497941) (lf 29139004497941)) (lf 1396146674501730326) (lf 118761551593620) (lf 3080313)) (node (node (lf 4093878293) (lf 123157516910646) (lf 4093878293) (lf 4093878293)) (lf 68723839311901) (lf 123709890928797) (lf 3211529)) (node (node (lf 125905692598437) (lf 131956428636256) (lf 125905692598437) (lf 125905692598437)) (lf 46734412161093) (lf 129757741613220) (lf 3473719)) (node (lf 12684992683) (lf 5436448837) (lf 130307900350669) (lf 3178861)))) (node (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 7449747535) (lf 110620845065368920025317422)) (node (node (lf 84022336846697872777953286) (lf 92369177608216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279119897) (lf 136903762026697) (lf 8389500989)) (node (node (lf 10805829787) (lf 139650460008506) (lf 10805829787) (lf 10805829787)) (lf 69823350956087) (lf 105785658223678075989245982) (lf 3227925)) (node (node (lf 126456052383911) (lf 139654620758136) (lf 126456052383911) (lf 126456052383911)) (lf 56630687899719) (lf 136905372803301) (lf 3424585))) (node (node (node (lf 1679533) (lf 12885426181) (lf 1679533) (lf 1679533)) (lf 106114751783085) (lf 62127843434569) (lf 1974385)) (node (node (lf 88520954929301) (lf 116559507521576) (lf 88520954929301) (lf 88520954929301)) (lf 106115288604825) (lf 122610245001371) (lf 17114734817)) (node (node (lf 53330676293661) (lf 139651399532616) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117023) (lf 1843297) (lf 3391779)) (node (lf 128104984289445) (lf 1477224663142154248) (lf 131407546245323) (lf 3473751))) (node (node (node (lf 1319057) (lf 11275477032) (lf 1319057) (lf 1319057)) (lf 1387141674136010772) (lf 1744981) (lf 2089209)) (node (node (lf 10404368998033204142098) (lf 126455917625396) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366643761306) (lf 68725987057741) (lf 3219847)) (node (node (lf 29139809902627) (lf 14362312790) (lf 29139809902627) (lf 29139809902627)) (lf 12953575609) (lf 8302034753247350751392) (lf 3211569)) (node (lf 128654538801323) (lf 8560262142083443753096) (lf 62129722662989) (lf 3514795))) (node (node (node (lf 83417800140907063963435012) (lf 14630920282) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 855785096552431766) (lf 52232641372183) (lf 25233924152)) (node (node (lf 10537361557) (lf 131953610063926) (lf 10537361557) (lf 10537361557)) (lf 95509714830349899919622172) (lf 1008927826794610844) (lf 3195149)) (node (node (lf 125355869667493) (lf 128658162139236) (lf 125355869667493) (lf 125355869667493)) (lf 11953868503918762827780) (lf 196819964190790) (lf 3277117)) (node (lf 15906250925) (lf 7315497029) (lf 1080994218402152652) (lf 3285391)))) (node (node (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (lf 16040452263) (lf 14027448523) (lf 140203907735787)) (node (node (lf 117658348617879) (lf 105563317338136) (lf 117658348617879) (lf 117658348617879)) (lf 66524279021593) (lf 123709622395033) (lf 8523735135)) (node (node (lf 10671579287) (lf 119859653066816) (lf 10671579287) (lf 10671579287)) (lf 69823216705591) (lf 123710025195679) (lf 3375385)) (node (lf 22542605918217) (lf 13893181639) (lf 136904835899561) (lf 3178833))) (node (node (node (lf 1433745) (lf 15704342533) (lf 1433745) (lf 1433745)) (lf 106114751766697) (lf 62128917192777) (lf 1657386792662171728)) (node (node (lf 88520954912905) (lf 136350717116456) (lf 88520954912905) (lf 88520954912905)) (lf 9150449853405433594008) (lf 120960977551514) (lf 16712081601)) (node (node (lf 87046201075363972919820304) (lf 125358553464916) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200551866543) (lf 1585320401457348688) (lf 3195173)) (node (lf 8560081976655523119240) (lf 128107132035271) (lf 130857723322538) (lf 3195229))) (node (node (node (lf 1812127763) (lf 12215001142) (lf 1812127763) (lf 1812127763)) (lf 103366442524820) (lf 186922681532436) (lf 2089191)) (node (node (lf 120409073885339) (lf 12080611380) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026797) (lf 105180088500219139439820828) (lf 3350935)) (node (node (lf 55528894275619) (lf 126458467762266) (lf 55528894275619) (lf 55528894275619)) (lf 12953559201) (lf 195719848296484) (lf 3391797)) (node (lf 7315234859) (lf 14698520779) (lf 68726792429645) (lf 3457381))) (node (node (node (lf 117110136316053) (lf 15302008932) (lf 117110136316053) (lf 117110136316053)) (lf 31339772813337) (lf 1540282755446259734) (lf 16712016057)) (node (node (lf 14832378013) (lf 105565599039546) (lf 14832378013) (lf 14832378013)) (lf 106115557187741) (lf 53332690001999) (lf 3326221)) (node (node (lf 25841275035683) (lf 139653278580836) (lf 25841275035683) (lf 25841275035683)) (lf 15369576645) (lf 1612349146650951718) (lf 3375425)) (node (lf 8707709976289488486564) (lf 14832738507) (lf 1957999) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x203c370881f0d361a0c34285c7110e2d1443b4b4b9122138c3428876969317542ad4b438cae198c42f802d006213d417d886711220b6c44686cf050e130c5a18b478ce6203c370881f0d361a0c2e38887168b0fac2de4b438c3e2b725a0c05700aa0ad424d8b1e967f05542ae46e58f6e1b943f4857a967b04e45748b3b965a150259cc6b511192cde2e3856a966b0a04599c66310bd2cc63548b1c965f1a1c4314b2d95161f3a595c18504dd2ca641387fc964f18d42de4b258d022252591c30d05b60d8a590c05700aa09e4140828d10b621542448b1f80fe033a58ec89516371a0444847d1949e1f4258cc6010aed2c5e1be83ce95cb0e445724b1380c62c4a58ac2bd00fe0b02589c36d08dd2c460b2855c951f2a3c3b44b0f8b8e156a50aca1500752c3658386e38dc619ba585c07304a92c260c28578960f10fc29f476d90261db2582c8290fcf204c3f34b0380e62aa2580c05700aa09e414b8855013a033257fc0eb0a812bf60c48578952b0e4454a4afb8f721f5c3b84af9872e0dcc23c89db08b52bde0318aa9955219ca57ac29d027219cc2a086e38dc62042546ca8d08b92bce11781a695e30e441e74aef88f62bb6545880c95d700f401680e495d3024423d4ae395c6094a573c22f0c812b962ff857695c72a2c3ae4ae1953e282256fca2311052b76341888695b72a7c2ae4ad98cee27fc2ae4783853a19d2374c6e90f052b5e35a889495ab10fc322419580b201540ca81ba86e30dc42ad419f833e02c2569c091061e09b2568c08504c52b3e0c2857a8b9f173c1ba855a959b1da4413871e959717242ad46d7826601bc05746d58dae1b52564c1370e071c0c01d4ac7851a09ba562c1e10c892b0e048847c958307940f08354957f024413749bd904e26f255ec315012a09b255dc131062a0d4a55cc2b303892ade039845e956b0a4c16e82508deb1bd40154ab3910e1a0c4484ab180e61172557c3730ab52ab654f855a94730a5c33946d39472156a368c6d30da12aae1cb84789553205c373845c954f01cc12947df86e6156c3ef845a954b2564243894a95470adc0a480cc95232a443af4aa1852619ca54fc9ff0cdd297e52f866e953b20143cc4a9b902a19ba54cc4fb0a812a5e517880e952b1bac3d884789527085c0cc4a9190421d22547c8270fb11ed640987b4951b276c23c4a8b904e1ec2544c1f904c1288611781a89077282c3ec4833907602444198a210cc6210a543c7070fee1de2542c1710b3615aa511c3970aed20ee41d866114451f1640d87c494a7002c0038a5295070bec12e470b8f9a1b7e01d86df0e152a063d388210fa129fe2f980388e9f1ba43a7474b90261d2a53eca39141129ee00580090abd29e61c58568935726ac3b04a778c0615da53ac3970af529ce301857894e30cf41694a6f94d21d22536c21d00911b8e37187d294d720843af4a6990421f6a533c7d70e4529962768a63870e11a2530c769104e1dfa52fc6e310211c9e40d872694bb2044409878094b704a41a24729903a1ca252cc5d50ab9295e1f584be94ab20544fb85788e9b1b943a64a5389a61182528c80f149f208440f4a4d8016001c22f4a4b938e1d72524c32f136d287650e81a4948b29143b44a4794220942522c6eb101a19ca521c3eb0981290627184ba8ecf1ba43b34a3f8f4e1b8451ec80f0ce528ee33a880f10421d7c12a46e78dce1eb251cc45f0fbf1f7c40287aa946f095451ac7ad14671f5c3b24a318f2a28be41087a6945b27c43b14a2b901a20964138824945315dc513ca0b1019289640888131001288e4218a218d02210250eca1d0e99287e1c583d68f371b9c3cd4a1d8dca286e40a867694330e6423c841d0aed285e3da881310512856382879190161e42284c509073211e2509c3910aed284633a89fd93fa1d7a507c2e504a1283613e818504aa15ec3ae8a0b904e1f8a504c3730abd281e2b6856b081617d401c49d993b225b43418972940b100425f4a0386da116a500c39106da0daa4ffc7db13fb208440749fb812a27e604989b093ef20143f449d993b225ca4fac1550add27664ec868507d6256a4f9c32d05a527c637287de93df024413649eb86e6116a4f3c18504d5276e4f387b093b327944f589db03a6074443d89730d0a256c07080df13d2276401c84b913db10342de49eb93d613044f049eb93b6074c4f0887b13ca27a6297852d00911b5636a800293cf1bac3d249cd8006059c4e649db90f627744ba89db13b2279c2e249db93ba25d44ed834105b1279e1f589e093cb27744ba49e38b7e17140fe84010071276e4f0887b01c20fac2e289730d02276a4f0c95b13bf1a144b949dd8d0225ca4edc97513b318cc31880488e071c0c4ebc02b13ab1b5c37b49d38c0215e2368c6d1000527461f585c2939f000c4e6c02b0da2206c37a49cb8cea2726135880d138f209c3b449c193821c024e2c47913871ec4375880d0cdd270640d879e937f1bac1cb89bd8fc615da4ddc3e9137314b425c49b785f60b4a4dac39f13670f941b549b18312062c4d7c00300761b5440e8702935b1c0c01d49ab8dc6208a4d4c3670b79269e1c2846e934b01fc23749a3850e19ca4cfc99f1339268614988e4933f267c4d0817111ca0a6c45749a1933e0a2c14381711165267e13c825d133b266c47282931189266e14082871191) (q (ReplayFast.packedGroup 6 0xe64048847b0a0626c403280608cd72954338460982fa11d43c5894b0cd61654304478b869221b4424869d0d72197c4a28bcb12811e26118802b13aa1d5a391c9450d722e6a380c80b0f151bde01586f7103a1d5c11886a3840a080c135438983a60b420dac81d0f1104fe5d588e917620b0c1c48bcf128e19bc40a880d100a209c40187e90ed21ec440f836106ba0b4c09f8bb9119a0a041918a9311420244136826f036a2e6a304c5ff0d462f020dac5a1048a25141128475069221b4424869d0d76197c2538941179a2f2c0da8b370c810c8e07b8086827f207c1ae8245128a0d8411f8225175623a45d88bcf128e11d41c4866f102e1f5c391880d104e1ec43b48815100a200c1a482c310da212449f87db04be23341408a9311420244136826f041205f45db894b0cd60c8c2ca817b0382005456380b100de2f1c29b813f12921cb42ea881b0c821c04304803a978311fc1c88584976f0d2443688490d3a197c4a489410baa2f2c3204a93803e03123edc81f06ba0b4c1228945179e251c337880f10421f6c07b808717822a0a40fcbab11d22ec45e78947071219bc40b87d70e4620344138769101e20843af886f103e24fc2d08bb9119a0a0454988a1012209bc0be81c3176e2b1c5d7c12d06c52a4e2d0801f038a070c0aa816f04aa094403182db018a0b440a2821703ae00e42f78ba2903f2e6c5d588e917622ebc4508091179e251c33788170fae1c8c40688270f62203c410881f10de1ae435d8a93128a252449e814b158e175416d869b0a7611ea5d7cbcf128e19bc00f8b9b1527203c41087db175621bc35c865f0d4e25144a489410baa15745d781550c0206ec4a18a9301f12f3e32b8b9a979b2f2c321857708660e441ea4bcb978a15d408a847e9793007c25080cc977b09bc0aa817d0379285e50b8ae8958f005400f88a101220a340594389976211d45d58ac7177a2eac2d0886f12922e7c17f82fd00720e242b485ef17592b1e5d8847517562ef45638b9a973f0d8c08c80a4958f24fc5cf8089175623a435a86b9128e25144a485d50cde203c4068821104e1f6c3b4855d02aa06f40e2817d003e2b1c4504b9f97562ec423a8b9f177b0d745de80a4973f16a44a385951282169c4a28089175623a45d8847506920b0c0cd886d10922e844a586bb129224f42ea866f101e20544068821100a209c3ed88030ed215740aa8a83119a0a04137826d02fa062c0dd801f0146041c5e28b9e978f251c49e850115df2bbc3374bc58c0a181c543c03b150e0c925e1c3e3097127064e0803a978305542ae85d512912efe0f6817a82970b4c0a58362977b047c1694bbb86fe15a25dbc2db06ba2eda5dcc17115052ede1288bb582aa06f25d8cbb117352ece1f584b89763198449c4baf901e205441088050fb6200c3f4855d0c8215e40aa822502fa06ea0a5c11701ea052a513ca270cdd2eb634189429757198c5cd4ba986da10cc1e74b298c7e1f8e59487e2974f20142ff87e90af92e96280847a8fff293c3ff4ba3871215a25d0c681129103e616c82d101f2278a53fc2fb06c517e62fa8a7e8bef17dc01b85f8973f175431f86410aba10e40f0823100762e243aa478f90361e3a5cec6b5173725245ccc68112952e5e1cb866f15da11fa5cac4ff0a8a2e4e2098478972310fc30085cb0c7d2e3e3388a270af52e36187826a970f05945c38b109717195c33089549713206c3804b87945a094241dc5771076156a3fac81b0fe92e160b082e704a12e0e05280cc94630dcc1da8a3108b52e063588b2496ff05f42bd4b7d845e191256bc68115ad2da63408b688dd7016c02a8391072e1baa56bcad710cd2dee32b8894943f125c50f47a990261ea23eec8130fb92de63598b248f2f204c3cb4b6796ce2c723b9c7850ee528a61438a290ce52dde514866e96cf2d9c4484b758cda1b125b9c5d5155d2dc615b836296df10fc09c854696db0e5c5b5c4790aee27dc3db4b2186fa0f5a580cb211602217a5b4c89516cf1e9c5974a1f8b3a287a5b2c36d16b12d8e23c8b6195da19da50fc05b00aa287a5afc80510052d761cb8b5b887e0ed25acc66f16af2a5c22d4b55872e2d4e5838b2d08f128ce0b8858d0ad91eb63d68a3304a52d46048828515d20c5c57d826c969f271c3d24b4384da27ec13547058e0a00ea312c5ff0c4a2b7a575c091133f0e5c23e47d58fae1f523d3c6ab09e91bae1e7886a89eb195c27a46e186da156a27acb4300b2015401f8031005a22343d386b90d6e224443384f515ba187c331865f05a6217c44184b5050e06642de86730b8e19242f4880d101e21fc37586e10fc61f6c2ae855b02aa0db40df836b10ae0e4456747a7968600fc01782d103ae1984331803d16860b4c44686a70cbe220c57580a5096a21cc02c8057006200bc2de85fd0f4e19c413c8363133d1e9e01780310bfa217c422882f009600b4406880f0dd61b843d887e30f4e1aec27b838514320dac1c8857b13f611f23d3c8910b8e130c40f869b0f4e00bc01885fd00ae015443386cf05d61534271885b10de117403180c704be098c0b882c0969b1a144484a5194a21a6a5a3c37d0b55284e509836a968700c4017802d1686216c18586b50d76223427a889105b6130c33186a710be0a045a34b4391220b6c26182fb10ce2d0c359888d0cc61a9c42f82870ce2) (ReplayFast.packedGroup 6 0xdaa612cc25097130b62f4856898571354614c07508b9309e21f8b0701da1512612c123097d308e09d86fb0e6530862a283f10a81307e07b8082939706144e54c1d86ce12e2601cbe713592fbe2f087748c2f0fec229460985c204e41a845d390b6012211ac673102e1f5440a874d101e28bc26989ad072600ec60189d70eaa1fe400085db0ba60fcc1fb82350c2e151c2308be317dd043e269860880bf043c02f80d68f83137c36e87c0942328441294c1b80ba11ea60cc72f135a04ec60bc4350a8920ce0038005106602c260ac38b0ae1304e1c584689823055c4e74c0f870a11a2606c10b0a81302e09d8b94981301b422e4c07883611e2602c393135a2f9c554845b06ea1bd403586d4980726b45f38aa900ce1b523a4c7490345300600d81a497ff24ac18788fc97fb1eb422e4bfb809a01440d44bf9840e082c0d14bf78e0a26b45f386d917eb01b45544bf382620d425f8c07504a52fbe05681a697db17c42b743b9802e0ee25f5c5870ad52fa62eb843d0c7d132e2658bce97cf135426889d6946f01cc51b8ab097cb179401587f2962705945348a6b0abe2c4c12a4be3830606044d74be1852a19ca5efc56d0ad207ec0ba4bdd845e0d3a5edc989087e24c254ac673152a20325ecc5970ad52f5e1c2836a90ef014c027854481d321dc024400386f2000c3c640d58212017c07480d497ab1a4c4b44bd382761b743994bd189a22f3e1ba845a979b24ec27d893897972f2c14d829311592f2e459829511912f265e4828b052a23125e4c8ad050222ba3dfc2dd0f7d142e346868b120d13f65e484fd12b6142c4a744fd89fa14044a64bc992ea256427d8968978f073c2e04423884610ac1ea4bc5887a10e43814bc181020c1c12f4bb9812211fa5dbc367097d2ec647a85cd11e12eb64ba84c712d12eae39185bc884f011c21385c50f0a07525cfc6870d06243a5cec42b084e0daa4bcc6850d06258218fc311063e2392424c849131217344bc4b899186261c56788fc966310bc31a8b03808614d257dc6470c9216f2563c6870d02245a04fc127013d2a1e23d8afb04dd009602a8024912f2a1c4578285112d2a1e14c8283113521262e585d512ed209e451809111d92086237810308d11fde59884e90fed2076342880b8d0e241a1c0c367070220162de87850bf91fde25884eb0f0a00e23ebc26104be1f2e0fc81768f7f0a3c3dec16504a11ee61c2879d87d60daa3c2c5bd03e217123bec1ed02e91dd60b1855c8eb70844424401b809a006a00cc04d00310076026801c8037003400d4019801a006200ec00d003900ae3be802a80071df400147538efa1d6a3a1c77d0e851bce3be86f280771f2c01d46fb8fee1bea36ec7f70db91b6e3fb86da8db3202c36c474190161d0238bc80b0e2d1bc640586f08e7f20743df473b903a1e7239cc81d0e7d1c5640e87148e1b2084386473790421ef239ac8210ee91c1e41387068dff209c37f47098f0a1c22030c78500c11c963c287248e231f5c3dc4153900a054a107c753041d054e39c81528e1b1cdc0a947098e76054a383c73502a5018638880608dff1c34030403b8e1200ea37dc707007500ae37f802a8df31be401546dd8df600aa001c6dd00051b6e36d80028db31b640014a558c062f124fdc00f13f526c600889b093ab0a5c58146d785221b5a496c6011445233615d8bc8846b014411a423380a208ca09dc04f027504f6027813c80f3001c03c423180a208c20b4c00902d105ae004816a812f003c04b418f8022063a0c6c01103190e6e009839a873b004c1ce437980160de21bbc00b06ed110602984408037001400d4019800a0062221c05308850076002801c80ef001c03b48a1855e2a0a424c059109121b61558bb888a7016c229445580b61152123c059048d053e02b814e84930164124414d80ae0532424c1eb0491207e09c829106a1206e01b830a9027007c0664811888a0f3a401c3e90b791fa61f4862d0b7904fe09f832f17351f6e5d689488f63007c067476190261d823ccc5710f17055452347698bde16f41fe85688ebf048c16947238bd617b401c4393971200ea106c1f103ad04fe09f872282970834105826a827f2e8409f406f80de0bcc129413f973a251c09f892d02960adc4508bab11d20aac4668a39101a209c3d887691022204c3e9827906920b0c436884912961aec49e843f0cc224e4048826d04de08241c9850309fe2a1a1c9c54508fe04bc1c98a86829725245cc814b173a251c5d5813f125a21bc35d8949127a198421f89390cde205440288030f321fa43c5865f12820e5c5c883b7076a250c00a836d01f2074c0cc81c3044a2b542e385d50ad224fa0a5c94902962e6237ec02b0f961bf20dbca5f1001052e5ce89470c6e2eac474813f125a21bc35d8949127a10fc337880f102a2084402875f10061e643f486611272128c3c5865f128216ac1cb8b9117720ed41db8943119a0db400a80f90502074c0cc814b044a06dc56a85c70add052e0dd815504a2095416d8063173e032c0a5478b887e17fc31f85cb128618ac51189408e1f03ac2a34609898e24ea1adc08904dd04fe5cd813f04f22eac47482b9128e0aac4668671101a209c3b482b711422ec4048826d04de1ec440a88050fd2203c410870f06b60b0c436883910921aec49e86090cbe0b4c4a080d10aee))) (q (ReplayFast.packedGroup 6 0x2d9c29085568dd72034545880f145e015c02a86eb08ba11f40318089018d2f8e359888d0e16211402b8055009620bc246849f0cde21cc435880f102a20341cb8a2f13ee2a2c23c847d08ba0224089805d00c6031450c857b17c626c442b82a910bd2d3636f87cd0a29023e047851108f51e0e20e8c068e17354c42a88910a6e21140258b4d0d02225435d86b310ce223414e8783101a271c545866310be02445748c5d13de33ec08a86a18e161a82510c017053228826abc36d0ad12de65bc888c9aa335444334d55899a116a6a9cb6710e6224401f803d00821a1434180e9110e14645d94d5191221aec5924415882a107431f4d4f83aa17126a6c22f06a9352e18b89ee9a9301cc42a4d478b922b6a6a2c1e3069d27fe33789ff0abd289e513892c9a8727dc40a87829a8319bc4464d3f85d6094a69ec6b910cd313662684429a771e842214d39807e00f402084d3099a21ec28e80e89a6f17545564d2989f213ec6944d35833206fa3efc4d30fbd34ce30f88869a6329a43d94d2f8d0a03a2696c05700aa00f45c1417f844e05fc0d3460b8642182c3524d2b95162aaa694c4b901d1349e03f846c9a4b0f541b283d694ff016402b8a7e9a4717bc1c185bd085a0daa690c329180203dc4db4c018542097a0acc80d138e09bc049809104d6044440a89f70e9a15e41cb814b18f60e4c0ac86ed18011a8635085148bc71a0c5278a2f09a6116c60480750bc61a6a68dc26104ba040468d4d1f84ba347618083030071346e0fe80389a331b7c3fd4d1785a60b6408281ef007128961178671144a190268ac68111f9344e2068105007103d607a80e486e3177c1b84d118eb208c22b0c929122a2e3447d400b801600242b047f394d6293c517829305d633f46048683148e337c5f885e383ce27341fb802b0fe6178a565c67113fe2b2a687c08101c92a0603a8d0b15021172686c27b04d533fe21e84d119fd342e09b84d50a8133a608080829567180446c49cf845a1c0a264c16719d10e761b68673102e1f54533880d151620544fb874d101e29a423a8139014e115c29b866d108a012c01f803d105e0104238846900c612a405780b5075e023c0458ab301d213ec23c8b9515ea0fd426483770f0e1e343c786f3073a273c00e4ab388ea14dc559803d0082342c29a8bb29a170db423881390ce6205c5338063015e02445994b8784fa2e1a643cc8708b932d6140809100de2ba41368c5d196a09bc62f85751885342624c80829a0f12640634d0583da0752681c281148d2d462808b509a03144418d86a499ff140429f4cfd85d61a6a4e6c375139933e630e8584939f33d44e78bf919f133ee23e841908f5273e2ae8775139d33e65f189ad0346078c4eb4bf983062fe42bc4cf7811e11ec08680ae99eb058c4e7c159139d27f614b89fc99e7057c12a4cf1854e09da677c091015d33b654b845e99d729a45574ce985e2291a673c39719cb13ec23c4ce385d6291a670c139015d337e34a8b5899bb13ec23d4cdb89a6116a66cc3e90c4216f266bc4b919ab10bc2de47458e8a0632668c20919a1334e0a8825099a3080c1a74ccf945e27aa666c13915ea332e2a38415088533261178cc7887e190a662c33f05a1330e0368060998312242374cbf83a60b6265ec22106892af613d8abc982305846084bf185d22fc252ec67314ba0d4265dc4fb15d132e6175807309a62ff260bc4ff182d1eb603987ad156132de2ea869a996b19cc576caed08f90bde17b8cb38dba1dda658ca2f08bd292e5258252995f1dcc1374c0d8a063032656c09508f532ae4e3826e99531b743bb82f4943727dc50d4ca7830a0a2c33543f187de0fc422d4ca599460d4407680eb08b9328e0798ca181de117264fc5ff0d493276114814b0c81326e27d8b06993306441988276992f074c2df4c95862e09aa649c45904a932460b28ad8991f04a409182d4991b08bc0d14c8b830a068a3dec2eb0f792b8e0398ae315d1322654085408fa304e417585470fa21a6a643cc0902ce057c03a8c8586ea273a4edcae913b62ac2641c5e105da1a6a640c1670ab931fe2f885ef007131f603f825e8dcb1b9423e434d830a02441cb801715861edc3dd874d0e4a1dcc0d380b3069a09c263dc399135d31e606f84be98ef01cc3d6845e98eb13fc5dc4c73812222aa638c2d305b207bc1854c6f85a607bc16c4b8796222e1c0c287d905d6282c4e3857904de09ac0888a5498db18fc5128670841b0b4c16b8219041931ae0b8856a82670bbc099835498d309b462e83150725319e60f8a5698cb05c42f885ef04ba0984080803898c71a1c4ec8908939b057c4e64c5f8026275c62f4c61855a2a0a62fc419022a26b262ec26d041209ba62dc06504a5159e2d0801f07a515962b28567081d3166361892893fb01cc51c89fd04a5315e5b0847a966f055459b4c5580da1b62553c291154d314e271846c8a271c2c28941a582ca06925fdc05300a2190a43ecbfb02ca21f2628c36f0769313e009800f08f9313601587a29897081c10581a6989306042bc4c4785862b1c3468998986330c41da4c458a7e04342a34c43887a0fdc31f4c418b8616f410d81d4987f04dc0788540987b0e2c61c4c3b870a11c261cc48508d130de244846c986b176c31f49ab9356094a619c38b08dd2f160298bc498632a2c3c94c2f8722) (q (ReplayFast.packedGroup 6 0xa644418209007e00f4016804101061264061886b075a0e5c337881513ee287c2cd888b125a221c3dc8d2e943f0a64441820900b201545bf81c2901305c455c4807855609723d3c49b05762f8a3cbcabf10a90826104888d0532220c42b874b10be0a2c338881513ee065443f803f007a01043418685159e221c07483910f711d2e3318b2485331a046a8420990ae065443f8a1f10d61e9c42a8b250d621ad44458867053208221dcccaf0fd90826246887b087e005c025882f027208bc5be8801100e20243a587970faa1ba40d381a907720edc2a3854506aa0d4c099820903ca0fd462f47a78f4e2e0444547a7808200fc01e8b410ba6126c0ca887f143e21ac5b3848d10f610fc56b82eb051e2df4400876115be11b20cac19505f32c6c5bd42f599660be20cac88d05ea2154246803f007a010444887a70c6e17543678b3f0ba6065413c82b71922215a0cac041007e00f459f85d3091a1e9c31b86cf1122175444682f510aa2c6c44a855910f6016c02c805700aa012c4178b2f065e0d8c16d8d41101e20345348a4f14d6271c545869b0aba130c26984d709b205540b281670ab621bc36e885706da1c640e281bb02fa2c04591885f032a16ac6948499079d2c8e140826f04a6017403c4b0185ea2154334848910be2c045914b2f965e224259fc48d0f4e18dc367889105ea215458d8895055a2cbc53fc32f14fd297624c846c90b70dcc0aa846100c609923d3c88b11221e9c01f803d00821a0c342888701d21f7e1f58afa8f4f1e9c58d889500b601642e385cd1a6619523d3cb1b112a2ccc4468b1b112a1ae4433866f101e29ac5278a6905ea2154246887b050e1e9c34d84c309a6156c437836d15be11c23d3cb1b112a1ae4433888d050e19bc40782eb10b61f7c42b87a7180d1f7e53482f510aa016402a82b1167e07123d3c185171e061440a89f70af2106c58d8895108a012c41781591ab11786517845a89eb0ac424c807f0f610bd617a89f1102a2c6c44a866f073b195c44642f59636225401f802f09ea222c44885e10d62223456d85c70b9a221c30f85bf03aa0bd458d88950bc213d444586b90d622234246887b10ce27fc14e87a7073a35622f0c4f511162c6c44a8d3d02aa13d46a98883014e2c6c44a848d10f62114025834902721984331865710e6217c4468285012219bc406881710322a2c53386e9015e2b0403185e110b6098413182c105b6066c52e8355199a081418a875507260e6463a45e1891a21ec4488b1b112a198432b888d0cde203c527866310be0a1443982f50bc233f42ad84c30739178627a888b1636225444886b1111a123443d866f10321ba44078a6b053a177c2f08139009620bc0b282eb00de1f7a666c35106aa081411947df86a20d544eb82050eae08ca17ac4f511162c6c44a88910d6221bc246887b09a613d44458b1b112a012c417888d0cde203c40b8a2f0faa0bd42f085df0d72219c3bb89d70f4227ac6664777853a01c60388aa885eb123443d866f102e1f544078a4f145e134c27a804b105e1f7c2ae855b0d360dd40f2868708ba2ac403889d70dba1e843bb8ccd05e913d624686371636225427a8cb58cae1b3a27ac8910baa156c52c8b1b112a00fc01e80410d6a2234337880f149e358c341869b0d0a1a1c44382db03ca03a4431832f09ea32d42948bb2996b015c02c8b1b112a0cbc1b18d5311062234337880d1516271c40a8b5f101e29ac1b686370ab2016c02a88731a5232d442b85ad02ca0f4442d886b1a5a0e5c561885e996b123443d804b007e00f44178041055634e42e98cb510bd358e58d88950d6a223444885d50ab60db4246887b0986134c437847100c619846b1828d1665358e246887b0cde205c533880d151621cc331885f012202bc29d8ae89ac3181c1184d298722123443d803f007a0104439847906d234a2522ca4504dd2c8624b8b209abf134c4f54d5d82a215726adcd190c35354e58d8d518cbe225259ccb3910cd34e602c8057054e0ca41b14b2380b2015c02a80cd019e022456f8b2304d934b61508d2c99db0dd45ac4cb983c607a41aa4c9582ca27fa5bccced0cdd2d2e1488cb8962f0a6c3384add8bb21bd254ac283030a15e43f68773192914860cc81ba891b22445bc8b1d00ae2d2c02d848d10de2b7443584910aae13e435d852110ce34e454a805b091a21bc56e886b0922015458b4adf80c6094c03f885a95bb2b7458d88950d661484446866f102a27dc32f8ade9a731234437805700aa09e414e829310aa216c24a8b1e95bb224456e8d3911221adc5924d399aa20d2469c8d5311291486246886f10e6120c2904d539aa6356633088729aa71acc446866f101a2a2c5a5848d10de016c02b865f0cc61aa4441885f0aae0e5c24a8ac310a934e62ff8b4b091a21bc34e86c7092611a41c0c38507012d2e2468b4b10dd34b61948a7e891b22442468b2486df136c1b7845a97c7196c32e8d2c939f015c02a802d010e033a246c48d180d1c2e11489ce8dd717741168640891b2244385848d0d66223435b888b00ae1bac261805b1a72155c24f886b0cde2034545881513ee133434e8537072e2aac23e81130aee211402587830c0e2d32375cbe30dd6301e32f8882891b21cc246852097c71acc5ac888c8dd71acc446870b06da2f8c29086eb0cdd148602d805710e6) (ReplayFast.packedGroup 6 0x24442ea890a90df1a1c47f486b850a0c3c304486786e62d6a431c8db1566235a42fc10f127a13344ad4857908a130425c80fb10ab101427b4845883e0fec22a482f86ce130425c80fb081213da404c073052233823dcc10106151e9e1cb8373087e30c45554797949627ba3c5c15514b11d2e00f81c48bc7007c0e144f3843e00fa1adc24f06b513c62ea8b86891b0a146a5446184fe27ba213c5d119010f6e01680f700710f26278803509e50d6e00385e28013002467a434d8012273217cc283069908260098c7a83430f6c6914195852a324209ac27f15c501660278c2280af0a3c5c24055885e109a025c2a71931012610b81d480831a1c481403f805a012201ec02d14d900c62698a3e805f26645d28956805b00b41a4802f034221ac0ca887f101216742d085990b16223442b8bcb1116220c1178671102a1d3455c874b10be06140d181550ade0db41c583c9005a010401f803d005e174c42f827b111a21bc339880f06920af465889cf1a9100b658e8b39034221ac0ca887f0096215c2d0802d10de2ae409a402d8096215c4338891091a21ec0ca887f034221ac2d08041007e00f401785d300b2015c02a820909a6171c337880f101a28bc53589c7005a00c442f82f910aa0adc0e281c302aa05f412a806306b62a4a17cc041007e00f401785d3032a21fc0398b0b08c205541b6857080b706640e14031808200fc01e802f0ba61a1c431819510fe068443585a100b201541538d39038a0b6c3c5402d891a21ec2698041007e00f401785d30cde203c4068a8b145e00c4016845709ee065443f81a110d6168402d805504f20a5c42a89cf091e34a43d3404b80962244246887b0412171c09a886f09a6065443f856906da2d5c020803f007a00bc5f085d2826b0684435819514f221fa025cb1d1122065443f81a110d616644458041007e00f401785d3052a162c4418671101a271c331885f030a09bc1358111108a012c3438134846b0e2c238413594aa329a017c02f05f2223411a8857026a0a6c433413585f222340178135046b00bc13c81a110d6065443f805900aa05c42d081c4826b215c1458b2310bd00be3dc886715be1ee4433819510fe0684435805700aa223440485a10b32162c42b888b110619dc40689c7005e2b5c43788911646217c0c2813510aa123c1568a1e826b19dc40b87d5194e08242ee848d10f6134c422804b105e181430386390a7e151c0868135046900be4398b2f0bfe1ee44338809111a065443f81a110d616644458677101a2c742c588830c02221c55c85bf138e168442b8b2310be061401782ad0f2d00be01f802f14fe0752597c7b910ce2024446819510fe0684435858b1106168442b8b23194e217a591cd2d165d20260d0886b032a21fc1bf8808947f28fc22d4ad796ce06844358195187a21fa44ac06304bd1ee656b885f05f22234246887b032a21fc0d0886b1122082434086730b8e225440788150cbe28bc3a688830f7216842cc8857111608bc0c281a302aa15bc1b6838b19b621ba3dcc2090b8e0684435819510fe15a43dc838b10dd2b5e32e8349091a198c36447b9832a21fc246887b0412134c2e38d5708b51896175839d84f609420d0c39d111a06843588b1c873b0e74439866115ae123433686c8873b19b42468ad70d92068455c819510fe016c02c866f102a27dc1ce86550b0e220c1cb857b0cde20544fb819510fe068402c8ab900b60e7432a859b10ae161c441818516650e7631281a1963a0e74445848d10f62ae43dc8887087e06841b68b2310de19bc4d488150bfe2d7c31f8cdf11211ee63dc888a959304c45644b23832a21fc1c281a095af2ae40d08b2315ae00fc02086bf1116224410485cb110e26a432c863496471ad456bc1a1032a21fc1c28891091a21ec43784d3111a2d940d04a0f8526338a0dbc1b70c7d06860d08809832a21fc55c8568844f10fc3008b29125906860ca887f101221cc507888d0b2e167c2c4888b10ae220c5bd8397091a21ec21f8845009620bc2808603137a1f3c3fe8793184e1514321863f076e0ed4113822f04560fdc00b81a113ae15f460c89f7021620ac3524a0f9aa6283a3dcc7b90b962242507c19510fe2b5c246887b167e19b41d785b111062024439819510fe05c4337880d141e2c8c44a85011a552c8e020803f007a2cd42e94a0f901221cc4418b3f032a21fc33683af0b6205c40dc8155164622545998041007e00f42e9866f101e29ac02c80571a060b6c4488a0f05d6218c433832f06c52cfe404887311060e5c0ca887f0b361d2c42f885705162c9633a881513ee2b3a591c48d10f6140433b8b1b9a5620323a5c74b11212c063038c0295bf1ad458e4ad78ade2ae644885c70411287e1ad80cc940718dc367480991221a0450f47b9841222423d3ca0307a108262468209006200b427b803f007a010434086830d0a225444380e907d61aa425c429980e609fc1294209832a21fc0168209053222345b387b90f4e020c61d47b9832a21fc2cf805900aa2022244c07f0562098214cc2991106123443d8209032a21fc01683850f722d9c234847118721224435866f010620540b88b5f0ada166c445843f0c7e180c50fc66111291ee60ca887f070a19b4104848d16d211a423887b902e201fc2b685a109511ee60ca887f070a2da4238846910e6)))) (q (q (ReplayFast.packedGroup 6 0x26144ab8a23126923ce343890491d7239c47b88f311ea289c4754e0d872e2b3a705c87710f1253e4a784d31271345e68b81689c132de40788b589b6b36d44714e0795d2227a10dc5bd0436170a478c281052e226a46ac8f111aa0a041294e059292237c55b88a890f721ec34d4e038c66073c2df4e018d0e24326ffc16d04b937f647f831711c537ee0c2866a824712e409184be9bf30d9c2d7861d0b7937de4808905155624326fac957130a2aac49a41238246364a4cdc99b134223125d8c8f11762156a6f9c915062224a26f8c16511bd37be49a8985132a255c1cb8caf171d37b6157825e9bd71a0c4bb4b2f965e0b343558d9e9b83130407d84f6859b0d9c2e18d9913520b3426081291b8137a64c8893f8d062622373c8490dce156c49f4de783a2170a6f2c431007d2d264bf8993169226626d4c1d11b51378e6cc81d10b7e170c1f486349bc30b3426045cb91ea172c47b4ddf896216f421786349bbb0a2c4e54ddb89ce00e26dbcdb71b661a346d34dd996b225226ebc103020a098a6eac2a304c136366c688da925b263449a8957130a24b44c84dc981c613026d3cb591205365e1528260965f365c6d38dc9025212c45978dc1135137266cb83671b91374e34389129ba31a1c4854dcf9966097a6e6c35704bd37266e484c09b4f365c1b38dc91b4e130249fc93f16b225ea373c7e113e21b9c40a866f08b6251a6e5c94916b226526e4c0fb0242038a6e3cc0304c537163408dc389e2264a6cbcd9706ce12e468d85bc9b8310bc01f4dbf932e36f6340899480ab015425c4b2f84422f1c5974dbb92261a1c4ca4db9932e36c43384d719ae226626dbc9130d1a265a418c833106136d64828ae9113936ce62389169b6323f414088e09b5f1a1c488460d931a18344c24dad8562097a6d4c17903fd36164988d851301365e6d48d971b3d36a66d4833f1b3d36ae5f88be49343268447c827b124d26864cd89a09b2f0d9c6cb89b9007d36a61b384b91b4f1ab46c147bf922a237c49487bf1181248e49182eb11a9369649a898d130a255c51389909b4704a409084ba909321244be898d0b9226426d0ccaf0ce1367e6b98d689b3b230c58b892a9b372b1c34689149b33088410c85be9b2f04a409084bc9b2b2b1c6c84d9381ee038a6c8cc471229363e4ac898714ea24da5c8c7e31721363646b88cf11b224b44654691973e2454348898c9b17244c348898a9b1326544c8898d118223ec4c28601194d2d565aa89589b0f0a8412e4d85955625426c1cac71ad12f265e486708d131a043444d81855a31f26bfcd730d1135f65e58676992b32544704d7b8d0226124ffc9ff12f932564cb88c3192a25fa6bccd731aeb24d46ba89909aef26644ab850112e513c64498853118625fc4c388e109e223f24a9c99312a614044b74d759332255c4c68973130a2b8c4964b5592ea24dc4a5898709a62d526b9c6811ae31a0c4c74d6f92ea336c4a54d6d931a351c4be4d6b8d0225fa6b4c9990d131a244c64d678d06262a6b2c98b0d0626526b1c0df02020b5a6acc9b104d5355e01c83e31755354e2df85eb0e462ace6018ab29aa3047c052412f825e150408980b29a97175456d4a15848a16440e14159830a20544fb8579083620344e3815904de09ac0a5839b022228526a4c47100c628426a2c6210c4600fa6a0c37b07a234f61fd836a999b00e46598ccc9a5312446944d3982da0992699c755046134be3bd83269a5b03ac02c4cc180fe33025eec29b17b934ae1b383d09a53162c5914d2382be1b42041c46f1042020a68fc2eb06a1347619482d29a3704a42178221007d345e3a086f898830fac6204d1380720e342344cf5926a28763418930802f0a7c00b8a1c99c71254276846c8aa70e9424044a3804a032c062855309452b5e28f8ad699c3276c0488b0b026a134c26a84d11012059c17b4c5187e23142576caed0cdd333603d825e99670c1c1828038996312ec25c80df07c600e2657ccaf113e0a1c44d4caf853a0a344724c9995762f12648c2ff05fa00e263fc68512992c5612e8b1504c531ee0f48d4498eb25c42628964805b00b46894c65805a345a62fc02d1a3d316e0168c7e989b00b46324bab805a2eaa2fcc02d0bf103e601680f88e4700b43914a07805a281a010c02d0041008e0168022807300b401c49e3805a278a61fc25104aa157c07783f70df130f60b3855d03d20942618c02d09d613a401c4c238522316a60cc1fb04c527a601689e8980f00b40b88c6b0ada102c68d4c03805a34725f1c1f9020a0c22397c45d0a82306c07580a9027601dc38a872e97c314fc61f8c4c970f1a0c4c04b8582e209823afc1290ebd2e061ca8435076d13b601684ed09de00e25bdc6a5160a15e25b4c3170d492d9e5a08b5b93322d5e342896896831a043458966967f264459cc68113252cbe59785c0966b0c3c599c28716852cbe10c81d4964700b41c58c130ad215b4410840d03f600e258ec6b511192b8e3f587110a022aaa56fc3e703ad2b5e01683e30072139c06e84ba9573172c46c4ab381be0b5a53fc1d10b7d178e2d385e294db06140c4816894970bb4116834e943f1bd464e8392939f1a0c46c49cd85761ec2448c41f0c2d223646f868111c120ee1cb883a91171ac446d488789f614fa441c4c1097203ec071487f806613da43dc68710e7) (q (ReplayFast.packedGroup 6 0x179261fc165052a19c44078a69102a27dc53581951892015c61f8c5504a9120e24184689cd71a1c4944e65961222c2730c51f0975313628c848b09012e2e26080fb18b5269624c89a493eb05c4626856e9373171c4fa48bf8462190a1ffc3ff117e36ca4c1c687122d24ce0408e6a917f0ffc6cd40b382260434059465189c638ba327c563035d15966488d1c87ff39846cf8c5b0be217bc1ff80df0d8e32447328cb1097e16e41f4867f191e39c2251cb3f0d02261447d89290c062da20f8c2fd03e20b421ffc6491cc1065e61884ba802f005c7308197067e0d0412c803e832f06c42b783ff02e6005c2cc8e610946300c327840f032e1aa425d419798060f7407082cb0cc6166c0cb803f0c52088c1ef86510ac9128e59780df04b200e41ef836b0cc20eb21ffc1b10ade005c2cd81750b361df473081f904b20b4417cc33f068200fa12cc3e51371005e2cc859b1cc206c42b781550d7239bc0b98c311cea096c12c83ff0d560b6433186611aa2128c00b8983117e24cc49388f917160be445340178cde005c3418e77130a39e649a839712ad005e00b89809cef20544fb8683130a230456788fa87ff0b2c35483fe9ceb2cbc25a86610d560b440eb8047075a0daa737c59b02ea166c0fc86ab1cdd39ce1968e71865600fa737c77d05a139866cf8e61036239b61f5836b0b7a10b471f4e6b986211c2734c3a106d5399e25d84b901be0f7c01c4e659bb61b1258cc98d16322642684c4711a1211a2730c5991b3e33646f78e61007e261c4cb89371caa13e4295895916372c6c3374e619b7a39946cf85991cc133361568ccc9cc313e4730852b0cde203454586811be9399672a8d9e9cc337bc66c803e9cab37bc66c8e53807e38ce0708a429bf3376c6584def8c46325a1c4cd990711376e2728dda9bcb138c2344dc1853e22a26dbc46908e201fc2544da798de30c26c1c1f918611c1e0ab81810e0d35e61f2803e90ff00dc43f43ff89820ffc6018b2f85a60b5c10c81d6802f22ec47a8185002d2bee0fc830a836306bc32c81af0cbe06c22c4c03f01c21302231c93712ea331c4c941b1835e395426181b108c6360c6fc8e33165d118e1b384631caa399c61844639caa10242c484c306da0d9c4178dcb09ce00e46f38d7283630e142c48e550812130c1b68367098203ec2318db6835f35e41b381af0b12395420481b10d6637020d8ce55081216240d781b106ce35e473084c101f62bea18fc31f17fd35e60d881af1b4e3952597c36d1b6d06c60d785891caa102459781b10d660d9c6e041b1835e162472a840909860db41b384c101f600e46f38dcb0d0606c25d8cc031c692d1e070803e965f395420483670b12130407d84639cce00e20d8c98b16b2250a0d7c1af0cae162472a81b109d6118c1b384c115f7038c0228d7888c739542318d9e83eb07d4111446398620d960e889d0836306c46cf41b39b8e07b472941b186ce2bea0d7c385168e39940d786910c3e26a20d7cb2f0b12399472a8409070a0d941b38e6918620df42d7824108c6198433184c11aa2119c1b68de701c2379401f8629039a06bc111830102fa06c40d98d65019619bc4cd8def101e203453489c717621a0c137895101222292734c6270c9e10c2733cde71b3d379664882d10c9e191c0e68de49ccb39546188d9f06ce398e6f38d9482f307440bc8243192207fa730c5970b460e3a72fc1ef0b8535e671f8d9e8b13398432d8588966336bc4c8467f99220b522c9c683124916262c486571cc1162672f8e611caa10242c48b31160619fc1c785931bbe367a33fcb311cbe39846bc8b311caa30c47308e5f165e274466a81ef03d614d408e86cb0cfe0d8a598ce550962399472d45899cbe398472a84b10b12398c59885bd1b3d397e73086b11cbd399610d8d9e9cbf397c6cf4e638a923952730ce610d2239542598409165e3192730ce550962086c66a803f0a5e396c3628e5f9caa12c457d4e5d8a4e14ac01f4e5b8a36147c01f4d7986fa35e2721ce4312d935e632c8d789cb31a0471d4e239922388c01c4e5586ce395425c4017926222ec00b88a49cab1aa472a4e57901a2a2c6fa4e5586ce39346cf4e5398060b42711c1cd1c4539460c88222835f07340d781fe9c9f0a1c14588b29c9b309466b821b007d2b8e5718a2287fb12e425d83fd01be00e2725c0e105b137e62c785911bf139264c5897711b222ec47a81651a0506be0d782229be337c44604e4792fa23040ca88de9c6f38dc4a24d4d931224946a688ba9c8b0bec6c04e4389a6250a720c0e10a3e12f2630c06316f12b4617d8c6115a138fe2de821b0c6923ae47588f89607011c5814e3d824611b271dc9851322230449488fb0c062a5271cc36702452c9e10d8cd7164d253e4a789569c6f2644269896e9c6b098c12e82b5010938ce27186c49bb326144ab899112e62d7449a4da786da36ec2618da70d0e3762718c519097138be24a8d269c5b03b41aa4e2b931a25b466d8942900f32cc4034ab99572236a5ffcbff122d38a648a890909a6240a713c127023e12f2712c68d0d02245266bc3e919ad388e11b81fe99ab0fa466a4e2191c20a4c4954e1f8546097270ec9030d0e252270dcb31097138661f4851b0971385e48d892919b6248270acc4f0af228640c5803a9c27254457488a49c23190c0f1863e9c1f) (ReplayFast.packedGroup 6 0xc442dc9870cde203c40a8a6913ee06bc3418871131d00c6079899918f603cc4a58c5905f626641ff897f132e130c361897510fe19bc4078a2f0d06263c69088fd006209e414588c30b4e24dc42d8ae0806303cc1ff897f132e366c2d3893706e600c26cdcc5907fe03cc4cb85af075e366a690cd21081a39526cdc98712fe19bc40788c3098620544fb8a2f05f6214c421889308ba018c0bb8265054223f40ac8b8899271bd44eb83930f4204c40f14c7982ca324a62cc0f3133231e462c8ac69ae317b472a4c5998b2330e4cc8c7b8d062ecc4c74c5993321a0c4c7810518b131e61ff80f318f22ecc0798d7098f32664495897f132e35c43438c79122d297e0798a5f132d31e6261899910a6210c44986371caa171c2f687230302040c4a5866f101e1fcc56d88e102aa098a62cc7231ca930f62af8a2d073912f610c82d281c7038c25e4c21839a0b425e3c7230c462f1a602c2ab02da06ea5f2c2931a91014e029804f0a8d03ce6cf80f31b792ee65a28b178bda1c8c1f58c3118f103ce1ff87271b3603cc34089850cde203c40a8a6913ee06bc438c3eb1396037c27584be809b014c0268871072e0eda559c39717712a7e34089348a1f0ca4283cc9118a903ce0798dbc889f113c28340f38b660ffc07985a70c6e1a04420888f12fa24d44a4850f06e62b8433781e7101e28bc4f58e0907f22f9253dc3011bfd143e54f850e8a27045428941b98206375c0dc825e93970fac1b58ae5175524061f587848d3f1a1c48045e592fa143e49a8aaf12910c4606f84c085ef2acc01c42f5889e330a0c1c53f13ae104c3d0818281e703cc6de4183935a110c098854281e70ffc0798726830330c4658417987d639a2079c6491af6367c0c082f5036205e41ff85af048618dc07983491b361a343408841111e23040c188df1be20a540ca8671101e29a4535855f187a095412883f701de0bda0c1c9a51b82272a079c5b30d022774420888f118224a458b881513ee060c07988df1be21792079c8c112522c5c40c86e9102e1f5414d888f10a22104125850f134a22a457a813918420d4407983108a0b300c62a42f583620ffc58785ae82f30ffc2d78d9f0302090c0bc8d7a848717ac1f1844d070e13a420741798c920ffc6cf818109f21b8c6cd86810d3e230417a892904861884311803f065a038453d8179032d0bd654a85048487324427c82f5180a32c41218da8980b05e46184859809e01441a942f589f2300c5d98c3103a20bd42e046e389c62eca0c0c1811af517960ca829b162e203c5348a6b04a2015c2af82e907ee2f92245c4130aed0bd625a82d683030ffc393848b03020bd42f286e31c1517965d0885905ea0ffc6cf85af1b361a044ee866f1252203c5348a2f035e2f442f2827905160a5447d88df1a4200dc0bb8a828bcb20544fb880f14d629a442888410b660ebc31b85e505f6272c01b85eb07c6113420784c302ee2aa40318265054223ec5f9c159159d179642088df1be22c4461e85e4939729ec690830d139623ea42cc2f510b10c4640688250d1a206437486a518f6184c5f942f585ea0a6c62c42f59b3e0ffc2d784510a0e0bd428f851b06360c4462c4a7b996630144db431b8d02223a188c63717420d24338881513ee21f44078a6914f616cc6cd8681063600fc46f81d31806143c16889cb067223ea17ac3ff0ce220643748d9f0b5e060418882f518b31a0462c4c5585a6301616880df1bc90bd65d083490ce220544fb887d101e29a453d84510a0e16cc31b82f517de301463d42f58ce22034412868d069220544fb818310fa203c5348a7b10321ba45458a2f08a2141c2d986370d020c6c46f850f0d4a272c30988fb0cd2255c73a847b194a0bd44eb8351021226b2602c50f0636237a3c8c3ef0ab506060c08d7a8a0f17ac0d88cc283030604245c68111810606337848b0f220ffc2d7818105161a04282c5051aed078e2218546830320544078a690e9a0ebc340888f1aee25244b981810eea058c0f181a3030a141633488fa830320544fb818310fa203c5348a7b145e14042828507180a0604382485986921b22245c66f07fe16bc228879109f2367c4078815103229a44fb86e9035e21646618e6f0d02060c36189290a1e0a6c2454183830618542bc450f861a37cc60182d105a607440bb83db04c5122e40a89f710fa203c5348a7b10321ba451784f918f6143c245866918aa23ea287c9570a1e25244ab8e750a2232943814c7b90321ba44078a6918f539d64a483751b9639c61fc855a9cdf0c4414d8e6e86230c44737c6c310c90c46028804f06220d4a690ccb3065234841688de583a200e2661c5eb07c61394207431180a2013c186831106aa218416d82d103a2376c5d94859902a27dc43e880f14d229ec3a685b30c6e216434088df12920c6c62c487d802600442bd485990b20a5443e479187fe1c9e340897c81b31c9c36880d9198506063c88180961f12446f241af86da2c3c0d74bf393ae0bd45f989ac9b5707b40bb4c7b98f61dd262ac80d138e20544fb81850af609c41c88089090130162838c04830306041cd857a987f0dd42ef855a8fdf04dc2a345e5852a17943f886fd00ea095218dc165052a19c44078a690abe06541fb881513ee1d345fc88190dd229ac61f86130fde0c6c63d8daa8fdf0a541c987ef187a))) (q (q (ReplayFast.packedGroup 6 0x1dd62e8877497e712cc6d345e58bca1a0c72b48bf93f615ea2f2c80d15163612105c031117e198c10583af0b4e19bc5f98c7b006220544fb85a7075e198c341884110a2223c4c2892911f617944604bf3902a27dc4bb8981110a213c41f8925117623d42f2c28717e516be49282eb1c91082e018864903621adc45f85af188a3304337880f102a20345348a2f13ee2a2c33085e518f631e44a78683041625ca2f2cc950bc9330601886611b6d3256721898c988b00c4331899b117e19846228c950ce131164bb898d11b22494149866f099231122d7c8bf098616bc337880f145e179463d8c798d06252449a83731b9517964bb894313d624c22d7c5af00621adc2f288bf186213a40ed8c790cde205c5338c4502da300c53d8dc71c3e09e4158806317df2fbc341892912e623ec4ab8bc711512fbe5f78950988b2064374880d1516271c40a89f7101e29a435b86631336311464ac6831082223c4c2893511f6255c307c81513ee0e5c2bd8a230c1e203454589fb133d31164c08951126223d462283970af609a44cf4c7b8d0625f2622c98112a228646224c798cc200c2622c9771302263446c8885109e20fc492896d126223d468f83711a1a062c56445e5917e1a42105c985129228644be85cf111e214442089350bca37d41cb8a2306e61744281857b041638243814bef924a25b445288f5178f04e46774b499b2611c2570c36514bf30c452ec3eb1c9927f634388e2926700cc49949d583de2742191c32308e122fe32488be837304140dc49cb91e6255a45fc0310c3e2d12438c3650071216e34f89348f9b01f452e47c793ee2d7c3038579040619023e1c1870af11e863038639188a26b21a6c06d06991d4e084813c8e4f078412846f38de61e322b2c8290d49144624c846887ff14045b4432387d6048a06cc49f056201ec0a387b0819f05b401c40319b7e19bc06c83ff006236fc4bf89931332261c06789750b5a16ac3d0832311c211644a5880f102a203453489f7151606bc34389171b3e05e428889588a2726c4137451187d60dac1c884790aee13e42ff846b8f0a060222cc5d509a619bc6a5880f145e293c22e824f0d350c8e4c9897f133236fc1558d4b02aa14420b3c01d025d033e6df866f0a6e00c406c899307fe25fc4cc85d5130e210c4498dbf0b5a066c2d584ab101e2054406881714d228bc5278a6b16be27dc5458a67169229640d787c312b2144c470868702ce245c22c8349019e22ac14b806f0ea62864393894b09c612442358063183e284467b82db0a2a347457488fc819f266415b8149093e007c0678323161e252a191c06311c2115c22e8323010e1a6401a8a110aca36c2289c0d913320ffc4bf80311326144c407477789ba1dda059c6f513ae1f143778515003a02ca3e1c3ff01b225fc4078a69035e00c42d581791b3d1d4e4fe869913a91c9e3e387cd13ae1d4c1f7863f1ac2191222cc8e11086224c4958e2105d633f450883f501e211643e0451394d229640aa85ad0f420aac288ca83158d138601d8bc50eb222fa076c0ed0d49036601880d90d8912de1be8cc081b30ffc3938d7b0f4200c41ff8dbf0b5616b434080d90cde2644301880f102a203453489f7104a06bc53986a50d1205e40798aef01db0c340be808904d233c447d40d980620ffc6df85ab01b219bc4078a69035e2c3a06ccdbf0cde00c45d086811322180c447885110821e841ff8dbf0b560ebc2d6819b0956203c40a880d102e20645348a2f14d62d7c4fb89c714ce06bc53b8a730722106425b88df0a2603cc73a851108ee13844548073052e2ac405780b119e603b400e868d01b21bb2270c537056e052424f801f019e0f3c0318087086611740738e11005700ac3e184e08a27223c4288537095611d46268669011223ec3de818b0a2512de27c82ab0d1a245425b8a828f7b0a0413647a180621b1a397c89d0d0e22a225bc16d089f376c73340f38d02255a018c3ff01e625fc4cb8999089e169c018866f101e29a40d78ac7132e25fc4c38999126e25d4337880f145e357c4a58999132e19bc40a89f70f4100c622780f30062169c49b89870a3225644cb84f91635113e0798999158e0ffc07988c31332265c22784b712ea1cbc42d897e8f4321c46b9472f806213e41ff80f312fe261c4cb894b09a619bc407881714d21f540d786830a82263c39788e1052a2b82397c66f102e1f544068a8b138e20544fb880f145e1cbc06f89ca8e5f0bec3af824b069213e468e82d311fa0c34195828b030a00fc138852702121cbc4ac44b78d86113e1ff85af075e03cc4618999006213e44bf8987132e210c44986371256297c6ce829b0fa6203c40a8a6914d627dc0d78bef089e25d43d084b7115626943de88e0896f2bd409c84d709b212dc2a247a189f2210c449894b187e134c685853f096f275c3d08443082e122a227c9971b3a203c4958999161e146c28f803f0c6e252c6b9844f178e300c25b4bc792fe29ac46189970536214c421889311c2325463c87f2896f113c0e982d705ee12dc06f8bc698b31264693403181e636cc0798cc301e62664018894b186235c46b94031898603cc01888e113320ffc4bf89970cde2b844078295145e230c2d389eb126d2b864bf89970cde203c4708ccf126e169c461819502ca1a5c523403181e626641ff897f132e) (ReplayFast.packedGroup 6 0x256413d8bfd1abe0d343e988231a9e1a6c64187610bbe1bd427f839303160c4c686876b14d60d6c128476195f214fc1f98be1082e104c5b5434d929625d42698bfd1126214c3d487611ade0d34128431187d20c444404d9d8d0223ea6cdc0f312b1084e0b881c1838a07041098198959b04e41428ad3159a33ba5aacb551325364e4fd89d28fc72b9c3f18b089b0b06241044d059a0a16fa466cab111550476250801f0b52108c29a8127023a23326b8cdd91adb0db43ce4d67880e11523a0c4e718b5095e37a86f90da21d04036825304ae0a3c0b5413b8da21cb43c3813b07de10fc1bc4d5997a23204614c9d717ce30a2640c5d9190133865e38dba97c3001c5f04a258536289250fc26d012a024c6ac400b8016287a643c27f19c12f8643b8be0919715cc465454d8a9a321a0dcc83503712a0626a8a80836700dc0d94887898a221a3e6c4eb0f99301611f8c04988310342fd431f85860c7a56fc3491881268612589a0822f011c56f40f5822e03d2016c1fd005935864eb86f5135a1f0c368474b856e1d2a09dcab10a7e151c281813a80a3310c1bc404f809e01441aa4d5f80ea13545fe4d4f8a0604c42a047c38c0e1f0a690c60719a215e230ac60513590c6618c86150d4918463088d1d831615e2688c35b141d33ce2f48cd891b7252c4c9897f12b2261c4ba88db126d333e0b881c5038208ec0cc435986b2070a015c3f500551e5e039827f0f2d273625089cc9883310414288989983130c5d94ca1843634142e146098c12322e5308ad2990f153c6924ad3850a2b4a620c27b04fe227a042c0f701092e466318972946335dc6fa48db872e10fc51848cb91b6234c4658d8d172223625e3c6571b292ca65948a2281a7034c6ca4a099082223c4c8897d126a255c5c58a08978708740cc4b8b9322180c4cc420b841622a25a2c40d0bf92d0e2718b01892611a2069c65701a5284e1b9893694130dcc511883b0fca17642eb8a128f2b25cc4ab8991111e2144420893506e60e5c21f87a71bb228c427f85030f2a1e4c5348a0b1412156c51181e7160129f61b9825f04ba018c0aa8a7c948304e405a4a13945e116c22f80f1005527fe048828904dd0d3603a834c81a7034c6dd49ed92a227bc45249d582e23752481c925050e23d2439c90911fe238c4828bc71139200e22e890287cb01141f28dc88c9f243448888b111fe08bc43944198872106429f442d87ea39c2214c42d08520daa2d5c6311005034e34880d30c9e16aa4cdc81513ee2c22439c8b11916238a2d5c5ab0be22fb42d6c1ed13a116ae1f58bb317163102270c9b10af50c2615589f483df0fa40d78d4e8373218465441af87d21e1208dc3e91009034e33780d3130a00c40dc86bb1252245444788511082205440689f7138e2a2c33089571432198c59a88fa81a7380434880d30cde203c40a8a6913ee37442ff81ae81b31bfc2bb40d3806206e435d853701a6005c2d583af0b5a198c330811b0ce2368413c899b01b207bc12e816d1bb62f0c01c41ef93c607bc184411b901a2a2c4e3881513ee2d7c4078a4f14d21a1c43e890b106a2444430890311fe21cc48288e30f8e30fc50c828716660c5436f87a308821914116834b143e137443d40cd8236049406641b98d2206e42ff866f101e205453489f709c226144be81af8aee06bc37fc3910f39138600b80d3037219bc40a8b5f101e293c5178a690d9e0d2434389031c5221ec65085ff121620d448888611212240c52c8be908b20a9e0f28ca88373005c06985ad00620a9c4c2897d122a198433188fb03722eca1e3c2ab1b9d06e6337881513ee25244ab880d151628644e3880f145e223c4288841098621fc0718dcb007206e446f8c870502291c1628b42854f005c36780d30cde203c1a48a69145e293c343890b106a24444308909120638a46a58459187e117443d81e501de32a2071c3e313d9034e34880170b56034c2488a4109c6038c08b8557078e2c3a071c4e3199d034e07180170b5616b401886cf14262ecc5a289850cc224544c8834908ae0ebc0cd8c3103b608fc66185ff0c6600fc08380d311f60a9c0fe89d481a7255c4b9866f102a27dc4be857707322d7c5f48579101a223c428884115fa062c4fd89b109c20e4c069873d0f0e1bfc1bb806902d227fa509c031002e16b407186cf1982284c7004cf1847e0d8a509c661176633c4319803f186208fc0ed84c3020e17fc1a4819b0cde203c40a880d149e2d7c4fb8a8b10f60b6c1538a130b8e1a1c2bc891110c22414471818b0c8238546884a138986203c527887b05b629a4618823f0362284c2dd81ff02aa36bc52c8dd0942720544fb85ff14250a9e1538363022e290a678ccc31765333e60e8b48998724046184cc18d9e2d1619a8337866e00fa071c0e30d212bc600f8af08c9335b44c840e3808a005c018863107d2192407188048fbf38044c240e3806a1034071464987d200c431885bc8417252455888de802f082c01887df0c9214b42978017168a00fa254c82108e201f4254464984161f7c66080178c92005a660c5e91ca9065e2fa85f901be065a3efc7df0d2131ee0898b4c98f30f7401c4b49969212ea5a2c6491bdd191e4f486291771082e10589950c92191c5a28d6688d70fa423548818e463362105c0310d72082a434c881009a21a2622c68312ad)) (q (ReplayFast.packedGroup 6 0x19b467080070d9625bc2f48383059a14120c6c5ef07c6068471f41878b3e0acc603417f9806317c12f817300f600e204bc56f036215aa003c6571b36001c32b804d9af6261a003c66d19c227640268657000d022e43b853f082e015e68c8618809f06244d74007928a0d346ea80070d0223844c985970ec2013c41187a9117a336a027c4d319fa171c2314007869a001c2ff8b8b133218344b785e91351001e003804d92521a0432b892a800f001c0d4401198de075a003c66d19c2063404588371002001c456888b11be2b9c4e785c71b4e16ac2e94007831a022c41b882310021f4c3c0894500ae013413d817f05d6134c0278d5f1a9e2ff4003801116da288c27f87e5145e29ac1b7839d05220d6a026c39702fe134c67e8d4f00222db45118b4b09fe1f943f58a2f0f361c445268c2b06de302422e804d08fa0a4404b835b0e361c744eb86d50df6077c0c3870c82ff23046648df280af0d340c6808b106e2514147827b104620043e9878100ae0bac2698cfd009e2ff46a785c70022083c0bf8b090fca29ac18c420f8ee622d202bc5591082230444788511be609ec400878115ce08bc55d864306a6083c3d68056841f10f4117818505ce0ba437e8bc50fe20c4c2f385b5041d015e21c843d04f608bc55d8d5f069e0c4c1c9805717890d4e26a853d19720d4c5e2428f831a022c41b88010fa61e044a28cc109a6353c457817f0cba1ac447b417f9696134c17587ff0dd62fec008828f045e357c5fe8643000e01b45e289d70dea348437787ed00361b443a7817e831b20dc4148743069a022c4a28837104620043e983ff075e0e5c571899911861d8417584d319fa0a3c0c28d4f0b8e15f46af87e516da28bc23184ff06de165c0c643ff928a20dc4148823069a1d9c04783ff09a633f449b85c70ee7167423147678ec21a04660405780ae2a440b0408b8cae022a1a9c31304520d4a045c08b106e20a43a1c8e10a021a9418b865d1189118e175856b08c615a2379cd9d11f9118e1b6815519b628d41ce408b928a20dc41488010116195c2314291887e0a42231c463137e1e92231cc2b15c6224c4298397075e197447e827b14461f943f587ed14d61e6c388877318a22aac55e84ff031a18dc04782eb09a62ff418cc35b0739063644988531086264c3858462811725141a6859f033620dc41488230fa6022c05386570de61e943d78a0b15161d9c0c68761011e0bac2698cfd166e0e720c6cc4f0a022e94680847910ee0c643528399062e0632379c34d128a20dc3e988290116195c37987610a02340418c887716d600441cc87050e021d0c22d845f0986018c32e8dcb11cd1d0e41b868110020d342ac836d00a2227c4c846f387fe24dc4cc8cdb06da38520c6c03b0df615e43a3871d031a000404b42918e16190a047c9991aee2da2045c19b0cae219403982910272023c3d287af14162a2c3928767189e20cc40480b50116007437686d10af20544585408f90ca04e414880730336156404787bb0e4a3822047c19b0ab22194039829102722ac455b84d1172a023c3f58a670de602d2047c139052201cc0cd85590de60de405a878d0e421d0c53588890cba313c47e885d0a02023c18c86de913f25bc6b4488985222bf45538b0b05ce05aa432c8ab0a022da46f24837869a1ea43b687b50fce22244908865106e232432b892b0a022e9455584790722227c4598c490cba239413e8095030a024c13583210411227e48c8e1f113e12842b3836d1c2d387e048865d11c938265588ab7016a13443794de58cba226a0d4c66d13b233820b0c6ed0dea006c0b081a8911337944444dcb8576007c08e84a10976354406546f3803a1bcc1bc48af8cba22ba444c889111a19b467089d9128a22243d4834d149a38243da876d1b9538263d48cdb06da35cc59f896f8b2e30b245ec5971c1122264458e1f128a37cc4b787a914a61ea42698c090d62222445e8e210cba23da710c7e718921db40c28abd0afa343418982089c3f195c4468657069a25144f287a9149a1ed43b68e1f1b97223c4cc8d7708f219741cc8dcb11f5387e2cf87a919b60db46cf8c2d167d38562cf84a1003e1b2c1eb864b0ad138261b68c2d1b3d25be358896e9be71ac44c84945928a379632b8dd58c6e1b2a5ccca4f19f91ffe2ed843d09ae18fc3ff8cfc928b25144a486b11731373e2d4801f094234923f7c7ef13ad219e1cb88669ab329a45178d589b970c5c13d8a1e8dcb08a432040118026003c00886e48ba736a42e9434d869a372632b86ca9b8336a46decda7007d36a6021852f1ca5369e31981d31b0b0fac2e240d98bfe0362309c87f16890d36358888d069a1ac43368ce11b4e26644c2894912fa1a241f48613098612fc57cc0df1101184e6bb888f10a2210449489731332255c31b865d0c2623ea1a6c6b1111a1ac457c85350cba13e431b834d12ae26644b98985129224a44208851111e25f447d86890c26130c1f58c2495f31ac444686b11b4e255c4cc8973130a2524494897d1aee1a2457c8cc18cba23ea57cc88f10a2210431b8cc10c2709ec18b8af91b0a1f4c414853f1a9e0c64352861307261e7c22183f10f4a271c50f4d858f521db43da8c09157a343423c818b1b09369e358834d8d0218dc4c3892b12fe0d343b0c65d11f90d364a5897505d6134c44988531086) (ReplayFast.packedGroup 6 0x1af4015865d010a367c003813501e606342fe80330e49063627283e31c8232f41a282190b8904d60c680f30be2376c17b81d30b7239041a240858cba02140158007026a1d3c6018d9f09ca0e0c3798a5d0b8e1a044c389931256230c3f185ff17661d0c72d41358056367c0c68504810b00ac003838f0b5219741598187010a367c07981350442085410e8219037a17140b683e30bf904d63af834481e736646f183451bb602ce28f8cb0810b00ac1c7865d1b3e001c24e85a9010a14143af803709ca112c1f18cb11c3238fc27c803f08161d0c1e685ff07221a044c38b6b12b102166cf895713321bcc282875f006e139465884f90aaa128c50b88a88057001c1c780850cba00ac05980f305861d82015c65d010a0c340038537095600ac340813481e703cc6cf41359296256449588fd11c222ac175879681e702141158007010a19741a2851f01e617c46fc40f39bc6376c305402b92ae21044cc888f125223ec46f88a90e36118417482e70ed628bc105802b1c0902ce24e801f057603342aa40858586021432e87610cba0214003838f08521bcc5cd83af0a6e12ac0cd80b30d12021432e8429000e0e3c2558537075e2e6c379819b016603cc24684f9094620a43da8ae908c502ce4ac88431126264c495897f133223844558adf0baa0bac63b87ad053204d41ba84dd0ec61d944f88b5f14ce320420a80b2891b10a432e86f301e62ecc2618681125222a41058b4f091910a621480430cba0214161838f000e1d842aac49d0b52007c15d8d250aaa2e0a214c4291b3d1c6e49483170e3510a6003875f007e001c28d8bb30852139462a47619b8a0e0a042c007071e02146cf4741923a381c472408587d60dfc736874101091d7e28f8e32871f001c35e838e8e9f0b4c16880df1b5638d23a1c1d301f11c960fd8bb08e3b319425d471b92ae252446f8797115117be2f48dee8a930734733438f978e001c2f78549071d1b4e0e88c5b0b8517be1c784f90da6001c2558537173617bc340898712b224dc4c9897f155634c45b94711814a0322369cd9f07d60212311c60d0ad2100401c442987d62ecc6ed802d1bcd0e3e00386231b3e0fac5d984e5071e20143ce84290759188e6cf80071766139c6ed8c5b06c918362b681fb0ad1182e0708e608bdf28244c245e7806a00cc2fe45d3907e213c44287028b6b29644bf4597847a15f60c881c2897b12f416b45658f46110a003c65b000d118e34088a8873b0f541e9840308a9084e2cf82b3042508ae10c82211b0906a613d826c82c307f4185411d88160e3a042cb27045612fa003c0070d6a366c00386bf000e1ad4026865d0352001c0b08b9b13ca0abc3368ce105f6097c03188a102aa0214269845d0f5627c46b58a59167d0216003816103522e6c157866d19c20bec12f88a112fa26646bb88fb17161e54042811d1b5623041688185061a2dea042c085115226dc574830d0f6a15920b0c0070d6a06a44f28b9b02c2134c3368ce10586197434088e1130e25fc6e1884310a6224c4c988db11fa175408e88ab00e609fc4ed8ab10da62ff427f85030f560dd417982f10f8e1c0a0b0c1a9173627943368ce10586261446f897d108226646bb888f10a226445c587a7126a19746ce839d1152058408e88c0873b2ba43d987bb14d61c94643411d823a215c6e741a9800e1afc00386b5000e19b467081a9114205cc15782fb04be367c17d818d18aa00e41ed832d0656040c01f835987d212fa0d4c0070d7e001c35a8d9f000e1ad45cd81a9009908ae06f8c5a835306a43368ce1000e1974631868111c223f411588c3030a1a04470865d11fa230c13e818d19223154186826b0ed61dbc51789f719b6363c1b6859d17bd08ae3368ce1000e197434088fd18c606346488c55065a0cac01f819907d208ac27c84b9069b130406f84f684570ae42cf84d316aa276c455801f06b106a64b9865d11f62e2c4c88851111e35dc4cc884111be05840d488c082c309f40c28a870af22db45b58091012a1f943f587ed13ee0e6451787d50e9e20ac6158cff0c160e4c0b0822b0de906a60038d77133219b4670859f0352316c2f782ff01be315416b830d0b721a9425f88290986040c07f87a90f6a082c4e68a30835315ac0b7818d192200e462a838901be0cb401f83e919aa1302003c657000d05de6228950800f366c6e480070d62367a003c34d0d62001a047c681011d001e231866d19c2001c1a6857d0cba06a41f5839d184a0114261887f0b1205dc27c875f1bae300c6ab84090bfe1e741c8867d0fae018c54689411236252c4748a95116d118e3368ce1000e0d342be865d08c515f631181d31aa5118e1f58007069a19b4670839d008a30942c484c309f21d7c60180e3081217fc3ce8391075a047423c87b50fa620a40478c630a821a0449581391155023e494808f11f50e7601f8345110200d4282434d8cae06a41a643839c7626621a6c66d19c2001c1c1839d04ba098c15a808505ae07441a643ff81c600e21cec30106990e0e3368ce1070605dc6d581fb03f2378c168438382da0d321a9c5fd168a28121a6c3eb069a17f45a2840b176630945ce8534869b0fac5938e6d0436377c41743198be62e8a0d4c65703510b3647d82918d0623d2147c9810d062612107c03302e6281a0efcc030072037c59741a99b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x19467b45218cde203c40a880d102e293c5af89c714ce1a6c4e78cfd05e623c44ec8683106222144c4897711ea19045f481950ded115632f84550cc6015c24c87970e4a212461884c300ae19bc4078a4f139e33f4341898912ee24946a5819502aa22ec00f823f056e14823cbc663132226144c6860111be21243cb88fb08660a0463644558cbe015c39284c309d613a424c804708aa1ea23cbc8df11f61e5c1408a1a8f5321242fb866f101e205452789f70f2e273c67e8683131225dc4928d4b02aa388a3cbc8491c8e26145788b188ecb237c68188fa8e4b1aa425d80df00ae307468446e382720a1467743e595ea24a20decda1102e299c4078a6b133a16840de81c302aa00541f28255119e226404880b087eb0fd41f7853e8c930e8c1b5460f8c9221444be8d2311bd06de4c8898512fa18040db43e591de226c52088e482c318044e9864103c229b202bc65702c236ec3b2805682c3015c1f286e302c108de49a8a7512ad06ce5458aea82c3015c0b0861f0cbe195c00b83e5046e01145d984eb186213a43918453036616fa11bc05707ca0584307823702c2015c1f28bb309d630c4391803f1c06015a34fc5e91a0a15aa307c05707ca187c10a818088d705cc5f641618cc20582173c4bb183e11c20e7c3850ad105860e782e70cbe015c3ef846b0d3e1a1c3378815153a0eb4484890512220e5c21f816088d719bc40a8a9d075a35c2173c3e500ae08de1f482e6839f073c1f280571c6611aa0e7c3e500ae197c6d386330cc232d419a8797186208dc0e782230cde05f440a8a9d13ee216c3ef860f0d0e1c923cbc3e51766015a392ca751209183e02189571bb20e5c1b68b49186208dc0e78b7f044516c61fa83b487cb195c1f2805713d2369c6dd40ab8cde205c3ea881513ee2a744288973126a255c4c88a23072e2e5c613843f0c0a0edc2a28109015601621f2c5b100ae13e4294860f07ca1c9434f45b18a5213e402b860f07ca1c942d8460f8cbe261402b87251c0116c658d88f287cb24d458d8956836707ac32a41619ada0ed202bc66100ae1aec32b8d6500ae197c35b81610ca206cc50e865f00ae1adc0b086510cae0f944c08951114a19bc4068a8b15d6198c47543e58cbe015c35b81610ca21a0c0d9c929125a350c45441618cae015c331899d02c2197c47581b3130220fc44289511262262446c892515420bac4078815101a284453589f7138e018c55e8c53092a229451180911846181428941b38d06058602b865f0d6e369202bc6571aca198402b414f8d722642061c24102da071202bc6910cae030c2748c310cbe015c19782fd0d72053c16881ed0cc6201c337881513ee36943f888ea829f195c32f80c31862015c35c832f0986198c17e8349058623ac0a78da507ca1efc1408673102e1f5440689c7069216c411f81610d0625b45ed89ed0a8e0adc5d74161850219cc40a8a9d10d2205c3ea89f70d0626044278951126225b44c48c0d14aa288a0a7c8490cde203c40a880d102e293c4fb8a8b0faa24b46c68b870d3621f44ec868305e62544498898917b6267c50c839715861f1c2a3809500b1015e32b80c309d230c432f8cb5002e053c19e8057180605843398da104f231f20b0c81513ee06cc5c3868312a224c448188f5072e1fb40b08b8e836726144ab8935125223ec1cb8287159e2e3c460816182fa09046ff816d037e0ac401140578cbe015a0a7c65f0cae005c3318057180606cc168807f039a07b40f580231a6a2c5202bc99d0ce6205454e86370d3a053c0b08b8710d2164c4ce8673102a27dc43e880d1516271c341895111b223d455e8a190296015a185c7fb0c3105864c28841111e255c49a898d0c1e23ea0a7c81513ee383c5c3868312a2288c49840c38d5212e425d80c30f521a42061c6610d221aa40a784b906ce195c6db84bb066a11c42348c1f018603043d78e66829f198465a865f0cae005c35484b906ce12ec6db86910c52011c19f80df0a920b440b0830b029e08e43cb480980fe09923ffc241038a07ec32a47f18d061fb64c089511262383445d47eb8562301a16ec2dd17c91f5e61887bf870a18320ffc7bf179628f20d5c23f06c606ac0ff456392ae24a456988fa8363158c0d847bf94d62e7c3df897c836f17240db45af8b5e273a3ddce490d0623ec4be88df1be2340a0c6c18d007d1ebe17e823706c516be34185ae8f5b15a43068c411ccd1eae25d84b90f5303846bc47a782862dc23cbc4530ca917364c5897b0b9a26523b9c97d124623523b5c2eb14211d3e09b835081430d0407080a08d5b0bac3a740fd81fa2e0a04fc52d0a5e1ab401f8191013e09da3b0c76108d51d9e03184c308d91d963b08da708d700fc296863108d503f60a680fd01fe11b23b0c0451b511d3e4d58cfc8e4b369c4f4471b9cd623fa311cc8b10d517f63438cfd118d15561b385c4891b0acc53d442984da298468f43e59196235a1c7c397030a0a2404883b9159d0e0e316811a868b0fac44142f78c5e1712173c4c1097203ec1f2401181c20d0402180108533101422a401180220b62115c95911c223f423088aa843323344a5421583a217b42df414f806a206a050c0a1029e04aa105c659010906361d489b2826b011c0228d79097103ce25c80df06ce188a042c0850d66001a042c65b00572f1c00386c1000e) (q (ReplayFast.packedGroup 6 0xaf611c866e8153015c70e408381061ad46b2852902ee020c35c80a8844726144b988fb073214fc2a28ae9012a135402c40a98cbe015c041820109f2027c6f483490446213c4b68981192a19bc407880d102e28bc54587d508ba11ec23c854101520e640848d2c844719bc4078815101a205c4fb8a8b0faa11ec70581c9945e2934341866301ef261407b88fa8307135457f845c813f015c3ed408384461ac43488d650a5205dc02b8223057a0ebc32f80170c6e13e4041809f0cde1f6c100880f101a205c5348a2f149e2a2c3ea8a4d08f211ec6278e0b03921a0c4b6892512ee32546858c3f1906060a0e4c201131a24a44c2897312fa342c2e786f70732024c04a89ad0412275c2e881c8813f0c6410781de8107088c15e85290cbe005c0418d7d0ce609e44ce8343013d020e02b84f9044618dc3ed82bd075e0804407880d102e28bc54587d508f211ec6278e0b13b2020c2698cdb0a7e15041fa8413088604244e040838cbe015c27c87db101e28bc526880d151611e462788170faa382c4ec847b138e08044c688df1252261454083990cc623ec049809513f6020a15ecd650a52197c27c85e50cdd08e64068a8b08f2272a111c6cf03ff015c10541f38cde205c3ea880d15162ba404a8093135a1c540da807716f20fd41bc41d9812a024c6b082090bb207260ae8ada838b1a0c4c840f79432364a041c0f7041226b40e4808281ef0e645178a81157a024c10489ad0e1a056c041cbe713ae0fc429f405785f21adc17c80830c3e330c02b8bb30105015e02b837d05f2020c30f8cc301060c8c17c864701070be435c805706fa198c32b80f700ae020c4d2866103b2362a07bc0570106269407b84e91862195c17c81bd1806198c21c84550cc200fc3138c0308aa00fc22481c51b8e14440f98654838b018c23281ff07ad03de07b8c1d0d2203dc331808308e2018c02b8c391266316425c865705f206f40e2844907ba10941e88039180607fe0108dff04f214ba0e2c4bb01c212e401f819787360f7c601414d803e341a041c05706fa020a050c6630cc20292041c69101ee0be405086b90105028632b82f900ae06f40cb8a788107071407b82f9029a0b9c27586630cc2020c31380a1007d020e32b805705f203dc1738663029a13a40e281ff057e30c40de803f089208e41118082847300841cf83d0844711243ff83c51af210c20a6c1c501ee1eac27481ff01ee0be402b8657037a07143d5866309d6130c0a641ff81c20d04632414d8932053401f844907ae0f3400f8391074e07fc33082bd00c61c420ffc1ff133a19cc4078a6b0ee616bc46f89851be2230450688fa838b071434841d99b4220344e3872f173e14820e2c2f905ce30c411c84eb09861ae4314865700ae06f432f833f0cc60734111817d0c1a115416d802d15f6195421981d9057e020c1e581c50f7625c446e89950b9a249c3e888a683b31264237806303b207fe46e89950b9a249c4d086ac83b326740ec801f07a60e440ff42e781ee0b9a16ec01f037d06f62c7801681ef015c1be89e901ee015c4d2865709f20be40de84c305ba1ae46c5872f173e0f944b941bd85f21ae407b847100ae2694294865700c6198c6b28da1195e14b207bc05706fa27a417c805701ee1664591856d0c1a1264618847119d205d435c8c3108e21a4417c823d183e018c32b852900ae0cfc53882d5057e085c0de8d6481ef03dc34843438552007c2cb40f781ee0b7619f8bf283ff2e3c14741d99afa203c5358e490ee61a0c6f8876481ef0be429484f900ae195c2348d0908e21264019806319d203dc25e81d90d7236ec31482dd068607fc2a4c23d1ca114be6b28da10a5b205c5338bee85f3015c1be82f88a43158c48a4511805a30621e1c57713090d16021834485f30be41e186570cbe14442ff86ff0a5914462888cc305f10f0e17c83c30a421d82296cdbb0cde20544fb85770fbd148617c80431b4e0d12288c3c317660be2173c2e700ad0f0e1e182f913d218cc3fb43c385f20c8c297852d1b7a0be216ec2dd12e2244c49388f912aa2b3445342dd8cde205c533880d1516267443983c305ba1d021e1c8d31132231446786e311910be617c84e30a3a12e41b38057161e0be617c869086030adc40942e78a220b9a17cc05706fa0be41e18c310602115421c8057136a00fa22ac33f18410f0e35482f9097212ec0708e67060235e41cdc54919890be632b86631aca0e6c392805707360e2c1e1846f00c61aa422a852105f2171c2e58ab9050215bc0aa8a3a85f31aa41e1839b00ae0e2c22a85211862130c59184390b422f2417c880f149e1a6c16d82d1039a00fa1e1c39b07861c9602b838b13690f0e02b86a907360e2c22a84e9186218341e182f918ca12d45eb45218a4230c402b838b131a26444c286010c1e230465386f78cc623ea307c5a10c19148602b838b0b161eb21cdc6570736359222ac4bb01be342221cc34101c231ba1cdc05706fa198c22a865f0e4a212461881db0986015c1d784570736020c16184850cde14844078815101a218c52789f7138e2a2c4788b8719fa21f43418885131223d44f68e13022a29521cdc849131a2644420888f10a225cc4be88df1152261447d860111e228e43358c6d159620544068817031610e421e89f71516299c58c83770f0e1e3c30783930736) (ReplayFast.packedGroup 6 0x26b423d873900a217246a38d5902c10966261825880272fec52686410c7e0fc4385400f8026003c23e884a84730e4c368809319f5088e27f8478832f004c0078aed1095017e32b819700be020c1a241c5921223bc1878920832f369c02fc05f0cc205da02fc05f19c2369c6b2405f8cbe015c04184ab032e034c0e28e1d04721ae433187df00be318c34386b90cc6238c47f89a3101e28bc66d836d0d0630b4487405f88ea0804447884110a225cc48a88fb12520a1c1878673101e203440c8a2f0e6a271c54586e915a62e3413683cb194a06240498209057a13fc1c986fb04461cac37a805f03b908e602b80830cbe065c70e81c501a61f7c11c86330cc61da416282010cde203c40a880d145e293c3a689f7138e2a2c6278c6309a6336c22e868706da018c50c886111c615b43068569079600e42e3803b0d361dec16d833504f20a0412f88c6866b1a6c16d88e304021a7417188ff064a0cd44f78ddd113a22c40a2823b16e10b8e0aa83490bfa05c432742c58ab211d41008991111e21044288973122a23ec3378815101a2d7c4fb89c715160f2c1a180ab09fe26b4171834d058a288c028434d85160a0414688c111be1fac45442c589fe23ec4288841111e080417c847701222b3c45488c10fd6237c162876485f32bb42ba826e85c705542b6856b06da171c5ac8539158a2f9a162c2c505c609ac0c48bf68473065c34841c58cbe065c23a8057040207141a686370d72198c11c87df05f20eb66318dd110de19bc4078a2f19b60dd41b984d308ba20345458c4f0a0613fc52688170faa271c40a89f7149e1a1c641886111c6324c143839b80d60f1428942f9911e21044288973122a23ec49484ff05f10d360e2865f0106065c0698057040219bc4078a2f149e29343ef866310ae20bc0f98c6309a621ec6518dd109a619bc4068a8b189e205c3ea881513ee203c5278a69187e28641a68daf037330fc52c845903ca1a1c0dc434d85c2320c6a788610e0507ce23a866f101a2a2c627880f0fbe28bc526881513ee2a744c8888f12e624544be879511f6219c1e58a19135a07cc05583c515da0e441e883cd094e007c460828b02b107ce4078a2f149a0a1c0f941c58152065e32f805701060cfc1ee81c5002e065c07981e30ad20d9c204834c83c717e42f980df0e3903ce07984ba832f369c35c86370402015c337880f102a203440b8a2f149e27dc54587d5051e21f450c8197110a25b47158c95131a25dc492837306ea353c64186df0ba61e8c09b81e2832f1ae40cb86831251065e6d3828f0d0619bc4068a8b102a27dc50c887d101e28bc5268a690106010c05086630c6e369c100888f12e623ec4be83cb0dbe26b41c987a303d2237c15384c3032e12e2153c66f101e29a44be85cf111e28bc52688170faa2d6422e837300c633d42218547025a04dc09c86f511521dd446082b1152507a62e7842718510726337880f145e293465186f503d2079456d41c580ae197c6d383dd054e1564100828f068627640e28989124a369c4c68057192a19bc4078a2f1c562034545881513ee293c0418a191b4e221462784750402198c47a83cb0dbe1e340e482db19220bec34d83ed11b2177461585d283930db42ac833f008e0e6c169845501f612d401c836b07da0eb41d78378838b0a3c0e2866f101a2a2c40a89f71432180451381c886870d2436741c98cde20345458c4f101e28bc526881513ee2d7c5fd8051039211ea153c2c304022124337880f145e293c526828f13b21b3c1a48343110a38ac64a898d131225dc1ba869b15b6116465182a686870714337880f145e293440a89f70c02274c341834312f90f766d3809e8797140c65643c58a0611dc04984e0868719bc40a8b5f17f6203c5178a691a8e17242e781510c8206740f082310f121d5c61583198e7205a215fc66f101a2a2c627880f145e29344e3881513ee25ac43c8909057e11e45768a1918f507ce18781f280a3140c36f89ad0f1a01445ac85391c222f9a17cc2870cee20344e38b3485bf211469542c7873227ec23d41f3901e206451786e917a232940f941dd85be0d3c0ee82c684471bec38c8673101e29ac2688aa9135e01dc0a88ab483e7216438589d705be0d3a041c08313d1060e3378b0d101e2054406881716b228bc4fb8a8b0faa0fd422e847b08f22ba460d8541012a0e64075805903061f0c001418381260e6404a89b10cde20544fb880f145e2f440ec86070af1020e32b86630106369c29489cb05f2020c6d385290cbe338418c84f917221ae41a482010156134c3438847121a238c337880f101a205c5178a8b0faa117423c847b15d215041cc80951a5902ae4c8888f130a2104428891511f619bc4078815101a205c0558a2f13ee271c54587d5075e11e423d8a1913f6024c04a822304120e4c21e83430496060c337880d151611e440a89f7143211ec0ec81f2868723ec420888f11be0a04615826b0dea0b140ad876486470e444e2431980ae13e429480831b4e197c67086cf0cc608e217cc0570106369c70e42399c3a272c38d8637040208e43ef82bd00260e64337880f101a205c51789c70faa293470582f8847324244238861121a245471488e31346203c40b8239145e1f541cc839719b6353c29f86df07ea159217ccb3505cf1a1c47d42bf802625ac47783991669))) (q (q (ReplayFast.packedGroup 6 0x2064374880d1516203c53586bb124a221441f84110a6e1a7425580a1109217542ee85db0d2a337c34b8aa901561be437a87010f8a020c1bc40ab80c624943bb8bf101d6229446c8d4d05622e12050c9510142198c47a40a180ae250c337880d138e20545af880f149e28bc2088259193a221441f869b05de0bb405083f10c8a0d2c50f40a1910a213c41f86f50ba6025463440839556267c089851480a31a0c02f404f801e013c28e805080bf003c35b86bb0cbe19844c8898d130a1804337881513ee24a44068a8b138e255c5bb88511082223c007853709561bdc2bc83990c220b1c59983150d41014601f80e10872376c25d404f8cc2198c6b286910d4e05dc028804f00be0a42028c33f001e147435b8051042e0b440418097005a07f42fd84010971020e007851d089e07e422a405f809e015c00786b70d76197c3ed88490cde065c4078815101a29a45178a4f13ee271c5458a4d1bd60cfc1008c3f00a205f410b82d105b61a6c34184dd110a26244818981171e09bc50c81d880a30cfc007851d089e11540e681f4809f015c00785370d6e1aec32f87db0a3a223c420898d11f6261449489911b1236943378287144e18044078815101a2ddc53489f7138e2a2c1cc80f7009e168407984c31bb628fc1b6860e809f26341438851111e25f40db85cf088231a43cf400f83fe003a008c72313a1003e330804f19c2013c008805f001e005e31881ee801f198c02789cb00be003c19b80570022013c050800f00a2020c02f865f1c3a1f7c631868709a61ae432f80d30692015c423886111c600fc488866f020e203c40a880d16b228bc4fb89c706da200c03180170bfe29542b4876918b6377406e8141116204ac1e380890f7a231a00bc4d316b20db442388350ab22bf400b88c70ada05c473240518106197c06980571c3a1f7c1a4855911f61ae41a680ab12e619bc4068a8b0446271c47d8841111e014450f40ab8fbe25cc4c8866f101a2a2c11189c7102a27dc47d8841111e0d2430382f9015602a623b88be80a32644337881513ee25cc4068a8b04462d7c47d891510a22104447831d14460144055400f8022028402b804f0106272c70e80a901a61f7c07789731252245447d8287001d03be34389091c5223fc47182871346203c40a8a2f149e1d3466d836d0ad230b42b685c705c502a6008804f0142017c31586cf0b0e1a7a050c663009e272c32f805709561a7402f804f01421ae4337880f145e02a41a48b9101de1a1c02b804f0cde1f7c40a89f70106034c4c888fb027620bc42b81f28277181c68e40ef922a38a422e890b0cde203c5278a6910f6244407781b88143272c3ef8e1d01421c6c70e813b001e0a1c173400f8ce6203c4068819145e271c54586e9149a0b9c007822307960c3c5c6885913f209b2050c0a111dd04ee4848835108e218448a8e2911c600fc48582871346041c554880f101a205c5ac8a4f15161f541ba8c830446053c09d8313135a0e4c4eb81c91a1632dc1d6414f88b2344209dc909106a218448a8e2911c6242c4d18287101e203440c8aa9145e271c37481e881af130c5b240a18cde20344e3896b1242071415f8287054d014e13680930db6027c39580d703b9013e008808300a61abc02783e91bc21712029c011009e18c42d589bb005a038c62a404f8106013c00840178502005a027c05f1ca500466b286630d2205dc02b80110cbe1f6c050804f0d7224fa027c0570022197c3ed80a1065e0d2402f89d90276013c17d89b705a2037c568817303ad013e269866f101e20544068817145e27dc4e38a8b0faa1a0c529845d051e273c007822300a623d4036818305020f2c28984770aee15ec303804e8277134c31b88490cde1b9c4078815101a29a45178a4f151611743418b870d36088c47a897701de0f2c3e38a5906ea07942e940a190a225cc4c6898502c2053a04fc6f90dea1b6411c809318b9005e339880f145e30ac40b87d517ea04ec22d40119aca198c3488177059a280c32f8de9002e027c05080111bd21a741438673101e203440b8a2f15161f5400781e313b2134c66d83cb00a61a0c4c08223050e2aa40318673101e28bc526880d138e20544fb87f311b20af41438559135a1c1436f81b50ff6186457e86d90126288c1378379030a0fb445d81711b8d078e4c681e313090a9e0c5826a83c70a1c339880d151625cc1e58223111e003c4078a2f149a20544fb80830c2226b40f1830d050e19cc4078a2f101a2a2c1118a4d138e2cca0f1c1e30ad20db45ac84c317ce076c1fe40118142004416640a18b2624a2008c28f050e19cc4068a8b001e00441438673101e28bc52688190dd2205c3ea880d1516271c40a89f7149e28644ec84d319b62aa4341888512ee1fcc5e88c8306e62f8405081e9994a0b12050c2870ce6203c5178a4f09a6320c5e888851552203454583cb138e20544fb83130736174a008c2870ce62034545800f101e28bc526881513ee29a41478083111e25cc4c6897d04460f2c30889ad072607a446f8011008a1e7c4c6888f01420a9c2618be7097612e40ed80df18f1004602f8011007d0b165278a2f17a2320c36e871904da27bc049807682c31a0c0b088fa84470e6411142bd83160c4c13541618cde20545af860117f6203454589f71432274c513880f145e29341e5818b13f6) (ReplayFast.packedGroup 6 0x53c06741b7823e02641808143003e0adc2ca81d7007d012e02580cf9a4a0f4c1ce8403018600e201ec099003e0adc065803106020644096807f00c6034c55183a306d206dc01e804b8b52033a01ec0990602007c15b80cb1546034c03f8031023e050c1d18369036e03d401f804b047634940e081c302da096c01e84f3042e00e416784070b821a420dbc007029e12e442a8d2483230e84240411f806202642a98191003e0adc04c80cb00fe018c0698aa3023e003c003814f036e08fc01c844507ae0db40f941b78322026400f8aa3056e032c03f8007029e034c3a5816d073e350401c419181a6007c2ca83a707aa111401c812b82da08fc3a5411f808e026418082b7003e047c2d4865d0321047e04c8301025a007c15b80cb00fe018c55180cf83722e4405d866f101e203405b8a2f151605dc49c893b08ee339205dc94712ca255463a817709f63222018c099060204b400f82b7019601fc0318aa309f200c421185950b52053c5c881d9016f203c40b8a2f0faa05dc2a0885f129100c604c83010286007c551809d0742007c15b80990602050c55180d3013a00fc02586650cc2196c299803103823504067409d8a62003c29a4099816e04ac04c809b03c6047c2d4814f0176034c072809d003e19840db821d180a00e41bd83e11cd106de01f8347074a0bec16b81d100720dec408412b816e047c2d481e3029e2d9c197869081a70adc03d81450f6102de04c80bb003e034c1d083cf1a7a02ec15b80b70f6205140b040b7856e01ec05b81dc81a70adc06980b7028a0dec0b040d381760adc3d8807b06f6077204cc11f0b520adc069809903aa07a4031807b016e06dc0f7812b06da1aec0f9cb9b16f236fa0f7c447089600fc19881dc8257007c05d811f036e16a404483cf072204aa0dbc0d303c6047c2d4814f0112198c0db41e983aa078c08f85a9029e02ec04482b7003e1ec409681490371075605d807f08de0f1c2048c5881a7034c27a81430149034e06980a483732e440dc8939128e24ec4e18cdc83732e440dc896512aa31d427d8b3b19b906e60dc8c7f12ad06e633788170faa2034545880f145e2bb466e839112ce217c66d8ba90a8d06de6df8d9b09fa2bba0a7c00f0061034e08f85a90b42169c0f180bb01120adc00f80450086050c09387b100c601ec0a78391077a0efc1b481b701a604ae35d812a81a7034c2c483c881a7034c1e441b7824a077401b8127008635442ab8e27081e2e442fb89b703aa17142ff81b702ee38720dbc7a5141620741e1414f824a077403185a901120dec1e78433089610141fd8e271722053c337880f101a28bc54581771272337449d4177837211720a7c94712ca255466e8b2d110d05063378994823f02ec15b814102861ec403d81e30132007c692811f024a06dc0e083d302da096c1b48039080e0b4c6508690828302ec0f481770282053a0c8c19906c2070a0a0c0bb02ee078c15b801f0476070c0c883a1028107a60f180bb056e007c03d80b7036e0f4c1cf83a1007e029411d857c836f0dec6598039047e06da0f1c1e30cce199405241e38b2a0adc00f80bb024a050c3d883a300f60f541e9840303bb32cc678803883af064c11d81c2838b0bec71240bb838a165405d8048838b02ec15b825f038a003c00f82b70176075c2478499093e128404482db05f61ae40ec880f101a293c54581dd12ae25cc66e896683bb217c43d41d98cde07264b286851329071615b80bb091e127c2508089038a099417d81c883af27542d08cce839327946df866f101a2a2c563802e838b05c40aa848f0176127c2508089038a169c02441c59b3627946df866f101e20345348a8b08f600bc5d285b512a506e642f84c512cd06de0cb81c306c609cc0cc4197808e010c11d81c3007a0d8a0bbc2b7003e1ec41ea83d3028a100c0b0ccb31a7200e20a7c39f007d05060cc8043014904ae6df8aed1b35012615b801f04be01241ae81c280930f1c00f812b0092160c6a0412b856e042e1af825e80930adc12f830505f60124183801f018a09d40cc821f13c61a4207bc58b0ad103ce1c5882081072664041897481df1674075c497164502ae1058b668143196c4ac40838a6e11d44b484fd098e2cf202fc8e1045622ac3b68781103d015e085810904d9014e0078d9e809f252c509897e802f268c5158b68801f003c359804f002e014c02b8dba80a7005c4ca8dd31b82013a00bc04f00a6011c00b80578c62003c28e89011bf1014e331800f0d6e013c6e0865f1662015c00786bb1b8212ac28e80d30cc214dc34e805313fa21bc34382870ce6203454589c7102a27dc41a8861120a243450c8a1f121a01041438673102a27dc482880d1516218441a884714321d344078a6b149e29a429b869d062a0c4c4d68393169a1bb423d8aab08f237dc6da8ae90036024c1348391093e08240418dd115e622c42b387eb06da231c66f82eb148e2fc467e815b00bd020e52c8c3f039232dc0ae84dd0de9014e47d898512ae24a44a4888f1082214448a866f061e0a1c4078815101a2064517873516be271c54586e9194a1584136818b03120254049820908f22d3420a805307ee0fe451f405f89b6275a027c04f1ac901460b78a06809f1984348800f0d76017c027865f00a2260404186631205020e02b894312a2003c35b89890cde)) (q (ReplayFast.packedGroup 6 0x292162c07f1b2d0afe13e8b12834b061413e81a4807b264459c800f00790aee618846908da2edc1c383da856f0acc24d807f1a4e36b46c18260844f2124340898f044e264a08fc11f12e5089e49b8227130d0a9e0298290824b04942a2429192f20a444c641c192ea252c4b481c111550a6623188aa85231a3c4b3428f8c6218cc01f4275801e1a04461424786c6091c0f582d0848f091c10882d084b3148c12c4273885e027212dc5e917b10966292803e84931814245863e847b09f45888a8f13cd08ee52c8a6f191908e619c8cbe8197126c15a807f0195012664085d90091087e3598b66843b0a64692421989d6021210bc493181d07fe2768d1283ef15ac2b48173071a00e20fac08109de11b20ebc00f1b22003c56341bf92761a144a44193899a2532091c8ab11fa2564146809118ad02ce0c982fb0132103420080b30cbe048c5b341938132102c200836b0b02026420582ab18fa1004324840d06d6008c0eb83a9007e197c6128b6681330aac5e08cb30131035635d8b6681670aac12f83c7005a102c238404f87c200e2018c0b312ea199c47e899713321b2401885c70bd21c8c2f68665009e03544078673051a36c400388aa81ab16441228193133228bc527868512d203544a5804d08ba1a6c0318ac705b60f1c06f82d711c22efc3a5821881ab164412281930cce23f43e688ab051a19cc40689c706fa24cc1158687061a06fa027c97f132e19bc4078a69145e1a144b4804f1862156c1b684a8809f013c6b74031816603540be82450c3a164432a866711fa265c33285bd12b2107c30b803111560a340488a44837f141c48b40d5848a18742c886550326035421084530b7e0f041dd8a15037e30b41558bbe832718742f5865507f616f206ec0dd097d02ce33388fd132e1b0c49582871332164430e80b30a9e152c2a8864b08a216f4339880f145e2ecc4b48367185a11a44a5804f1aa902ce0fb89990b22187432a85ed03ea1a1c48b819301662d9a0c9c99903ee18742c886550d0e245c0ff803f032603540e9836905ed07fe2f681f51c322d9a0fbc64d048218740fb85bd15ae2d9a0fbc23d007e1fa45b341f59bb62d9a01ec03d12c507ce0f5824683df0d9c25c8c25013a335c205838283db124460941e9986231620f1c5a114f10776516855a83b30df4237408b8c0e022a0eacb61133d07260fb82488383131451b40d58b2233e2045c8170faa14fc2a0880f0e6e022c4d6843d0e521cec06a83d9095d06e62f88a7e836f0c5c13686a5011213e45148391090103f624d801f057603f40218d250ca606642f141b196ce367c618861d0429047e08f8956809b01344a541ab903a259a0ceca510cdd065e016810508120d9c72f80388323003c48f817b8d72258a0b0c875001e224a09fc1b1168504ae2498c52824b1f4c3da8ae8823f22a4494811f11f503b60768975125623f44cc89591156245c44b860882432eb44cc411f96a2266207bc68112d103d616b82d1024232f2076cbff063e37f2069c8271299033e49a837312f903364768317123d031663787b905a503063408928817724ac4708d3f133102de2858bd5122d02666ff8038810f1e74572890080f7175c56e404d89a62662025c457093631cc55240498aba19046ae81e1033a345a020c85f12ce25cc2628948807b1a144c8403387460dfc1e84031803e0adc0eb8007048a28543a5803f028600c401981fb03da07e40d580cd024a126404380c48063007c00382450e9605ec1d1837f07a2192c07b400780f600f42ca8007074600c2003c07b008200e401e837b0746001c00f803d0b2a127c16f8648808300f42ca812a807b026415b803d00c62a4c096800709321284247849f0082053c07a8b91039219bc40b87d5009225244ab8967098a2a62024c85f0a8213f43428a491015010601e8063009100f601e800709321284247849f00960e4402080b7173636fc4f2866f009a203c40a880d145e27dc4128a8b08ba38dc269853b13322e2c01780ed14e502de03d85a7006101060038499093e12840078b91008226544a4866f152e05da020cb91016e19bc4078a2f02ee04fc02040b78d0a2592025c03d000e1264250848f093e012c0078b91016e251c4b2895518ea13ec54640b78cde203c4068a2f151605dc49c8ce51275012e2478499093e12845cd8dbf1b362794337880f101a28bc545845d0a7611e201ec007091e126424f84a1007a0e44025800f173636fc6cd89e50cde203c4068a2f1516117423c84d31aed00f6003807b018200f4023848f0932127c250801f016e02ec02d866300621b1203dc099056e01ec0a28a928183026400f82b7028603140218007091e126424f84a1016e02ec3a5805b04b60ccc3d340bb816e0894122804b001e2e6c6df89e50cde0134407881516f228bc5af836d08ba0f4471b84d308662e2c321405b856e007c02d40b7829e012a01ec007094200f405b814f007e026400f82b7018a08ec0cb825b0e9502de003848f0932127c250804a80630adc00f80c3006200e201ec2b7000e123c24c849f094203040b0803d00972e4405d866f101e02dc5178177179900f624f848f013a128400f814f00620b7c1bd84b9080a0f42018c01f089a0dec1e8400781320adc00f80cb1546034c180806300fe04b4018811f032200f40db804b000e) (ReplayFast.packedGroup 6 0x3c0c3c2cf1b3d035e007818711c20a0c04b816f1862082c4cb831f01ae15a2141c01511860a544cb418784f2003c0c382a102e605c46ed80150d8a09f41418289005a10242b442a1854209920c3c00f055e265c0c38014855f040c007866d055e05cc01c8ddb081a102436282b584fa15a2157c27904ba0a86016809685130a0c601802d19662f8c04b428384f2097a06bc00f01ae0e144a5427d8b0e053a09ac87f0269096e07089f2847730ac642414d87d619240a6419f82aa256456382fb1506098c13c82ab0542018c46188fd06c202440cf41f985e6136434d41ef8aee261a0d2ca2f18550596612809d097104ce2c5814e820311b40cb846e81bb04141f580dc8107138c305402583f2040401c4015804a00542ce8bbb002a0b8c1534015804a020c47086590156125c099892b03de168c4cc865d05d625fc4c388c302ca23f43128c3d0ec60db43a689f7034a2e2400a839107a507be099892b004a02ac24b897f0cb2261c461808311c2264c117865d057e23f2099c99901061afc4c986590d0e197427840838cb2196c012808316ce03b615a808503d201fc5448c7c810725640f7892b1186197447e8283130e06144bf802506d225d44218853004222ac09c80910106021424b899901da04cc4c9823b086611342248c0304b60c34138877114ce1f5437187670a8d096e16882d3057607345a3423b8b462c84042413381220a0c0c2822f0baa32ac11d87e30ffa1dfc0b186070265020e455895911fa020c49541ef8cb607bc4cc8ac71c8a02aa0f7c959055e25fc4c388c3004a0da4455865d11fa0a24048818503de125c35f899313322d5c2ea8cab0fb229642ad815506da097423484e9196507be4ac8091010a13f45434025926e230c01288ab0cb619644c3865d06f5009632d88c30cba23f4055849b004a23840f7899904b6059435f892b05d618943b189f7187a0db423480a9130e06146c7425b854e02ac0f7897f0d7e24ac32e88fd004a2384461865b1332256449b86590bd2096c4c381550efa06141cb839b0c4907be15383690cba02ac012849b0cb626646d982c304fa370c5ad83eb073a07bc2748c31005a20140e8862d0c5e1624647803e83df07bc234439d94ba379c618427d8cba02ac01282a711fa2384461827d0cb624dc24d89590cb2261c1738185072e0e14237856f00c605543be8255073716fc5d38762871f01fc4d342bf830a09f40b282bf0e910da61b486bd13250da6153836912fe0b8c1538b670707082c2718a5c86f725641c788fc86d326641b485d506f50dfe1b6893703a615542ff862f1076261a1bdc2a7126e2b1c5b3820b09c638645a1865b06da0d9c4ac855b1c821f6401f8a0b03a615542ff862f1446261a1b4c65916ce02141be8b42824b256427e812486c325644ff88fc840f2e2c4c241e18c7e19140f082070f110d7e28285eb09d229721a6c3850add0d1e2ec855c81cb039416a43458c0e18521a1c2a518f90cde0078d72866b02641e3810309ed0cce1b68b9c866314fc2a083f315910c8630286390fde1e8218fc58d029d07de18081f6863b131c27d8b3b19cd0c5e1f58e3c830724540c18d94861f10b467641b78c0606da17cca8b079507b620e8207072506c62e38a5c82672df40998c98834f207448a407189ba01c20c1c00f103902ce2ae815f0da901260598c6a805300a402440fd8d7e03f20bbc45702ed023e34e808e829b003c7364147801e2c9a079c4d3033902a60d88d94811718745d5402b801e00aa009c013059e01f63308b668027022c4ab82e7132a01f445482cf12ce17a44c8898518b6171c0a0880f102a20345178b5f138e1a2c4cc8a8b0a12051c47d828d15d202440ea850d08fa24d405488a90122214407380f304de25242ba8012828f0b3c4b3868b0cc62662079c4ef03d902a635d892881170b3c18382e712ae01f44548141101a2a2c5b38ae90ded01f64ab85e913220b9c4ca8985059e259c62d80a912e60c1c0a3808b06920514079866f12ae26144478841101a2a2c2848cdd1bea02244fd807c81e725cc447885110822524020818280fb205c3ea88150e9a01f424c838b029a341c06484731182005413c84c31336069c31d853e8117051c173899501520b3c18389730bd2259c4ab8991130a223c428884118b6039c2e385b312520a1c33b880d138e2a2c345850919ba37d41e58b3501161264079408b92e6259c4068a8b0a1220545af880f145e223c42889490082022c009414791f60b3c063c66316cd02a6167896705ce26542f485f118b602a416789670d161aec4cc40a9828e039c2e380a900fa338a054c92913221a2c4cc86f712ae2614337880d151614244e3881513ee2d7c4078a2f1292223c4288841050e0c3c00986070e0a1bc406382f91516142405440c7850e2614337880d151620543a68949014e255c447884108f62aac6fa84790112006c24f8391058e2bcc460801f0ace031c1b68c60861f1434656430792ce25cc27d895681d7167c075430189de085a173c65705c70b3c5b3404d809a25d216fc4d315610b3e0a581d6859b17c46ed82170415052e166814b04150b3662d80df0be20b346ed8a56859b003c2f486c48297316c06f85f11862295a08cc32102961a92065c00f0d95029603e84eb08d9009615a849b004a2c7c06581190cb6)))) (q (q (ReplayFast.packedGroup 6 0xc1af8db9102a0df40bc83eb0f3a27dc1cf80871862059200acb671ae62b1c27180831c3200fc195850709222992001c0031332082c5ab4003802a008c4cc804b132603ac4bf85d500061b0449580850cba23f413d824b093a2d9c6298b4300c60db40ee80ba810b00540118003093a238415980ab03ea021453d8d94810b13b401c83871601008e01180aa80bf15a42b5838d02de0c0401c40238046087c001404b8d7a000a011c02312fe000c27182168047000c5a184e309260a9c1b38e191c7a3094718803f12b206c41bf40038cb202ac1538015000625fc2cf82e7039d000e5b3804b132626642ea89870cb62564055802312ea000c234836d0ab61f843cd8b5d06fa24da025c0ab1b3e2d9c0118003062e008c001804b115602943918a5c8097000c32e88fd004611b403180150d7e24ac4cc8975050a196c4ac86e30e4229ac69f88e1010212341af81811a36355a011c65900be1afc02f83490156115c5528497126e261c1cb849b004622ac4ba80150336210c4498993054e10fc4cc865d11fa012c470821312fe17545ad8003176613e45598b530f661edc26b84d914d22d7c0f08a5880bf02ac24d805f11c21974025405f8d96266432e80150b4a02ac24b849b00460acc061897508ae2a9449b88ab125604e44c3831d12d2000c24388fd054e188c48b8cb106be2c0c52d404b930e22ac47e8457090e125c0258aa5126e06cc3e7877f0eba1c7c3c9805f010a24ac312899880bf0e5c47e88ab04fe25d412580150336210c4298893015224ac09c86e30dae2b0460b824f00be0d541898315007626b43ac89d7046610ec2d88b6e81530e5c4ba824b0d7e264c153843f076a0db4054800318ce11c2054c97512d2048464d408591fa021422b8497154a02a449b408591fa22ac13f8085038102a623a8987115609fc1d78397094a06cc3ae879304aa1afc0318975132610fc1da83b706da02b4092800308e10286337880f145e302411d8b5880a3003c00186c5001e261c6ed84e31332003c4a58003132e130c337880f102a35cc2f089f700930db404340038006003c02482a70416264c4bf8659130e26642ea80510fba156c1b687e7010e30c2028c00f000625fc0248993002a082c0288659056e238424d89990baa138c61881db0cba130c25581610fa620044118cfd125608fc050892b130e25d44c980150336130c429805b126e10fc065405b8b52007c02d80470439014600780491326000c4bf820b1332175427189751862076c2748015054e197447e819b0986210c42984ab02c222ac32c89870d960d2415c823f0cb625640488051126e16a419a88e104fe02a43e9880110461a6c4c181f905b6074428380cb05ae0c3421e84b50456275c402876f0eae17fc3e382310c81032e29f863f0c8a140c30381ed1a6502a63ee876d177a2962028c43f16520e5c303860516a6140c1c9875504622b5440087b5158501261058c3100920a9c30e89008093138c2758c310cba01240078015092e1afc49589751332169447e865b12b203f44558091050a188c09c8917091a2384214830d18e2307c0ec4049801e261c32e8015186209044cc85a511fa24dc32d89590cfa0124470805109361afc495827b0d06260c4c7821503a217fc07a8a2302021f940318a6b017501464ac88ab004609fc04881c302fa0ee46c740498b4a0adc01180c28007000c32e800f132e266400180d705761b14339880f145e2b1c6b985ef19e600fc19d8e3309f212c45f98e5d12b235bc5008b628007003c024805100062662028c00f029e0a2400a40038006012402880a9010a0a9c1578c308153003c0ba86c480a3003c00a86c504fa376a001c00f0092035c0288997000623841078ddb030d000e007804900a2000c4cb4051801e005402880848007003c00187d71295000e00780a90d8625d41a488fd0092261c06b85590986210c42984ab02c2115c343867317ea245c4078815101a205c51781a515161f5414183370bde33cc01f81071c6613e42588e5d0a7e150409185c312b235bc1f880a7038e088c555800317a626c40ad81528153003c12586370092035c26184ab02c224ac17580a9129602144cb817312ea376c2fa82568153003c47e84eb00a2281c00a81551a06265a024c00f01ae12ac0b080490196265c0ab89750d9a18dc14a81730152252a0b9c8e1133224ac4298673101e29ac68880ba82af003c47e8049019612ac0b088531086130c2ac80d71256265c6ed81db1332138c4a5817311c20a844618157126e04cc175828304af28fc1b6879882af0bac33a880f0ed6340c5178a6b00ea055c1b782568543003c271894b0092032c4cb8ddb01ae130c2c6816f050615c41b68a3e8197003c00a80cb02eb376c0b782a1054d032e00780150b3e032c0558051986213ac0284049801e05d414a80150b3e01240554295801e265c0b980d713321b142c3820f030f30c4339880f145e0a0c2b4836d1add05ce0078ddb02e6061c04b4175801e0a5400a81750d8a0aee0078ddb133209f64c18683131e0b3c1b24175852a1b0c007801504fa1f5c43f8175030e2faa14ac00f0b1a0a5461884eb09c619640b78a070d890abe0b782a1859e025a14ac20b001e16344a582950062367a14ac00f132e130c3628b591bb60db430642898b3e053a06bc0d70507) (q (ReplayFast.packedGroup 6 0x1afc58e8d9b13ca14040478c31047e016c14c868d0306324412d8c55061a0cac230803f0eda06bc4148c9e811f195c32c865b005600d407782a70d7e02f202ac4e914c5014e32b8035054e365432d865900561afc07782fb114200dc6f68c3108ce07ec0a64035854e00d432d865900560b3c52f8035059e16b404b40358cae026c15380530bda398c04d82a700aa35142ff86570006196c32e86590b762f1c01a8681130a255c49a808f160a288a029c09b054e01546a2865b0cb200ac32b8c31184a0f8c2dd80530072358c6ca4055854e026c32d8659005602e405f8c31018201540b240c1854e026c05f8d570cb6196401583670cf6208205fc5ed0f0a16fc44881eb0cf2195205cc65b0cb22ee4015409b8cae196c32c8d9b13ca026c1138d748137196432b89e50cb6366c0018a9f005601bc05c809b09360a645a880c1017b365401bc65b0cb202f401b83e31962051c0b2842b081626ca05ec6570cb61964283832b065a00fc08d83e91c3502e632b80030a02196c32c802b0cba130c27480b90d1a060c2518507061a1a943408206817320b43ea8b070079026e32d86590056195c234838106ce386a037c65d11f6195c037405386ce11c2026c4e3005500be1cb8e4f1649005600a8665055a00540178149091e19b40268519029e032c6598053189a097c05c83d30a9a0d9c718404d81aa00be00a866116ce0ab4017804d196600542478053013602f401f80db03ad02f625b8527026a333204dc09b0a561202029c3a100290136017866d001e1b1401b8015091e0ab433681bd089a075c17d80db074239741e6840907f900be336801501d60e840de802f091e0ab4026844d07aa02fc085404d828a12dc1568cb309ee097c24780bf1c720f4a017c1430742013472e803f089200ba026c2fb055a0cac16881cd03a6077c12f80bf1a8100be24786650902053c05e83d4802b030c00a802f000e0ab435d86b90ce6205c3ea800f0082013402981a705f60cbc16880c906c604b42a089e0819308440f94053801e0c1c63f800f0082014c554806303060bec12f4053927613ec49e404d858602b2017c49900fe3604659838708dd00565b3801503d20c146c0401596ce013406b80c3000e0ab40538015038a2e8405d80a9075e0d2433988170faa203454589c7104a203c5178a690496014c4a78a4d0d0227747128d77118200bc26884d505f2046404980c900ee117c06c839300b21e1c3cf86f50a8a0de40b183470885036612d8411172a00fc09680da819302ec05487130e2e0e4c3988c0a80a722545544015802a2662026cb671b2a0524026849f00a6001c0618651019632cc06c803f088e155c26182ad02fe03240318aa91735032613280c91b56354416b40d99966096c6ca4053809a0ab40a4849f019632cc06d8d94809b146c28f803f01b2014c4cc868d122a0bec02640db86560b44108836281af035c47d40c381860a2c06d88ed0516003c37940eb801e2dd206dc0c305161a1447d40d98d02005206bc68511da003c68a40cb889613942ab40c3800e230413a80070d0a22e205dc85101761a0442940bb801e1a1442640b1904207fa056c183103a1a4c4b340ab8d0a15dc4af404f83a2036c027400d89b62f3a002c0a9000a003438140a981520c6c0b040a98d0a223a052c5a1180d02861c88aec811701fc244816d19c502161be846880df1a04001405182aa352a025cccb0a8100d61968e4a802b2b1c6b98b67002a008c001899716ce35cc1678ac7002a00d4391875f0096324417e802d07c6102c1a98e1905920b2c01f866f0f3a20543a182f7072227dc2ff81ee80972d9c6b98ac7002a00d4391875f009637e472d804d83a60cac168404b87d624040f8832b1a3600fc25c862d00a100d65b384e701be295a011c3eb14ba379c6ed4015802a252c6238b671ae62b1c1a48003132e25d4362804d004600d43378b59102a0db44fb80030d8a2d9c025808b14ba261c27b80d901c5012e1f18870806b0d246b98b67188e00544a5897500061b140268023132e2d641b682b5002a01344a58003132e25d4337880f145e11740318d73158e2d9c01a850f11fa0bfc362863710a6224c4bf804b11c23734282404b8cde203c534835b0aba1a5c68140238006265c42188531126171c167872312fe039c56d8b5901e60dd40f28ca902be028200acb671ae62b1c0018ae1002a2c5c36240158006265c3378ac716ce020c6b984e31c3200fc19581d3040214dc01188c3002a24dc001899715c20b3c4bf85c708ae0d2442188531126203c40a881714d2293c5358b5f14ce15742ad837102aa0db401888e100de22ac025899305ea1c8c06f867e80df138c24a846880971a1414b806f09921f044eb81e10d3610dc1d9824f135a02c408480b480630aac54140238006265c5b38d73158e2b84167897f0b8e06544708e4505f622ac14f867715b6203c406881702aa29a44e38a6704c6156c0cf808106da1c8c36284e3090500565638d7316ce2b842e38003132e0054461802312fe06544708e4511560a7c338880f14d2156c1b68b0f12661c8c3624023859e04cc53c401596ce35cc00a897f0b420b3c53c401596ce35cc5638003132e005436285a7048a090c018850f130e008c196832b1a8a00fc224866f0caa203c2e38357178629a45da855c8047) (ReplayFast.packedGroup 6 0x279c18a808e80eb175400889651346203c53480610ab60fbc2ae88150f8e206437489f716be0a1c34c805702c21ce439f806700ea043c31d845706aa055c29e84de80cf268c40a8b5f0baa27dc124880d138e203c534828719021dac078800a80c3257c004c65f16cd00060aa801106920b6c000893b01162c52002c01112ca2b6c0aa806105d62344170890705da0bbc340896912b600444b282db107a19bc4078815102e29a45178b5f13ee1f1c53387d50492001449d804116e60dd4000845d009a228c03386ef011e0a740048166800b20f412e826304f2018c03f88a3027202d40578005020e02346878a7111d9001605c8005085a151a030c68112d200444b282db123e0184468866f1a9620340aa89c700ee202c451801112ca247c6c388ed051a00c445c8b2b01371984069407782aa0b6c000814512750186008896515b61a044b4891f05ca241c197801112ca256c22c819505e20bcc41e824d049e19c44078815102e20645af89f70f8e1f54124807700c2191456a83ef00f7014c380837680c329a40ca823101b618ec3aa8757085a020c059813301a2018408481130a8501de3208c4301b501a62d08b2280cb08bc114801112ca2a8440689c7102a27dc0aa883d00ee0174034806503aa228c497822f1172007c112880d138e20544fb880f14d200444b2883d0af215dc0be839905ba06ec2d082a912ba23b402b80c101b201ec3c88c6c80ef15e42bb8151017e026c55e874480371b0c48f400d89b60a4c51f867307ee2e644074001814e092c0f2801112ca20f42ea866f101e2054517817316be1d34497800d02ea23b400a816f123e0bbc01b804d0fea1bbc00d800115ce2df457986830d02105c62581850c35000600681e500b61c64077800100ee032a0bac01112ca19bc4078a2f05b60554152826500c6032e34c845c80e300444b2807111a2093c34c8aa880e3247c0f2801112ca19c44078173125e28bc133883d049600544518071001a1a1c06541738baa33aa0b7c26714d200444b28281051a0a1c46888a3123e0054557892e82db2034545881516be1e0c20a8b9318d905660088965050e115c0b8826104ba018c16d8aa908be043c1b68a3312bd02c6007801112ca1a740ac802f133624bc2ff838b092206e405840fb930e003c4af403392ba003c4bf40218b1629e407d85e9071619242db80210b160e2c2b683a3006606b42c240fb8cbe367a05bc6b916cd0086333858b14f200842f485f91646126424b838b17be02044998471005a03ec12f82c10d72083405b40218b162c8c24c8021006734a41c5858b14f200cc324841f1acd059601d8d2e82b322e400788c2827b0134342883c824b049426784cd10720132092c83d1276136c026410f8d2a00444b28671102a2d7c09288190dd2203454589f71276137426d883d021e1a045b3805702c20134375822d0c0a0d5404180eb0e5a04f4574866102b105862b9810b011e18fc20980aa80af2064374880d138e0c5402b835082b71adc5b340738022259449d8073145e0a5c535845d0d32094a0acc1931271055e1778e2c82a70a6c33888190dd208bc34c834e829f04f41aa414982920a9417d83290d86091a0a6c03b0eb1051e02e826c812f197c4c240758af21bac536406d80da01d404b4145855a20220a1c04d01ad04fe008866f12c904d63558b668267207416982db03390266184838d013104b62cc8c14814b0a8c052412b81c20b4c63783e301ba00e2092c6070dc9048e57e80bf0aed004632b801116cd0486174874e812f025c01b411f810600da08dca6d0abd02a605481e0817702a405d8320823302ec0548330821702ec0548344816702ec0594029815200a203dc0a900f5040605480bb182103f605480bb1ab503d605488be81df02a468b40ed81520b1a04fc0bb0152027a075c0bb01522d3206dc0a90f11036605d80a90e15035e05d80a90f41032e0548ca8819302ec0548b32818b02ec0548158801702a405d800a801302ec0548008818302a405d8c68817f02a410440598176016205ec0bb015226ba05cc0bb1789026e05d86d4812f02ec368408f817602a44d64083815202ec1c9406f817602a436f405f817602a437d403b817602a401d405b81521b7202ac0a90df9014e05486f8809b02a44eb403781521bd2015c0bb01522952012c0a913f5004600886571afe000a008c02500221af432c865b009a38640158b430256195c001868d0306020c01f81d31ac60e0c205803903fa31541f582211009009600886bd0cb2196c0268e1900562d0c0958657059a04fc1c6805f012e07dc3be80250b7e18d41c48d94806b35145d540118cb6196401a80110cae00dc001865d01da0152008c0370cae1b2c32c865d0cb6195c0158035006e00442d4800301fa0152008c0370cb2195c001865d1cb2196c32c802b00a630c41538657188e060c0e8821900210156340811e80a700dc32c86570006197472c865b0cb200ac01a849708da00dc1538657188e060c05c8d4501c2368c06240378cb619640158035054e03bc32b8c470306014c35f803680a70a9c32d8659005600d424b805500a603bc32b805b188e060c648825b18aa0cac01f83e9061a01bc0018c311bce22342e38681130a25f411e88c080b7014c32d8659005600d424b8055054e01bc32b80030cba))) (q (q (ReplayFast.packedGroup 6 0x1a6c26184d7015210fc497823512ba320403d855a80cb181400889650036000433888170faa256c41e85db0bba1a540a140518022000400d896512b607e426c82f30c7201c2018c02b033600444b2802111a2006c0008671102e1f5440a89f716be203c5358a4f0692256c018805b00ca01440fc84d905e618f4038c70f14210196178872680b710f461a4051907a036c1018578806300044ad8641198e171c2ea892f03c62572015c2c3117200ac06088ec805700444b2801b0ce220344e38349030a09ac13781110056329a010c01112ca259c00d80c70ce62034004895f015a01447228021117201f447681851146271c55f894c8043014405b8963015a259c0088965003619cc4078a690042258404c80af0061014605b8963015a0b0c004895f12ce00444b2801b018e19cc4068a8b138e203c53488ed069200044ad893b00b6257443688b9030a2d9c330894d00a237ec41383cb005609c2002c0050ab5016e00d801112ca00044ad85d514b201c4079405185f6006c000801112ca0ab4722825f1276010457b40218b660a4200bc06300fe1b8c451400196ce19844b380210022259400b80d5123e029422b8537107a006c339880f101a206451789c70dd2329452580c711da000446881a9001a01cc68f80510ea500060088965002e029400d80d5123e19cc06388ed16ce206437488150e9a203c5178021000222e4117815317ba117416d806304c605540d18185011500060088965002e029400d80d5123e253433980c711da20344e3880f145e00044ae802102b20ac44f788a28043029406a891f12ce00844ae8001818e00044764021802225944a680d5123e029402d8673101a2a2c03286370d8e008418980a680cb044408a847a804300844b380a50c6e004406a86c70d0e1a7400b8965123e253402d867310321ba44068a8b08ae14dc41e869509b605b4047808301d605943968ae909ba036409282ed029d00860528637002203543638967002e259448f805b0ce620544fb8b5f101e293c41e8a3f0cbe257c01085c70d360584176808c8043259c0528637002203543638965123e005c02d8673101e293c51f836d0042234432f895f102a1d342b7815502e222e411781a3030a029a010ccfd1372283a00bcb4112d2005c35b8962802f2d044b48661129a022c0088965002e24bc06a891f00ea23444b382eb1276008433880b311da015c4078a6b1a7e340c40689c7102a27dc5af8b410a6e20f404d82bd01d610dc30280650c8501de1c68c0280eb01d44ae80a5168225a406a891f12ce00040534075927600840088965015a0a440ad89630ce220543a6807718b613bc181808100ea098a03bc93b00ee13b41c2846a80ef24ec1a68075802e24bc49d80d5123e05540b888b9144201d2010c0d5123e00444b2829300ed005e49d802112be02cc05280d511da124400b8969016a06ac008896501aa247c14386710c022584330894d0922259c000895d00d202c2042c49101f2074404240b58022259406a891f050e19c440a89f7161222e406a891f0922259c000806912b9005e0088965123e23b41438671101a271c41280cd0c06005c514826d036e11dc4a6408589da0212059c0c112cd00860ad802101661a7400880d50d8d02ce33189688043035448f88ed127600844ae8967000202960ad896281372a2c1cb89bd08fe181407a408b8cbe257a03bc08b11a1016e00d8966809f074c0e8804f022e00fa028c05b0e65006e008896500ee026c052893b0116247c00d88b9053e0a2c45188ed00fe12541c782c50f96300200dc01b12c601dc04d80a51276022c028891e803701dc04d80a51276006c045c01112ca0a6c14e88b90116228a052c0ad013601dc13c801112ca02d4059895d02e221b4130891f00c60a1c4768669014a25344978c070b3616345bc896312be0db451389f512c102ce03b809b016a00444b280c111da0a1c05980b9123d030633180f6817324bc36183731a6e258a05ac01112ca22e414f829b0516228c48f814911d9026e0088965013622e414d891f00ee02d417d881c816b01dc0088965013622e414588ed053e228c4ad827904be0d0c031893b02ee2a5c09f40b380222594143828d123e001c45140af8f16257204dcb67013606440088965050e029e33188ec8137004431b86cf00a3207403b8279002225944368a8300a2257203bc8d10022259414080c711d9019e04980be800300444b28287107a175403b8061000219c44f88b5f13ee0624407880d0ab6157457e857b149e271c0ae826b062a042c0da808d196e043c216806708ae0ec41bb408d85de0d2c02683ef0c89019e2ea801112ca01dc5af8b7d117219144f8855d1aba019c46881550d0225a409f880d138e198c476828704de09ac1a5810f0912026a03bc0111536259203ace2f1145019e2ea829302be2b62000c01112ca17544d1880f14d201842ae881516be27dc124855b0f8e20344e38a4f050e099c41e807516fa19141168067085a32dc67e8005069623440b4800104da1cf4451808d0105019e2ea89a3101e29a42ae88150f8e27dc5af8a4f050e01dc34c805702c2019c18c40778baa32dc67e82ef01dd01d600889650baa268c4078a6900c2157440a8b5f13ee09242ad87c7101a271c5278287107a0fbc03a8cb7190633f417780ef009a) (ReplayFast.packedGroup 6 0x445b389990d1218dc4ca88410822188467983e906b2001c4be84c10986230427c851b12e619bc407881714d21f5429f888119b21fdc07385c712922b6c557830f02c600ba003c01113321a2400688fb16ce26546ca804700360fa4260851b12e6011427c895719e625f41ac888119b2038c3fb81050b8e252462a801714b602240518ba518ae1ecc1408a6911be2abc0038934802f00444a48b6713321a241ac888101fe040c0828cd9001a23ec02383e90982130c6ca8cf3132a315452d8b9d06da047451f8357051a2a4c454400d96ce365400b8d45001a00fc1f48af90032146c2604019802236545b380171a8a003401f801b132a33cc4be80190cde203c5348cd90b8e1b8437f401b9cba0c4200cc011132a255c6bb89c4802f00443338985132a010c19d80e11c660b4c63784f9024e397409580dd12ae3094391803908121bfc5b1847904f21edc13b89f702fa16f42ff857e801b074c19c854880130a3c65e400589d230c464881d105ad000e00189968003259c00889650002006c40e8b67001a2344004895f0cc619844a68673101e29a400c84c300821a54002847106da156c4ae8077004100160008019008200444b2801b12b6001448f8b670cc219cc40b8a67129a198c476800d002e234200cc0310c6e2d9c33188ed0cc22534000895b0022259400d8005123e19cc4068a8b079600244af89c7057a20544fb880f149e29a400688d10d0625e43408a19010600ec39e87870ff218644cd8afd0af2288c45c802b12ba320c00c81690236157400e83768063000400880050d9d00be0268d3a805717a4542401981061e7c0478005123e00044ad801b0022259433988170faa203c5278a2f13d6320c5e8804b026e04f2006cb670cbe0064000800d0082130c002891f05d6006c008896512b619cc4078a6b04a6018c40b87d5101a2a2c40a89f712be2864015894d082e10742a28139186e228a015c95f0032000400680410986001448f82eb003600444b28673101e29ac1298063101a2a2c40a89f7143202ac4a68395125e121423640198022259400d8005123e19cc40c86e905d62d9c00c802b005e0d5468f82050106015c053402f907a00044ad800d09ae136400c802f00a61c5c01584d3000a247c175801b00222594339880f14d6094c40c86e9101a271c5b381310272020c03c8cd100ba09bc053402f8002003402084c3000a247c175801b00222594339880f14d6094c03184c918762572015c00112b6003426b84d909a601042618005123e0bac00d801112ca19cc4078a6b04a6018c40c86e9101a2a2c523883d0e2600dc5608139114601e461b8c1b12990066000895b001a135c26c801112ca006c002891f0ce62064374880d138e0bac5238b67107a14ec33183551a3e2b0447686a3062a047a006c01112ca006c000895b000a247c33988170faa20344e3881513ee203c52782eb148e2d9c3418681107a33f40f3802b001a24bc01780190cc623b402b808b057a017c01d87c90ff2145c51186190bb602ea00cc02b000a247c00889650002256c00d8673101e293c67e800d125e00bc1758a4703ce205c3ea880d138e2d9c340883d0232006415e80a6805f00444b2801b0002256c33988170faa2d9c21a853f0cc213fc4a6402b800a247c175801b00222594000895b148e19cc4078a4f19fa079c40c86e9102e1f5440a89f714d62d9c4bc86870d0220f42ff862b0c3e0a3c4af8963020e17542ed8d21015615e466984190106017c39e80370ef205ac0908185064d0036002891f05d6006c00889650002256c339880f149e33f42e38a6b04a62064374880d138e2d9c40e883d00560034186833d0682347c1a788ed01d204c43518d0d028e104466980bc801b2d9c0068661129900364bc881d000a247c00889650002256c00d8673101e293c67e85c7049616fc2de804f05d6291c0f388170faa203454589c702aa2d9c41e8d4f0cbe198c638895f11da039c15e802f09fe020c3678037001a177c49d812d12b900be29f847908260462015c979192e2072010c8ed000a00444b2825f04c605c445c82c1005e24bc24c8c32803b177c4b34019811625a2002c06112ce202c5b3817b0022000400d8965004223441a4895b0ce2203c40a8817145e2d7c3ea8005127601040d28019087a016c29f85470c0a181c08682df00b1006600889650002256c01088d1000a24ec00e801b0ce2203c51780410d06069440a89f70e9a2034161883d0032015445c8751005611741278bf903961c1c036402b907a00444b2800112b6006c338880f034a28bc6048a6b0202094200ec2f10bba03ca00cc01112ca0084468801b000219c4407895b000a24ec22c8041145e116c22e82df0336069440b87d5102a27dc54e8b5f069220f402986f1003201b40298701009a1f0c1bc80db1702331c06b8ad4800b0084468801112ca006c0008671101e293c40b87d50056066c01880510c0e1814533881513ee2d7c1a4895b00ca0bc434b8699000a257400e843d0c8a151c29f8231021a053200ec19b0002006c4ad883d00a6013406d86f102c22b5400e892f025e01a424c88a2800b006c0088965000219c44078a690009019601088d10022259400d80010ce2203c52788170faa00ac0cd803100a2115c40a8b5f14d629a41a4895b107a2844128806300ca)) (q (ReplayFast.packedGroup 6 0x16fc2de804f00162d9c16982db00021a144ca80070cbe2614330895703a6198c0cc88fb0012205440689f7138e2a2c006800f1252292435c86bb06ba237c01e83071a0604ec00c847a801f004400180010d0a2d9c00586610012203454589c7102a27dc05680050b7e16f402782d305b6265432f898512ae198c47d8841168216cc1a48057057a003c4ec83070d9e339450c863701da01bc185866a801f004400180010d0a2d9c005865f130a001c4be8661001220344e380ad0cc623ec15e80050b7e16f402782d305b6015c1a48957102a27dc545800d16be203c5178a69132a074c0cc81c710821adc01e875b001e07541378935031202140df84cb18ae2bb425680bf0aea11740358029013d003e0088819132a255c4208093003209a45c78709017d0036000868510822d9c135826d0312062c04a809300ce048c67289df0d6e1aec01e89290c0a003a005c003000a16f405685bf03a62d9c1a083e7007d002600880010d0a19cc4ca4007800a16f41b38003026a004400180010d0a26545b380ad0cc623ec00285bf0b7a013c2b782d302aa0b6c68188df07c2300a002c00300021a145b380050cbe004a002c00316ce198c008800300021a144ca8009007a25f42e380ad11f6003400a8017007e0014003827905020a3446f88a91c8a030c17d81bf14fa24d2003c0110006000434289950ce2000c0008685101a2a2c4e38815020e2d9c04b89f716be0d24000869316821f1c124805f0ef20c94135800704d90016008800d002e00fc083800300021a142e3800911f600544ab8005132a179c01e897d108202b45b389290392197c14389a3130a066456c880f102a20343e380f914d229ac5af89f7138e2a2c0e8855b049200e45a2836d00de020c00783ed0f461cf400c826f03aa006c536800b17e20ba46a489488037009c11680290c8a15d46728440802f000c00086850b8e002447d80050bce02b402181d313c6039200ac00300f900360018b670cc200442e3800300021a144ca897d155a00442e3800300021a1447d899512fa02b4006855d13e22054338828705020a3449488df1152391400a8016801b00240018b67001a1aec008800300021a144ab88fb132a00f44be80ad16ce27643378815101a27dc5458cbb19ca0f2c66e88a9012e00444ab88fb132a210409d8e7900ce00540af88de801b004400180010d0a255c20880470b8e002447d8005132a179c01e80ad16ce24a40e48287134620544068b5f138e2a2c64e865f130a0664007801901f207442dc8039080e006c00689d880370044023800300021a144ca8b6704b202842184019802220544fb815512ae25f44ca8841012a02444548269171e08dc1cb8067018a057c46088df003e0ac40dd40058022000c0008685132a00f44be80ad16ce2d042d9830d067e0d04197803f1252104414389a315b2001440a880d02a22d7c4e38c9d04da01f44ab8095001e00ec07e8747144a063a00bc0cf037d003e0088995134620344e38841019100260018b670cc6000c5b3865f0006000434288fb130a0024008800300021a144ca863716ce2d042d986b912520a1c4d18313062a2034545800f171e19ac20d861900de1fea007c003015a2d9c35b89d900021a141348661001b33744ab40098022000c0008685132a261447d8b670d7224a414389a3000a205440689f7138e2a2c136800316ce1984003c0010d0a21044ab8a190049001614389c91345000e008800f1b2a001c07080df09560fac00b800d000a000c4cc8019097219bc4078a69003617fc6a2803d0d8a008c2ea80090ab603ec1b6862f0319006e48083fe803300440078005000612ac6ca8007002e00341f580df0966297439186c51cb6074c17b85c5130e17fc33780098b8e0fac40a800913ee00e42bb840b185d0016255800f1b2a001c00b800d07d6038406f8681000a2ecc52e85c70e4600f400c880f102a29a44fb855b06da0dac5ce8391007e29dc0e982f7130900660088140801b25f43408032800f0044006800f000e1a041f584bf148613e46ca82d905a631bc0e98197005a376c72e836b0b7a1b144ac83910bfe18745b58986801b003c003868100060fac25f84c31486365468d81290b8a1fdc0e9894b007e0ccc5ac400787d6001c25f4005801e365406f84b500090026407881514d227dc024855a800f003c6ca83eb000e037c002c0e1006a00440078d95000e005c259800507d6130c4ca866f102a27dc0048ddb09c625245ac836d019e021c32489848013004400789950cde2034545899112ae25cc6bb8b0d08f224d41c8879d06fa20ba003c011000a255c1f5800f1b2a265452184f9000e04a4169819706460daa003ca43001e365400489010fee376c003809c801309cc6ed8e5b004607440fe822105a900161f5800f1b2a00340028a430a5639740e9823904361714016800905a900361f5800f1b2a037c0708017006a003200bc0e101be0fac0a586d3043600e40d0803e801b00444c8800f07d636544cc899512fa19bc407881514d227dc006879d06da10242ad80390b8e379a006c391075629dc4c24005801e365452b8005001e365452b80071ce6290c00682d903a63972006c01114ae255c0078d95132a290c0038e7305a6065c4e1800c800f290c00780070a3633541678612801b13e437f8478800f) (ReplayFast.packedGroup 1 0xa9c0018b670d4e004400180010d0a2d9c056866311f600144ca85bf0b7a013c0038287050224a452488de800f004400180ad000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h52 h58 h59 h61 h81 h97 h122 h123 h126 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1110,(R u70 Z1941 70),Z2807⟩,⟨⟨Z466,Z4003,Z466,Z466⟩,Z1379,(R Z2218 u105 105),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u70 Z676 70),Z4078,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,Z2388,Z3382⟩,⟨⟨Z902,Z4153,Z902,Z902⟩,(R u97 Z1724 97),(R u123 Z2628 123),Z3616⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3875,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u71 Z1156 71),(R u71 Z1991 71),Z2835⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z4021,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,Z1402,Z2269,(R u61 Z3227 61)⟩,⟨⟨(R u71 Z726 71),Z4094,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1552,Z2414,Z3433⟩,⟨Z957,(R u97 Z1774 97),Z2689,Z3690⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3935 u126 126),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1202,Z2033,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z566,(R Z4046 u126 126),Z566,Z566⟩,Z1426,(R (R Z2328 u105 105) u125 125),(R u128 Z3309 128)⟩,⟨⟨Z768,Z4117,Z768,Z768⟩,Z1576,(R (R Z2458 u44 44) u64 64),Z3491⟩,⟨Z1001,Z1832,(R Z2750 u125 125),Z3746⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3987,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2143 u44 44) u58 58),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z622,Z4062,Z622,Z622⟩,Z1485,Z2353,Z3331⟩,⟨⟨Z856,Z4135,Z856,Z856⟩,(R u128 Z1633 128),(R (R Z2567 u52 52) u58 58),Z3566⟩,⟨(R u6 Z1069 6),(R u97 Z1884 97),Z2771,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3832,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1127 7),(R u70 Z1949 70),Z2814⟩,⟨⟨Z474,Z4007,Z474,Z474⟩,Z1383,Z2253,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u7 Z691 7),Z4082,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1531 u126 126),Z2393,Z3388⟩,⟨⟨Z913,Z4158,Z913,Z913⟩,Z1731,Z2675,Z3633⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3883,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1172,(R u71 Z2000 71),Z2841⟩,⟨⟨Z528,(R Z4030 u126 126),Z528,Z528⟩,Z1409,Z2274,(R u128 (R u123 Z3243 123) 128)⟩,⟨⟨(R u71 Z732 71),(R Z4100 u126 126),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1561,Z2420,Z3443⟩,⟨(R Z977 u52 52),(R u97 Z1784 97),Z2693,Z3710⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3957,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1213,Z2043,(R u128 Z2896 128)⟩,⟨⟨Z576,Z4050,Z576,Z576⟩,Z1457,Z2333,(R u128 (R Z3313 u126 126) 128)⟩,⟨⟨Z784,(R Z4121 u126 126),Z784,Z784⟩,Z1587,(R u128 Z2464 128),Z3509⟩,⟨Z1011,Z1839,Z2754,Z3754⟩⟩,⟨⟨⟨Z427,Z3991,Z427,Z427⟩,Z1339,(R (R Z2164 u105 105) u122 122),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u6 Z635 6),Z4066,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1493,Z2360,Z3339⟩,⟨⟨Z866,Z4139,Z866,Z866⟩,(R u97 (R u65 Z1679 65) 97),(R (R Z2588 u113 113) u122 122),Z3572⟩,⟨(R u6 Z1077 6),Z1892,Z2780,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1139 71),Z1958,Z2819⟩,⟨⟨Z484,(R Z4012 u126 126),Z484,Z484⟩,Z1387,Z2260,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u7 Z703 7),Z4086,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1538,Z2401,Z3410⟩,⟨⟨Z929,(R Z4163 u126 126),Z929,Z929⟩,Z1746,Z2680,Z3645⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3903,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1184,Z2005,Z2846⟩,⟨⟨(R Z551 u44 44),Z4034,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1415,Z2304,(R u128 Z3295 128)⟩,⟨⟨Z749,Z4108,Z749,Z749⟩,Z1565,Z2430,Z3471⟩,⟨Z986,Z1800,Z2698,Z3716⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3975 u126 126),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1291 u25 25) u58 58),Z2054,Z2904⟩,⟨⟨Z580,Z4054,Z580,Z580⟩,(R (R Z1476 u89 89) u125 125),Z2340,Z3317⟩,⟨⟨(R u1 Z795 1),Z4127,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1610 u64 64),(R u128 Z2478 128),Z3524⟩,⟨Z1039,Z1848,Z2760,Z3759⟩⟩,⟨⟨⟨Z434,Z3995,Z434,Z434⟩,(R Z1347 u59 59),(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z651 6),Z4070,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1499,(R Z2376 u126 126),Z3353⟩,⟨⟨Z886,Z4144,Z886,Z886⟩,Z1705,(R Z2593 u122 122),Z3578⟩,⟨(R u70 Z1093 70),(R u6 Z1920 6),Z2786,Z3816⟩⟩⟩,⟨⟨⟨⟨Z162,Z3864,Z162,Z162⟩,(R u71 Z1150 71),(R u7 Z1976 7),Z2830⟩,⟨⟨Z506,Z4016,Z506,Z506⟩,Z1392,Z2264,(R u61 Z3168 61)⟩,⟨⟨(R u71 Z717 71),Z4090,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1543,Z2409,Z3417⟩,⟨⟨(R (R Z950 u67 67) u81 81),(R Z4167 u126 126),(R (R Z950 u67 67) u81 81),(R (R Z950 u67 67) u81 81)⟩,Z1763,Z2685,Z3656⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3917,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,Z1193,Z2019,Z2862⟩,⟨⟨Z555,Z4039,Z555,Z555⟩,Z1419,(R (R Z2323 u105 105) u125 125),(R u128 Z3299 128)⟩,⟨⟨Z758,Z4113,Z758,Z758⟩,Z1571,Z2437,Z3483⟩,⟨Z992,(R (R Z1825 u44 44) u52 52),Z2736,Z3722⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3983,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1306,Z2135,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R Z604 u5 5),Z4058,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1480 u89 89) u125 125),Z2345,Z3321⟩,⟨⟨Z849,Z4131,Z849,Z849⟩,(R u128 Z1622 128),Z2541,Z3550⟩,⟨(R (R Z1055 u69 69) u81 81),(R (R Z1875 u5 5) u33 33),Z2766,Z3775⟩⟩,⟨⟨⟨Z443,Z3999,Z443,Z443⟩,Z1375,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u128 (R u123 Z3083 123) 128)⟩,⟨⟨(R u70 Z667 70),Z4074,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1506,Z2382,Z3375⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z4149,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,(R Z1716 u33 33),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3610⟩,⟨(R u70 Z1100 70),(R u6 Z1925 6),(R Z2801 u126 126),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3829,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z2811⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z4004,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1380,Z2250,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u70 Z677 70),Z4079,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1513,Z2389,Z3384⟩,⟨⟨Z905,Z4155,Z905,Z905⟩,(R u97 Z1725 97),(R u123 Z2640 123),Z3619⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3876,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1158,(R u71 Z1993 71),Z2836⟩,⟨⟨(R Z525 u67 67),Z4023,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1403,Z2270,Z3231⟩,⟨⟨(R u71 Z727 71),Z4095,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1553,Z2416,Z3437⟩,⟨(R Z973 u52 52),(R u97 Z1775 97),Z2690,Z3696⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3937,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1204,Z2034,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z569,Z4047,Z569,Z569⟩,Z1428,Z2329,(R u128 Z3310 128)⟩,⟨⟨Z771,Z4118,Z771,Z771⟩,Z1578,(R Z2459 u64 64),Z3496⟩,⟨Z1002,Z1833,(R (R Z2751 u113 113) u125 125),Z3749⟩⟩,⟨⟨⟨Z421,Z3988,Z421,Z421⟩,(R (R Z1320 u89 89) u122 122),Z2154,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4063,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1486,Z2356,Z3333⟩,⟨⟨Z858,Z4136,Z858,Z858⟩,Z1634,Z2579,Z3568⟩,⟨(R u6 Z1073 6),Z1886,Z2776,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3854,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1129 7),(R u70 Z1950 70),Z2815⟩,⟨⟨Z478,Z4008,Z478,Z478⟩,Z1384,Z2254,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u7 Z694 7),Z4083,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1533 u126 126),Z2394,Z3390⟩,⟨⟨Z916,Z4159,Z916,Z916⟩,Z1733,Z2676,Z3635⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3884,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1176,(R u71 Z2002 71),Z2843⟩,⟨⟨Z532,Z4031,Z532,Z532⟩,Z1412,Z2276,(R u128 (R u123 Z3244 123) 128)⟩,⟨⟨Z735,Z4101,Z735,Z735⟩,Z1562,Z2421,Z3446⟩,⟨Z979,(R u97 Z1786 97),Z2694,Z3712⟩⟩,⟨⟨⟨Z315,Z3959,Z315,Z315⟩,Z1269,Z2048,(R u128 Z2899 128)⟩,⟨⟨Z577,Z4051,Z577,Z577⟩,Z1462,Z2334,(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨Z787,Z4122,Z787,Z787⟩,Z1589,(R u128 Z2469 128),Z3510⟩,⟨(R Z1028 u5 5),Z1843,Z2755,Z3756⟩⟩,⟨⟨⟨Z428,Z3992,Z428,Z428⟩,(R (R Z1344 u25 25) u59 59),(R Z2165 u105 105),(R u123 Z3050 123)⟩,⟨⟨(R u6 Z644 6),Z4067,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1494,Z2362,Z3341⟩,⟨⟨Z868,Z4141,Z868,Z868⟩,(R (R (R u97 Z1687 97) u105 105) u113 113),(R (R Z2589 u113 113) u122 122),Z3574⟩,⟨(R u70 Z1086 70),(R u97 Z1895 97),Z2782,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1142 71),(R u7 Z1965 7),Z2823⟩,⟨⟨Z490,Z4013,Z490,Z490⟩,Z1388,Z2261,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u7 Z704 7),Z4087,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1539,Z2404,Z3412⟩,⟨⟨Z931,Z4164,Z931,Z931⟩,Z1751,Z2681,Z3652⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3909,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1186,Z2011,Z2847⟩,⟨⟨(R Z552 u44 44),Z4035,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1416,Z2306,(R u128 Z3296 128)⟩,⟨⟨Z751,Z4110,Z751,Z751⟩,Z1566,Z2432,Z3472⟩,⟨Z987,Z1812,Z2700,Z3718⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3977,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1292 u25 25) u58 58),Z2059,(R u128 Z2905 128)⟩,⟨⟨Z586,Z4055,Z586,Z586⟩,(R (R Z1477 u89 89) u125 125),Z2341,Z3318⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4128,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R Z1612 u64 64),(R u128 Z2480 128),Z3539⟩,⟨Z1045,Z1849,Z2761,Z3760⟩⟩,⟨⟨⟨Z437,Z3996,Z437,Z437⟩,Z1365,(R Z2169 u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4071,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1500,(R Z2378 u126 126),Z3359⟩,⟨⟨Z889,(R Z4145 u126 126),Z889,Z889⟩,Z1707,Z2594,Z3579⟩,⟨(R u70 Z1095 70),(R u6 Z1921 6),Z2791,Z3817⟩⟩⟩,⟨⟨⟨⟨Z163,Z3866,Z163,Z163⟩,(R u71 Z1152 71),(R u7 Z1977 7),Z2832⟩,⟨⟨Z507,Z4017,Z507,Z507⟩,Z1393,Z2265,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4091,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1544,Z2410,Z3424⟩,⟨Z951,(R Z1768 u33 33),Z2686,Z3658⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3919,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1194,Z2022,Z2869⟩,⟨⟨Z557,Z4043,Z557,Z557⟩,Z1421,(R (R Z2325 u105 105) u125 125),(R u128 Z3300 128)⟩,⟨⟨Z760,Z4114,Z760,Z760⟩,Z1572,Z2439,Z3486⟩,⟨Z998,Z1826,Z2742,Z3724⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3984,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1312,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z609,Z4059,Z609,Z609⟩,Z1481,Z2346,Z3323⟩,⟨⟨Z850,Z4132,Z850,Z850⟩,(R u128 Z1626 128),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3551⟩,⟨Z1057,(R u97 Z1879 97),Z2767,Z3776⟩⟩,⟨⟨⟨Z459,Z4000,Z459,Z459⟩,Z1376,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u128 (R u123 Z3084 123) 128)⟩,⟨⟨(R u70 Z668 70),(R Z4075 u126 126),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1508,Z2383,Z3376⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z4150,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,(R u97 Z1720 97),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3611⟩,⟨(R u70 Z1102 70),(R u70 Z1935 70),(R Z2803 u126 126),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3830,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1118 7),(R u70 Z1946 70),Z2812⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z4005,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1381,Z2251,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u70 Z679 70),Z4080,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1518,Z2390,Z3385⟩,⟨⟨Z907,(R Z4156 u126 126),Z907,Z907⟩,(R u97 Z1727 97),(R Z2643 u113 113),Z3620⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3880,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1163,(R u71 Z1997 71),Z2837⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z4027,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1404,Z2271,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4097,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1558,Z2418,Z3439⟩,⟨(R Z975 u52 52),Z1777,Z2691,Z3707⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3940,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1207,Z2038,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z574,Z4048,Z574,Z574⟩,(R u61 Z1432 61),Z2330,(R u128 (R Z3311 u126 126) 128)⟩,⟨⟨Z777,Z4119,Z777,Z777⟩,Z1585,(R (R Z2460 u44 44) u64 64),Z3500⟩,⟨Z1003,Z1834,(R (R Z2752 u113 113) u125 125),Z3750⟩⟩,⟨⟨⟨Z424,Z3989,Z424,Z424⟩,(R Z1321 u122 122),Z2156,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4064,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1488,Z2357,Z3335⟩,⟨⟨Z860,Z4137,Z860,Z860⟩,(R u97 (R u65 Z1670 65) 97),Z2580,Z3569⟩,⟨(R u6 Z1074 6),(R u97 Z1889 97),Z2777,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1130 7),(R u70 Z1951 70),Z2817⟩,⟨⟨Z480,Z4010,Z480,Z480⟩,Z1385,Z2256,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u7 Z695 7),Z4084,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1534,Z2395,Z3401⟩,⟨⟨Z919,(R Z4160 u126 126),Z919,Z919⟩,Z1736,Z2677,Z3641⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3885,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1178,(R u71 Z2003 71),Z2844⟩,⟨⟨Z538,Z4032,Z538,Z538⟩,Z1413,(R u61 Z2279 61),(R u128 Z3247 128)⟩,⟨⟨Z739,Z4102,Z739,Z739⟩,Z1563,Z2422,Z3469⟩,⟨Z980,(R Z1797 u67 67),Z2695,Z3713⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3961,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1280,Z2049,(R u128 Z2900 128)⟩,⟨⟨Z578,Z4052,Z578,Z578⟩,Z1468,Z2335,(R u128 Z3315 128)⟩,⟨⟨Z789,Z4123,Z789,Z789⟩,Z1595,(R u128 Z2473 128),Z3512⟩,⟨Z1032,Z1846,Z2758,Z3757⟩⟩,⟨⟨⟨Z431,Z3993,Z431,Z431⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2166 u105 105) u122 122),Z3052⟩,⟨⟨(R u6 Z648 6),Z4068,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1496,Z2366,Z3351⟩,⟨⟨Z882,Z4142,Z882,Z882⟩,Z1693,(R (R Z2591 u113 113) u122 122),Z3575⟩,⟨(R u70 Z1089 70),Z1905,Z2783,Z3792⟩⟩⟩,⟨⟨⟨⟨Z141,Z3862,Z141,Z141⟩,(R u71 Z1144 71),(R u7 Z1967 7),Z2824⟩,⟨⟨Z493,Z4014,Z493,Z493⟩,Z1390,Z2262,(R u61 Z3166 61)⟩,⟨⟨(R u7 Z706 7),(R Z4088 u126 126),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1540,Z2406,Z3413⟩,⟨⟨Z933,(R Z4165 u126 126),Z933,Z933⟩,Z1752,Z2683,Z3653⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3911,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1187,Z2016,Z2857⟩,⟨⟨(R Z553 u44 44),Z4036,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1417,Z2311,(R u128 Z3297 128)⟩,⟨⟨Z752,(R Z4111 u126 126),Z752,Z752⟩,Z1569,Z2433,Z3477⟩,⟨Z989,(R (R Z1820 u44 44) u52 52),(R u61 Z2709 61),Z3719⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3980,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1293 u25 25) u58 58),Z2061,Z2908⟩,⟨⟨(R Z601 u5 5),Z4056,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1478 u125 125),Z2342,Z3319⟩,⟨⟨Z845,Z4129,Z845,Z845⟩,(R Z1613 u64 64),(R u128 Z2481 128),Z3545⟩,⟨(R (R Z1051 u69 69) u81 81),Z1850,Z2764,Z3762⟩⟩,⟨⟨⟨Z440,Z3997,Z440,Z440⟩,(R u123 Z1368 123),Z2170,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u70 Z661 70),Z4072,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1502,(R Z2379 u126 126),Z3372⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z4146,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1710,Z2613,Z3591⟩,⟨(R u70 Z1097 70),(R u6 Z1923 6),Z2792,Z3818⟩⟩⟩,⟨⟨⟨⟨Z164,Z3868,Z164,Z164⟩,(R u71 Z1153 71),(R u7 Z1978 7),Z2833⟩,⟨⟨Z510,Z4018,Z510,Z510⟩,Z1394,Z2266,Z3211⟩,⟨⟨(R u71 Z721 71),Z4092,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1545,Z2411,Z3427⟩,⟨Z952,(R Z1769 u33 33),Z2687,Z3663⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3921,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1196,Z2025,Z2875⟩,⟨⟨Z558,Z4044,Z558,Z558⟩,Z1423,(R Z2326 u125 125),(R u128 Z3307 128)⟩,⟨⟨Z761,Z4115,Z761,Z761⟩,Z1573,Z2450,Z3488⟩,⟨Z999,Z1828,(R (R Z2747 u113 113) u125 125),Z3735⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3985,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1317 u89 89) u122 122),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z610,Z4060,Z610,Z610⟩,Z1482,Z2348,Z3327⟩,⟨⟨Z852,Z4133,Z852,Z852⟩,(R u128 Z1628 128),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3563⟩,⟨(R u6 Z1060 6),Z1880,Z2768,Z3778⟩⟩,⟨⟨⟨Z460,Z4001,Z460,Z460⟩,Z1377,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u128 (R u123 Z3085 123) 128)⟩,⟨⟨(R u70 Z670 70),Z4076,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1509,Z2385,Z3378⟩,⟨⟨Z898,(R Z4151 u126 126),Z898,Z898⟩,(R u97 Z1721 97),(R (R Z2619 u52 52) u59 59),Z3613⟩,⟨(R u70 Z1103 70),(R u70 Z1938 70),(R Z2805 u126 126),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3831,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1120 7),(R u70 Z1947 70),Z2813⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z4006,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1382,Z2252,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z686,Z4081,Z686,Z686⟩,Z1519,Z2392,Z3386⟩,⟨⟨Z911,Z4157,Z911,Z911⟩,Z1730,Z2674,Z3632⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3881,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1170,(R u71 Z1999 71),Z2840⟩,⟨⟨Z527,Z4029,Z527,Z527⟩,Z1406,Z2272,(R u128 (R u123 Z3242 123) 128)⟩,⟨⟨(R u71 Z730 71),Z4099,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1560,Z2419,Z3441⟩,⟨(R Z976 u52 52),Z1778,Z2692,Z3708⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3951,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1212,Z2042,(R u128 Z2890 128)⟩,⟨⟨Z575,Z4049,Z575,Z575⟩,(R Z1449 u25 25),Z2332,(R u128 (R Z3312 u126 126) 128)⟩,⟨⟨Z778,Z4120,Z778,Z778⟩,Z1586,(R (R Z2461 u44 44) u64 64),Z3505⟩,⟨Z1004,Z1837,Z2753,Z3752⟩⟩,⟨⟨⟨Z425,Z3990,Z425,Z425⟩,Z1322,Z2161,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z633,Z4065,Z633,Z633⟩,Z1492,Z2359,Z3337⟩,⟨⟨Z863,(R Z4138 u126 126),Z863,Z863⟩,(R u97 (R u65 Z1673 65) 97),Z2583,Z3570⟩,⟨(R u6 Z1076 6),(R u97 Z1890 97),Z2778,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1132,Z1952,Z2818⟩,⟨⟨Z481,(R Z4011 u126 126),Z481,Z481⟩,Z1386,Z2258,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u7 Z697 7),Z4085,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1535,Z2399,Z3403⟩,⟨⟨Z921,Z4161,Z921,Z921⟩,(R Z1745 u66 66),Z2679,Z3642⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3900,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1181,(R u71 Z2004 71),Z2845⟩,⟨⟨(R Z550 u44 44),Z4033,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1414,(R Z2298 u41 41),(R u123 Z3255 123)⟩,⟨⟨Z746,Z4104,Z746,Z746⟩,Z1564,Z2424,Z3470⟩,⟨Z981,Z1799,Z2697,Z3715⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3969,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1286,Z2051,(R u128 Z2902 128)⟩,⟨⟨Z579,Z4053,Z579,Z579⟩,(R Z1475 u89 89),Z2337,(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨Z791,Z4124,Z791,Z791⟩,(R Z1609 u64 64),(R u128 Z2475 128),Z3515⟩,⟨Z1034,Z1847,Z2759,Z3758⟩⟩,⟨⟨⟨Z433,Z3994,Z433,Z433⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2167 u105 105) u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4069,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1497,Z2368,Z3352⟩,⟨⟨Z884,Z4143,Z884,Z884⟩,Z1704,(R (R Z2592 u113 113) u122 122),Z3577⟩,⟨(R u70 Z1091 70),(R u6 Z1918 6),Z2785,Z3810⟩⟩⟩,⟨⟨⟨⟨Z161,Z3863,Z161,Z161⟩,(R u71 Z1148 71),(R u7 Z1968 7),Z2829⟩,⟨⟨Z495,Z4015,Z495,Z495⟩,Z1391,Z2263,(R u61 Z3167 61)⟩,⟨⟨(R u71 Z714 71),Z4089,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1541,Z2408,Z3415⟩,⟨⟨(R (R Z948 u67 67) u81 81),Z4166,(R (R Z948 u67 67) u81 81),(R (R Z948 u67 67) u81 81)⟩,Z1754,Z2684,Z3654⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3913,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1191,Z2017,Z2859⟩,⟨⟨Z554,Z4037,Z554,Z554⟩,Z1418,Z2317,(R u128 Z3298 128)⟩,⟨⟨Z755,Z4112,Z755,Z755⟩,Z1570,Z2435,Z3479⟩,⟨Z990,(R (R Z1824 u44 44) u52 52),Z2729,Z3721⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3982,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1294 u25 25) u58 58),Z2117,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R Z602 u5 5),Z4057,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1479 u89 89) u125 125),Z2343,Z3320⟩,⟨⟨Z847,(R Z4130 u126 126),Z847,Z847⟩,(R u128 Z1620 128),Z2483,Z3546⟩,⟨(R (R Z1053 u69 69) u81 81),Z1851,Z2765,Z3763⟩⟩,⟨⟨⟨Z442,Z3998,Z442,Z442⟩,(R Z1369 u89 89),Z2188,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4073,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1505,(R Z2381 u126 126),Z3373⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z4148,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,(R Z1715 u33 33),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3602⟩,⟨(R u70 Z1099 70),(R u6 Z1924 6),(R Z2800 u126 126),Z3823⟩⟩⟩,⟨⟨⟨⟨Z187,Z3874,Z187,Z187⟩,(R u71 Z1155 71),(R u71 Z1988 71),Z2834⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z4019,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1395,Z2267,(R u61 Z3225 61)⟩,⟨⟨(R u71 Z723 71),Z4093,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1547,Z2412,Z3432⟩,⟨Z954,(R u97 Z1773 97),Z2688,Z3689⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3929,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1200,Z2028,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z564,Z4045,Z564,Z564⟩,Z1424,(R (R Z2327 u105 105) u125 125),(R u128 Z3308 128)⟩,⟨⟨Z763,Z4116,Z763,Z763⟩,Z1575,(R (R Z2456 u44 44) u64 64),Z3489⟩,⟨Z1000,Z1831,(R (R Z2748 u113 113) u125 125),Z3743⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3986,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1318 u89 89) u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z616,(R Z4061 u126 126),Z616,Z616⟩,Z1483,Z2351,Z3328⟩,⟨⟨Z854,Z4134,Z854,Z854⟩,(R u128 Z1629 128),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3564⟩,⟨(R u6 Z1067 6),(R u97 Z1883 97),Z2770,Z3780⟩⟩,⟨⟨⟨Z463,Z4002,Z463,Z463⟩,Z1378,(R (R Z2195 u44 44) u59 59),(R u128 Z3096 128)⟩,⟨⟨(R u70 Z674 70),Z4077,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1510,Z2387,Z3380⟩,⟨⟨Z899,Z4152,Z899,Z899⟩,(R u97 Z1722 97),(R (R Z2620 u49 49) u59 59),Z3614⟩,⟨Z1105,(R u70 Z1940 70),Z2806,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
