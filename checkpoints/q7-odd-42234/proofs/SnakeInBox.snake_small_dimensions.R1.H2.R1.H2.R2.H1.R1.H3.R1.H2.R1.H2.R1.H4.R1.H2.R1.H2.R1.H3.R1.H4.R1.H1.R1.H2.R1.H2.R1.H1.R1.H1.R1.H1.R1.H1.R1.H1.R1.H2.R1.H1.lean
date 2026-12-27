import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1835537 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507192058031) (lf 286739) (lf 286739)) (node (lf 4094042157) (lf 2064508) (lf 4094042157) (lf 4094042157)) (lf 6644392003) (lf 68725987057741)) (node (node (lf 118209782210711) (lf 3195139) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959857203) (lf 123158724870216) (lf 3959857203) (lf 3959857203)) (lf 128106595147973) (lf 123710025212121)) (node (node (lf 14966579355) (lf 3473717) (lf 14966579355) (lf 14966579355)) (lf 31339772813353) (lf 6375989319) (lf 13208364209916567371846)) (node (node (lf 10847144907794660253730) (lf 3473761) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115557138589) (lf 990910679573102740) (lf 129207851638955))) (node (node (node (lf 1679533) (lf 132507192107217) (lf 1679533) (lf 1679533)) (node (lf 8707709976289488486564) (lf 102266661453876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11953868503918762827842) (lf 139103322218709)) (node (node (lf 120407060603027) (lf 3244301) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824099) (lf 125358687682646) (lf 12550824099) (lf 12550824099)) (lf 8560262142083443753096) (lf 6913040483)) (node (node (lf 123158188531868) (lf 3162431) (lf 123158188531868) (lf 123158188531868)) (lf 34638710399003) (lf 62128917192783) (lf 1071983720075411622)) (node (node (lf 1035927981531652258) (lf 3309929) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 4362592311) (lf 122060220711062) (lf 62129722662989))) (node (node (node (lf 5570224147) (lf 811059) (lf 5570224147) (lf 5570224147)) (node (lf 12819226795) (lf 117659958689846) (lf 12819226795) (lf 12819226795)) (lf 1026937276964864197) (lf 53332690034719)) (node (node (lf 6241394717) (lf 3162391) (lf 6241394717) (lf 6241394717)) (node (lf 103916265447573) (lf 126459138850916) (lf 103916265447573) (lf 103916265447573)) (lf 129207314768067) (lf 15504007331)) (node (node (lf 1351717) (lf 3457353) (lf 1351717) (lf 1351717)) (lf 855787295844221098) (lf 132506252353737) (lf 128108608659625)) (node (node (lf 128104984289445) (lf 3359091) (lf 128104984289445) (lf 128104984289445)) (lf 864796144299327662) (lf 15101272265) (lf 139104396091621))) (node (node (node (lf 99516339626131) (lf 1711436585126035516) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783085) (lf 128655343566906) (lf 106114751783085) (lf 106114751783085)) (lf 127008023060679) (lf 123710025162911)) (node (node (lf 2214846491) (lf 3424553) (lf 2214846491) (lf 2214846491)) (lf 11437260579116744491030) (lf 14832738507) (lf 125909316706469)) (node (node (lf 125906229469349) (lf 3424599) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311917) (lf 51132995624981) (lf 61030211084363)) (node (node (lf 102815948431523) (lf 3539325) (lf 102815948431523) (lf 102815948431523)) (lf 106115691323553) (lf 122060556427466) (lf 7584211047)))) (node (node (node (node (lf 1597587) (lf 1080995317913796782) (lf 1597587) (lf 1597587)) (node (lf 7315365933) (lf 105564391079976) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 105180088500219139439820828)) (node (node (lf 117659959279767) (lf 3326211) (lf 117659959279767) (lf 117659959279767)) (node (lf 3691405347) (lf 131954818023496) (lf 3691405347) (lf 3691405347)) (lf 119310502125705) (lf 123710025113761)) (node (node (lf 8191210140627843104918) (lf 3408183) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101717107974313) (lf 14027448519) (lf 13208364209366475784230)) (node (node (lf 127004935774371) (lf 3375461) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971885) (lf 12617996333166656897046) (lf 1062978719843958954))) (node (node (node (lf 647215) (lf 132507191877809) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 117659824472116) (lf 7449485359) (lf 7449485359)) (lf 125907571876035) (lf 139103053717709)) (node (node (lf 120409073901723) (lf 3162383) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661834789) (lf 138552827412566) (lf 33538661834789) (lf 33538661834789)) (lf 58829979607107) (lf 7181492323)) (node (node (lf 2886000675) (lf 3408193) (lf 2886000675) (lf 2886000675)) (lf 11584825526706189451290) (lf 62128917192777) (lf 57731273498665)) (node (node (lf 57728186064937) (lf 3457387) (lf 57728186064937) (lf 57728186064937)) (lf 4228341807) (lf 53332287348809) (lf 68726792429645))) (node (node (node (lf 10403094675) (lf 1851570) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 126456051843126) (lf 16040583343) (lf 16040583343)) (lf 47834058006599) (lf 6510338127)) (node (node (lf 10805813403) (lf 3293463) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163571348) (lf 128658296356966) (lf 846777897163571348) (lf 846777897163571348)) (lf 1679437) (lf 1876069)) (node (node (lf 29140078370853) (lf 3342667) (lf 29140078370853) (lf 29140078370853)) (lf 855786745484361882) (lf 1080987069898653896) (lf 15638257833)) (node (node (lf 8560118009301034123428) (lf 3506547) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 860289795624386718) (lf 51133398278171) (lf 139104396091565))) (node (node (node (lf 98966516703378) (lf 16980345020) (lf 98966516703378) (lf 98966516703378)) (node (lf 132504104607919) (lf 116561118134336) (lf 132504104607919) (lf 132504104607919)) (lf 127008023109831) (lf 1008928926708973726)) (node (node (lf 2080595991) (lf 3195179) (lf 2080595991) (lf 2080595991)) (lf 105015777091735) (lf 15906513101) (lf 130307497435301)) (node (node (lf 1026919682362613922) (lf 3178841) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 95507501207548606221221916) (lf 12544200349672429731860) (lf 13355938164705535475786)) (node (node (lf 129204361715875) (lf 1490998) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 122060489179290) (lf 7449960551)))) (node (node (node (node (lf 1376393) (lf 1974385) (lf 1376393) (lf 1376393)) (node (lf 12684992683) (lf 119858042454056) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 139103322218715)) (node (node (lf 50031738724379) (lf 3482023) (lf 50031738724379) (lf 50031738724379)) (node (lf 92484965266054652776169490) (lf 123159530176596) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 119310502109321) (lf 123709622460577)) (node (node (lf 1297071879269629980) (lf 3522871) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 12416639145) (lf 14966972619) (lf 128108608413863)) (node (node (lf 100617059360931) (lf 3506533) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401697948) (lf 122610110881991) (lf 68727060930667))) (node (node (node (lf 1695919) (lf 132506789224625) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 126455917625396) (lf 4228243495) (lf 4228243495)) (lf 117111747322053) (lf 9298167940976811344028)) (node (node (lf 981886983818403986) (lf 3293455) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464596172608782356) (lf 128657491050586) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410416455883) (lf 7181459491)) (node (node (lf 12013838499) (lf 3547567) (lf 12013838499) (lf 12013838499)) (lf 103916399648939) (lf 123709085573325) (lf 62129454227529)) (node (node (lf 89464347826477860678565896) (lf 3285391) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96111964126363120197550110) (lf 119311441764553) (lf 139104396091627))) (node (node (node (lf 12013756563) (lf 1769656) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446959) (lf 105565599039546) (lf 62126769446959) (lf 62126769446959)) (lf 56630687948871) (lf 6376087583)) (node (node (lf 10805813397) (lf 3277083) (lf 10805813397) (lf 10805813397)) (node (lf 1499191) (lf 138554169589866) (lf 1499191) (lf 1499191)) (lf 5436448837) (lf 13134568226422340206628)) (node (node (lf 10773348923201055662114) (lf 3375445) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 33539064504365) (lf 5704933395) (lf 15638241481)) (node (node (lf 8560118009301034107016) (lf 3187075) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779568176) (lf 12765570287955625000986) (lf 9298240007368016167084))) (node (node (node (lf 1237015) (lf 901214) (lf 1237015) (lf 1237015)) (node (lf 132504104607913) (lf 125357211287616) (lf 132504104607913) (lf 132504104607913)) (lf 1035945575865450695) (lf 1843297)) (node (node (lf 6375596055) (lf 3440941) (lf 6375596055) (lf 6375596055)) (lf 105015642742935) (lf 8707854109071898132676) (lf 1062975421309026468)) (node (node (lf 30239321546787) (lf 3490139) (lf 30239321546787) (lf 30239321546787)) (lf 106115557187741) (lf 121510599237829) (lf 131407546245323)) (node (node (lf 1053937981860438178) (lf 1736788) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 869299194036617376) (lf 68725987057755) (lf 7449960495)))) (node (node (node (node (lf 630829) (lf 13577312605488510795824) (lf 630829) (lf 630829)) (node (lf 15906250925) (lf 128654135607336) (lf 15906250925) (lf 15906250925)) (lf 46734412161093) (lf 121510733455517)) (node (node (lf 10404368998033204142098) (lf 3211529) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12148170899) (lf 131955623329876) (lf 12148170899) (lf 12148170899)) (lf 7969930299079227113608) (lf 1013431976714698912)) (node (node (lf 123708011454623) (lf 3506491) (lf 123708011454623) (lf 123708011454623)) (lf 12953526441) (lf 16040845519) (lf 1071984270166999238)) (node (node (lf 819750800968704162) (lf 3424615) (lf 819750800968704162) (lf 819750800968704162)) (lf 1564735) (lf 122060287959238) (lf 59930565189677))) (node (node (node (lf 1812111379) (lf 1085498367919390896) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 102266795671606) (lf 11879702695) (lf 11879702695)) (lf 954875284611965122) (lf 1826911)) (node (node (lf 4093878299) (lf 3178773) (lf 4093878299) (lf 4093878299)) (node (lf 101716973740197) (lf 126458870415456) (lf 101716973740197) (lf 101716973740197)) (lf 129207314784459) (lf 15369789635)) (node (node (lf 15235080355) (lf 3342663) (lf 15235080355) (lf 15235080355)) (lf 105015911276699) (lf 132506252353743) (lf 13282160193960349040712)) (node (node (lf 101716705222823) (lf 3408241) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372719) (lf 14564384969) (lf 130307900350669))) (node (node (node (lf 46732801122323) (lf 208915598770268) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215908654132681343016) (lf 119859250413626) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 118210990497987) (lf 123710025195735)) (node (node (lf 14832345237) (lf 3309861) (lf 14832345237) (lf 14832345237)) (lf 11437260579666835947558) (lf 7315497029) (lf 130307766132963)) (node (node (lf 125905692565667) (lf 3490133) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860061) (lf 6107586627) (lf 16175145129)) (node (node (lf 10994520702001000833058) (lf 3416479) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421873) (lf 122610379350219) (lf 9298240007367613317292))) (node (node (node (lf 1252047977422446610) (lf 7382745150) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1080969475564880040) (lf 138551351017536) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 40136939708425) (lf 12986944728738600517664)) (node (node (lf 12819112095) (lf 3277107) (lf 12819112095) (lf 12819112095)) (lf 855785096552431766) (lf 6376005711) (lf 61029942616135)) (node (node (lf 56628540153895) (lf 3342687) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021045) (lf 120960776315076) (lf 130307900137643)) (node (node (lf 3288703019) (lf 1867876) (lf 3288703019) (lf 3288703019)) (lf 5033730115) (lf 68725718605853) (lf 132507192090855))))) (node (node (node (node (node (lf 548883) (lf 131407411994831) (lf 548883) (lf 548883)) (node (lf 7315267629) (lf 98967321215016) (lf 7315267629) (lf 7315267629)) (lf 13356277955) (lf 68725987057693)) (node (node (lf 100066162565266) (lf 3219847) (lf 100066162565266) (lf 100066162565266)) (node (lf 3557187619) (lf 125357748158536) (lf 3557187619) (lf 3557187619)) (lf 119311039013063) (lf 123710025212065)) (node (node (lf 12819095703) (lf 3506485) (lf 12819095703) (lf 12819095703)) (lf 35737953558569) (lf 7449731143) (lf 13208364209916567371814)) (node (node (lf 10847144912193109418018) (lf 3490145) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 139101174472885) (lf 1761367) (lf 1071986469458690250))) (node (node (node (lf 13691617436) (lf 132507192107185) (lf 13691617436) (lf 13691617436)) (node (lf 1433647) (lf 105565196386356) (lf 1433647) (lf 1433647)) (lf 11953940561512800755778) (lf 123709890928797)) (node (node (lf 120409073885339) (lf 3260685) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824083) (lf 126458199326806) (lf 12550824083) (lf 12550824083)) (lf 1663051) (lf 7181475939)) (node (node (lf 1335331) (lf 3277119) (lf 1335331) (lf 1335331)) (lf 34638576115739) (lf 53331750395977) (lf 1908841)) (node (node (lf 1384489) (lf 3359083) (lf 1384489) (lf 1384489)) (lf 4362592303) (lf 1777753) (lf 62129722662957))) (node (node (node (lf 5570256915) (lf 679987) (lf 5570256915) (lf 5570256915)) (node (lf 16040452267) (lf 119858981978166) (lf 16040452267) (lf 16040452267)) (lf 1630279) (lf 53332690001999)) (node (node (lf 4093878293) (lf 3211543) (lf 4093878293) (lf 4093878293)) (node (lf 101716973625493) (lf 128658162139236) (lf 101716973625493) (lf 101716973625493)) (lf 981897982156300482) (lf 15772442819)) (node (node (lf 29139809902627) (lf 3490121) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844221082) (lf 1008921229322191048) (lf 16175145191)) (node (node (lf 128105521160357) (lf 3391859) (lf 128105521160357) (lf 128105521160357)) (lf 864796144299327646) (lf 1008925627905638600) (lf 132507057823949))) (node (node (node (lf 117108525670547) (lf 139104127525053) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849709) (lf 131953878499386) (lf 132503030849709) (lf 132503030849709)) (lf 118211393151171) (lf 122610245099727)) (node (node (lf 2214846487) (lf 3457321) (lf 2214846487) (lf 2214846487)) (lf 101717107957927) (lf 15906480331) (lf 130307766132933)) (node (node (lf 125906229502117) (lf 3473751) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311901) (lf 46734814781461) (lf 59930565173291)) (node (node (lf 129204227498147) (lf 3383707) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171377) (lf 122060556427418) (lf 62129856897071)))) (node (node (node (node (lf 1597603) (lf 1080995317913600174) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 109962437656616) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15235342531) (lf 105181121531399715726917660)) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (node (lf 3691405331) (lf 138551887888456) (lf 3691405331) (lf 3691405331)) (lf 119311039013061) (lf 123709890961617)) (node (node (lf 1318945) (lf 3424567) (lf 1318945) (lf 1318945)) (lf 12416639157) (lf 14966989007) (lf 128108608643271)) (node (node (lf 100617059377319) (lf 3391845) (lf 100617059377319) (lf 100617059377319)) (lf 139100905971869) (lf 12617969311018801217558) (lf 1071985919098699946))) (node (node (node (lf 148439304618014) (lf 132507057856721) (lf 148439304618014) (lf 148439304618014)) (node (lf 3154468903) (lf 119858847760436) (lf 3154468903) (lf 3154468903)) (lf 117111747289283) (lf 139103053717661)) (node (node (lf 120409073868947) (lf 3211535) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661834773) (lf 123159932829786) (lf 33538661834773) (lf 33538661834773)) (lf 12175256455500821782594) (lf 6913024067)) (node (node (lf 6644129827) (lf 3440961) (lf 6644129827) (lf 6644129827)) (lf 105016045559987) (lf 12396644407632502292552) (lf 62129454243913)) (node (node (lf 89464347826477860678582308) (lf 3195245) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4228341791) (lf 53332287332425) (lf 68726792429613))) (node (node (node (lf 12013707411) (lf 15638143161) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 128655075131446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151028807) (lf 6510338079)) (node (node (lf 10537361557) (lf 3162395) (lf 10537361557) (lf 10537361557)) (node (lf 828761849185206420) (lf 131956831289446) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436448843) (lf 59930162520133)) (node (node (lf 55528357437477) (lf 3178833) (lf 55528357437477) (lf 55528357437477)) (lf 1548349) (lf 5839167571) (lf 128108608430249)) (node (node (lf 8560081976655523119240) (lf 3539315) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1581121) (lf 52232909905995) (lf 139104127590605))) (node (node (node (lf 116558702747794) (lf 139104060407996) (lf 116558702747794) (lf 116558702747794)) (node (lf 106114751766697) (lf 117660629778496) (lf 106114751766697) (lf 106114751766697)) (lf 963883583378350274) (lf 1008928926708908190)) (node (node (lf 4228112411) (lf 3244331) (lf 4228112411) (lf 4228112411)) (lf 101717107859607) (lf 14832738501) (lf 1062977070778040516)) (node (node (lf 1026919682631049378) (lf 3359067) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 95509714830349899919622172) (lf 12544182333624451366932) (lf 13355938164705535475754)) (node (node (lf 129205167055019) (lf 1523770) (lf 129205167055019) (lf 129205167055019)) (lf 869299194305118384) (lf 1810525) (lf 61030076833871)))) (node (node (node (node (lf 1638537) (lf 13577312605488510992464) (lf 1638537) (lf 1638537)) (node (lf 15906218155) (lf 123156577386536) (lf 15906218155) (lf 15906218155)) (lf 46734143692867) (lf 123709890977949)) (node (node (lf 50031738740763) (lf 3514795) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282405043) (lf 125358553464916) (lf 12282405043) (lf 12282405043)) (lf 128106595131529) (lf 1013431976714764496)) (node (node (lf 1297089471455674396) (lf 3359035) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 106115288703145) (lf 16040714443) (lf 131407143526599)) (node (node (lf 127005338427555) (lf 3539301) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401632412) (lf 122610110881943) (lf 62129722712141))) (node (node (node (lf 13825851550) (lf 1085498367919587536) (lf 13825851550) (lf 13825851550)) (node (lf 7449468967) (lf 128654940913716) (lf 7449468967) (lf 7449468967)) (lf 125907840344261) (lf 9298167940976811278492)) (node (node (lf 1286173) (lf 3326223) (lf 1286173) (lf 1286173)) (node (lf 11363446580124630417428) (lf 131956025983066) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206509478091) (lf 106993846205060452603936802)) (node (node (lf 15235063971) (lf 3178821) (lf 15235063971) (lf 15235063971)) (lf 103916399648923) (lf 132505178595533) (lf 62129454227497)) (node (node (lf 97318121824421) (lf 3309935) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405495) (lf 14564384981) (lf 132507057873101))) (node (node (node (lf 801725406134829203) (lf 15571026104) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 62125695672361) (lf 109963645616186) (lf 62125695672361) (lf 62125695672361)) (lf 12027664488512367419458) (lf 6376054863)) (node (node (lf 12684894365) (lf 3178785) (lf 12684894365) (lf 12684894365)) (node (lf 34638441930775) (lf 138554572243056) (lf 34638441930775) (lf 34638441930775)) (lf 6241787981) (lf 13134550210374361710628)) (node (node (lf 99517145063587) (lf 3391829) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504349) (lf 6107619411) (lf 15638241449)) (node (node (lf 1400875) (lf 3219847) (lf 1400875) (lf 1400875)) (lf 11806208975238779568160) (lf 12765570287955624935450) (lf 8855504637150434525356))) (node (node (node (lf 47832446984211) (lf 901182) (lf 47832446984211) (lf 47832446984211)) (node (lf 864788446912544936) (lf 126456722931776) (lf 864788446912544936) (lf 864788446912544936)) (lf 1035945575865442498) (lf 53332690051153)) (node (node (lf 6375858207) (lf 3178801) (lf 6375858207) (lf 6375858207)) (lf 855785096552530086) (lf 1695823) (lf 1062977070777794724)) (node (node (lf 56627600613411) (lf 3277149) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472891) (lf 121510599237781) (lf 131407546245291)) (node (node (lf 1053944579064430763) (lf 1753174) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 869298094524989600) (lf 53332555816989) (lf 7449927759)))) (node (node (node (node (lf 147339658756124) (lf 13577312605488242360368) (lf 147339658756124) (lf 147339658756124)) (node (lf 12684992677) (lf 131952670539816) (lf 12684992677) (lf 12684992677)) (lf 55530505183301) (lf 139103053766861)) (node (node (lf 102815008792731) (lf 3227913) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550856883) (lf 138552693194836) (lf 12550856883) (lf 12550856883)) (lf 8560226109437932765320) (lf 1013431976446263456)) (node (node (lf 123708011454621) (lf 3522875) (lf 123708011454621) (lf 123708011454621)) (lf 864792845495992488) (lf 8781650092566125297862) (lf 1071984270166999206)) (node (node (lf 1035923583082487970) (lf 3457383) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 35738356244535) (lf 122060287959190) (lf 68726792478797))) (node (node (node (lf 3422724115) (lf 1085498367650955440) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 105565330604086) (lf 12819243183) (lf 12819243183)) (lf 1026932878649893058) (lf 53332690034775)) (node (node (lf 6241361947) (lf 3195157) (lf 6241361947) (lf 6241361947)) (node (lf 101716973740181) (lf 128657893703776) (lf 101716973740181) (lf 101716973740181)) (lf 120410416439491) (lf 15369789603)) (node (node (lf 12013887651) (lf 3375433) (lf 12013887651) (lf 12013887651)) (lf 105015911211163) (lf 123709085556937) (lf 132506789404901)) (node (node (lf 101716168335497) (lf 3441009) (lf 101716168335497) (lf 101716168335497)) (lf 106115691372703) (lf 123709622493385) (lf 130307900350637))) (node (node (node (lf 46732801187861) (lf 208915598770236) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795126824) (lf 123157785346106) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 127007083520195) (lf 123710025195727)) (node (node (lf 14832607389) (lf 3227943) (lf 14832607389) (lf 14832607389)) (lf 11437260579666835947542) (lf 7315628109) (lf 128108474425541)) (node (node (lf 125906229436579) (lf 3539285) (lf 125906229436579) (lf 125906229436579)) (lf 35738221977645) (lf 6107586579) (lf 15638012073)) (node (node (lf 10994736874783114616866) (lf 3441021) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421857) (lf 122610379350171) (lf 1957999))) (node (node (node (lf 100615985488019) (lf 7382745150) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080969475564863656) (lf 116561655005256) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 48933703852101) (lf 12986944728738600452128)) (node (node (lf 14966595743) (lf 3375413) (lf 14966595743) (lf 14966595743)) (lf 855784546461073558) (lf 7449747535) (lf 61029942616103)) (node (node (lf 56628003266595) (lf 3375457) (lf 56628003266595) (lf 56628003266595)) (lf 139100906021037) (lf 120960776315028) (lf 131407411962059)) (node (node (lf 3020251173) (lf 1884262) (lf 3020251173) (lf 3020251173)) (lf 6644342851) (lf 53332555767885) (lf 132507192090831))))) (node (node (node (node (node (lf 141841429446674) (lf 131407411994799) (lf 141841429446674) (lf 141841429446674)) (node (lf 4094009381) (lf 100066832859176) (lf 4094009381) (lf 4094009381)) (lf 13624713411) (lf 68725718556749)) (node (node (lf 117658348609682) (lf 3227907) (lf 117658348609682) (lf 117658348609682)) (node (lf 3557187603) (lf 126457259802696) (lf 3557187603) (lf 3557187603)) (lf 128107132035271) (lf 123710025179345)) (node (node (lf 14966579351) (lf 3522869) (lf 14966579351) (lf 14966579351)) (lf 35737953542185) (lf 7449862223) (lf 13208337187768711561254)) (node (node (lf 96218610196643) (lf 3514795) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472877) (lf 52232641470487) (lf 1071986469458690218))) (node (node (node (lf 385055) (lf 132507192074449) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 109963242962996) (lf 3288719403) (lf 3288719403)) (lf 112713432342723) (lf 139103322218701)) (node (node (lf 102815008776339) (lf 3293453) (lf 102815008776339) (lf 102815008776339)) (node (lf 6863008549520194945170) (lf 128657222615126) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 58829979623499) (lf 6778806339)) (node (node (lf 2885984291) (lf 3350935) (lf 2885984291) (lf 2885984291)) (lf 11584834534455804051498) (lf 62127843418185) (lf 62129454243941)) (node (node (lf 26940786663461) (lf 3391851) (lf 26940786663461) (lf 26940786663461)) (lf 4362592287) (lf 53332287348821) (lf 68727060930637))) (node (node (node (lf 82814444134824463330082835) (lf 203416228479026) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226791) (lf 123157516910646) (lf 12819226791) (lf 12819226791)) (lf 47833655337027) (lf 6510338135)) (node (node (lf 6241361941) (lf 3227927) (lf 6241361941) (lf 6241361941)) (node (lf 103915996881045) (lf 131956697071716) (lf 103915996881045) (lf 103915996881045)) (lf 1053955576194228418) (lf 15772442787)) (node (node (lf 55528088969251) (lf 3195211) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844155546) (lf 1080978823360118984) (lf 132506789404873)) (node (node (lf 101716705222793) (lf 3424627) (lf 101716705222793) (lf 101716705222793)) (lf 864796144299262110) (lf 1794139) (lf 132507057823917))) (node (node (node (lf 117110136283283) (lf 16980476124) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783081) (lf 138550948364346) (lf 106114751783081) (lf 106114751783081)) (lf 127007486173379) (lf 122610245099679)) (node (node (lf 4228128799) (lf 3522857) (lf 4228128799) (lf 4228128799)) (lf 101717107957911) (lf 14027432133) (lf 130307766132901)) (node (node (lf 810742502202319010) (lf 3490135) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723570810925) (lf 51132995510293) (lf 61030076801099)) (node (node (lf 129205167038635) (lf 1376296) (lf 129205167038635) (lf 129205167038635)) (lf 106115557171361) (lf 999920078253801626) (lf 7584211023)))) (node (node (node (node (lf 13020446866) (lf 1080995317645164718) (lf 13020446866) (lf 13020446866)) (node (lf 11879686315) (lf 116559507521576) (lf 11879686315) (lf 11879686315)) (lf 15235375299) (lf 123709890978005)) (node (node (lf 32437539397651) (lf 3416479) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959840803) (lf 117661971955796) (lf 3959840803) (lf 3959840803)) (lf 128107132035269) (lf 123709890961569)) (node (node (lf 53330676293663) (lf 3473719) (lf 53330676293663) (lf 53330676293663)) (lf 106115288719529) (lf 16040730831) (lf 128108608643239)) (node (node (lf 127005338443943) (lf 3424613) (lf 127005338443943) (lf 127005338443943)) (lf 7084401006900703232156) (lf 12617996333166656798742) (lf 1941613))) (node (node (node (lf 1433759) (lf 132507057856689) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 123157382692916) (lf 4228243499) (lf 4228243499)) (lf 125907840311491) (lf 9298167940976811344076)) (node (node (lf 837756402579759250) (lf 3244303) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 29140480991253) (lf 125358956118106) (lf 29140480991253) (lf 29140480991253)) (lf 12175328513094859710530) (lf 6913024035)) (node (node (lf 11208532131) (lf 3473729) (lf 11208532131) (lf 11208532131)) (lf 105016045559979) (lf 12396716465226540220488) (lf 62129454243881)) (node (node (lf 89464347826474012186542088) (lf 3309933) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4228309039) (lf 1549291054346977352) (lf 110016382146554406048989228))) (node (node (node (lf 10403111059) (lf 1900760) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 131953610063926) (lf 1450033) (lf 1450033)) (lf 56630687899719) (lf 6376087639)) (node (node (lf 12684861595) (lf 3195163) (lf 12684861595) (lf 12684861595)) (node (lf 846776247694688404) (lf 138553901154406) (lf 846776247694688404) (lf 846776247694688404)) (lf 5167996997) (lf 55531981545509)) (node (node (lf 55528894308389) (lf 3211601) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026805) (lf 6107603027) (lf 16175145189)) (node (node (lf 8560118005452542083208) (lf 3252619) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356260913) (lf 52232909905947) (lf 139104127590573))) (node (node (node (lf 116560313360530) (lf 139104060407996) (lf 116560313360530) (lf 116560313360530)) (node (lf 132503030833321) (lf 119859653066816) (lf 132503030833321) (lf 132503030833321)) (lf 1035941177416278210) (lf 1008928926440472734)) (node (node (lf 6375596059) (lf 3260715) (lf 6375596059) (lf 6375596059)) (lf 105015642841255) (lf 15906480325) (lf 1062977070778040484)) (node (node (lf 1026919682631073957) (lf 3391835) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115557187765) (lf 12544200348022960848916) (lf 13355938164155175485482)) (node (node (lf 129205167022243) (lf 1572928) (lf 129205167022243) (lf 129205167022243)) (lf 869299194305118368) (lf 53332555817045) (lf 61030076833839)))) (node (node (node (node (lf 368669) (lf 13577312605488510992432) (lf 368669) (lf 368669)) (node (lf 11879686309) (lf 125355600674856) (lf 11879686309) (lf 11879686309)) (lf 46734412128323) (lf 121510733455565)) (node (node (lf 50031738707987) (lf 3547567) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550840499) (lf 126458065109076) (lf 12550840499) (lf 12550840499)) (lf 128107668971721) (lf 8302034753247350751392)) (node (node (lf 106113677910173) (lf 3391803) (lf 106113677910173) (lf 106113677910173)) (lf 12953526453) (lf 14966972615) (lf 127008828350631)) (node (node (lf 127005875298467) (lf 3359079) (lf 127005875298467) (lf 127005875298467)) (lf 9298010295745849426076) (lf 119311441649815) (lf 68726792478821))) (node (node (node (lf 1204243) (lf 1085498367919587504) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 131953475846196) (lf 7449600047) (lf 7449600047)) (lf 125908377215173) (lf 9298154428528259072156)) (node (node (lf 2214830107) (lf 3490067) (lf 2214830107) (lf 2214830107)) (node (lf 11363464594523139899412) (lf 138553095848026) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410282221763) (lf 15504023779)) (node (node (lf 11476983971) (lf 3342661) (lf 11476983971) (lf 11476983971)) (lf 103916399583387) (lf 123709085573321) (lf 57731139051561)) (node (node (lf 101716168335525) (lf 3342703) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405487) (lf 123709622509769) (lf 132507057873069))) (node (node (node (lf 1220629) (lf 15571026104) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 116560715481146) (lf 62126769446957) (lf 62126769446957)) (lf 12027736546106405347394) (lf 6376054815)) (node (node (lf 14832378013) (lf 3211553) (lf 14832378013) (lf 14832378013)) (lf 34638307680295) (lf 7315529805) (lf 13134568224772871192612)) (node (node (lf 125905424130211) (lf 3424597) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860085) (lf 5839151171) (lf 128108474212521)) (node (node (lf 58827831877675) (lf 3375485) (lf 58827831877675) (lf 58827831877675)) (lf 11806208974138999439392) (lf 12765561280206010400794) (lf 9298240007368015970476))) (node (node (node (lf 47832447049751) (lf 770110) (lf 47832447049751) (lf 47832447049751)) (node (lf 1080961229026328744) (lf 128655746220096) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1646665) (lf 53332690051105)) (node (node (lf 10805829787) (lf 3211569) (lf 10805829787) (lf 10805829787)) (lf 855785096552530070) (lf 5436465227) (lf 1892455)) (node (node (lf 30239724216359) (lf 3342685) (lf 30239724216359) (lf 30239724216359)) (lf 103916399665325) (lf 119311307415701) (lf 130307900334283)) (node (node (lf 1053944579064422562) (lf 1785946) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1597507) (lf 68725718605909) (lf 7449927727)))) (node (node (node (node (lf 1417373) (lf 13577312604388730732592) (lf 1417373) (lf 1417373)) (node (lf 15906218149) (lf 138549740404776) (lf 15906218149) (lf 15906218149)) (lf 55531042054213) (lf 139103053766813)) (node (node (lf 120407194837147) (lf 3178765) (lf 120407194837147) (lf 120407194837147)) (node (lf 12282388643) (lf 119861129461846) (lf 12282388643) (lf 12282388643)) (lf 8560262138234951729288) (lf 1013430876934635680)) (node (node (lf 105563922088092) (lf 3178813) (lf 105563922088092) (lf 105563922088092)) (lf 1531963) (lf 1712209) (lf 1044962122311188646)) (node (node (lf 1035927981128999074) (lf 3506535) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 35738356244511) (lf 118761685827734) (lf 68726792478765))) (node (node (node (lf 5570207763) (lf 1085497268139327664) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 109963377180726) (lf 16040468655) (lf 16040468655)) (lf 1026937276696404162) (lf 53332690034767)) (node (node (lf 2214830101) (lf 3227925) (lf 2214830101) (lf 2214830101)) (node (lf 103915996995733) (lf 131956428636256) (lf 103915996995733) (lf 103915996995733)) (lf 129206509461699) (lf 15772475619)) (node (node (lf 15235113123) (lf 3408201) (lf 15235113123) (lf 15235113123)) (lf 102816351084699) (lf 132505178579145) (lf 15638257893)) (node (node (lf 101716705222821) (lf 3457393) (lf 101716705222821) (lf 101716705222821)) (lf 105015911309487) (lf 15101272277) (lf 139104127639757))) (node (node (node (lf 1243022086335799314) (lf 208915598639164) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 11216124835161333678124) (lf 125356808634426) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 118211393167559) (lf 123710025195679)) (node (node (lf 8117414157133615939732) (lf 3309863) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11437233557518980268054) (lf 14027432139) (lf 128108474425509)) (node (node (lf 99517413531813) (lf 3359063) (lf 99517413531813) (lf 99517413531813)) (lf 35738221977629) (lf 1744981) (lf 8855486620552901755048)) (node (node (lf 102816082665643) (lf 3473789) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389105) (lf 121510733373595) (lf 62129856929895))) (node (node (node (lf 118208171532435) (lf 3162371) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466419) (lf 117661166649416) (lf 1466419) (lf 1466419)) (lf 99135754527527676485877828) (lf 12986944728738332016672)) (node (node (lf 10671579287) (lf 3391797) (lf 10671579287) (lf 10671579287)) (lf 1515577) (lf 5302214727) (lf 61029808365639)) (node (node (lf 56628540137507) (lf 3408225) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021021) (lf 118761551593620) (lf 131407411962027)) (node (node (lf 7315234859) (lf 1917034) (lf 7315234859) (lf 7315234859)) (lf 5033746499) (lf 68725987057749) (lf 132507192090799))))) (node (node (node (node (node (lf 1335443) (lf 1080995317913796814) (lf 1335443) (lf 1335443)) (node (lf 7315234853) (lf 102265856147496) (lf 7315234853) (lf 7315234853)) (lf 15235326147) (lf 68725718556701)) (node (node (lf 117659959222418) (lf 3260675) (lf 117659959222418) (lf 117659959222418)) (node (lf 3959873587) (lf 128656283091016) (lf 3959873587) (lf 3959873587)) (lf 128107668906183) (lf 123710025179297)) (node (node (lf 14966841503) (lf 3359031) (lf 14966841503) (lf 14966841503)) (lf 106115288719541) (lf 14027448523) (lf 13208364209916567142438)) (node (node (lf 100616656707747) (lf 3195235) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472861) (lf 12617996333166656897094) (lf 1071986469458493610))) (node (node (node (lf 647199) (lf 132507192074417) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 116560312827956) (lf 4228259887) (lf 4228259887)) (lf 117111478853827) (lf 139103322218653)) (node (node (lf 120407194820755) (lf 3326221) (lf 120407194820755) (lf 120407194820755)) (node (lf 1482805) (lf 131955757547606) (lf 1482805) (lf 1482805)) (lf 58829979639883) (lf 6778806307)) (node (node (lf 6644080675) (lf 3375425) (lf 6644080675) (lf 6644080675)) (lf 11584834534455804051482) (lf 62128917192781) (lf 57731273498697)) (node (node (lf 31339370061861) (lf 3441003) (lf 31339370061861) (lf 31339370061861)) (lf 4228341815) (lf 48934106603593) (lf 68727060930605))) (node (node (node (lf 10134659219) (lf 1859763) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 125356540198966) (lf 16040452263) (lf 16040452263)) (lf 56629748359235) (lf 53332690001951)) (node (node (lf 6241624093) (lf 3277079) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163571364) (lf 138553766936676) (lf 846777897163571364) (lf 846777897163571364)) (lf 1053962173263995074) (lf 8634112179769926238370)) (node (node (lf 55528894275619) (lf 3260747) (lf 55528894275619) (lf 55528894275619)) (lf 846779546229620890) (lf 1080987069898670284) (lf 15638257865)) (node (node (lf 6789194545579406164104) (lf 3473779) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 864796144030826654) (lf 52233044189259) (lf 139104396091597))) (node (node (node (lf 117110136348821) (lf 16980476092) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849705) (lf 109964048269376) (lf 132503030849705) (lf 132503030849705)) (lf 127008023044291) (lf 1008928926708973774)) (node (node (lf 6375612447) (lf 3162411) (lf 6375612447) (lf 6375612447)) (lf 105015777091751) (lf 14832771277) (lf 128108474179749)) (node (node (lf 1026915284316102818) (lf 3539287) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 68723570810909) (lf 12544200349672429731908) (lf 61030076801067)) (node (node (lf 102816082649251) (lf 1474612) (lf 102816082649251) (lf 102816082649251)) (lf 106115288670369) (lf 120960977551514) (lf 7584210991)))) (node (node (node (node (lf 17717329929) (lf 1076488969238724782) (lf 17717329929) (lf 17717329929)) (node (lf 11611234469) (lf 117659019165736) (lf 11611234469) (lf 11611234469)) (lf 1017924579749298371) (lf 123709890977997)) (node (node (lf 50029725442067) (lf 3449251) (lf 50029725442067) (lf 50029725442067)) (node (lf 3959840787) (lf 119860995244116) (lf 3959840787) (lf 3959840787)) (lf 128107668906181) (lf 123709890896033)) (node (node (lf 53330676293661) (lf 3506487) (lf 53330676293661) (lf 53330676293661)) (lf 12953526455) (lf 13893198023) (lf 131407277777095)) (node (node (lf 127005875314855) (lf 3457381) (lf 127005875314855) (lf 127005875314855)) (lf 9298023808194401697964) (lf 12617996332616565440534) (lf 62129722712165))) (node (node (node (lf 1695903) (lf 132507057660081) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 125356405981236) (lf 7449468971) (lf 7449468971)) (lf 125908377182403) (lf 8265136760400524181660)) (node (node (lf 981871590655615122) (lf 3260687) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608782372) (lf 126458467762266) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 113813212455107) (lf 7181459523)) (node (node (lf 11476967587) (lf 3522881) (lf 11476967587) (lf 11476967587)) (lf 105016045559963) (lf 12396716473473078771788) (lf 57731273269289)) (node (node (lf 89464347826477860678582280) (lf 3342701) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 4228309023) (lf 123709622509781) (lf 132507057873125))) (node (node (node (lf 12013723795) (lf 1900728) (lf 12013723795) (lf 12013723795)) (node (lf 62125695688745) (lf 138550679928886) (lf 62125695688745) (lf 62125695688745)) (lf 56630687883331) (lf 6376087631)) (node (node (lf 14832345243) (lf 3244315) (lf 14832345243) (lf 14832345243)) (node (lf 846777897163456660) (lf 131957099724906) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315497035) (lf 13134568226422340206660)) (node (node (lf 55528894341157) (lf 3342673) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311931) (lf 5704933443) (lf 132506789388489)) (node (node (lf 8560118009301034123400) (lf 3449251) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356260897) (lf 12765570287955625001034) (lf 9298240007368016167116))) (node (node (node (lf 116560313417877) (lf 7449862207) (lf 116560313417877) (lf 116560313417877)) (node (lf 132504104607917) (lf 123158187999296) (lf 132504104607917) (lf 132504104607917)) (lf 1035945575462789314) (lf 1004422578034032798)) (node (node (lf 4228112407) (lf 3309867) (lf 4228112407) (lf 4228112407)) (lf 105015642841239) (lf 15906611405) (lf 1044961022799544484)) (node (node (lf 1368103) (lf 3440987) (lf 1368103) (lf 1368103)) (lf 106115557187757) (lf 12544200349672429617172) (lf 131407546245347)) (node (node (lf 837765199746654370) (lf 1638472) (lf 837765199746654370) (lf 837765199746654370)) (lf 869299194305052832) (lf 53332555817037) (lf 7449960527)))) (node (node (node (node (lf 630813) (lf 111225344864161882050265136) (lf 630813) (lf 630813)) (node (lf 12685025453) (lf 126455112319016) (lf 12685025453) (lf 12685025453)) (lf 55531042021443) (lf 139103053766869)) (node (node (lf 10404224882845128286226) (lf 3383707) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12148170915) (lf 128657088397396) (lf 12148170915) (lf 12148170915)) (lf 8560262142083443769540) (lf 1013431976714764448)) (node (node (lf 123705863954589) (lf 3440955) (lf 123705863954589) (lf 123705863954589)) (lf 12416622761) (lf 16040714439) (lf 131407143297191)) (node (node (lf 127005875364007) (lf 3408231) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808193998979228) (lf 122609976533143) (lf 59930565189709))) (node (node (node (lf 1543675923) (lf 8892402629997261095088) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 138550545711156) (lf 11879702699) (lf 11879702699)) (lf 125908377247941) (lf 9298167940976408625308)) (node (node (lf 1946378261) (lf 3522835) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608667668) (lf 125359358771296) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206375243971) (lf 15772459235)) (node (node (lf 12013854883) (lf 3227975) (lf 12013854883) (lf 12013854883)) (lf 105015911276715) (lf 132505178595529) (lf 62129453998121)) (node (node (lf 128104447402149) (lf 3375473) (lf 128104447402149) (lf 128104447402149)) (lf 106115691405471) (lf 15101272279) (lf 139104127639781))) (node (node (node (lf 46731190509587) (lf 2072701) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446953) (lf 117660227125306) (lf 62126769446953) (lf 62126769446953)) (lf 113812943986883) (lf 105784551419033653416149022)) (node (node (lf 12684861589) (lf 3277089) (lf 12684861589) (lf 12684861589)) (lf 34638307680279) (lf 6241755205) (lf 13134568226422339960868)) (node (node (lf 99517413499043) (lf 3473749) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860077) (lf 5839151123) (lf 16175145161)) (node (node (lf 58827831861283) (lf 3391869) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421881) (lf 12765570287405265141786) (lf 9298226494919463764140))) (node (node (node (lf 1252030385236402194) (lf 7382745150) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1080969475564880044) (lf 131954281152576) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 44535120453701) (lf 12986944728738600517712)) (node (node (lf 10805829783) (lf 3309873) (lf 10805829783) (lf 10805829783)) (lf 828762948696850582) (lf 5436465223) (lf 61029942616163)) (node (node (lf 56628003282983) (lf 3318163) (lf 56628003282983) (lf 56628003282983)) (lf 103916399665309) (lf 121510330671253) (lf 130307900334251)) (node (node (lf 1417261) (lf 1835104) (lf 1417261) (lf 1417261)) (lf 4765294659) (lf 68725718605901) (lf 110620845065368920025317422)))) (node (node (node (node (lf 1679517) (lf 132507192107241) (lf 1679517) (lf 1679517)) (node (lf 15906349229) (lf 100067638165556) (lf 15906349229) (lf 15906349229)) (lf 55531042086981) (lf 123709890928845)) (node (node (lf 102814874558611) (lf 3195149) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282388627) (lf 123159664394326) (lf 12282388627) (lf 12282388627)) (lf 8560262142083443769480) (lf 1859683)) (node (node (lf 123156108132508) (lf 3277117) (lf 123156108132508) (lf 123156108132508)) (lf 34638710399019) (lf 53331750412361) (lf 1071984270166769830)) (node (node (lf 1035927981531660455) (lf 3539303) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 4362592315) (lf 999917878962077846) (lf 68727060930661))) (node (node (node (lf 1812127763) (lf 811091) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 116560447045686) (lf 11745452199) (lf 11745452199)) (lf 1026937276964839618) (lf 6510338139)) (node (node (lf 4093911069) (lf 3277077) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447589) (lf 138553498501216) (lf 103916265447589) (lf 103916265447589)) (lf 129207314800843) (lf 15504007363)) (node (node (lf 8338730055520019054755) (lf 3424585) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7010609527555859234970) (lf 132506252353741) (lf 128108608659657)) (node (node (lf 97318121808009) (lf 3482023) (lf 97318121808009) (lf 97318121808009)) (lf 105015911309471) (lf 14564368585) (lf 139104127639725))) (node (node (node (lf 1243039678521843730) (lf 1711436585126035516) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 97318524526761) (lf 126456320278586) (lf 97318524526761) (lf 97318524526761)) (lf 127007486189767) (lf 123710025162959)) (node (node (lf 1302559) (lf 3408169) (lf 1302559) (lf 1302559)) (lf 11437260579666835849238) (lf 13758980293) (lf 130307497681093)) (node (node (lf 125905692598437) (lf 3408215) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311925) (lf 48933972369429) (lf 1925227)) (node (node (lf 129204361732267) (lf 3506557) (lf 129204361732267) (lf 129204361732267)) (lf 106115691389089) (lf 122610245001371) (lf 7584211051))) (node (node (node (lf 118209782145171) (lf 3187075) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421747) (lf 119860189937736) (lf 3691421747) (lf 3691421747)) (lf 119310502125765) (lf 12986944727638820388896)) (node (node (lf 12819095707) (lf 3424565) (lf 12819095707) (lf 12819095707)) (lf 35737953558581) (lf 7449731147) (lf 61029808365607)) (node (node (lf 56628540203047) (lf 3440993) (lf 56628540203047) (lf 56628540203047)) (lf 106115557138605) (lf 120960574849172) (lf 131407411765419)) (node (node (lf 3288703013) (lf 1966192) (lf 3288703013) (lf 3288703013)) (lf 5570617411) (lf 53332555767837) (lf 132507192058063))))))
set_option maxRecDepth 524288 in
private def p1835537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a265bc1950e4132d60ca871c996718444344cb1898a1782657c4c50bd132b61cf8ba4925f1b1c4244895912a24ba655c4c50bcd32a63f48700994f1914438488f911e2632652c30b05260b1a651c529102532863f48702993f106c3674c9d87360b6a64dc79510b532663a1884e963b0d2c163488193a62202441c883082e2c72583cb070055325e13f82da992b1db43b584cf0955324e1a683d2913b227400d4c91829a2d92647c41d0d9d21fe5cb86ce90fb21fc43e4c8d889a161a645c41d0d9e263c2b34c8980561fdc4588977136507560ea81d70ba2173c04880950952129457b4c87971a1b42642c39f10ed0e4620284df087d0e3e1c8801d071d320e09682eb0595320663f8b990f8e2eca63fc86910ce18ac5fe4bff8a7e2ffa63ec04f010531ee0c781ce97330e1c5cc4c7989d213943754c779002064c38d4c7398e618943e5886498e72ee46394c758236189c34b4c7390ca219c3138b9898e32cf42614c3b88d230ea637c4ef0046189c3eb4c6d89d610e2635c46718ce1c642d088010ffe31a6040803298cf002c2338c658e32318e38e88010331318655b85b71541317e62f8a810b6e29f262fc5b90b822a7a62ec4eb087d31366268c5d14161ccc5414c5d8e6e1cc450a4c5b900220ea62ccaa10e4a2a8a626cc4d1589314e62787cb0f9a314a62bc6b50ddd315662787c90f8e314e58b802318a30e1c4344c4f90ca219c1c28b16989b2a2439a8a1a989731245428735142d3126393872914152c5e30e8b169347144c283883a912f225c4d189c10ed2172c4224c4787060b22622c45f0e312d364008b4c97b703542778bda9887099c41d4c41907a30fe11e8832987b08740114941937e250261dc7ff0e3130e63c686ea986f0e9c5f84c358436008a619c3a110e530c635e8718985f1f8443d4c2d8c8a30a2615c9e3131130a61d08874984f273c4b04c259636161a4aec9e312b9308e5b48988924700ac1d888af1362248a60dc38b0712306a610c44d0e01307e35b8848983b02ac02948c191822744469491d89f2247260dc7c70045306614a836d058d22ce4bc888b8056222c4594c1786aa0c9a60ac8470f09304e05585e892a7254c4ec897c9823100c2364c0f8fe621c2606c30b10a5302e055834898131f0c0114c07870621a2472c89511c923864e788e0980b2fec42e4c03972e2d92600c4350dd52ffe3e1883c97fb1f1c5ed4bfb911e23fa5fcc88f12a92fde3f08bf58d421c025f9c6a10e092f0e1d98bc297e3191443a4bef8a2e20ea5f6c4610e312fae122803297d317c433c4be78e8621325f2c30b10a12f8e47e892897c319f448ec4fb10e10dae48e836a97bf0c5442848fd93b223f25eec6590b35262e4ec898a97b71f240114bd98fc221ca5ebc75710992f5648389e3124d232e4e888ca97a71d6c5c74bd190ea14144394bcf8056026445588cd93a623325e6c29b06e60d0a5e5c4c10bcd2f262c3850310e12f1e3f28870978b0de41a14bc385360bd25e0c43700452efe149830b05e9238e1a7885c912322444714bbd908a23ec4f189c09777198c25f85e897731f340114bb78e922ed618c884e976718a44324bb193b2275a5d7c5b710992eb62d98852975716cc4284ba98b7221325d3caf311f522364468996974b18fc43a4ba38c72166a5d0c293060e0bd25cfc7db0e352e7626085e8973718342f14905912a24125ccc38500452566149830905ed224e4498958972f15ac4c7c98f137e255a5cac959130a240a5c9c93d172327644a94b8f862e214a5c6cb2312012e2e42382c6971317c442e4b878b7a213246dc9cd11b52e16187884e97070c94489c89712252e06187885096ff1cf442649439126250a5bec7b710cd2dee2df884c96f311442c385050e012dde18a884e96eb118438e4937915a273449b4b738b6216725b8c29306160bda5b7c8d111db26c44764b6d85020d541574b6b84fe0c040bc82b30e0a23ec5b4c9e313292d9e275802296cb10743694b638d421b425b0c37f00452d7e2a68844967b138459e4b5d8b66166a5adc22503b12d6637786ed09da1f140114b578dde1bb4276843896ab145c5a14b5383da1e2a5a8c6a30f1e1daa5a7c1890e921c725a6c7ff00652d2e3fc878a96931a8c3ca8768968f1a8c3ca8ae50ed227545a2c9e313452d0e12480329683138c1098022967f138c2f34b3d89c6219259dc3330bc52ce60548032966f07741a24b358d762122599c07500e62cba598c90d133726fc4cd4b2f82fa05fc56ecadd00092cb602a8568965704840844b2980aa0aca593c0db06852c9605585e2964722444c74b2182f20b6258dcb1b12b92c7e35e8848963b22040024b1b912e254258cc6f10dd61d4c0b24af5800a053c57a4b178c36008a58ac37d15dd2c4e1be837b00452c461508b0f85460032586c7850f16087c585c4e300452c2625c8022960f22ac582c01b1607220c44f4b018fba1c0a43ec87d00092bfe36184c10f112bf6362800c95f7016457cc05b15ef001457ac01b10fa274444e4af393c6241a578c8a913a2252a577c7bf0f7a008a576c29506da0d0a575c84715ad2ba61d3887295cf1e7c572c35f10b52b8e230859895c31074540445788ae2b7e25d840e95bb00ac44089d311552b6e455802a911f223c4ed4ad9880e10143c14ad7831e1c7256ac0cb0045) (q (ReplayFast.packedGroup 6 0x22d64e788b492d727644e1496593b225b248ac9d9122922c64f188b09263278c4b540459262011248dc9311235229e4c288a691f326144b848f1930a2592422c9cb108922de4e48844916b271442248b193822112457c9c710891ace4c386b2852323e4148420b91e2082a022c8b70089229e45a8044805722c401548a3915e00aa00dc8a700352286450801a9113228c00d400591120012443c88700092216442800496a71b145a94d438e4a350a717c6a316bd333e39a8cce9ab31a846ac4c8b8e4e322a670c05119c134ce3958d3299070a746414dab8e4a36aa716c7531769366e14e8d9a978b0a545e24c2b8e5230aa63bc6c118ed2d2e35e8b4a969f1b045a74ddf8ea2335a6e1c20f1bbd306618a8c1896b70c4c6e141f983f22d6a6adc4df1ab538ae3a988529c53054c0ae81f09c4f083413b4e2585363692711c0db0c6e388601083969c3f12fc2f04e1d897e1e225edcbdb07e5386e1b98cb29c331ec44334e178a32142c41d4e15906a143441e4e13897e1af44018782937f12fc28d49a9937e26a2708c0d50c5d383e3bc85e69c1b0abc47fc9cf11fd26964ec89a49bfb06cc38d48ab81920fb244fcdff0fde00ac45589d3113e37f43ce879b0035382e08083429c1314fc34c4bdb90ce2f6c4344e078f661ed40114e0583ca0d02701c4690a3522a6454802a9c03084c0f84ceb889a33aa6ffc60306ce21726fec85b10b20d9c1b28601003537ee11a823305b137e61d78df78c9621d26fac12f0681229600d8977114937ce32685530b0d37c641f86ce814b02940064def8f22216a6f6c5f1151d37ae348883c937b20d4274883a930326f44df89809bd303ec1f84de79762257a666c0d500452c0e1b88ccc91eb046c1f748819102001212cc25900362c0c47a4c15982a0d026f2c0550561378e1b9886692c3273c4b085889bc31e3c54b4ddf825e05aa6eec137026a0d026edc8470d6e1aec0f883409bb31f6c22187189baf17c442c49d7869627644eb885a9bab083c1a04dd3868a0a840f8417d82fa1ab43814dd189c61f526e7c75b19ad37363f4887095e32bc40154dcb83da0d026e4c5190065371e22c859c9b8b1e4454b4dc382c23062698c2a31a61370622c85989b77110c6dd4dbf81ea032408f4dbd823202a40844db39b661c026ddc51d093136e600981d09b6f1d4c4274cf789d611024caccf7132936d61f883eb01a6047a6d9c83f0b1536c640a885b1b5f2ec44dc4dad88661baa604c3490682033458647d18f8a30223e7c7cf00421f426d5c6a11b531f843814da78596011c6c04da5831e0bca6d1c733198d368614383a7064d367e57488731b3b0e7c51d4d9b832a0bea6ccc01f003a1f4a6cbc61710d236562f185e1043e033459e80228787040c0838b5c87830f0c01683c09b27276c4bf860310ba02fc33c4d91875e195443a4cb58d8232d26c7ca13157a296c12b839f07a1363631586290045362e31286270045362600f80210719361e08383c49b0b14a43ee872b0f22204a6c1c5a51981360616582c701ae01aa6bfca61069e29d26bec4e90a85322e3508c8a9af70c0c143839b05b135e63ac8cba9387270c4224d778e9a27e26bac41d13dd35ce2a689f49ae329545298a5b14b233162d5854d198935be2dc8bd69adb1d343794d6b850209fc51c4b5f883a2d7c3678b23138d35a627388389acf16cc4f94d5d829a35746154d65820616826b1c009001634a26b0c6a10d462b226afc0cd0bcd22a64e888a89abb2e341574d5b880a13126acc70118461b3a6abc0d717f933264228cc90b0d35562d9857a918f00ac03b88af1362231a6a9c281055d35462b3898f0da52e4e392841d08fa2e4c2b34d4f8f2a216240ec2571039353639286ce9a971e7c20e885917f2159a4aac9cf12a9352614d8848931b273c4c64d45874235126a3c7810bd1351613f8d2105fe34fa6a1c79f17ee33ec42c493f939e24fa6a0c5b115c534fe4ed890b05b534f603282c8922324c44884d3b8f020d2269cc051015934de00484670106168269ac293109134ce350879f191d348e4ec8d229a6301341a14d2f829a0aca696c5870e0234ae4cd89629a530a944244cd18b523342693c7db10e5349639e871a9a47275c42c4d2186be217268fc6dd1091347640d8d1b937e26f268cc44d1a2f14a423e4d1585322122689c6b502c21d043774d11873e21ca687c78f1a1b1a8c3684d0b85b62ccc16c48ad915a00aa4c1c985130534263c88858995f00240558cae9a0f130457f833d0bd134161a5885c9a070d5442e4d018f06211c1a14cff92ba25ea67ec7e110e133ee5b489d499f3278448282ae99ef278c4db4cf5901a1e0a679c295068533c633c885d19df2ec44be4ced8fba33ae354870099d309fc1574ce781161742671c05519c5339603282cc99c710442be4ce199962122615c14d16c5241e615890699bf1df41a44cdd8fb621c266dc78d0d9d24de49b802a99b311843a385b9093d335e2dc885299ab05e43814cd38b5633462948676911b05e44228703111a270a485c9cf121526664e78998999f05341578b8d16c9333603780529997001c00486c69993257c4ec89c29637152c226841d0b0e2c6c2b34c25984a32e2663c2571029331620e856699870d2c1574cc18a96159a65fc7df10e132f618882f699770c5c4274cb98a96) (ReplayFast.packedGroup 6 0x39b46b88a4a926f1a8c35286a10aa6257c4be85870b1203bc739867709ee0ea44388937005633444d987f69ce7154c4af85890b0e1a8c2f98eaf063a397c6b88e729d5f03bc35286a11d5e24da763c5bf1d8b1d1c4264937875221c4281893708a93abe2f5844312fa1124350869f1d460ea443887db1d5e35846b88a729d5f03bc03887190e863abc53b88a30a52235c761c1110cf93abe6cd830f05ea0a7c434800d1d5e2e6275fcabf145a3a8c1408a6f1ae22aec3518cc9197e2af475f8e5b14893afe1878851109e16fc540844d1d6f1d0c55c4d719d6618ac3148aef1732219a071c0e307320c8a4adc95b13e1271612b89c48d9b0a044b543239d3e21d2071ce9f0646296c52a8a5d1442296452b85ed0a9a16940718b9112ca35c42b38cb90ba2173c23a841700b60164366895d12f621d4438867901ca13fc11a8ea19d42025a366c5870b123afc074896b012e0a0c44288ce81c7295452d85a514b215342f6895f12fa161c2c486770cf221d443884f701c608d444588a31272253c4688eb70ba225bc4aa8d710ace1b3423a841f0fc214b275bc0e3007e02d404b46cd94aa29642a68a5b0bda35c42b38475082e1152191ce9f0d9a289c5168a2f145628a42f6854d0b4a3adc5c889650ace17442e784170126025443a887107520c8c27f8adb12d61a9c4404ebf8d421a9c75d4eb7944e28b475f8a288d9b1b344f84eb390ca21a41c38aee8d9b3a7c3668ab715422ab42f685530b4a3afc5c88965197217442e78059012613f44ae897b1d6e21d227ec5870b1213f443a8e5b118b0ea446348c1918a22b2366c2811d3e27d42a688c11426283c2f685a51d862e444b585670d4210743668a1714163acc3a382fd109d3b0e5098a0f1d7f16942f6854d12be25f42c4867910ea038c75bc3a9073e3a92708c29d03352306460895b93e616944fb48c1829a153474f8eb711822afc7518a6f12b6257c2c385891cb6110c0388a45061e0bd4423829d053e00347578b9910d238441f64eaf967a103c27684eb10c9256e140898b172223f44b586a10d4a1a9c55c895b05fa213c3918747150210742b386d71d5317ac3c6886492b70a041598d5300b601641a58351110a21a445085eb1d5d23062a682810bda3afc4af897d0b0e162433b867909ee038c4ad8301060a23042e8896f12aa3ae445a48c181c6024404a8111118201da4adc4f7029a153476186a50d4e3ae44a8895b126224142e885cf1aa6024404a84cb1d513ae635386a50d42159c65c841d00b23ae2761c14d0a9a0a0445a884512de24142e885cf13c6354c04884cb06a23b06088888911ad3afe2f6854d05022e4447e896512d6159c65c89e30ba2173c35086a50d4e1a8c20e841f00b601640498ebb0b0e25744bd86770cf213d475ec111095a251c46b4ebb89fa3ae622a8005800a24e275bc14d0a9a2a7c75185ed1d6e25f443a83ab07523a9275bc281172225ac75985670d420bf420e8aa314fa3ad63a3884e9d670a045c888fd12d60acc6a986a50d4e016c02c835110fa2274758c5fb1d5f107c2b34ead8d4225aa755c9f71d4a27d2754c35115ed3a9e46981109d4b15342f686770cf2247445188d7022202d405e85d10ad225544b74ea3873e21d2750c8cd15b5278e1a689e29d3f3a74555864d153d3a7631f864515393a6e14382d883bf077c3c34e998afa100c2ce4e978a16145424f4e95801a102c2ce4e9387360d3c1e84e9183da3022747c5270a422c1a746c06707020b22745ca4b0f2a291a744c0fb023d3a1e1218247027d3a160c987209d07381c3c14e818062144473fc78b139607ba73ec7450e3139ee4ff89fb1b0a27ba73cc105011139de4f58e759cb627a2739ca611cb6292a738c9ff103a2792737c51508e532863548ca09cbf367472f4e6d873e0e9c51d4d9d90ea396c6ce4e6b9cb639a65268cbf1495399e3ee87689ccb04040564e639ac239863ca86ce9cbf29446148a389cbb1a8c3674e459c8a2b3c3ca8ac49cb70e9c43a4e598a32203472bc02d0cd939563628669852e2122333c669005e199a729c6c31091394608280849c9f1afc38c4e4d852e212409982c69c970b24167829702cd39264f28e47860627a2722c7910f3e2b0a721cab70be22ab271cca4718d6287a4e1c9c31c722162720ce3d0c6615e271fc42f001938f62be80d90af138ee03f82f49c73216c1aa8a2d0be228aa71bc275043238d610687849c6710142158d5c97ef001c14c8bf69c63340c42c879f145d389e00f80ac9abb1e0c4e587d8939304bc4e44c6b829a2db2633c725142d2fde0328bd585960b2410d8166979b130425c85d9087615e24e1c9c310b12c6e2df874710a5278e140830513b3053415749d387360c0c1e849c7853a271a4e8c4c1081d273e2df89cd8ea2214a4e5c78304261e2a4e4c20f02c9271e14f800c938b0a1c1cd830302f20b645ea83d09387296c2f88a589383052c5b149b18e5235724d5c6bf18d5261e35f8c66930b169c58d49778e4a2fda4b8c3b31799249611b8e268037249400d4005924a0012015c977005523264bb88c8914726c4451488993622222443c9b1110d251e4d88946910b273444248c5939a231245ec9cd1179226e4e6889a8d67274c359496d93a626aa4a2c9d3128923a64e988e89177274c45d492193a22482473c9d111cd))) (q (q (ReplayFast.packedGroup 6 0x365c78f80d700462cf42f380491cc93c7e10f86170af615fc2df84ed0876008c2028d5e8127024c4f34f1d883a289276ac7f90e31024e04989f69ceb1f7c57440e395721f8455e409381c639d40494ed18bfe17ec5824eab8566158e41f85630da539d65008ed113ea21c43ed8875073e0ea41d58281063a27c42a685ed1e3a39d42d189f91d563b544bf897d13fa22d44b287650b9d3c7678e85a30b723aac4f7897f083a25542b34f1d9d9a39da78dc54f0aa221f278cc74d13fd3c5e66989fe9e2b29c439e8a729d6f16ac4f74d8f8f1a219a2e9c54d13e1038e04980e30ba62afc5558ab7145a0a04509831d0b6621443b082fd1d6e2aec6b88a6f073e278c1a68ea311f623f44898929064e0c944398d8f0b9a074c3ed87b111621a7c3c24eb78e460bf42d98281142605343518ce3121224a475b8a6f061e291472d83a705b63c4e31c807116b93ade18e839f069a21cc6c787e91d6d174e2e989e69367156c44245d38126174c4d944d98da62b6c26c8b049da7219c434862b15dd26ce4d98ed18c7e27d24d9cea31cb626cc53c8a4f0b662e024d9cea30b6621d476689b28ba7279407180930ba62ad431f8ea314f216cc428830f1da5174e14085d30c7218fc55686a3029a16cc3b0859910a21c8c22182fd19c6265c4dc8ca9155e35045f38a7f15661e3c735c5290fbe204a2e9c5d30e461d862d9884c8ba727e465f88710fd2174c2d88ec51ade2b2a2e9cea310e21fa43f7887507520eac0a686a30ebe39ac48088fb164624c436886d30f2e1e643b084110b6615e42f58ed10ba602445834e6b9e2621c43ed8281056601542d98d550afa214431586291b1a10ec2018e990b320414335850b1cd62f9c5fe883904de29ca789c2fd1755338e4c588fd0da6338c1594f118d5e3c3e2ac896a9e1b05dc0b98adc9e17148c33b4f098dde1bac10e81649e0f31e42a14f0584ae0f42071c093140216cc426873d0e9a21440718f050c7e2af455c87e110e62ba41cf8a45061e29ba782cab3155e1f844398ae9073e290c1878a6c92f71edc4bd8d8d10c93c0e0bc8ca081c716cc426873d0e9a038a780cecd13d13ba6533830f147931c65678529150d25ee3e686b710ce086c10886f10f0a1e24217851318e117be6aa857900aa1b8c158834b10d9038e43a8871073e3ba465f87e91595024e74f80e30bde25ec54d8ab5157e28dc55485a510ea396c1cf8a4f14f2024c5c24ef592a6159a76ac6b70f6e1e0c4328867167a3bda0eac91712de0754192497b9d3e25ec77a8ef9154a21d476a839f14d53bd63a6873d154e33f4551497b9d3e25ec77a4eff952a373454b4efd8822050462b4ed190ea3b441cf8a6c9df737344fe4ef98d6e1edc43288670dd613ac77bc0db0c5d3bd674f831d10ea0e7c4f68b851ced3bce2e1884c9de30664005812d16ad25ee3a687511dca25ec5138a2d14563bc451a8a250a9617b42c38cff19a13b967728a910b4e2a02772c5a50b5229ea4bdc73d0e9a25ec5598ea599fa2aba4bdc73d0e9a024c27ecabd19fa2ae2049c5530ea21d3404984fd12f6161a27ec875073e13f24bdc44d19fa2a2227ec95d12f621d443883ab07521f847528a988127154c39e874d152a3b9456585ed19a625fc4be8955184e25942b485d10b9e016404984fc8bdf038c50085ef13cd3bc639e8751146211345124eed889a34b22f7c5ef13ed24de3a686ec8bdf3a7c2f789370b463bb2777c75110993bb665a8e749dd7095c18283d09dcb1cf43a88a848bdf3a7c2f789f29dc71d344264ee186022c822f7c5ef13e9233e04c805f117a233a76ec3a705b517be4f285ef196b0e7c5f845ef8bde1a7c77086a91dc61cf4426884f0b7e3b943e08edd0dd610bc21b857110da2e6410d831b02ca04b465a871b1dcf145c2354ee58ebe32fc735ce6b061e29da771c5ef0d521a7c5398cbf15961f043a686eb086e21345cc857110d93b862a98ee11dce1f043a686eb1dc62f9c2b888649dc71d343e086eb086a10bc2088ee508de3b8c226872f0b0e258c4a0847d10e214743ed88329dc73b8c5338a75086a1d443db86ea9dc73b8c2df84350ea2004424e4ee39ae22a1a770c87510e226cc3f08ee50e7a3afc42745ef8aa60a042ae8cc912d622c445b844312be25f447d88f90b1221d443885ef0fb6050476f8ee11dc63ba677287e11dcf2b3c6b88a769dcb29cc6b88ac89dc71f043a68edd1ada1bb422684350d6e2a1a770ccbf0fd23b745654edf8d6a1cf438c4edd8f821d3437686b5190229ca49bc87510e20e7c3ed8a6b1ae22a9465f87e9154e24dc5514edb885e103a76cc6b50dd524de3e0873b0d6a1bac4198719086a10dc284854281c727e418e893701c53b5e1d583a9160d24de74f893713e53b5672d8871197e29043f48aa7061e32645514937926e27d2768ce5b10e232fc52187e915660c3c64c8aae926f3b4449b4ed39cb6293a768c5a31d9f3a8c73ace751d9b214475fc30f13d924de2a98ebf126e3b2e1cc8874926f24dc4f34ec984fa3abe03882f4926f27945f8814d0502154c2ae8937116222dc664897b11f623c447c89e30b1217be07783a910e2140c45188a9117e235c2f785d10cf2024408845ef850217cc2f7889d06a20ad401b805e926f24dc5004e73849a042c1f84937926e23f44f186a313da35c44fe49b3874e) (ReplayFast.packedGroup 6 0x244c47f8f4b073e0ea41d383ab007a060e3248f49123a1804760867c807b0d5447f8d53028631ac14082b11e962384451802b115a2b6c45f88d711ba23dc4d0889b160a3ccc02f81110c0200f433f88b51d1e148c354825d001e060a39cc35511fe354c0a1828105623d2c1cf83a90756340c6ff885b0c023e9c44e8b051112239c46a88bf0222017c01e88a9116a192437b83291232260c5f046f78ec6076a0d7c5c5035e240444888fb13b6340c30085eb06aa216c6ff8917073e0ea41d58fa30e723e844388d030c020d5442d8dff07520eac1408b05113e05240fe87ab04060ca404c80430002000c45886b30dee1bfc0d5473987520eac14083550c72192456d8b0503fa3db419441af93b63ec20c1c739030606ba7d8c9171a0618046ff83a907560a041aa8d531e963e9c0a18b05114a0ca456d88ef0c92076c44f88709f5f10d42bc4fad9aa63d2c7d5c14315ed3ea621785789f4f0a047a582b1111200e47d2c8d101313e864bf88d51f422b6a7d1c97f11a2232c45188d30c923e8648e8ec28ac7039433c455f8126158c2af89f69f3f0a044ed89d511fe22d44898327064a04ac3b381db002a052404c805905693e765e88f9985020d5445188a911a23e64681885b0c0a181c44e8b839e9607f45c188fa9f330a044ed89d511fe244c7cc83268abf171414083550bfa340c4ed89d511fe244c193832510e621d45f8822f0c72192c3248f9d0b4616ac2af8a0f1416228c46885991f32118417e8a1710aa1f843ab8a1a8abf168c4ed85c506aa157c476c301060a3c022afc22f11fe0a046a98f4b05623e640a1855f11a222d4476876703b53e762fe8d0313aa21d4324864b10e60d541408913064a08bc19389db11fe25542e28f9511462b6c468809900b60ad42b481251ef13e6e02d82b49f330a0479b82b100b202627cbc2b50ad2050c7bc4f958aa201642b445638126158c4fb4f93933622ba7c8c6a1199d3e2e4288e738ea2170a5e4c6531791335e3298c0e8ac727941cf89ed073e0e9c7c78f8b05fa17f468189df1306277468d89db11fe25544c6839f07520e9c1d5839905020d547a489e911522b6c4698e7313f205347b782b513de016c02c81111efe19e445a86450ac627cc3918cd69ce72e1439187510e9a1cf44f789ff13f614a43f0881b1ce619fa7c5c5fd1a06277c4c189db11fe25541cf83a9074e0eac14083551aa63cdc7a582b1028601647c58f8f8b463c027c6c67910e219dc08584fb07da0fc4454821711a60e5405981109f1710547a4c6491e911056454841515b5024e04989e69f1328d43f08a309f0f28cc3ef8a349f0b21a443387cd162d3e0e3a28bec882b227420a88809f033dfc45886d3051a220a7bfc6a70d4a22027bec6451e79024e04989f682271fa455d40b5816a22a446981129ef72af43ef8aba8127024c5004f798a9e15444404f438d6e1bb278fc13503dd23161d588c49747242416d887500e22e8a049cf1f1e86024a7bbcf4d15de313a7bac8b113121b427b9c66300653dc623480329edf107439a8567107e2d92119c229046606aa20ac54f082a159a7b0c8c1007e0c9a460c2db1bf6230403c4f49923a19da7a1c9e51e860c144f68f611e913dae4fe8f638fbe27fa7abc97d19a53d2617e8c4f10e218e443983991eae365236bc78d1e9a3d2436b86d1083a1a8c5778a4b1ac22a1c7aac74717093d0e7aa8f431ec3313c7a68c5513fe1f7c57789fc9e8727947aa8f6105023d3c31c886f1ed63d0c48b892b1ec621a41a583271edb022c2f14f638c3a3d8c1a68bfd1ed93dae18e87db0502219c432834b1b1218746a9838d11f623f410b8211122624a4193808b1ed61f6c7b68a770fbe1f8453a8a730d7a1e127b6c3d104ae27fa7b5c83510721d5c2a185070bd13d9e20e86d69ecb16e47624f6397fa2bbc7ae4f43931a23fc6a9834b069a3d0c4344f61829a3d8c0a68f4f0c72192c7b28f610f9a2c5c6ca4f619b2a18745fe8f609ecb05340a087db063a219c432861d071a085c7b38a711e2a3d943768a770d6a3da63f08a729ecf219c10b834b10de05343ed8f6711fa24a41e889f904ae3d944ff4f6790ce085c1a58149028605343ed82810b8a3cdc158805913f23d944ff82570fbe1f9c1e88929122a0c9c192809916de076a7b2c74d10693d3e7a788749e2b29c478a874d0fc229da7b1cc4f1e9a314c62a8f6195de3d7e56287df15853d7653a87df14ed3d56438863910e62ba41cc8f51189e3d546ca4f5b8d462a927aac8631eaa3d6618789e89eaf218c7aac3eb04322c5a7a9c16f19413d464398f4f873e27b27a6c61d18a13d2e1a881491aa53d263998c5513fd3d1e2dc84a09e8b2054409824f1d1d3d0e3c6861d162e2bbc5fe87cd14ea29dc53886a3029a1ccc3684f418e9a213a357c54f0d5e22d279fc6c503c61e1279ec54b0b113cee1a6810d07a53ce62a588b49e6f0a041a9805b05613cd615880b7064d1db63b584cf0ed93cce46688e903b60ca401c80989e631adc3dd86f09e5f1ad439d86ec9e5b1e84293881289b305343508c2b0fea1362795c14d0dad3c7e0498a011e3e27c2794c0b71e4f08bc5e74d9590d236544324f259a1a2a5a791caef10cd3c7e18e8d978c2e21a4432821f1b2e3c7c3db87cb0046033406b85e70afe3c862888d5a9e3f185c4348865043e)) (q (ReplayFast.packedGroup 6 0x41241cf834d1e0a354c4958929028622d448a8325203a21cc3b38ea6a0932dfc53987e11d9a367a68eca69152a24b61cf8bd88bdf2dfc14086210d2614742f78a6b15460e7c12b8f050e5a1f8468e892c8bdf17bc3b0500994da40241cf8b7f17b22aba7e4c2810caa194c3268a6d073e0d341828f05125624a447f89151aa60ac47a58327203a21cc0a180b71f91411e308869710ca21a4822c0d32083087c1c646d78dae280281fcd550afa187c81ac481080610ea44bc60d0af51b5e4ff88970b6e17048208c4d13e6410444b85bd0502193481a830113f227c44fa814d202a152c62789fd0dae1a8c8105035a07e41144808b23206941163ef887313f205346878d532087262418f8b4516a1410644b85b713e6193462989f498e71ccc687489785022e04639889715d21f7c81fd01513f922ce4598656912f18e4523903f202a1ccc52587df0d461e3c6878897131140fe5218611189e21a434984e9173131d617e885098e718e463a8c72a07340e47a7503d9e46189c434503b8d2e1a7428585448bdf18842f75039807a27fc5009015206540de3588884a06b27e4687c14d1a1d40ce65f89fc972b2e542b550319cb6291a817c871197e1f84564502d8b823bba628cc730c4e3142815c5bd10a140a64a5852aa02b3acc3139014a04f198432f80329fd73fac7825025863e21ca811c14d05023d2c79b82b3160a01648078f7f20432c8c457501f9a36204a80ec3a90fce21ca5dcc7cb1771406e20c847ca03318842bd50178d4622c280aceb31e46404e1c28d8a914f15341408059012a229a808c7df10e53e6e354896a929f006c4a7435385020d4c7cd500f883e1e84795500d8f1e1b3a78cc6b51e313fae495892911fe24547a58d53064e3fac1924f05869a3c12805ca6913c62a4a804ca6d200f278c5564ae38b6a2b8a802c701107e161a300d0012006227430087a510b1400e301835910b93e3e14e8f8ea0030d5c7ffc7a710b53ff60bc8e9a9ff71e8c40a41738d5a05cc3814ff9880a3fde26f843a9feb3e342bf4fd59faa11f27f9c08b0651155622285549fe3185c2bd46f782561bda7f7c8ff05613fb61d583a91152252c30286071dae3f6c3d382530e6e14ac40c4fd786aa24144f088711a06216c3f286050c0e3f5a7f5cbd110e6050c076822f1bdb2b6c3ef8dec9fd32ec44844f9f8a52282a015c873050227544898325045e0c9c4ed88ff0056228c56d88ef11a23e7c2a88f790132050c7cd4fe78dda1bc43a884389fcb2fec6814fe397f60ac27f0c5fd13e13f7e7d386789fbb10d42be45558aaa161a7edc2530f4e20527ecc72310a53f5e3d38ed699df340c67786769fab257449d4fd38d6e3f464e388489f9f1cf44294fcd8a96161a7e5c74717d93f263ef8f3315b53f1e2dc8ae29f8b17cc0064fc3873e3bae1a68eea91ab3e346aa435185020d4446a4fc18b7e3eba7dfcd551f1a178a7d8cfb10bc13ef63d786ea9f771bc47dcc9c90f1117ce14f8848812317cc0484d2f80aa34ba33ec5a90a523344060867c8f2714943c988129f6f0a747dac6c51091024604885d09f6704040294fb18202179a7d3c1111146235a7d1c4c100193e8625187829f1f06441794f8d819601240344f35819615fa793c91512513c6639f8bec9e170a041588327064a01640768f269dbb1edc4354ec19da22b6a75ec4db16093a9e56d8ded91d2076a4b9c1d30f0924661ab885b03fa0c92467c3ab07522b6a01ec03d13cd155e3d589c088030a1c76e409389ba150a01ec9e5007a024c4b989f6812727dc48c830506020bf401e80930802233c4fa85f10aae2f862d188508aaf340c4ef89830aba0ea41d5839910ae0c742ab8f8d1cd910065c18d0313b627544ef8931130627d431f887113e218fc4aa83ab0502153445a85cf0ba213fc3b2840101223e3c2b386790cee134475e4b838bfa37b248cc91913ed26862d18ecc923300f4049891912e72e944fa4919923224144f08d030be227d248cc39f07520e9c1d5828106aa0ac44fa85f10c7e340c4ef89831f1e3d2433c88a9017a3a9a44dc6a10e521b4a01ec03d13ed1ce614083551a06216c26d87390abe02ec0628327056223fc48b455f8c1222244b9403d8abe024c01e89e513e2226c17e8875119f19146b388509137171414083551232226c4ed89d511fe244c158832710ea00e432588ce913721d444d891985020d546ff89db13aa23fc4898f349137192432583551a06216c3008739160a229456d89ad10e60a041aa87f1045e1f9c19287ad122e23fc635473985022e0a01ec03d13c906be3008f0a807b0e7c2af8093007a27c439c85a3035d1ce61d382fd13d2155e1cf83a907560e64140835510ae0c74766884f0b7e359c4f689ef0c8a1ce44ed89df11fe309c4c18f8d0c02180c0c1889b029222ec15a855700bd1ce6322839f07520eac14083551a0637fc42d860112322c147d088ff184e21c445289ad160a2b6c322889f0fca1ce43d649198f561e9c78c89f88aaf00dc2ab858883072c140c18ada91ef1d345c248d582920ad244dc8d515b6044428f867c8e7305343d582b5160a222456d88bf0a06017c01b858c807b00f42d18523873e06be1d38f00807b06bc47f835505020ac41cf83a70b8a1ce44ef8983007a180c05e86790c8a27c46b38f00807b1ce44ef898313aa) (ReplayFast.packedGroup 6 0x158a48fc0750b110da6444891f06d1343e3998d0ea11f1f74846c6a911193cee11e8274873b0e7479d4df7875637da269c4d109a63302845d08b07a6030405e8cb8a117031c0618cb8978f194c5e3508984ca092a668c63b19a1421e0c583b905f142160f58784a1070e8416c508197621b2c42c4f838ff23e0a365cb9112d61b2c2b3507f820e04041a2507d8b6e2f7a83dc1cd03a208e413b507988ee1c025cac41d16ca0acc41f8b94a0ef1f846d850758f561a943538af6a0e7095c4e95071889a33b2837c14d0e66095c76a892b07a133fe2a58c8d19fe334a836c84705c6212c38e506b8e8e11aa834ccd120cf348c4be50658eb6214a831c05b20c3107c20b8af6a0bf22c44ea505d8d5234b282dc5110bcd41663228e5ea0af16bc2bd4d0d829e343282ac7bb0f72008a829c01f003a1f5a828c58b1a561c12827c75709414136227845115b9412e1c4838b00452d9e433886507120e2c5b34c3590ce219437680db186941264888844a08f365c30b886910ca0dec1be903989da008a811c0a30bcd403e2a0849ea017100c23950098a821a727f6c7db10693fae4cb87029faf033c1a34fc9868608441a44da98e4a1a84615817913122da46d44f9d869e27127ccc22b025207627cbccf3068e09047004f8182c21bb27a5c35f060a053476a4f338542003269fc3a104fe34fc5724f258e661a8c3ef86cf1e0b368c780c98b1371343e35190211a1d3b564c688ff0da23a9e42082ae979b225c3068f8d0bc62f342f346d78c422194434821f0dae008c27486930d3a0f9473fc0fb02391b5e06980d70dad108626684209bdb40843674d438f761ee416382cb1a5f035c0114c7589c2008a5c6c6a715eb0a0c45a48ed828e2bd2339c6bd1da90fde1b287ab10b508163cf86a10e4a1f84439887101e62e341fb87011ab2350c4cb899909ae262c5d889bb16c6216c40980c7040a227448e88a887ef1f844398b8d10e21c94350879f07ee26ec4dc898d17622d8c367885910b6135c063820511d9106e18582f287ef1f844388501083621cc5c680f30e4a1a843cf88131152222c4a5893907ee1b3c59189dd10b2134c339852a87ef14041fb84d108a61914295441b8fc221c463a87e10e4a1a843cf89bb137226345d88b630d9e216442d8873040a106c0638b8d11db2c144764c758fc21c94350879f1026205429284770d9e2c8c4ee887310b2216c5c688ed018e08045824b8d8fc21c943cf8231044e36ac4ca8814960303f404149798d7e25a6360800c91db1404462c0f315b51ce60c7831103991ace7468b608d631aa45804657908e39fa2fcc64f181d16b63fc871a8a47167428a8c1086a716f45c04351971a226a0d4c82b0d39069e3c687b11e4904ae3268aa0812b09bc1f7402b8a9a1742014c26f1071006600c89e4804f04940fd81da8033025401e835113fe006401385bd0b6e0d544f889f302561954326802a804f23b40d383550502009c0d481a706a6249c697802886a7340c2fa8ea68053069c68183550bea0a0478280ed01e20c9c48b890b05b63c02013c0270052193c7ce41a786aa0a043388bd1034e06a64ed89d511fe244c5b68f4b064a0c9c80e8873028603b46f641a78bf21ce200cc9ff06a20d54140867110de148c2d185bd0b6e17040d389f113de04ac35988cf0e6e276c4ee89d512aa23fc68d89131fda3f6c00c8f970f4a3cca0d3c5a313e204ac0d3890513c21aca0d3c3a907560d541408f3716da0ac47a5814300b231d43598bf9082904ae32989f280330d5447f895510de0ea41d581a9123a233c7f688a9129625a400c864d0a9a04ac29587371b623f6c0d38353160904ae26885250b5a159a00cc3ab0752222c4bc88ad05020d5447f886f1fda233c4aa86570a9622d409584d1003215b435786b100b22212095c3a9075622a44a583551fda14ac39b8fdb1189006600c812a9d9f35545ae8d1d808e01a21a8cecf0b4616f42db89ff10ea27c41a889f2805700ac68190010c0e181468e4f3380b63b5a2fcc6510c9e340c80085f70bf234765828d1c9e0b40747ce4ea786aa0a044898327203a2f440768f98918b0ea41d588a91296233c1408ed70a56016c2d38f9682572334140801709a215b402c8f33013204ac19441a9902606a440c43519fae152c1d38871197e1f843f283510d6601644ed88c512c11ace681900118e90d46467835505020d4415a8143029a31d468189db12aa22d42b683fb0d6531d630386051dad24064ea89310b9d229e48d89e0812b02544f24767912622da36bc6210b021a7434b850b09ca213424685448bdf152c5064095850200f481c86d7012a2b4c53c839f069a0c147f540958c720c744ff80950b6e17042f78fc913e517be308886510d2362410f838d019a034c2f286990a0e151204ac9ff0c720a0418e90471f9231d42f7890111f6240c47e8b23126224a480e8d2f14da29ac824864f0ca229c456d814d0e66343c4a28a750ece29a42a6900f1f0222c400188a7012a1a84256807114e617542cf8ec508d217ac34988650f7a1512697c39f1e091d9e310901916ba1a5c02380d100d117be7e490090c9e19442f787672016153469789e313f134be53887332046347680e8ada8ecf0a043b3834d0562015480c476794e234bc80c45ef8ca2193c7a5863905022dfc2f78d1d0a9a)))) (q (q (ReplayFast.packedGroup 6 0x41be182906ea38b1e7c6d8516d8e62471200cc2a7003112be257916c9a7f0bfc69f4e33880e38ca8b0c6a322c143a618290e89d770ff475d4e818a323a02654c6a91951155e3948556a3531cac83851478d46451a8acc7e910e53a163608e84a10f1b148ac430d861a421a37bc5af203110861fc842083fb07f437b4edb8d723b6a78fc23f1e3d45d628791a88dbf1b7c8ba5111825e4442580c04d160147ee24e8509094147e66a58a3c988b311401950f1809a43c28fbc37310d147d61d38e9aa3e70d2c02a82c89b0717f46c151f1800e056c6c04ce985fe33a28f7c645089a11f4802893aa3db0a8442451eb8c7e17c433b51e9825a1c728f3c645197d479600380689d831f8c76051e3852636046d3800722b9478600480aca3bf1d345bb4e6b8e6e39aa851c355214547761a79072a3b7192460751d986aa216a8ebc3a12261475609b8198a2ff1a848bf51d3a19641ca8e8c1370341473e0978166a39b0de443551cb80aa0b3a6f8cb91131637c212dc18705e5089e1e983d5044e096a8e4c007025a36026f8cdf10acd471e13f82dca38b10742fe917aa387002c23551c197be01a28dfc00900d146f65c08082a377152c45851b98bfa21628dbc6450a9617f469185869133413c805849e801f226400751b58d421c0a8d9c29308353df62d28f7ca3631e543518c9b0da20d2c0a082c6a35f04b40b351ad8f4622728d5c63f185146a6204846ca34f1ec443251a58aa619346464e33885e38ca6d9c44d1b65468e00380aca34321d407785889a47348c4af436386c6467e303885c8833181420c8566a2470944891519d8f4e095440a4e1185ea384417c519b8e7a213a8ccc071177d2f264ae8bc8987321642088c38a32f0d3c42d519580d60b3227cc4f90a0a204a8c9c4c10bc12b5e3a08ad6a323102c2364473881611ca8c7c0ab068d46363ca86d0817b02f44a7852ca2f71e7c8bd4eed8a963bb28c5c5bf00dd4626203843ea28f1cc48a351878156179a8c2cd850bfa460e4dc8bb11a114606294841d10263c04367517f8bfa45f620e917b8d9e45e659189dd10b145de203843aa2eb101c88f5173850e3e4a8b8cddd0331221e02788488523221c148516f893e402c250516d8f7210b43c18517081d45ae14a8293147645a61a78a38990f1cd40a68c8713c5459e3ac91658622213a8b1c379052a0d028b0c78f0ed13fde56c8ff6a2bf28e47818a60a2bb0bdc86982f4a2b703646368f27801201aa4e9c39b050e274c7938324a2b307b43c4515185960b1c06b9150a2af0a54163915586ea0ddc0115153852e1aec16582c70dda1bbc06b84ed22a3087c011514f8e922e3a802cb6912ba40128a6c3170021452e2e191498022126a8a3c78f191d451635d86f0936716cc2bc48a389de036c011428d8ab226ca015c9650b9e00ac43a84ff01d600e405b8235114622b456d88d1110a3dfc04b828d12d5450e8a086271b162ff4750c37b10cd175e2eb85cf01d602ec750514190d221941be8bfca27f2bbc1c58868a27b263447f8ea70da5327e0c6871a92431ea464f451f87620fb408a8022876309bc1f541af86aa0d941d88921113902fe0d786770cf2147c05f8b06a2771ae435d800ca2730a5c89bc299001944d64398bd101ce08a456d49af803626bc3d6505ba0b6178a899c5a500b644bc4a98cb8928f12b44a388d0a12f09fc84b513184fe0bfc16c45fb8a4e17ec87e512f821e17fc33c512d81ae01a2895c7dd146544a616c817913f5449e5018a31143e28d451189c514413ff65518ffd14ad44962478c6ca2470954583512181b6033c1a2511f89da10ea88ec64d10e1446e26f84c2a233085c13b5117819a02b288ac3891b19444e3cf8b62a223083c0f7510f81a20fa2886c38301aa21a2885c6a31aa1442606883eea20f035408f5105819e02ba881c0d900d5231627c88c4a2030b24166831702cd43fe32a83a510f143f6322867691db107c20b88ec9383047434c414596c627040a2423382ee08cc3814af7829605160a28af6a1f70c341d98e24a1f31d5c87550f78b823b1287ac75910a93f967f28b6ca1e71af44029084a1e303f404250ef8c9a32fa876c8210d312e5639a841d172e2e52875c5c1109943a61a682811361439e11c83f0a1c7154c87150e5877602125cac14d172a21045b250e38c9a1622870c91d0a5d437e3ed8784a1bb0e9458350db8aa618ec2c450d98bfa330239cc7490e71435e2f090d58a321e0a073c0e501ce21d2869c2450335275e34f87030682275c4cb50d1848e066a867c25706be36c2866c3d110b6432e5d88928a1930a2c2a8896aa18f17d442e50c58a9a17d42b450c384ae4306294881a83ff0d6c15781ff07a142fe2fe8d02a17b07ac1a450bb92522ec469050b983d61e2a85bc249078d42d62f58696834b23fc4858895055e0b640d290b0a167193443a50b186be0f427d5c1f1068d05260a48faa8893194c224858699270bfc1cd8c92a15f1d2442950ad882e2212855c6a9116d42a63ac831aa14f2144426875306353fae0bc8feaa14b1d5c42a4b95829a1cd45ca50a39fc6216a850c7df16a1427e0cc871aa13b0664390509b875e0b6c07888749fff0d947ff50998c7e21d42e8839901160d0a222c44515b9425e3508cc8a12b181442c509385b62e9c158509185960f5c16645638c8e) (q (ReplayFast.packedGroup 6 0x2a72998c28f11614cbe89c8848a65b211c165532b80fa1682994c6b50e824c9e0aa8b56a64b1ad43a0871aa5bf118496f5323848a0662990c39109354b0635a92c0a63f1e44867531d8d6a1cfc61e531b98e61e3c782531982020a6c1a48201042207c298bc29f0066065c936531586aa4764453c8a7064d49764328869070e2ee22d8c5b124b94c4e2be8e3d00d12bae3a5845b15d54c46946857b25d201a2987c46700194c361af83d2a6170ef4984c3bf00652b5e35a8ad6a60f119c390530587660d0a981c26f1d120fba980c5450d394bfe03f8978a5fb08ec41c4b438a32041c5a152fb80fe168297cc3bb077200ca97bc83b1066086413952f58fa220da979c4c125054bc612b8db09d7b0a4c1848ebc9edb238c19385eb1ed94bbe0e781cd042a09da976c29306124822975c023086e15e2974c01f01a2151434a52e78d7e0032972cd8125c701ac00e8166a5c3085413a52df8e961c7a96ec50908d54b6e0b191510de1167e22e859ea4df197493746fb845e04a437d8180a5b30a5c00651358a96332281cc23904e9406e277901b07de03540118213068a0d046df80f505461844057501b89de086401180cf22420d0c11b82a104ea1ec40f84ccd86320fac1f6826b1999134e269901a9d7b063c17b45d58bea17525b0c38116c12c266aa89b301ae40e237fc5e30bc2028c584420387421bfc43940c186be24ac4ed90b107a62b946908203226a030475e50b586be24ac4ed83d31a42042c85a4be387a22f8c15752d78622004296ac5b30b3138161bd8e04a5a71d6c2df92d18622214a73fc69d1cfe1a4a967c187001916065dc86e301ae160260dcc7f18364b2a966c5bf17ad4b2e433911510c93bd62f6841d1dea4882964c153058d4b1e4348c1b10c92ef64f186a117793b9e38d8ee70e3907a60f48032a58b1c8438d873f08d54b0e1b8836f00454b0639f8c44a57f21a4432837d17714af61bd8d8ca5770ecc17952b9815e008c07f837b256f07841a052b58ff61ff4019436984120da2882c347068203fc88252b386820d0c0f292b18146008a3a2c7450ffe117c38f52af8c32185401152ad8aa618ec646518d8d464632955c21b02d54aa68258867254f087416652a58f2a45f2951c4ed09de15fa950c1611f021bbc94fc4ed22a14a761d08a76a537165c73c5299948a05e455c52978d2e1a6c2738544a52b036c1c95293843e087416750cba196465a8ffc5fd1a9d45263a391489c172bbc3c248e585ee1c748ff871a879b36bc409436b819e484a16ec59b0467011c0414201820e382a061c30102f21ca4350814d0da626244c98b6915e6239448291b50e0a0b6416e823303560abc159850301de08041e680c311520daa948c8470e3a393c947c24703314a3630f862300454a2e14f800716e20c2c0238bd4a51316a464652878c2a179a942c3a110f14a0e3c48783048607ba940c08702113fee12a8ffaa4fb1e0c93e8786a4ff22ec461527d8d8a49ee12081eea4f30a4c18582c8a4ef186c30e904b1e4544fe89f8864a4eb25fc3228ca70bfa37e466b87f50cee364c42e885915b6134c1048b04987b10d47d786eb0dde38f42778c3ca4e7191467e50f582f21cbc3824d2b863243d22c6cd2b0b193ece42381051f6549c62878409098549be25c80230c2602742f1408d8e921c6a022cb051102015c046804496eb1d2c5ba526d80fe0bea743c1551d0d49ae0048084a42703f4909526981a20472933c791146549960839260a4c717d442c526181fe178a92fc0a3068d497622e8598a4b71fa45195259820e48da92bc07d001949560818052a0cf1e3428e8832913320ec41a851d0f1a419c33b41c59132071400845078a0e024a929c3a7050e0b82928c54b0b4e352a927c5450d2549361028a34a49720d4924c20d04e5491e344811b248b381c41c52438f1a322a920c5b922e948fe2db8598a4531074914523d89462d222c7c65510ea03bc2c7523b889a48e63f48d58a46f196c01952358fd230ca919c93110ea21c42e7823509fe3222918c30f05e542962a090a50632004444c522f8022127a730c6a31cc148b625f84c108d537c66f8893ca09f1d5c2a085c1214a1a4c18c8011209e127c2018c5ca457107422692298e4e3562913c54b0b4e322a912ca21050e287a911c4e1098948862d2863b0ced327617f8c9ca43f152c90ed05f10b136a65318a5d140e297c6d48a38a43729740a68a069c7338e4502521985fe0c145025217803a18da90aca630f3e2972909c04d0159345e398841d0b56345a908c7270e4a2a22699ca35144e28c46998a24a41f1a849074d4d8d423532895ca35225628c2907c7010e521c9450d4b8397062a442fa8aaa927f24fc23e4af98a9e051c57c520d8a0e13742a3520b872217a42f080cf09d618da904c18b05e5481e06b8396a40b0c44901c349026a066a685c54b0b4a33244228451089e24446854fd58b4a152c392844d083a14a47ea8c8ca403127424f84e5087d47fe0818b54a3fb091c019517f8102166a75cc54b1d7106be1af81ae9b531e7c6d4517d8e4e45f2847c72d211d444e393917e9e4b1e3c792505987964162731c2a7007912be36184ae9c771d7c7314d0d8e4a444a404c7991a19201e14f8e3a8c63201c01888088c5b18b400f8630835f0d9c0d7517d8d4245f28c0c7312301) (ReplayFast.packedGroup 6 0x1d1c4064e1fa4ca4f647fb86db27964d8c74093cb1c3d4ed60838e819d0200ca70fce1f00653fde9ff936327b2516c932945d28b20024019905b0a324f049da8ff6a8b34d8c9ec945b24ca5164213800ca8b33fe42f380ad003e00748bb92829fef3fdca2c843aa8bb17842f18ff927824ed29ffd36327b2516c93280310492090411d945715b23fdc25c800d091e1204246857b2782019402380630bc62dcc011866d0eb605a411093ff1cfd516e1c8939f28ae00cc2f08e810a324624a2cc02124f9515e12481df24f95156a059338a8a72c94a0d85e0a8a300cc2889186a80f2d84672c29919c91ace14983070d660b1a9ecd3d90db64d8c9b29406a8734ebc2a59438a89f2b445278acd1e0628729fdd44f27f628a2a27cd6b003229849d28a3914be281c8478a62a7f728d45108a1f1466289c50193fb146151361409314a8972c042d0515f94be457c50354498a92146aa23c4df080a10e2a22ca5f0fc2298aa21d2130bc93ff65208ffd141d510655e8ab9157629143588a12a87f299400c8a36a87b295c00c8a28a8773a8c53454398f222a92a1bc2931b4e0bdaa1aca610f22298aa19ca6b14ce29cc8d48a76a8630a041a68326a84b29d48ac8a72a80f21242f185e100a2506a9ecd3d926c6501c99c54238fd221eaa0dc40500194f669ec926526c6508ca1283c926ca506aa12d365284950be14982caa85b50bc006521ba4362882a15ca831586285455b8e6b15895096932942d061e50ac2479424a85750ac2bd84051ff200343ad829f285f011c8ae542d8e8e5092a15d42b0bc9496e92d8a30a4771e5491d542ba78215eaa14c44d1ab1509e023800ca84b3fe42f05423a4ca0e641e293d728355086032800ca83f0c44428541d80fe0032a0dc0311ab61782a0cc40308d5505e56894158fd22b32a09c48d09ca150aa08c169044142763a4909ca81f16ac54f540d8bce502e055800ca8130ce442446b182f21ac2a03c0ab0672501600684071091500e1498c46a803113489a53ff87b61a729fecb010b394f0602493c0a7f70a1c9fcc54b211d4fde3678ded16464e944ee9196a7eb013404253f390a20f7c34e500d958e2b448068ad2a7e3391442d53ef805a00c49f185930cd9389e21e84410012389a9f6c48d09ca11029eec01f00420e4a9cdc481080610f29b1d36324ca00cc9ee93631ab64e6a9f5ca7106be28ba9f4c7571072139421d53e78b2211aa9f2c25714e14f8e1748850a7c316f433653d59c8a4f5456353df94ba2b145238e7515854f7636293caa7b7079c09f53d987320e442f093d78c7221d29eacad10f1e2b4a9e9cac122b22b0a9e8cacb15923c9453953cf952e28fc5348a990fbe30ca9e6c87510e64df43f0937ea79709241208784a7770a1c4f4539f820e03fc2f25363a6c64e7c9dd848f005e001c82d93c10af54f269e293c7807a29929e2c03d14ba297c1028a62a783032c05653bba6c64f049dd53c38e9a1d4c9df53c1805e00c41e493bd8d764ef29dfc03d14ae297c52d927314c54ef614e8848a77700bc9b1800b000e10ec00f80ad20b54ee656893b79b9a2b329dac48f0af54ece1408c16a74328c45148a33235228929cfc00b273e1aec37393a109623f9a9d8c6a90e054ebe54c854b154d4eb654b86a915294a6694c8a12a7434e7c37386bb26c600c4017800b000e0f241e2829d1fce0c3c00f80ad0bca196c432875327420b1c9d5c03d13d54ea65b093a7860e0b1a9d2ca570a9629529d1c48f090216629d0d1f1268d4e7e9b18031005e002c21e848f273b0f245c083c4a6bb4d74549536385422cd49b1800b0eae10ec26f939ba6ca17829ccc98d13324e549c9539784e620e29cad36927114e4e5618aa115822a0c9c8c44d19514e263698e3b26f728cc0a68a18a6cf2b0c3f48ac0a6c70a8459a82a126c64de482d832f10d6028c19d800708224e2431c86630a22196c8439391091e1d6c218857b00464d9c9bd53918e464e349c752c9862e4b229c7d37715a54e368179238a7170c5c16352399c8a2b2c5678ac5154e4dbc91c5389a6c6416c19780a30676002c00385e1096210ec011848f0eb615ec9bd815700d14e1e5638acd143a293c51b80c384fe030a9c2d37d27024e0e5548645157d4e069bf820526bf4d7c550537f95721914551537d954e191455e537b8062088413c8c1900d14de63608848a6c74d849b1537795522afc9398acca6eb2a9c82ecacb159e4dbc3f4905ca6e7309c9b8c58713f611344f7536f95961134544536d833e04fa9b1c00b087e0e4421e84e509021d1c9b29362a6d72b4c5548ad123ce2afa9b4cd6115861aa45605367826621229b2c6391d954d8e84386310a354d8635d91eca6bf191455b535d8bfa2ada9adc48b09ca10e29acc4ef0f054d5e01184b91d054d5614a87850f66381c92fd15524bd4d4e08180fd06914d4612283c6a69f18646aa534d8f1e4d2e3518deca6932b342fa8aae928711342a5847d128622da9a3c01f00420e529a2c14d060a06b29a1c2a306914d0635a859d0b3614548c847ed82ee1fb4381533f89ca13ac34e533d84ca2be61dc83f092e32d947ca856f15f2159a1c2cb17070a18743088971076602a408f83eea6770e243e48866a673416c6ad85e6a66f185c7c288650f6e2ee406680d7266b416c2f38d5b0afd4cce66085670a9a))) (q (q (ReplayFast.packedGroup 6 0x36fc1f74dc98c1a3172609c5e128ba00bc6ad42efa73a21746a78d7e8387387c27582ef182610142038dc928c6070c373842f1a92449400e949500660f1c6f186370cb650229ebc87325b34b643f087df15914b6656587e9159d0cae96c8cfb27dd070e1778c131b92518c2038403080a002c70f85eb0732104439193d70c1a15c430b92af084e0cac9ea81c300663dcca27945f271d513e6a4909d10921464a4441c384920914390875d289e070c428544f8732528443a832f0c7217a2195c2ef1826101c70f93d71a924abc2bb8dc928c6002c3ac944f078e0dbc195948f02d2501618a82c88657387c9eb92af05de304c2038d491b92518ca2783c704de002c004832b2809513e3ac823b1092523c19553d785de304c6e49463080e101470f84eb082211043ab875b0e8e1c8c89285eb073235249eb944ea94b196c28d544fa7aa4da4a2f945b132e513a9ebcd491bc60dec1e394a1291e2122892c3990046028c9eb85e898270bbc70f84eb2946449460986db0dce1cf47f39487255d304e8928e1f09d6528c1778399206a10fc21d860d255e1d1c0f294870d8a304c2ec92d527993fde1de803298271e1c1248ff70a32304c006512585de449436d94909ee73dcc96a5489867217a2892ce1f09d6528c89282ef0bd610443919035087e10ec30685770c2e4abc3ad874729120a549ec8157125d52269ea831d073252941de948927995296a2f9386a91f0a54a4754a38e9a1d5c21d54a1848208ec110549f8f2229da7d5c3bd05363eaaa4ec5e9019e18da6e4c407080a1e249e58ad9067617a40838dc8a9371b3c591898b13ba26e440a8ad31a9e2b3aa04d4090bd152660f28788a92f146c019549584760cac4245493954a191455d5463820e518aa48cb1110913d6e7ad8aa0a91f0a840b4548d908e1b14a38548b80664ad425f8786a9130efc7b98598a7b30a549ec5487a79607943c28789097e20329daca4b0f22293270ec7dd219d0cae19b832b04410bbe70f84eb05de1b6c3738e1d27964ed43a98fe70c1a51649d553b580164ed49b254858bb21e0c28c880ca24b15c48925483994e295aa3ec2c7059e0a6403554599092395489b536580121304a2c4e1da6ca3872a3dc6130045519e083866317d600cc1248720a86b501ca1a88589c3b387ca338e1ca8e7295400c8a26a8d30c2c8f150d3a1a62a5aa03cd0327df28d46848a32a7c71f6c39053a18b4e3302869d1591529424606c80db0599387617786e71c3e13ac2f590910c1a10d42bb85710c2e434c39e93a107824ea470e846d0b324f0a9d0c4350dce4f8c3a9873d007a29845328a5b14be298c52993a11a114f8e3599472a75300bca344309861250ba9d0cdaf1b094b669d08a34a1a71d34177509185de1b9c36d8e1f09d63f9a1efc3df0d3538768488e1d25b1403614993a89d0304fc0064e1d85324242249ca9b069e29a2177ce1f05de387408385d928ae124c6e48ad889270bbc70f8e1d0bb2515c0838e81255e078c30b85770c1a176c80684eb0876124c3ab866d07920f140068e130a32271c3c380532222083417482f1280e071c9e44e8189d631748c4800b1d01387680682ef1c3e13ac81a946f091e12349f7860d0c3215dc30b92af084e1d5c70e875b0e8e434c017802d020603fc7fb8f3f001a014c14c93c8a1a74abc1e482491e7e51f270ece1d0eb61d1c9f182491fee0f140f184bf138e0c3c86985e924260bda9f1c9bf1e7e00cc9e59457001a4f8ca3d4e1d9f6e52020f1c1e300661b1470e547da8fa0f22a40c10301fe003414f8052a8ff3454006547da796515c006808928f7211c2ee8052a8ef0d541a78a22a8e3014c006546b8d4245ea9f7c39128d631729ceca5d11c629c2806c2ef1c3e403408385d90cc6515c019500d9c3e13ac81a900d091e1662806c4eb088215c42cc42ef9c3e4034306857128e2041c9ce9471020e387c80692af0c2e15c42bb860d09d640d42f5839908221c8c3318beb0b3a00cc12482ef27de0f04a3b84270eb61d1ca369139062a51e65b082c8a8ef40d48bb843b0e422124004800b0eba0a9418c815d16c20b3a177d4710cc6041c70f84eb206a40342b8859d006609243069413255e1d5c014917710920bbc1e052fd84924bf2a38ce1f201a4abc30b85710aee183427585eb073210443919471084e1d6c3a3946d28e60c545b08bf728eb0b3c0ab800ca8e72f941e054719c3e51be2758ff928d610eaa36c03d14c22974532879528bd51ae0049458a8d300c41e4546780121014a2c545ba7aa516aa2cd4590bd1518e01780ff1ab617a2806ce1f09d60e449cd8c5d23121104004848f28b2403430885e9020e518c9cec66d00624e72a31c59d10920bbc63e4d29a09634a2806ce1f09d61104208900d0c7217ac1cc87230eae1d1ca318ad3185e2b32a32c2871bd94f4650b93d1158140362088e1f09d60e449cd93ed0882123c2f587230b3240343ab87470c62518c28d936b006603e434d500d9c3e13ac220939b082246242f587230492091439093690eae1d6ca318ac715a22b4c8068a1d13123c945b48a790772513aa31d3d50732517aa30c69b07be2142a2fd36910b2276c4c686cf27a5516e4c58bb110b24032a2cc0cf01fe02b29ecd1550599387e9b28e1ea6c72c940064e1fa6c64f6470f93ff964a464c0064ff78eae) (ReplayFast.packedGroup 6 0x529401981e706820d2c1b6827b25b24f44125816f03221c0caaf899717624fc2ab7ce3b111e326aab6caa314d62a9491a8a40aad72a545348a97246a28faab4c0a90cba1792ab3c4812acb0a54a9f5563852a2122a80cbbf06165404a5954d98fba4bc29edd3db006551d6843800ca7bb1e0ca71880ca24b0a5426f839122aa1b9c1a08cf327b202ac56a81e128351206aab8481224a2192837d4a727a51206aab81c327ba536424087470e861d247fc843b003e00842759475268e3cfc425906f07d60fb413a802d023d41beab1803d2a1629745038a65242a28845288a3906be0e8483755639ff2007c2758d3903860bd49099286aac300f4a84950b14ba281c5108a510fbe4c6aa3ac7471ff210ec00f84eb1a721d2479f857510964de45ea538d9cd62b0a670d50101091206a6c93dd2aae12043ab94a31ff2007c01084eb1e7e16cc2f085e71f623994336800719c200c43fd8f9c9caf00c472b5225a9fa52d472f87e926fd1206a6c93dd2aae12047fc843b003e00842759224a7034e3c91c93812719489679f85b30bc2179c7d88e591cca19b400394d719c13e760f787869e7f52dc2bd4481a9b2555c3ad93c91e7e4f74218875b2aae0c545b08bf7090215dca3a92ae89034f74247857b0902551a79fc75b29b2555c9e494d92aae48942f5875b091e2f94aaf84110e46397c79f8f9caabf2b345698a79149e55763f08c329f3b397c9bf937d1f3a556e1028a5ca44b53642478be509024b64a7e8e5f1e7f18e49d14481a7ba10c4247857b00ce008c032848129b2555c9128f3f1caa530279fc00d1cb23cfaa6cd3dd2aae37242de889729b21d1ca735559803228baa9cc19705e553669ee85bd112e555c6e494d90eae539aa6cd3dd0b7a225caab8dc929b2539e7fc94b6a9b34f74aab875b29b2539c1a98da8a9cf12349ee85bd112e555c6e494e701a21a72a73d55727ba12346e485bd1cfd53669ee85bd112e0194aab8dc92a7a551a9eed557087a1d5c3ad874727ba4f249ee9557087a1d1c3ad8757091e53645c08da9aaa655346d454d9aaae10f4247843f003e4fb462e8e7ea7bb555c21e87470eae123c21f801f27360e4462e93dd0bc2179ca6c8ce11cc9533652383a727a54f76aab843d0e8e1d6c3ab848f087e008400f839127da31740e194e727ba5334a9c813302cd539e2478bdea99b31741c8843f0042007c9ee827b2a72059c097812d000e1e24a7394cd0c62196c1258032aaaf1d4c3a686db265e553aaaaccfb1a11554e5328acd15a6293caa8c7e115d1553e4f5954d8032279aaa5c5bd275555265018cd5143d551ea5b93391ab600bc9e05545803227aaaa1ca7514962b244e28a1899eb538c86b8cf4aa834b64a7e553f8db62122a9ece55001954ee5668ad3143a2b445548a9b27f2293aa9ccd39296e0b326d4cda9144154de5608a1714e6278c5185535826221221a8c14d06a2278aa35c88f0d9d3e767ce8a1b14ee29346bd8fe911c53e76a358a1514e23e74523553385260c2ca17884902662f52a98ce55284154be2a585a51aa154b64dc8814a81f34e44244ee59dca29f4a078a8caa57539454a54eba9d62aa2a94cad30bfa2af2a72d4e51599549e2fe8a009a73179c7d88d38aa4b2e446604d7b82f235eaa91c85d28ee28846908a509a332b345548ad3157e346454554f1a8ee53c4510552190ba21646bf879114c6238c53b551f8cb21782a8ecea31ed221c2a8dcd111445517e55c8a5b28be29baa8cca53073e299a86ccad1154a2aec86c8a96aa2f21d4a8ad44f0fd25412a89c59b2a231454236550f8f222052a86c0550599542e531801914695426530801914650136026800ca4cf499c51a550794ca296c2fe8a54aa0b297c1cf8a72aa030414a80550387422942a80c0fd0bc953fea6e8870a9fb52f46889483a906296aa7dc0c91a71435e25f90d69d03098411041e983d23a0286ac4bf21a953e63228a569ed33da453b54f7819a34e2a7ac4bf0cb61782740c78523fa3a02a79d08f13c90ca61948327045a076aa78c35f14a13e964448fa49157033445554ef889a43d2a76ca57148229ac1cd8ffca5132a545468a91251229ea884c0d7221153ae54f85fd151953a6a718032a7cb4f9450a4e8580663a1400654e78cba5332a72c5fd157152be54994af1535538e3c182430f11538652e94df95d2291aa6ed4db0fc2293472d8a62a9b7297c72d8a48a9b3317421f8391003e00842f38fb124263994003859d1cb219b4a6bc787006207ba912c5e1097e15eca2e922529ab00b440654d394c6340c51a54d1814e0032a67c79f23b153362f2869501ea02b2a65c18b27ea0beaa64ca47040a2932a63c20514ed53162a58deca95f2a641028a949827304c99c94af0af548de32e9236a98729441d08a38a983509c2ce54bf8d8a07a43c254bd94d6329c53754bb804652e6031800c95fb1674424807f15f952de2f094af0bcd48962f18ad500923cfc0064d6b9ad64892a5acaa51576513c5f854b385e600340c88032a9630e9c51f54af82024f02a56ca65074e293a730d4a9074e3982a55ca65159a2b4452787e915d139867308a5ca95352a45234e619cc22982a54ca4b1d163972a53ca5d073e29c2a4acff9087613ac2f0548994ca0e7c53c545f8fd23442a27ca61073e29d2a04c14d146d449630b8c5c9c3f)) (q (ReplayFast.packedGroup 6 0x46ec20390d72b494706203840300161044391842f084e3524adc4425a382002c0b4875d084a3a028ded1bd03d210142f38fb12376101c86b81c32b7e00c43368407080600246a4884906665702ae2ca450bfa28faad0cad115162a6c56395a1157d570e65f8ac2ab8336fc04183ed10961672adfc63900661464ade53818e924e02adec4071a9256ee203840300164274ab355b9a13a4e02adbc29506da0c5491d51bd83d210147d8865b0066101c86b86590bce028c8dd91bd2b4956d64c689990d9e4e4aad2c4070c7256929c4d3891cba28caad2cd492b25563e3a49566a9d307743ae88490666523c1109231847a08e439051bda37a48c29c4ce5d1e56286291dc341046e0faa918c40723824f5431c8723109209f420889f913fa1a8c6f68cbf275d4706373842d1d034b0c7408022a37b00242de91c10af546ee43281c303d200240058405080e435cad291bb237a1d0c31c9516a37b1d0c3ac87570e9a46f4220801f1a7248c4425802102ce360491d536d94c255bc52e523b803e4d1c74483eca4632e045ef94ab007a29845298a5f14b62974a748a54a37b3cfc42585e7115639928ddc8652b4a1d0c3ac874d0c7207a420384050386104418e85e721ae4db48dd8d4910920a54199884b1b7e0fb4918956aa3771d343ab936d088200840f484051f62179c051840721ae569420181c3082246f48dd859d1a922c02918c72327a64da443a9387276e4e24abd8b230bfa27746a792b6a3771d0c3ac874d00161c8c336803103e2558c8dd51bdab4a1d0c3ab874d03d2101420390d726da3ec43ac800b088200840b384030012070c2088723183248c48de859ca4630c7431c866d0062066c91d9387053648c291dcee526d24e644ed887126ce48ec9c48991112643643f491ff15714db60f484051f62179c051840721ae5694208842b1a92008cada85b30cda4db4137958eab6b07a420285e70146101c6a490d7001210442bd91c12b1f1d0c3a686390e46558ca0ad3d310e24adcac79414ab4b07a420284070cba196c01994e32b4a101432e87570e9a56d4713ce270bcd56d63a695b38b7a304aad8c9f32b5f169c4f755ad8a9627ca91dd23b152d56ae5418a931542500456055a583d2197432d8033080a179c05181c3080e538c31c95a50d1256ac08e51bb872e0d0418e936904fa0a6c9c393d3271255acab691bb131156ae1348cdd1071569620285e70e86197431c84071092352419995a52b5321d49db88710fd24adaa35c6a328d6326aad3c1412019569632d95a387de09a40195517aa2e21c2ad0c6a30fbe4602acfc3a1143d5676513814d1419566e11c8220ab3345541a05597a91e0d02acac36f1d01564e43a92b7197e4a72740c1dd1d0156465388c29148d48ee54d8a8d14f648ec54a558fa4b61fa4566835f14e55056ab79414ab13152c64654e98f2a444a9f0ca2f146e55bc519536d8a16146441c52b794ea30a452550d79f62435ca7452b1801a0dbc6e548618b7a2f320f4c48110c207a495b93e1164a17842f1945325622cec6ad833526f2086c018936d292a56241c8536d8db61d4c9b653e190ca4f82ac6ca35149a4a7453b82ff07a1562e5508ac524e62adaa80cac92a022a92ac4c48f225a15ea9f0c481256e07a479085e7066656249bc863927c2559aac3c63927d31cf4ab353e183d2070c2408861256e0d2cac48f210bce0cd419980a31f62461c31c831d08221c8c3a687570eb21d0ca51843d00420e5c0b693e10062146433193e907c64db409c82f3270e4e644ed885b10e24d9c3ca89fca6db35249b653e180d215ec6aa93e0a56f07a424081c32b0e514c95882a1256d5626790940cab0f3c84a0682a1068255f609e8848aaf7373455d41e9890255f4abd8b250bc2178c37f8b3b0152086c25f800d0d8a07a2abdc1c3090255eca0681c3090255ec69d9585961e2122ac1cb0f183d55f624081c31b9655f49b15581867a1e22abec1c30902372cabe940caaff1e2419e8848aafb177c5878342aaf7421c2ef8dd49a77211c2ef8d3a9b970a846e54dd585423752abcca170fd22862958c5e10bc6137c958557794960e8453a557381520d22ab8c5150a321c829edc2a10d824f6c0c98032aacb09fc8475501959e49cc55d5409a81228729fecfff160d4a7694e8a4ca76f29cc1d08a48a73754a454c512586be37ba6eac1ed0691218624081c3052a218489284eb0aee4abc8aa8dd527b144964308481052a5594892848f0aea212c7fc82cb1092461c099800ca24b120443082950af601949cd88610af601942409565052a070c8928ff90876525494393fd276e00329fec66308da54049fe53b78822120443091cd2aca070c2bd9125292a18e47fc908700ca0a543918ce1177e558c09e8133068230641a593d313fa55bc9db53d3948e29c41d093d2aacf4b64438512580ca019c892539ba6f20032892c2950862455401192b7001921864308c5d0ea231b2430c481038644948c391cd08221c8cab3843f087a4fb49cd801f00421d5c3ad87472ae20034843957706960db49b493d52ae61b3c591898b13ba26e44308a1d159a2b4c5688a790fba368aabbc295068204bc8ca486199362184abac9f70bfa2a5aab9d36927aa2b045638ac5142a29c4561935d0fba095ca2d952caae3461c8e682952ad2003484393690c62) (ReplayFast.packedGroup 6 0x13ac5e284810dce36c4aab8405080610a4981949d0ea6002c00486db0bd6070c39185e9019e484c05680230c6e00bc01680f527ba066c0fa94a5252e212c1f6821707e1529613c8221071e2dc4a55952125b2276c4cc94331a22457aa4ed23f2939527e8259194812b184c346809500454ec65078aa3154a29040bc93b09d032a442948a7a9b631d3437386db09022f140f484eb03861d4c3a88fe7288e00242018d490bd2033c0548023293251b46d88611189e2124a25827d13f627fc4f98e8127f31914ac94e819522284c55d93f9148936c60678631004617ac3918637247e36c49618e810066146c28e868f07de27fc1268a01293e4b6440d549f93722ec468489fca8db455414a91949b6318c4005819d0bd6529428d803303ba092c1268217068209f4a9d832b28da276c4f08999112a50cc90c835f2b1a0f4496c949f1b6152962f5851d13fe2804a3689db13ba266468d943325b221cc409949f87421e44525546d90ba21649f7941306be527aa0aca0d02f228faa09ca331a4229d29e3d3b10e0e113454352258a72529270fc15d059512065e281e909d6489481a92d50c1a387c30b86190bd6104439193c7090200242028407084e17a4056802f27ba4da49c7923922f6573a9e3cbc503d213ac912903525aa183470f861703864f1c9c2d3852acd4f1e95793c703ca2bfa912c1e9255e2f140e1842f0902304c055800d054254fa70fcbc503d213ac3a6903525aa528c00487570eb245dc7fc860d0c2e4abc2bb86190bd6070c20887230bd2572c70f9213015a00bc0169413101e00a49128bbf28da5454a7e4e1f863a352470f94152b9b4f6414a820f2b3150569e9956d270e4e64a0a89db0c8a353c55d4e1f84de4b0c70f55cb8e9a1d5c7fc8bc50bd207a4275903525aa45dca51860d255e070c56c8aff29c652643ed87fb104e084401980f52b9156f650b93b7225156e63508c20a78f4abc9e388470d8a502c7e453c7a93217749e353e98f2a29c2609c5e918263f24151941aa7c309bc9618220a6f71cf43a38440a6071d343ab84409ee708443c44bc583d2176431c84eb1ee62f14331937b27c21d443a3918926054f869bd8bc50cc63dcc0f485d90c7213ac22086db0e7a4f749f4537b83d2176c0e192af26f6109c9f0537b83d215c45e2866509d6573481a843b22ee1674004937b10914e3650a8a83271a2adaac3d2c306894dee42882e501054db6660854b0ecd436686c8ac2a1ab283454b8a9314d24c6c513458d99d611342c64dc994a6296c52a8cff14bd2f167b981e90bb618e427585eb038610443918dc9162e184430b95bd1cae002c20390d508821d6c3a39485178a07d462782792ac2412c4248221052605044fd957b23834da483793cf2a5e55b25e2d3690c721c8c7e48bc50536378c4ad89fb27a64f3cab6854b1b9a43669bd8d50a1ab07a46e48f730e7a18e43088b172b7a101c72b94852acd37267b981e90c7213ac0e1936d1b92395c86a843f2312110431b800b0eb61d1c00e8e59290a07c489090d8a1ab372472b81e909d64db481a8f730aee4abcade800b080e561c3a490d51cca42748e095332b7143566e481e9255e56f420381c315b22bfc86a87db03ca084410695caab0f37240f492af1ee618e472c95872acd573eac58ac0ab7b07a42ed81c327c1561e0f485d915b21e1c0f284809b934db47b981e90bb218e42758dc90c1a101c91b844129c6561a9b6cf7303d2176431c84eb03861b6c39e87530ea24db472c8e570f06573421c95bd21b157360f485db038610bc95793e189024f1e6098b0f1f914db639e86db1ee607a42ec86390cb64c0e9ee95669ee707a42ed85d909d617ac0e184110e461d343ab87590e86528c81a91770882002400585710c3215dc9578617260619947b98e991092538c9b693c72a66020a9e3c2a505ca21429b6c31d1a92077414a948f270e0d14740834b27a62174ab793e113b628645258301029a44f2981c1e90e9a13ac3ab84410c1a185c95786190ae2528c005875922ee1d0c2ed8639038610443918e572b9a4c0c0fa936d17be545a9b6d51702d200f41378221278e0d2c9b653038c7235247e48295282a4b0c98155cd83d21d3427587570882183495791772946070c56c8aff21aa1f6c41381e50422572e33680fb2b930fbca7e55c794a6282c5428a3d1af6299aadfc243047e1c82acdc23f2b3556ee1bd8b36ab6b3d2c4ed4c13854207841a441e983d200242028407222e304c2f055a18eba56e45df909ca37b296c8c28a54a37716f434b511790d6179c7d888490666445a609d1bd237607a4202840721ae070c60955878e8e559a9e1c06b17a9389e9ea95a115a5304e60993c3080a561c71387472b1d389e0168e26ab674da4ada558f8c72559a9e2c315058d304e2028009085e109c609842f2b654f0e31c92371cca56fcae0958f21b31c8c9e1936b00160024add90d90e8e066c8d993c4a1b310449b593d508823b94adc801f00420a4c0b391950696216c4ed898d12aa436465f8e5d15895706331866500654f0e00587530e7a066cadd91b3278556fe91b8405001210bc2138c12ab7300f4a1e95092a164e068f38a5a9ccb14644054c1388221c8c2f38fb1296e304c7329117269e212c00e88ab2702392cab055a58cba00caa19d43314e946f68de81e9080a))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc350814d06023c0c7558996aceb09041a15673850222c2704c36f258651ec7045671896259c4278524784d21ff4923500d860e0a4c01082c9201a01ac023815722b959c640f851aacdf07741a0566d8c2e31fc8d3886517fa355c0669334acd7152c51f5669a5860ed41f74eab931623f4755896aaccf001c03556659996598e1518848acc3588c542565f94b60a04516565d94fa1914540565b9b9a2a92b11cdcd150d096e14e825aabf74b0c95949718a7e588a255d5fb095508c620e86a10c92192c2d596350bfa444c11887ab13b626344aa897084631a841fb8cdb113a22a43fa9647132e46d41188872ac8f10744c58b9112e158ae3da9646aa77192432590032c562274a9d8872acb30dd40ae8295058d0d5e3d5835710b5472e0a091caa5e7002c36192f2acaf107453456558d8613044e5565394be238c5395651a8f61bfab27c0d30d31421e25c9086ac9b036401155cf87320d2292ac2a32b9e4954019564b8d861304acd90850849592605185e8a4bf0a5492f8022ac3b14fcb0e564786ea09b40f2815d044113de8978677160a13dcb1bc94d2c6d05163ca86a11e06265c4c58bb1219238ecb0c8d4f082e181c0a256459f9257c2b21c0ab0546573c5dd83490cca59060f580329d231b141508e90ac7f421c6e584b9258558f615195ceac77276c06090dd87464372b1cc8ff018158ce2ab87ab2c6558de56d852d021a19eab1ac7a92c3258ce44791b8ac43155c4479620ac634abc37f55d58d861304aea562f852a455495940bd8bd62c5c2b486790cee07dc05e562d8cf219dc07388a9129614b420f84d50d9d3b5e6078ed710e958ae8018ed6ac53252c296562786b23b5ab12c2370f0d588e3d981c32c3958863d5836110b552ce183829308ba116497c88072965274636189d082ef05dc3fa91b4ac3f136c367561d8f6612e4b0dc60f09e1563658b86fea33f12e42784cdb86ce467a2ddc5bb2b1907d6391841119b607d28e7c20f239d43761b190dcac33107c3d486cea363262c5d891b0ac2f03d4b0ac0c9023913663f984d8ac2705348c655d1934a2ec46a795d11691584603f84590019583e97c82f4a5b7008496d560d94be1fa4530560b80ca15fab04d60902c62c5c76e560984361edc35b815b209612e49414c71959e2aec6388812aa37546c510560794c62ba452656058cba178ab01c6b70982576c8c996018bd2033c82a431f9762269418f8deea5e30d3c978542d85261bc416586b90d7650b26a1c6e51a8557fe3f08a4889f313e428089bb133232a2243c5a1090e166aaebc0672bad437e48b832510e6074c86f476d86aa0a04192431f86ae0d6418f876d1dad57f61498d350d721aec36e942d265957ee4a288ceabf31b8c0fa55f7a5864c1280fc529203d57d643a8871253a1f849db55f39a363612597c6a90fba3424438921d13b627742a785511332346c65084f910e60ebc597530585364c12af8d2af0bc557beaf38a8aabdb113464687050a965052af5c4c5230d57a6207800cabcf29ec2fe8a80abcb09fc51294ef1405578e01995e1867212ec2f455df86f62c5aaeec1791e0609fc5989082a92721d49bf915929252ce6150834904962ce28c7c2a3231d576e260840f0f06145c9ee55d9a10e07b409f84bf0f0a091c40655d7a55e15fa9e8c29501564f4459255d588b2103aae9c5e30bc2028c25a8022aba317ac25185e0ab9f02ac5928fc9068617a4957947b01b6572e270863688af115c00644958d32125434b448f9392123c0b255c9a24218da842c7fd210951ee307947aab4345d42d0559b897e1fec3c1558d8c1a15e2aabc36510b954ee3fa88a8a9d318549ec549da5f644eaa4dcfc9255d097645488f304b9516e3f48d2ca88312ec01952178042485aa15ca1315763c0c52253d18bd213848aa936d99e60d1c8e0c24103e12f160608ad08dcf086c1cb448f84360d120f4c31517a9070e0fa874703d213ac9bd86190e7a3fe45e285e9091e484c21d8009015a03d4016802f22ee002c81a92d50c1a4abc0e186e715b22bfc3ed8211041a5722373c7430e921d1c39e880b2b41123e0fa81e909d64dec39e874722ee21247fc8bc50bd210ec005860d0c2e4abc2bb90350e921d0c2f581c308221c8cabf8d4929d25734a478333067a4f5484e82210fb60934240885915a22b1c351949a8903276c4ee898d1a364e24a154425806602a42f44391a6be56420fac425189e2f1424081e909d61b9c220843f27461d6c98183910bd2184430e8b17001600248c485eb03861044391848f242602b4017802d27ba09e40fa956120962efc110814120de4da4369898916d24704a20448f978a12040f484eb0dce11049d19303084a18446278391162e46242f58411293235249b4884904fa256c9e7936d2ad91096212848103d213ac3738441087e002424793ed07222f1490585e90c2636c605680f50d35109624081e909d61b9c220875b260610fc9f69189072240d45e285eb03861044391920b0bd2184c0548023293218c428d803303ba36c4adb84249b6318c49ea936928b64b649e8899713721c0c0b7824b049a526c40a8ac48dcf07a4a4e8611090236c4aab8bc50c3a10142f484eb2606313c3a98009015a00b413c800b005e2c5c37386db27ba07d4110904b275554563228a8ca94b566c0cd549d83d2) (q (ReplayFast.packedGroup 6 0x2b1c2a585a7089a505c20e8d590e021e5c3cc89970c172e443058cc0a2e745cc810ca672042294a8b9d17320dd46eea538872a2e741444fe917314d6295c1ed8d10a2e7107471d898916d24e42828ca6914aa5c6c6885021ae3a3442806ca611432292cb708a749d9310749ca4c838b6e27ca1d8c00901050aae3ac874d0eae1c8cad382ab0b0a0ec45518a7d15522a945468aa107b61e5420e8e3b2b6626244d38b6916924ec465084a3061e05bc1b582f887634da41d88a5f15822b2454a8a85159a531420e87950a96169c1878ded10fe09f4140805505ea0bcc5188c8303d116163068b9b0b7a46ecb6d857a87634da42c2830f076229945688a9b1516505c675854b0b4e11344cb8e610d9a01c45df8a3687630c3c9b48ec914162a1c53d8a531506152c806827d05020bd41798a251b4e46bc1bf83b0a01b1e5418788b11f3626244cb918d185632840a08a2502de50da764c30f26d211348068c21132e26744c588f12042152c2d3896b1d92162a810c30f152e2a4c8c6814123c65672806c44d26d25c6c9b3854b0b4e10747308071177e0bd49ca827d20413986828858b02de257c179827d12d516169b49173201a4364a568c21132e266c4c58e61247a152c20e8585115d48f6a588a5485571c8c3ab874d0eb2569c91e946f05561f6cb46460b8c1615aaa37d36928de2a8c53e8aa9154a2a3455083db0f2a1074367898916d24be49d855a78b6e2f74a3cc59922ea0daaa37c3990b064be48b994c4a47b1d343ab860d17365b5407f946ea2e74da48068872a1b3282c5438a7b14a628f42a591731e051616523828714b90b8652a8a3f282a0a1c1708585115d4036b8d971d2c1a1fa42a5844d14325c5452542ab8e9a1d5c39193a90a720d4c155900d14fa2aa45528a8d15421e5420e95b3134e2a8c552879507b648a4221923d0a3540362db8bdd0b32143c1b543db8fd22a92155d7190e9a4ea41a9830f26d21d5c39182ab14be2b045648a95150a2b343ca854b0b4e10746f6887f04fa0a0402a947914610aaeb8c874d27520d4c9b487570e460aac5328ad115362a2c563941719d6152c4cb86cd131628dcad38b6485575c641cc887327520d4c29c874d26d21d643ab87232e36152c9b3971d0b4e107486c85eb0d32046c1ed83e1004620e4806878d272a37b443f8b2313ba496c155885aa1b310749528d512b4e4362b8ec7e9150d5c6e3f48a96ae33183c25885e0ae2f29945458a1d14f25b8c52754c5a6d2297c56494c515991f2e3e5861b10c9182e062860aa98b2b0454a8aa3150a29243ca841d050e5312b8ac2871f2643d21b5c5e106d617a2b89c89510895c464cc8706a12701cc02c9092a43f17f490f48a7850e0d3c8cb839b114d5c3e52f8a6314c21f745318a07198e2942b63ca1714321aa45068a0f2d8e280ab86c51309895c2e565970994ee29346bd8a1aae0f152c550570595422a9c8b08aa30fba2a9ab81c02f001212ec05685e8abab121caea807d00652dbe5b78098abab5754006561f89ae587ab80ca2f0d4228c2b7fcd7f2a855bf628b85132bd15beea3d85e2adf351ec93785e0adef464c90b9600841f083c57f56018982464cb0092f2adeb057c79856f39a122b22b78c8470dba0b1aaf7d39b2bde53aca9591a92ae9399e3548e66addf186495790551e62083c3c256ed897e272ab75c4bf1ab92cce2278b32add34e7490ac85910ba48543cf834f14ed5b9e5658ac12a561e7c42c56d3a75e5b3c526535989724d62a2ed45d2da55b9627785e0adc71134b70cd7b166243d2b6fd63d0019566e35b959aadbb178c34c80f500655b6e07a93c0adb303341c956d789c217a2b6ac5e30afe03fc9e056d38bc64f042bf546fa8de5172b68ce072b353c6e35085fd10ba276c4c6961913aa244c4aa85ab083a2d9488985670ade1eac421854f064e0c9405b81251e3525ce1a78bb1122a465c192878d12e55b3e143896aad975b2c541549b8bb6526ab66d21727a155d6aba8ad0ad972b04549958915415b2653d8a7d144a5b1e2a59672ad8b297c52b8a53274a3232b61ca95151a56e453d56c1850e0c9ab5fc2ef2a0e4d74aba8795232e29a48ff8a6ead7b28545388d7b148d5aee748800cad7351dc42d56b783ca5aba86bc6c30982435ab5acb6d13cd5ace4248d478156351c8c756b18d8a1e1409d8848ad5f1e144238348abaf0074aeb56ad94de238c52d56ab83ca5a7457f800cad53185c434886506f2412c27684e308a752dc2bf4005800a114ab53caef0c3a5a9658a8868ad470a7c03f84870bb6014ab50cf8d26715a7e32289f6ad3b07948c7569b962e09ac1f556998436085c0e34dbb8d421f845b1898913162da44dc87011b76204a86fc39f069a0a0486f4e0f8146383c92f54f986260e0c30b8b170c3a51f60ae947ca8bf53e4a2f5277a4ee44fab4bc00d2d2b02acb218bbb2d270edcb48c3b500655a3e14982f32d1b0e64439568b840a2af2b44c80704b60032a65c3b92995182e00d89750c155a1e0f6813ead0b1b1409f568395a629e44968a64ad03034406982c89b83370489c567f93d627b449689feacfb27ac4f688e3140159ee307853b0d2559e654c820515354cc655382051551024e41c80930f0d3c6e44e8f1b266221f2843c7b3210d572e2f480d92b9559de1508346ac9f20acb278bfc9d57) (ReplayFast.packedGroup 6 0x265c5e3831f10e52e4e3ae94cd15e317045f2493d8a5e0444391893d0eb60814b3c8a89083a48e249ec111272a14bc9b486d30eba2bc449d893c95e3044439191ca8a5f14bc4fc458f8fc246ea297cb930eb61a84369867102221c8c9ca8205154e2a649d78a8926de485420e85a719ae2934b69828712be265c6f689432b72163c3d4852f0fea2bc290ac11128f22e4c18b875b0d421b4c3918aa715324ebc544936f0b4e235c73082930026395442486c327ea520493080550bd632e45fc9214a7eb0c5c1e2818b16e25a649fa96fa9cc32efc0388e60a8f304445c9875b0da61c8c1029478a8cb1074a3254798d422a9c54c93af1512169c2b293f78972183c2f04ec1932a33521e6c3cd10b1346650692f114d12e4e36981110eba24ec9ca86a11dd224f61028d76927717045ef4643957e2aa42d2854b0d422b4c545841d089a14a47ea8d191726190c323893d1276262c5b48b650d9e56e41038ec08da71b4c5004feb94362934b698fea9aef286c52696d314ee24246bd46d382221c8c929875b272a35dc3695395aab6298a929cee524a62a0c5628a93156e4d749af8cff1541494e9989679040a54a4544937d13091b4e90d91cb0da5486e5628ac3156e479c55051cb840a40345674d779dd21b4c5c5d35f20611b4e1028145a6fa396c526411193f628043ab8111028a16162d9946e828b27ac0a281110b0a1d643a6803d1dd20b864f989f7186e27a2088c74d13f21d5c0a281112b4e1d343ac87230d420b843698b8b14ae281c52a93a514a62944510921b0b4e1074b10830506be354466b913d0c0a58ea5c5c6a10eb21d5c5c58a0b14ce5b2451288fb13c52e2e3ac8d7728ee1a845c59003941e29ac51483050502333a6bbca0d144e29a44f18305073e58e2369c9eb0e9a1d640a281110eae569c77482e10d421c8c3698a7b14fa571c51e854b2d9e2422369c6a10da6283c5468a6b1482107414396e11af64fdc22389090f52262c5d890c916ca0d8c57b46d38da62792601c8f1116d1b4e22686a113da5b844f442e185c227aa2b2c31516c2235a170c6a10eae569c4b887590e9a1c8c1708c03141629ecb648a251312275447d828106aa053468182b50aca1b4a601c9f317171a843ac872313e2152c4f389e505020534458898916c90b8618a8b611dd227bc17089f31243169c4f842e193e61a8422689210bde152c51f923d21ea267c4cd891105c2396a490c6a111ae2834b8a8a3e91af10742ab827d116226244a88b65239615aa2abc41d05920b1c02a814118050d5e096800c822335dc3ac875717160d5c01e87571aee2e2c1ab86a10eb21c8c08888d71242155c0c149218b862f9246bca672cba3a8a2abc557069e0e7c5f88f1b1519155e5348a6b0bfa1e5a088c7571aee2e2c1ab83cb23fe04421abca5714aa294c52d95070f2d04463ab81112cba396c51e41118d421d64088818394262a7c5488a45089a152cb8a41118eae3b9435087590e4604444ed89df131a309c4cc8983124237dc46b8a0f151a29040bb8557074e060c1ac8f1a82231d5c77286a10eb21c8c088895f132e0d5ca7588d78c8a57b21abd00306ae21643d488d682231d5c77286a10eb21c8c4c58921022253ac61b95c48223400c1ab811111ad17be2f78a0ea04305e492948d79bee235c5028c37141d235e35081772042112c5834111a00626744c18df71112235c088953b0cf147fe3ab85c317012e2e3a681450eb21d5c9ca946f10964eac72a8ee923fe45d42f485e1019e485c703839302ce2e2c941546fa8f2166a774c30b1dd14e563a681450eb21d5c39183cb272a00f45038a5514b6541c510921b14a60396b1986a12c6a16ac118964716ca303c4be8997131a19e40bb88751b2603947d35395862a395477491ff22ea17a42f080cf242e381c0b392f325060034024932ca3ff395490585a1289627441b585e3284e12e490b863701b6392a810c7010fe62c1a774ce55052654cc424915d0d86509a0a2c9fb028a280271dcc21055757444cb414593fa1c8c3ab82ab0e9a1d640a28e3b26d23ba48109173acba588a810c7e90e461d5c3a687590556051471d93691dd24084a4146b38d6618542f28ce1015a03fc5df50218fd200f4ae8900d132e56e49d8500d8fd20a4cae88997194245640b7839908353ba62d992d508863ba4530803d17ca2f7c8068a869dd31e543f48ca91ab2265c2088bb1136617ac42c4e3b95862974a66803d17ca16cc9af8dcc828b0aac3a687570e4605145608ab915922a545428acd0f2a10748ff8d7f911e39720a2c2ab028a35fc568948922b135fe3a6875720a21c8c3cc90211c7629846bf8abb289e3c6a3cccac3294e45620a2ca010e9a0aac3ac872322e605145618a5d156e4d9ca66803d061e1e648dc879b23721e74a9d8dcc8f33276c4cc879919410516391874d0eb20aac3ab917307964e545058a871502294c3ca91b9028a00f44ed8a3d1dd226348f1814123194e56391874d0eb20aac8b989fd1c7710743ca8e3b164627748dc89f6a2e7295454b8a93141a5c6c01e83152ba2265c7818ca1147e1e660b7968e8f2f19144c242ab855618342de86930af220ac0e142ab85561d343ab87230f2e297c5608ac9152a2a145668a73083a0d3cab747978e9a0aac3ab87230b8a569c338936920a245cc5548ad11516))) (q (q (ReplayFast.packedGroup 6 0x4a0c02795a083c704ec09896b1026e1e2428981c7047a20320c5c38f0eb617ac02281110e46171418881e30dba19c4a3d95a70c26106c4e388490d3e1b14006806f12ce12fc2ee877b0f02014c03d80330316097c1258399137e33865698ac715362a2c55487e10c1526fe9ca952313b626343ba8281116a2f649d7496786d617a417a82f7014e062c1e246dda42e0e4c32192f32d123f44362800d25f645d48c8851724f9078e1c783110eb6011408887230dba51ecad3861304d62144345868d002601bc99e83f107e6106c1cc83bb043e5a64237803303c605bc17682f1137e003442480530fb61a7c0458703132e262c48a8a01272a4ecc3bacd33145d1b76188875b02221c8c90b83930c864bccb4483bb077200cc25f836b24fa145c2d0464389de1f621c9d253158e190c54d438f871e0e4a242c26104950e4e08880451b510e3e1c9884b02221d742f580450e460af496b830f28f6184c1c789ff00de121434f88470d861b140b4800d2d4651cc36e84bf0eea1e0423982210932093428e943f272a548ca1e89db13ba152c45a8d1b05023e2440d46dd82d20e3c1b585e9014e585434d851d0a6a00cc36e878d12ce1f841e64967958e50246dd46dda94a515c17d448590920a7414f800d13a213042428db10bd10e4e088875d057a170442842bd808a04449e44045808a0e4cafc8d1f2bae1d4408885850dba0af418a9540857b04441c980452bf2575c3a885850dba347c96c866912ce582c2bf85e32daa36fc00686b910920af41f694fc92cf01141c995f9255e259c2b988508cd31aec334496782c64cb494986f08dbb57e482a899e87270e4c3ad804502221c8c36e87cf0386347c2c293692b1654049c792d922e638ec99846dd862e1d6c08886dd1ff252540e185e108561f642bb92928dbb1d6c2c283172bae106ca9e960b0532019470f92ae88372744b8184708727011408883930836259c18a86dc92cf41bc96c955f040a581a36ec04502221d74359c5bf10a1106e088875d0836070c21884270fb2087c10e8ce52a79106e088875d0b7e15f40328e55001a394c15d885087270114185829312ce57e43a995d70db24b6c95780231366582c20d8393058e056c8ae800d096a338220dc29306164b6c957960b1366575c011841b02b61bc427186b288370a4c185915d0836021236cc6dd0db250b24b3c0450222259a597c5bf17c9106e149802d0776066c20d496792ce1f3c0e18d1f0e462cbc675938e9a3f18342de8578965f2cbc675c5b317c92cbe8e5958a92cf0a4c1858e551dd2394c3ad9495001a582c03292af02ba50ba184c7530616060e1498d1f23c501165008045241e0c243a9875102221c8c0c1831fa5b20c7c83e923f0886581c4b3879119da26644dd8d9f2e1d259eb7f8a60863f4b64b03831f14f6294c54395e7147a1e441438b2e863f4b64b03831f237a4b644b3918515d229124b3cae9147d0c7e5308ae91495060e1848753061657f2022ca01241e0c243a987512bf2044439185c5008a060c18f8a7d150e1aa486c431f93d64b6418f867109a6259c2c589fc89a71e444fe431f94c62b3c3548fea8307417496c95010d521e4490a94830306162c8c28a8c808b0a4c96c8ceb008a294c53e8a870d5221cc66b8399063e106c4cb8f52808b163467592d90616011433884d314ae259e552887110e6407427c83ab1165134e185844d09a6298452a93a50d52169cb468e6089a711344b380710b162a5c2d384d28b171aa48d48997176226946f790250ed5134e54b854b178e162c4af896317222ec44a084d32002216cb13887292cf0a4c1858db2808b4b64149878d0f4e1e443d2942d14c2286454b8aa502b650e422685a7178e4574038858b12c6259c4cd8173184221cc42086ab008a233a675d2d905260c2c5538acf15324ebc544936f0b4e33ac4ce88f10b1601c46d9d1f122b9163696c905d2a0236cc038921525b21634a414db3977e0e648ac458d8f224b64772858d1a120f344ed8529184e26646d98a9e8b1b1aa496c8ee529d657bc2c689970ca60c7c8ac505d9dca2a9c9d7937d20b9408635b9020a78331f42d05261852e47c2907c3090222483a91cc08900a54856b2e8870a41f1adcafc9021ac0651624cfc6b70de2576c0ad947e8a5f1adc69a4309822214bc90a8ad3158e2a6c3f0899f0eb62a2c18493d52452110c91f8e268613044456987e114ca0c245748a4e933f485456386a102222b4c29787e114ca1c8c3ae8a1d03d216e424393d50b3201c4221920f132e267c4c589110da20504a349021149d4856297858302224e5449e8ac515261f8490a875b150648e45618d11230a29c46308bdea473485418494e0a42b04443ae81e90b72121ca6685991a220204a598a70a377509c5ea4b93840a59e45449113157924f608883c1840a27fa184ce550eb60a4c42486c3001a4bec03f917508da2dc42f4802f036e4f0418441e98eba16e42cc845908ba370424393a31dd23954424836b2baa0674a13877b0f0207a41e0824b04f61b4e10a8217059914be369852f15362aa4563811115a619c439185c50fc2182c545875b0b8224f45688bdf29124042305c54b083a169cadc9429132e1e8c3d0860a927b04443ae893b1dd2557a297c6d302221c8c2979369272a24f45628ac315424d9c5c9875b2726) (ReplayFast.packedGroup 6 0x25dc3ab8e1f20a23fd47bb87989c3f387c5654977808a1d744bb8c55208b297c9bf8d619d4629ca1b5c0451b8a0dac6b080451b2a36cc800c9fb102259fa6d9cb170c3a186c1888b9904d65a6c1f983bb023d121e77287e11b66121c8009215083a14a48f78d1114ad36c64088c4f1eee1e3496c8db1090d4006540860b153d36c63509215083a4604a148a9e890f2a349398a9086d7358440881e9008a1d741b590010c221704659849517024114432436b890e16e403f836b0b321024287800d053a21243628db0a0034004828c03d14bd400601e8fea9feb204401e95092702295a6b0cd610eb227fa71dca89157a16ac553937d26de44d26b0c1e9008a38ec52f8acb152a2b0450b8a3105021d5c62a8a8514e654dc1a6830511fe333c34f8d610f62437a71dc1e91c3e38ec3ab950a9c7707a4ad393aa8ecf1d9c2b34e1f83d201144bb875714c62b1451a8a1b275e1a8414088b1131223ec61589e30f1a313c53b4977808a1d744bb8cb30c22593c4324977808a1d740f487231b521a847728977007a17ac52b93a514a6296c8d3844d0c8a58346964da994ba398c5174977807a295c52a8a530f2e296a0f4c045204a36a470f81e91c7627ec8008ff483d3387c6d48045204a1b744bb8a5f14920e9c9e681e920222b2270fcda9008a1b743918a6315962b144bb86a10eb638ec70f8a889b5336a44fd50258c2232cc432904b09c65b92800d4f9180d3fd67308feb94ae49cc52d4e618fc2367a71dc3170eb6011426a861b0c3a2c5c825947c9c3f1b745268287275e2a9c0fa927725b137163088d949b7712e42f04db394d649cc5374da992ee0a4c022884924ee3654665861b0c3a2c5c0ae949e97272cf42f04977808a1b743ae89771726338468c8da90f32121c2dc836b0b3210242878db1898a007c30d92130bc536a62e08cb32cf6412a68ccc4f062a3d341c18c07162e16ee10e92930b760b1a670d2d92c0d2e4e4bb80450dba1d745788d191726338268cc2930616011436e875d109251a4243836b026610348dd4b938dba4b645c98f5114ae296c8f38a6099c301145c989770dba298c53b8b9ba5b234425c9c2930616313c60384ef22a2087458b4977a4ee01123ccc7991472557452847998f3224f6522955d14dd1e664968a6b1ed239b432288788dbb4cec58b92c68b77012c0354045808a27ea2c7cacd152a5b9c4ed8c2715722a8c9e68f7d0b170e648cc4585860227a21c9c393141d12362f78a0b141e106c50c439394d64c7c552418b9b8a3462088c03d1441011608880450726062a20dc6a903e90e4e4f387532a8907d67c98c208317062c0fa8b5d0b66011420d93a30725106e0c5858503e90e4e2be8047262507d6088804503ea1d6c0c593c90c1a16ec2468699173603d4a2e438f88de146a15ecff50bc507d60c58111057a2b4c5638a8b15521a842268977132e49cc4c58abf03ea347a15ec18b02220af449e958a857b183468f945d1ff23ec20c5c2bd0eb6062cad3838f057a1d6c08881e30836163a0c5c38f057a1d6c08887230726163c307818a871f1b7433882bd0eb6011408887230b8a0e3c9b493d50b1648fc2db844317021e645638a9b151633949144799a72a5ae44ed898d0f3208143678a99137f1074544458b99c24e549ea92d9129e2b0c5628a830b162a824a7d331040a59e4544936f24510e3e36e82bd0eb60e3c9fb818b8882062a36ec111057a1d6c0f1920b03160e3a0f1c1e32736389c102935c8b1f044439185c509aa0e4c3388ce113fe081464e94e089ab178c2f0917528950e3e8c9875b008a044439185c5138e0bb41c98671071e338426a82050b1d13569ca8aa715324ebc5628a8914ee28d42d386a1083a0e7c1408ded137e250c3d584d50c0e253c870438fa7ee178ca7a85452dba00b4a6542eda326178442491750d8a4bec00642bd822201141c7418b808a044439185c50bd6062c9ea82bd0ce2183c1768d6b0dba1d6cad38b9319c134ce5538a99158a489c5444b93a6d248749d792d9040a538236ec04502221d742e093fb247e2f7422e8459098a0daa176c5eb057a19c408893d526d2011439185c5071e1d6cad382ed20a2259c9ca832b05021b724b3cad3158e2a2c5548ce50c151b7690e89672e0d0bb6188861328f609ac5c080130d1a4cf41f983f12d320eec176818700662124b8186c6871f542ca1f9395040a556215ec11103c61d6c15e41e3a7aa389c42c8b9313ba2b145418ab72be62b0a0c5c5eb008a044439185c5071e1d6c0c5841b0ce2569c36e8319071e062c20d947b0b8a1c8c08880450bd61d6c33895a70dba09ac0f186c510a21a3400983f307e25a64675c24503411b7636e8c9d0d423394102929d137d33963f08ad2993b1f8456246dd8dba367c9ca49678d4208149d7921c815b17a44e58051015a1dee01794d483c71d6c088947b04d62124428868d00260fcc1f8821f2d324f2c0f181a08dbb2b4c5638a9b1516182c554441b8eb617ac02281110e46485c1c9864328de212c20d86dd0ef645d42d08071140235ac9ca952313b62634485877513fe08145238c9d14e11dee362836b0b42464428b94d68dbb190c97986c5001a1b7425f917509c24cac01191070066036c13283f28dbb0dac2f485a1019e36fc8c8839527520fb220dc0130c864bcc42481e3001a)) (q (ReplayFast.packedGroup 6 0x73413381a09fdb0e7c1a7892b13b60f448cb8873049a1e347f653f593fa27a44f789e50d525b8a101c9eb008a080c9fa89e722ca0062101d3f51ad6517452f93a514a2288451c83a104055176a2b89fb28ba24b4553545da8ba24b451a545d9ad651742a5839f28bf27a4101c2ff0182242c45a82032261517651f95511531515e51d8f6915d1502634c96150bc94c7e4f389ff13fa4c7c4f253f5a3de044402281c527ea459c42782fd285227cc4fd940914a229a45338a2314ea28242a5872f05021aa4a16c7e903e950264f5940913e150a635b87af0dd61bb4a238fb8a813152c4f38281073e4bea9fac045038a27cc9fa89faa7f727a49fbd0df13cd4fd642782fd06364e8c4f68d6b13d627c44f4839b0a964bee4f389fd25f6030299ec6b726794f2635b87af0dd61bb4a23816302b64a0a9d1c6b70f5e1bac376944702be0554941539b857221229c0c15b16ad4cf60b08f8116ae1eecb00532ba88e4c56a7191110f1147be8f789eaa5f71aa445a51ef93ee47bc4f652db81aa0422929ca7919ca34427c9c5a70a961a847c941c58b82071442a41118222280229ac41d2add0f7e1ef85350065044608889f8a16b242c85a4111822227ea1e0c30b109d044608883c0a1b308149d74e3b8f3e27fa088c111008a400417e89f121b20c3c827831506322ebc4fc8d6b13f627ac350925314fa28a471d8a0ea4a756bc83350d9822201145d790d8a2e71a6c34980d501ee047286cc9eb13f627e4022884d200245cc08885c10b460c2c4f882fd008a43644f3517393d627ec4fc81112002494c4f989f1008a45cc0e2c5410d361a4c06a947b023a00bc01681c5252720f441d87b5101d45cead79172a4a704444f880450b4617048b9521584e2073c0e8812d255605ac1f9821d1bd547c613881cf03a204b40d08247048a20ec34883f0a2e727a414390678d4227bc4f9854b1f273e4c83350d993da0a044f789f3073e436286fc2ff13d94366060899920cd416635089f882230444822c9fb046228027f7cabf156e5a2c55c4f1b862a0c649e44eb995464dfc2d2854b243e161c7a48eb896df45b441f8d4a92374e0c4384231878227e2088c9fb13ee2804088823121b23c6c7f7891b0bfa2dba7f7c30b09aa178c2dc8b010b35044611890d9208a04444fb4cb5916a0302088d293196a45cc2fe8fef007a47c40884fef8622416265ac30b20b1305e7f780c0846327dc4fd8a01196a485486c8f1b008a246c42985b913f208c45118a21144a0e7c86f491b94aa2a4c5348a2705020e7c2f1808b182e4c5448d87a90f562784a9d8ea2996b436482290d92526485486c89f10bfa27e43508cb523e2288290ad0d91e36494c02288530b72485426a529394ca4e0c93ecea314f1494e86c8f1b20b2485614985e31092483c99682c92a660574b6c50678a961a844578b23083a1c9cadc89430d9e1f6c833520f8092032c0354b2d84fa210c59682c8a3e345cc52b8a65274a297452885a50c8a548c8a2c87117e2276c3fa83a512aa309c5c68f95209a161a82cd059228932d665a8281224e280265aca29196a288a5b7c5c513d627c417e803d062227e43508b6ea2e745cc52a423193d627c450089ed13de1c9c1188ea2a24f548c4ed95ad116943864c28a8a9e37011486c89fb0bd6213c8708d6f0b8a27ac4fb91f105fa3c6c18b89f90d4227c45b7ca011cda35aca91947713b6275447f88b5122615448ac8df710e60c9419389e72d6a1fd40138f3716dd3c6e4f88a011e3628549ce8a71241e291a78dce6d189227b41a788e313b6242c78d95c6a1c347c48709126a41f3fa46bd51f1861646f618893aaa24f295c51c912714b543868229059157e2adc8708a90a0b341648de91ef9d46472e32289f2a37b30dc53550599482416451d51998d4210743b350df8e4e437a8b9ca8d196a29a28a2d14514ad45465378abb246a2912870ca9f148a5ab4350854b21c1451651c9127985a2942870c28720bd437e1a78f1a8f2f28f45208797148d4366800905d862a0c649d55005956e2a445168a13157629143948eaa9feb391c7fa86369c8f13bc7235001808a213a7fac0db01aa0fca723c4e7107938ee1aa8cce9c3f170c42a41c78e5e2852022c0451b2e071a6d8ca31144e28bc5149227144934ce6998aca97272a845148a6b141e4c6c55249b78b862142184c21d10cd071e02281c706121844659886517721e6606685e2861301140e38c530ea61d443a695f90e460c24a37884b1f0a07a46ca834b162e218c10d8f31228a1bc442386b9001a121c8289127007a281c51c8a5114c2391caee448780fe4572184cc530e9a1d4c3a887230612542c8288ee50fc200f452b8a0714a6296c528844d0c8a14a412b9005136e206a184cc530e9a57e41848487092b4b64a8095931b3e517a243c7b7133d07a67c287cb2095071e02281e9038e184465988652c9e087c1b58d89071a1f4c06680d30bca1a6425f84950a890dae659861117262e620e3c36b008a121c3cc875b0eb21354a37884b0026071c80089fe838f2c5c30d8c4f173209ac10e969b038e2e2e1f993a901f22faa3ccc1e92755121e1b581e9008a1c8c3cc875b0eb2121c4bbca5f14922ae461b8aa2890f35ac4bb848717162972243c8570b8a36c4243497795962a6456286a11c751e661b581e9008a) (ReplayFast.packedGroup 6 0xa0442b82a713e2449c2a58f4313ed449ea7591268bff016c2ff85689da33ac40a78b051da2016c2b4414f8f46053c5b1402b8a9a00aa26cc72909b149d62d29274913f1fc444f4ef58fbe34426d9c5a51de91b6e3088db28163001c0584487800e121a36cc6db0db14ba608392e890c7218c6f154678e4e56e299dc46728cd1ac639686b0a66f1b0ca4645d58a9a1752936c81129492c264518b08853f0a7c936497ba66e25ea785d33b1b164b1a282c5051e15275e42389d68c171cc43054481989a12024a1c5a71285374635c8dd09a532c4c6944e0f9c1e008a92ac0ab24a93bd62a58ef4a99b2104af252b9803a5942058d2b901611b5e2de86d699ff16ac67f50018c224002243c29f090d1b6635a86d8a997228cb4d536d860a577291dc3b524754c6614a936c812b183c04a52e9805a4c6280dc0d925d1218e431901aa553008495451338bfe44ca2fdc5a50bf53e5e14a8f96a98b1adcb7754bd876a56da0bbc72902ed4f8601093e0a9670084ae654b18aee551aa33c6bf28cd50e62ae94388b03218c2c0532980164ca23f6c6a90fd94a460059290a44317b491050a38502428a77cc97b1df152ae2d39588a94b1bd496c5451a8a22c929b2d36523254b2614b92c89613087c5844cb78d8232da743c6bb1d0d4ab62d492aca903065c7b8540387964fda9f3c6170af10c1e1839402a4ef14549f3515b8aee456a88dc33329ed417e07a94faa04b101488d48a3843e228a0bdcb05113a2b6c0bd887c9e870a042fe905f1a0532563db8f42821b191c086867882f71f8c0bd870297530e8c3fa8878892b1ebcacd411180720ca2056c111092a49dc4f589fb294a32540888495008a4094a408ba913fe4cac4fc803d13e20c444f789f70d421f848c0878d015a2f641cc9688815b1b0c8c984c125e6212430e80aca94b325408884951eee27fc73089faa04b3ddc3089025196621946c48aef019a034c42685e50d32170425f8544a6571adc3db86eb26561bb2a4fc7e113f552261a68ce8a903044424a8f77192a27ec4ff89eb26b71f8468894bca4831adc3db96090dd946f65608a9521272ae45658ac921162a12837c59b2482168282ec40d0d8d40869dd88b499c3138c3e94b3393f627a44fc8725166646d261ac5b90b3658442cc4b8b8ece152c535479994de29d48458a66892b0444022836b092a0f048de884e86d718448128cb310ca087c1b58799071912560888d95192a0444022861b0c3a2c5c24a8c531f0a2ee410d8c350de61ae44268c6d0b72408224ac1110c3632540228b8b1a32412c433878d26d24f3c24a884d0b7241bc67092d910e6367ca8c918114b52e2e088804520ba4eac58b8c4f0432087430d8b9906325a6c5c581c8a0bb4da464a804513fe27e4810884d0b724b6482e8a5514b62984529908b8f1e460282ecc9525b2367a810c9eb1cda4f32802d167275532560888c950c2232cc432879917f9153e7c287c10a9e219435c8b170436085c6b6935b107932560888c9522ce1b749d550018c36187458b8bfd10ce085c7bc4fa5a00a2ae27bcc83d1c2a150a64ac11118aa01144f58e6d0dba365401e861d162e2ff41368d271069153e3e587c1186907fe4f689e913e2279c1a689f913ee27cc8499673116a254449388fb122e3ac484581ff1f4a50c20e2c8cb0131044602281c5175e044218fd13b10910446800905d2002153c18581c5008a21342dc8c95022252ac2a781c5008a21342dc8c950222400418b830b063e27ea088d001061607148108110992b0114088854f20020c2c0e2884d0b724f2464a8f7913f53256a408a508a9f28040e28111008a21342d194890b8a32542a789f0a91307140228ba89ba31bac6e8840ea0435bdc26a8c6d20410c7e18f9483a9061cbc3958a1aa9072a243968a0aa903298452f923514713de64fe8e6d22b1325635b96f710922d5c098800d00a2013c5dd846d0b41153e4fd89f70bfa548c4ee89d513be26a44c18f492a2e27f432586a90fd2546c4f588732ce60ea42a78adb128a3de40eb8c94a2a7056c8a9547793d651dc4fd49778dde10a489c41c5808a07145bb81c5008a2e144bb48cf8502152c68189db279a335c4aa88b5119e3e5435586ad110151e64fb922fa74627f24bbc1c5022225dc4f5922f1c5a5532917c045201651e44f9500b8d6e1ebc101959b0dd617042a0900b27ea48baa3cc9eb13f627c46b589e90a9601141d389fd0d523e6c484899728f217044f7844d1c5a43d44f2547990aa34ac17e946fa25227924bbc97728f2296ca378a56a8f325dca3c8aa328fb2a9caa88a40a8f325dca3c946f157151e64bb9477a8de2914aa88abca8df1914a6e8ca6a67b2a44b8d8ca692ef0714088804528ae4cf44bb54578d6e1ebc375820327564fd66958271091620f299ed33d14b6295c53093a38c8a373299ec111173607126bbc249101d2e6e716803c838b07145004203a74650a20e2c04504060f0408891ef040607145cd8a5f14a2298caae8a38973704448f78203038a515c022811123de080c0e28b9b0d6e4cf47368d7714922b2c50b828723ba24a469389729aef1adc9fa8841125a35da9face6d1a221f6c3f0897312125c2299ed33d0b822f4a0e2c045038a4f244f58fed93da0f04009945d1c923fb448594ed27ea292414395bca8bb058418b915303a2)))) (q (q (q (ReplayFast.packedGroup 6 0x485c31b834701b2495499884c5001607c2998c4c103da0032923ca8d23df2a445348c2d147d1596056865d0cb640c431c856513f634648f75245a6622a828f7ce5b21cf53245274565815a197432d90310c72536c056865d0cb640c42b289f0a0630c545c0829325f20bcc34390e700651596056865b062a197431c85650066596c7f6c2690ffa491c1f98b6112e226f22b2c0ad0cb6358468c865d0c7215926e4cb6107e515962b286a1206115962a58e5b149e291c0198a3d04d252ac20e87270b4e257c2b28eed1316007c29f87db248a52a2642cc8513d535863ab91ee990b02b431c89e71b9207a46b080ad0c723214354951d015a196c3a691ef27923fb45684c85815a18e4a8e80ad0cb61d341e091ef27923fb4009945d190947be2e0854110aa45348b750d98b822732844c6391d4537264f380ad0c723724a8e4fbda98e29c26e4c0ad0c7236748b38ee92a2d30e62fe8b91176230e46c14d7d82c2454c4cfc1d1039a08e40d048cf8d6e3ef22c6c0bd015a18e48f7858d0d3e20fc4208d7d119e372455c8a951546539456685a521122e445d890811b0646e456084110f1a1bac3a6899f2de62b2a844c95f1efa536c2c588749b9302f48f7858d119e1a845ef8315109e39cc4fc48cf815a28845148a2d2112163e7c48ca68b1b02b431c858d14623464a6d91ff0b1e14bcab3458d815a18e486c8d1926de163452b8a5514b6298c53295070b4a3724a3b93948b1b34649b780ad0c72515c4678d19046251dc5bb87230b1951de3a88b76a8af4dbca3e947726df4dbc4f5543b89161baa9b7d1ff015a18e49b7938f9cb629029b7cd191402477c4f8854b16ee1d5c4fb85fd0f2e0a1c93ac8b7116222d444989d524e94bb631c8e76a3ff47fc5c2526d8eae170a86cc0ad0c7228848448cfd1469422601e87591bd11636297858d271d402e0cd80071ca13b5e6138f7c9d8328243588a3a9d5318e4afa4dab862e1d6c4274d058a5e3ba2596cb91176225ac6828b2c990b5c5c5544c5982de46ca1ffc7251d82368a101d2ed1dd102f605680bd07fe080c4f544ab8c221edc43242038cb618e425589fb0d421aa462c935b054e27e43a6820313f931662e0900b0032310618c9064895712ac308886513f61a8435489f90f6e27f2255c6391ac218e415386a10d5212aca8e8c410e9a080ca2788749883529c43a44ab8c72210441f865b0cba12ac00c875b0b8221541888e6d1402517c4f644ab8d52416425587af1d4629d2255cc4100650ffe4fd89eb015a02f432d865d0c7217141408ed70c222194434878d190a314c7bb8c55173218c426484e913e243646d58a7d154e2a8462c83db154a451c20e9229131237b41ff844b168a21ec25597049b57152c75488b7115e49b4478899b135252ac54380331506343c5a8887b1b56282c0e9839902de422286cc5c10d3a40261f28850990b18444328c8513e2402486c89f2a01327c43c695ad201149f63ad884ca013170414088b1131223ec804884d0ea227e46158927141140268938e6d185e27fa642c61110d20a9c432821f071a034c14087b124fa40249b78a6b07b632129b7c54b116e23c4a558a672e3a3212804c5c1201149f6534971b19093b5e14080ad017a196c32e863924fa27c476b8aa90a9622dc47894ab151617048058ce510f62e04a56500b8eae429276bc65d0cb618e493e89f120164dbc76b80190ea61d6c55090d9ab5e43629b7c0190632215434385c1002600cc13283f117d6073a86cc2810a96332467e936e9daf0a0486c8ed6a0170a9c93e89f1050250ec4f9854b116e23c4a55900b0e9a1d5c541500ba14a152cad788b7199223c422696cb20165982852c5c1214950ee4f982810a963b5e45889d51a06336c1fb86051dad485618c92151a5549f6a1d94a50a960a04153927d116e22c447889d529565ae4019878d28ae5474620c7570a823102a2bcea314cd195e133948c817b02b405e89fb0c720a9c35086a923de35f432b8a5d14c221c43f08a630e9a515a32bc6a10d5247bca7b863929c247bc35086a929ee27c472c8e570d3e195a467ccfd15a5195e4678abb28ee17cc424829d1f46195a467ca0112b617f446754f98fc227faa7bc2a713f21d34a2b89fc9bd30c641388e170cda041c6f454eba2221e129adccfd13fd35f66298f7726d1246e41d8d7d106902f64fd80ad0c7202f49ad891b29c333f4553491b923627aa7a1cc2b1435246e4f8935b0c72246c7bb89ff24da21c248dc91b1e8633f455e491b99ca246a9adc9eb054e315431c895b13e24d6c54f8aa929d633bc01e851d04e21d6466e883aa6b727dc5008f438a963d0a05ec0bd13d53aa656292111d5102f605e935b13fd53763ee908a9d532b14544841d29562614754895ea9af1f7454b51278eb6459205ec0bd13d53aa64c58ea90d9d400e51e8f93148d02f689380bd0a9e280205ec0ad224e02f44f841ff94fa0d3480140bd8c7228044f689f303fe170c426875913f2249c05e88fb12ba52aa0ffc75708ea152c0ff89f9017b152c4ad8811124e23ec481895d1126260c2c3845129ae27dc75880bca9af0a9c43291a70f1a43a4b63492793c627920ffc84f05fa17148b389f712b60a041539673124e0e7473681fe8a9f1d342a7884ca9ab13a42a35127a24e27aaa52cea314d552363ac8834a24f) (ReplayFast.packedGroup 6 0x12e48cf85e90bd618e44f8852d96f2309465c8503172225f44fd87f51152252c29690fd13ed080e361858d001a522c1de8202a917550495a83170d860a540199451097e522c9c5932d1146509c3c3832d177d522eaa08033015612fc2f4850b256a1d6418b86c3052a522c8c782c90eee509c41b81b316e1522eaa08033015612fc2f4850b28a24ad43ac88a3291620dc19681b3236555061df807b177d30962a58c24aa7b29e46198a4e96f332e44aa89db10ba2de2a72c295005e39e4162918f0402539273cc0ab00a639e492a553b8ffa07ac9aa4b7994f22de4527552983d21634007829522961b0c362800d015626dc774951b2a5254ec6a38cf31cae08041e3553b81560a548aa82c10972014c73c85e8aa53455c25c8ea90bd1546e8e781670436463a4dbc3171b5626da707c3791c1e5406b4e800c9c1f2c5c8e687bd1c1d53de25c9154967f1f643218b3ea9cb02ac14a86ff2c7a17a419684b92c9a0b22a42c4c119ea576ca719485241536b63e18daca7a30c5c6db514b8b1a558c00746e1803e1b82739c6ed0dde13b4a3686e1803a1f520f4c58d001e07a414a94e51ce61d34370914b29ee1aec89d80ab27a23f243e28163242e0dd493294a128a14f4614a93d1015639e498c82c100a553de14a951b29ee002c0ad8b59003e42441bb80a324be33cc0f383c7005e13149cf54f7aa3653dca80551b803a058c5ac5501a2aa008c0519318a297003ca728e730e9a16348a9951b004253dc35c88530b865404219853d02c2452c73793d10019546e14a915522ae0b240b19507a41e4c62a7bc7c30dd6137ca7b46e18e9a163414a830b22a6214c6a486b90b8654040b081630dc200448ae90f122764c649e891551cde14f424d5501a2ae4fe63e184331ad939cea72800f1ce64fe2a7dca911532479c54b53f9a7f227da7c5cf8b109d39ce5f28e73078153de21684eb28195396007858d28eb0a5460f44af8d6e1ee425c94e327ba33d4a4284af0bd202aca3a54e18ea60c5c95054ad8d6e0a540ad81ed2bb21eec3dc925ea72b1bc40e186eca6632c5c0f29499290e43062ee8344801f003c4f94f158e564302007c9fb13ee163400788e101de27c49ca8a79144616943ed854b0d9219143fa87e91ed23c5453a86b70f5e125446790850f061e1461c80330822257c06f93311b06161c01a89510dfa413414188b0a72b27c42c6800f11c24e543ed87f30fea52b492d8f890f5e233c56c94c79622307aa56c6450bfa169469089db13be255461389831f2a3df4614810d118d4e562c6800f01de2802942cfc903e1493618d884ea28b1cb44f24c1d8a523072800d00122813f5614d82f29da319149424c1da246206a5bcd38325092cce60e800c919f1d3446748e1994e27da228ca0d060a28fca0a81b184fe420a077cf850f962c4a007c9e713f227b44f989fb13ee03bc4f88b330c8a1f848998fd508a227941828257029a152c39285a5131a25544708ed1001e06c2599c9f101de2ccc32287e122661142599c58d184e3df43f080710a96309c2d286a10e4a26645bc8701236a05bc65e8999166532f614d8cbc81df03bc4ff4f059e0a30aa87fc81d10261f7450c4ffb90ca577c4334d0b946228bc9268a3691831304212488389821e2a2fdcdd50019114635085a50a961c94696845112fe26ec2fd8ba921fe22a47fd889c8ac7485c32140ef8b1a03bc279d1410c3618745898bfd10cd03be2c688c101de28a45168a23185a2fc46538a1f0732496c14d84bf0ac6461c0558e23068503be50089f31182342c4fc84f31022163418e80ef13ed158e25f87fb1ca62d4c00640ef8a9617f42d280ef14e634844ed8955171a220a077c5a50bfa45145f8856301de3b5e76b897e9a1723042c68a9515224cf492384bf0ff60a6c5a98e53001a461c0558e2306860e645f848c18b1a23043368e570202041408392051a16287c5148a2d185a288a685c58d1182395c3368101020a041c90280df0c724e545668ac70d42342aa2bc2a304023f249038052a40b0a6c17a920505f54e564f9881128ae27e42a594ad0a960c7435093951baa45145378cb5298e29128a2c5fd228a335c5f88ca7046a52344915457952a2a4c35094571baa491ca63c29b294b0bd417d8311033523062c688c1145228b45118c2d17e2329c50f83990fb6496c14d963d1d225172460c8c114015176729800c918351744f9404184fe0e8417f8cb51bf20b6c4398bd100822302a2ed45d13f2152c408858d294a52b655c8a732a56169469089db13aa25545c68bc91107360c7ca8bf1083a0e8c44154a5902252944fb54a990ea21c41cc87db1d2132d613f83a105fe32d2a52c6a10bfa19149ca914517e2329c1cc87db291a58f47488a3b001a0a6c729548d97e219144c2854b0b4a335c350827f212e22d445886f9075a25fc4c4962ca28b19142d285fd0a964514690545d8b1a2a3454a8a91267a491c14d8e5317e2329c1cc87db2c7a5aeaa2bd45d267a4e56a2b957b0bfa26145d49394a8af515c537547d897e5924b68545da6be373456153958a9617f43228cd7272a0a0c142888328af4e8c53a48838c8a16942fe854b1a42276c4ef895513063ac46c188832c6d4e564588dcd13aa504a685caa9157e2b3454d8a79149e4e0c1d082ff04fe342a9b7c02d0152178c2f484e11c46)) (q (ReplayFast.packedGroup 6 0x1e5e27684408b1b28042c5d6a71ff50e164f889f70b16003c60f82a305421adc6a490a70b7227ec2fe83850d6e352425789ff0fc227a45ec83a1001a299c260872b0a5212541e686370f1a028c5dd93dc8b170e1450044958d6e33d42c585e6870b12bc35b87b716264cc443541e9a1825262007c00f13e506be7f1885c81cf473c1a0400f81ce003c18a858d052a0db416481af297a30640f48385092a483c1a344959c52473a1c2c36d1832080c24d81670f6a5aaa073c1e9001e06bc62a83cb0b1a0c741c29369092a2a5455c8a3115822b245668795243e09f413f8a4901ce3d641d98eae8d5f1fa44fe46058eae2e12073c5a50a963df4073895f17223ac21c2c00f035e07a44088c550ebe0e1424a8a95157228c45608acd2a5629242a585a504fe4204484895f12fa3df47a48ca71bf22fc41698dfb191112564f889f7035e0e140f4800f18aa28044fc86450bfa2614350854b102212543ab89e7109e3d6413f9274892b17f43cb84951449126e3ac8bb4870b47fc00741af835e003c18a858d052a0db4164805503d234641c294af1fde16945608acb159a54ac3cf8cb917f246e21c2c1e9001e06bc68c94af1fde169418a858d052a0db416480551832050415383cb063a0e142fe8cb912ae255459189db0936343442c87a926fa276c2fe885d10b216946c98368893732746534385801e06bc68c8a00835f07a40d7893d035e07a4007858d189e0dcc8fb8f4d162e08641c286051f4a0c6424d94ca8c0b003c2c691f7189e2c5c10c8f4d035e1812329c3f3076e441a302d1f70c0a0c644db88628c0b0dcc1f5849b87e60edc08f41af83d2003c7bb8fef295e28042c681af0bfa152c2d2849b14622b045658a4904fe1e7c84091b912be25f44ed89551d71126e2fe94c924e62b1451a8495a91a329a0d7cf771fde0f2c18e82d107660a6c1878bc32bf601c426480e78bfa16943228f7d12be309c5d8897f1b2646e442e8679194e2fc41b480e7046a06ba0f4c00f03d20c547c54309897e179a0f4c00f0612314c2c6849503d227dc2a588f70b4a28042fe947914622b24524827f194e36443f787f1113e22b44ed8955116a1abc7ca9036892b1d3435b8495119e1ebc84286ed093650a44e48dad08524b0c8c78033001a0edcb1f449b8e9a09c49fa8f0710790c261848605093627c2302cab91596479c564449b801e314c184849b145a2af455d8abf0c0a417452246058f221aa42a5827f22b2373445a921d075e0eb432989db0c0a181c9fe505d801e314c55d858d0766373431c900dac7a13de89d8d48861327c44fd858d001e12bc96186fd25660a8c6e586b706122af400687e1098213dc82a80a30bd2360e31c88708dfb0e649e64309801e16349e68399061258fc2c58dd48613003c35b8309279a0e642c684af25864acc13e82a30dfa1e3427b800c8dfb19142d2921f236e1bf4438458b8146415227bc4c11a0e39643c14309801e314c500400f801e27ca148c161271501d64aa88b50ace0a2c14490ac801f01d400781e9a67a2a52007c075001e07a453990e1149107a68a8864527464ada007c00f06121b7403a854b229607a440893690b1a0a5418e830b05222ae4566952b0b4a162a148c30b20ba0b441488abb157e284c394900d0c723732148d05d26d20a9c2d284f7210e17f490f885913b625546c18cb9082e015401d8bd502460a428a5c00f1af20c22870d37f1851162e596895f1efa162c5f85087a706373456844f7a0ba13dc55d8795157d13de82e854b26d2421c3ca87a90f5617f43228a75165a26144af897d175213dc2c35087a7064ee282ecab726ce329a73ccac114e228545638ac30e5a5362726ce4d158939be19a85e720ba2122726cac1156e2b1c541918515850c2603a81e9061224f67f7849ba5b2329a184c3090b1a003c14a83790936001c30e8b1702ae465224dc1e90612003c2c68379093624f403a8007052a47346cc9195025e458c4dbc3991cdd126e184800f0b1a0de41858e4c861307a4007858d06123fbc4db849b052a0c2c8ae8bd51b4e43c48e7852d858a0d1a24dc6452be90c2603a81e90b1a003c14a83792296332c24d852d0146465418481669cdf191443c4b799532404454b449b80ea163424d800e927b2ae449e8abc90f34b6443c452d852a4c641a38021003a473ca36449b86f20a5418b938b05920574a8340758b1a003ca94807504070a5436281ed2a764d543fd803301520d1c843915480eb003c2c68295229651740df8e572a521634007829503d21b748a580751dd251744088203256a06fc05583c7006651447e483430a16228c9cb4203837e18e414a80df0402041c7d9895b0696455469d80550992461c2f591ef0a5a309422689fa837f02ac6a394f70bd101d600795290b1a0a54b15945d015601d472b81eb0bd212e492f40758b1a003c14a81e92a521b748a5820328ba02ac18b875910a6168c361881116f24ad41e3803328a258bcb1e83430bd6317445184c90a6618e4737834b106e47bc0df899f265a004c02a8475197214b44a8895d1e7a01d44f441bf8d3e0b140df8053093601c42a58f3d12be2cb456690e1158d2de62c6800f052a07a4a9486dd2296080ca2e80ab062e1d6442985a32c56204401780df29ca39e42e1938b133e455c02a84750a7a12441a584c90f66) (ReplayFast.packedGroup 6 0x4e1e92d8872a12727ec4f789e5212627f2800c2ed01de13cc6a489f1001e4e1c5398a6f14f2299c53a85fd254a400453853878082003c5009387146228b45128a330bfa4a9451790018d721aec0069001015601fc83785e8a70f003c4fb869f0bfa34844fd89ef13ca27f44ed92090fd21cbc4cc86b90d761c0480084432939424e397936c98932b3453c8a1d15161cbc84942ed808203bc4f8800f25c6162c17689f7140227b47248c490c7213547118e4913f227a49c38a31144a4ee4889878d2c954e1e13f835f13ca27ec7c889ee85db003c14d8e531f6a0bb4800c6650cc60a6c019905d00190bb6007829b1ca60bb471193b8989317f48008a7314ce28245388a23189203960a680e4a00330a42fe8a47147a281450f9223189610740a6835f227a276a6e3ca9b158e2a2c20e93868083003c0778d6f0081153e00680831b8d010607787592002153c007939700820a5418b884927fa59946c081530d8e1034205934128d14d7642e885b2aea1e549ae5469a89617a29fec013052a212472a8e5327f9517614a8e531caa21240df800ca7fb0034b2180ab037e2eec3328beb0066099c0e74041a72e153c02080eea7eb2ec45d153cf948e291451e8e8b222501064fd89f1001e1d6480089f70b0628042fe8040a7733ed458896b30019010602089ec9f6b0a847da4fe982d6267a020c9f90d42279c4f48d211fd201029cbd16701dd4e0e5638a8b15a21c9c5b28c2398463282998c31122a25702959c8591a42504c3ca8a2ea41327bc4fe92a513f1153e00780ef0a9e482495985b926624d565b193418c7256a299ec14103954cc6467932d983e10a458852b393f6003c077854f24124aca98fc9ef0b5627c2959c0ef001e4acc971c6b7119e1ebca2390852afe57042f452cfaa4e27c2959c9ed23ff47fc4f45275a2b227f291ac87322b2504ca0b5223949e348450f520985360c446a491510d721aec00680ab00fe201c02983bf2616514433195caa40316e477751c1893e12742728546a37b5c2c531518593d2458e16d84012a0535f63a983171af943065348c97144d420642484872a6604cc9715065a0ca2dc24acc95920cb2fac5df4ea9ab1e02b26e9c31120c903be07780ad0c720e164ff827b99fa27ea077c00f070a03bc13d85b903c642046e990c1052a19a4424913b1d52452a8abd4831596285c39b8a84a297003cb6684d4a1834b6418d884f0e46452c8608a9514d22a5c5068a3f26da289a8a5ca6f18662912860d0c114e629dc53c8a67230a29d2860d2d9263e424e5688a37159a28749b68a4e9ba70e14077800f04f616e40f190811d5203bc007838504f616e40f18db7062e420426a92171c46374c003963d2382463a6e9c4d50ea6374c83785e90146008c27784eb0de61bac0aa86b90019374e580913b0106212401681031ba5420614d800f04f60e146a486b90d760034055807f00a616348ae830b2102393606c806e8b1b0c446db427b81de0e14007827b0b1a078c7548b638b32166c22e845916021e662f492230bc5163613d83852296003c4268751093316642cd91750b1909ee1c280ef0c62003c24c81e30f32563c14d85990b3630d422e8081261600cc0f38191068209ec12547998622373a0f1d4af26d239340f192d9212512664268d490ea21ae435d941d268103be1c2800f01de4da4b3284990b724b643cc90c1279e30cc8564799870a03bc0079665093216e496c863122c6455c62692d9237a4da44fc8b630f31455e14d8a9916f243541cc83792a66483c1a14b63a5b22d8c55e8a1315022aec20e8f2496c727f44ff878f29ba480450589bb26362634512915716c548063c794dd1b46282a8ded36923791e66534879914ed47fe91a89fca183430451f51639a920c448a891ff2b82458a8ffc59508164b3c65e5163862245446a4829b0b7216840408033167e12c42068b13001a04f41a385dd1b292cfe2f0851b0c36152224cc385001e126459f914b8c723df259fc59b167e2c0404185e90bc600bc911449981de0e14318800f053635248a591632b820ef48e68597093147be86a8a98a2af0504a344499801e198c0088d4922ae3feca6a849909da46228e6ce9502720bea8dcc49d080e48028cfd5c31589458e6a4829b0b32102c0068139027a455c22e930b16720d0413dc21704f5455e3ae884ca297003c6a4838506224544ae0914aa2a30a6c1de9208a2974b642cc840b001a5a3412d511794e6288c5048eab14e9438617f8303140543069b48a4b148e29245228a4d29ba28f2856ca770f3229c264bc2ff192d421e5238a4b0f1e2932840c0ab164a461c3318593098a014c00f806ea0bb02ac03f83bd00a60d0c81bc0d700dd3f8e4f48f8b84fe279a7bec879276e21e46e695769e9b445c43584b516253ae6375886b085a2c4a707c61d162e2ee40af86ec967f16642cd84090b1b2c042f44385801e0e1414a8e55183e21247298e0f001a590c05581bf177619949858033216e07ac8c7915506ea12e459f8786870b003c2c68857070a1b0c362800d2c8602ac5dd930b1d52351c7118b249d5f086c0b64e29843a05b2686c59922ea1782644c5b924f90e162c68385001e3224a484cf5847a073a644c857098252142b191930bce18e4ae080a303d61e2c12489b706820a6cafa49b7843e0e5a49ec21f167d))) (q (q (ReplayFast.packedGroup 6 0x1374a7f40ef9bbe0c3ca7f40938082003c07280ad0cca198c07782f909364eac18a8e5516ee2f7c2c880330126211c14c800d09822744a7184ed2605024e7298bd50ffa09a400680611c0e3a24049824107e103be0728041001e0be424d80ef0e9a50a217cc0e5015a18e417c94fe934718e4a7f42f980823ddc00780e5015a1994331830f05f21374296c033077309a41dc8db489bb00cc1dc88071f1e003472986c3098252142b18d39061b007c00e87d885f30104187800f01ca02b433286630d6e21242f9829d061a57e4019800d077213044e8859705f10c36186800f0d6e212414e80410a5e0c3c07280ad10a63c242c994472b820ee417cc2f9047e091c3c5430d801e010418780e5015a38ac2c9830d2b81039600784dd0c72039429687059ade559a26ec00f01ca16e429684dd16c5194eb8d8a9481cb137400780410ca614b407286392ace199438296650106198c4d1819d2b820ed41348cdd0496246c4eb91072cd213bc6b449d7876a275c198833d07d6179c42591750b39275eb3288491cde3a54425923a93470a840198849076a09a40f3813919ba092a382c00f0082194c29680e50c72559c332866326c21d348ef884d0b2614d400695c10d720ed41348f091e0e20ec21682432cd236fcac34535854602ac019805309ab40dc7a341e399f632a2072c04103c62c0c00784dd09aa485c2f5852d0ca60c741e589a32cca3fd400582a1109204cc09e8c191b8e14d41cc83b7076a020c019906f0b4214242f48b55014618dc27788330e46434c4fd8fa522b22b0c5198a1901ca2a1a29ac31d1b8e0d041a4834b2586228ca2584e7088611b428b88330e4614d454a8a972e365054549879513ad14d63828ac1159214d45424705a6d24d749e789db13321c14654817914313fd6006914b10923fd41db83b52bc53fd60069093220e020c83785a10bd2118c88d95a29347003c26a874d109e47341ee83b7076a391c0198637134659220f1cb03001e137426a92170a5a194c02081e326c23fa47fa86b9001a02acb1e85e9076a13840f892c3231d3fd69b08849052a059437695f916313fa627787d48a5b003c0208b030a5a37447fa86650b7213747da854e9ba316e42cc859b08ba11647da800d284e590c1da92548a5b2c0c26e8041001e3fa46e8852d1fea45367da800c9feb199433196912c85374600796951f6a37443d9964b00193fa65818041001e3fa431c86630cca3fd27f4cfe916063ed48a65005876a57027f4c00f09ba2c0c9b092e3095e307c1518dd10cca198c0209691001e1374581936125c612bc60f82a31ba219943318041258600cc0f5800d068a13042ed84949ba3003c80284d49607010462a86530db60e647bb93d68ca7010400783190ca62c0c1b68b5b2592373c24d81e325364532581c00f0082194c18c84dd1b9e3fa4331866509364a6c0f18e2b0ea64d842c985910026267c0af8dd1001a0a8c055803316063d1a6e8d5c1076a57046e88265085a073c9618023047e028c1a2529b801e010433286630c72194c7facfb500660ed40f59643001a1b0c2608cdd0f153fa600780410632373c32984dd09aa3fa471681e304e21d647fa51cd801e4d8490b963d2126020c83785a10bd20034051914b080618dc27786eaa12700bc01680a9084a07c427095869fd3003c020865309ba0c646e784d5242e3ed48498013229a1d647f4514d801e482c26e804109aa158cb4b914b2bb5424e7168040a00b18dc4acc0a31f4617a2329c319189e0dcc8fb8b17299609ac32944dd80820ecc26e829b061e3f546a48139033608e411f83491b7e0fc236dc86323ed13760078041061e2f0c04083b3100e4cc48a8825b0066003425d84630bd2178405186db0c6e139c27584ef0a36274431882710eb220f2077c74d0d6e1ebc9e488490dda16e415c89cc808303bc02080ad0c72397a077c4dd008202b431c9517001e03bc02080ad0cc619946828759171e164c4ac44dd808202b431c84dd1cbd3bee3ac93aa89bb010480280ee85db3bec4fd404181de0bb43ab800f0b72214c26e8041052a453442490932372117422c90b926a9444e14a919501463d1a85cc29510923ed400680ab037e199494d803300a60b047a35093852a16e435b86690d722d8c00686630cca02ac0198f4722aa0afc9fc404189ba0bb4077800f0b721d5c4298041063541762148f089e8f59d41a3452d8d861304ae087fd2171137600782ed0b7203bc3ab885309e60a6c6a4830b25ae417429691b92cca117422c800d261604f41a091cd1c46165c2f0920b098a13747a3452d85361ae435d852ca0bb0a6c0078fb51ca614b661a800d20ba5702176c0ef09e6424c007804105da14b414a884922264d0400796650a5a0a5442484f309aa126490b914b0d8e04cc09e8d8124be212c27784e7272f20f4419823d04e5452e206840b28d1444e9a091128e5f2ae4509872f2855444e35d914b2275424e007804105da14b414a80ef09e64b8c7da8e5328ba18e43318665212627c49cb8a7314de299c8898a70a72f27bc4fd89f71852291c889c00d0066444c95a81eb0f1a463ca7b8786a12754f400680330fb607ac8c791550f6612e43c35001950a5c746198a3c8a5b0a54424830b090e478c099800d0d7254cc8e7920f0a590bb61769001008227b44f483a12126) (ReplayFast.packedGroup 6 0x450c20d8495006214e41e3963d0d0613dc307861328f606fc92646838a721d3427b861328f61f441368e1489ef1a64b0b85e2892b003c08b841b092a067c27b868100661a0c307861328f632bc0df4683964a1a0c889815b02c627020f3cb2503ce07744e0d5d300191a0e8aa83770a7e2702340c74d249913de007874d002600cc1338bff09ba184c05185e289bb099c3a687d10046195c0af91fd0395125646787af288e592c63684390a7e502220dc74d001e450c017802d109a106c4eb880f0c261a2c3e888328837233c46085fb288e31b49cf419f822e1d3400791430b1a0f044269429033e196c32e868100660ef427b841b1a6214d220dc29b1a9213dc35c80ab092a461a0cfc00f022e16343a68705033e00c429c92f70a265024307861328f61f4441e82151ada2d641e4c4070871067e007811722861c147fb900c822f003c08b80bd015a321432d865d13ce40c40cf85651a32098652e8a5f14c60814532419f801e02f464289e7062a02b432e865b0c72004c9308d7d22ae27c40cf8261154e32fc55242618a9656bc8179374833f1adc0cf8261079208ec9e583f3023641521e4c6b707da0fac08d823d046e41543c242618792203471b83ea833f1adc5b0837f09721ee49414117801e045c32d865d09ba067c341860f28f600cc1309668833f003c26e86710b8a47dc20d819e992f27f43c889fe98ab03441f94b0b97020ecc187868707e23f5411c803289bb003c08b865b0c7213742ed947b2bea0a6c9858fc88b171adc0f290550f11137608b86390b1613747be458b8836003c33885c50b16067a26ec4dd022e18c631c82ec89bb0a6c00781170cb6394c9858d491a761b14a06441b822e18e420d9566892b13147e484dc890b1adc6a4441b983e3ed424a82a31f45045e00781170b8a19c417c819e87270c643a9826b02be36e2195ccfb16161baa08bc32b18aa003c242947b0c26183c2f581171c5a455c17c832b2c7a06fc27b8393083620fc2f792d9095e18c44ed899919aa4ec42a58a948c634ebc42c8d0928722a5a257d66b1481121608b8485076e0ed459293610bc251040064485964a045c716832b0c6212bc89d8484883727a44fd92d922ae279c13f848d192e2a9c567841b1511325e13f908f13f90e4e5278a3704fe0e4a242cb2526c221242f185e128a6067414a80a901460cf458c8023001a1214a204b198042138c58c4393959a2b4c56894170d520e4a257cb2509ed0cae00782f9065612ba624d245154512be2e2800f0ce2067ea57819f046308c44fd432b801e045c72284af0d6e184ca3d905503ca521ca4c85dd2b0d06fe0b1946c822f003c17c86710b8a045ca57819f06562c0c0df894f8eea4f5a0dfc1bf16051dd69db929d074231220dfc5c50ce252bc0cf8fb5129e0a8c055963d164a21241cc85eb1a8e06fc1a58ccb00aa014c038885d13b626344858775192e39be7b48872929f003436184c12326183c2208d5d13a25bf4238432b865631546a4832b022e599400782f90536171433894af033e253c006813d027234ce1a490f105f5253e96c93d5081a17a42f085eb1a6621644ed89dd1332346ca198e6f22ae331c9c9894f142d39be18890f105e90cae00782f9065538c67de8a7298930814538432b8536394c7da800d015658f42f484bf2615045e08b83991cde4f5a08bc00f022e51ec2f58e6f05f258f49b084f7001a1ae4424827d052a0cac3a9815f0dda1e3496c93d7276e4a74abb86a9072621644ed8e31133229048d48a3c87272aa454d8a8b0a961cac0fa432ba2ae4b64624832b27ae4edc94e9577097612341c98791089a433c53344bba76e4a74abb81e383c6342208bd3610bc6028c2f08b25022e003c00684bb096a15144e04e6f801e0be435b8e450c2651ec82a9499290e4d8426096de9c8b464c5929361001933ee377821d0dd5045e00782f90e0a02a433885c5022e52bc581819f19f6391471888590bd6178a718c9db133250cc6dfd2d9186536d6054960499f700bc016800f05f223044eb860f0c2651ec7da81e5001a463c92a915500dd067e5668ac72422067a665d4af199629ac5338a7724a229c2665c85d13b626344b387749607439c524496784fe0bfc0d7419f92ce2b3208bc00f05f21c1408b819f160631561cc93d6960702a4b1e808702121a342f1419f801e0be4382802f005a203405484af118210e4581819f0bf60e64ac189ed0d6e0a840f694ad0f0a0d1c09f878d06960504500885b13b623fc4398f8919d227a22fdc8c1015258f42fd4b0391821adc3a98b572dea0554a3d9362918300b401788c0822f003c08b92d92d1a0be4382963d2276212414a90a693af02a42f14117805e00b440680a9095e275c08b80f920aa5adc01149d7805e00b440680a90d6e12bc2a286950c2651ec82a81e5290e5aba382c0a905360efc7e4947b2c09137600f839685f318446598ffb23ee0df458984e9167a1a64ab4811c81df4f5473c8ac481cb00bc9b740939c62534a007c00f01ca02b431c80930e0a024c07280ad0c7201040778c5505f213745008eff13ae54ac6e6957493af4824a6d452d97aa212466592e489bb0104077800f01ca02b43328663061e14b217cc04101de126c07291df275503be0728ea90127003c07280ad0cca198c31c80411eee024c6b780ef1e36)) (q (ReplayFast.packedGroup 6 0x274434c9155001a5a74a3d4157801e045c0cf8185037e123491b843d02ae14fc29c803322aa0a540548db5068e184ca3d91cf03ca32bc8ca4157852a450c2968157078e58f437384f71072183c309947b06ef0874a364157852a00bc1bb80f90d321a6c307861328f6212c657946d02ae4f0a1bbc0a9052a1b9c6798fc9069220e41bb947b168255a2296c20312e22d648aa88392c965404139448d852a3ba418591e31a9204cc296440ba4aa00320dfc40b0fb65a340df440b837e003c08b9143033e061491b831d0816371c1e380a901f232d434c848d0bd651ec10c8217041a0d1c4238785138255ac9e989fd254a27ea65ac31d030a067c08b800f228648dc21e840b1b8e06fc1e3810301520e64391851d105636d42f5947b0d1632d44e0956b27a610749cc89fb13b648d265ac31d1b8e07943c2869f108e4cdc428834700aa0bf41a58683166e29a44b38a26966f24fc382841d166e29ac5048a230a96169c5ca4b3790ba259c4ed8a2912aa4e82382caa114e21c14517493f94fa299c51287058a9632d2246c00f0d3220e42f5878d16b22704ab593d322fa27ea205c00f05361c140198539091a20e41398217003a0834205448d8a72450c382829b16b2414c6a389b7081704741a386990bba48946a4840b08dd06fe00781172286067c0c29237087a1c8c18e963d037e1f6c412865709ee17ac2468dc700661fec4e0956b27a61074764898913222da444993a12761123614d8d49010a0bec09c819a837f003c08b9143033e061491b843d0e460c7449f8dc7037e2cdc13982191062085c373820d04fa30541a289c12ad613dc2f5848d27a610743ca939913b6504a722ce8b2aee0e849f44b37801e2cdc29c80329c6f09fc4a14b37863a371c007923710721e345ac89c12ad6414c4db8d4706820d1413e84f7091b4da42f585dd1b6200cc9128443091a21cc9b38ec9083a26246f68b690bde12bc2a590f5154512369db95770fd2123459b922926da291a6a3ce011682002c0198ccb88de48925acd2b91c0d06fe0c28117001e450c91b893f2c7a02a418d8087021206fc4284b478a9607d24e0d00114cd24fe00791432c7a0a6c38286e70066021429c82fb09ee20e40cd88a31bb910f60c2819f022e003c8a1893f07822d1c1e3802f0152270440788c1040610f4932800d2c3a51ec8aa969c93830a5497b853f22aa0d1c925821313812d1e0078117127e0a540c2819f228658f43738b470cae00cc29c8e150ff613dc829947b00d652ca5a3c295137a20d48aa962f0fae414c10e9194927f06149268117001e450c0c28705127e0e6401985391a4e4bda59bca6914e629ac533922b14e124fe382829b2c7a021417d9205033600cc0518ddd0a7226dc1cb821710791a0e5208683147d1b9e139820d042e0d0232bc02f0bf6203a0c2c117001e1d6400981850cb6197401982670cae0c5c42a81cf0d0a091c41d4657822e003c8a191670eb2061432d865d0066099c009819f0cae0e6485b93511076073c28e82fd13e21b9c50089f31f1624fc5398a671f2629c249fc54b13f6517c4f346e794821a0ead7893e8caf099c32e865b0eb2450c4268685107620f48fe86e703960a8420dc21d02d5061600781170eb2004c8b39143083600b41338657062e073c0e89351030a0574b1e86828d0351ecae94657822e106c133802d001e1d640099167033e450c34090b726a2195c4de81cb043a2706a3d86ff0fad1a0608b841b04ce00b4018800f0eb2004c8b3819f2286213442782fd1382028cb0b86811c0e26dc59b91fd21da072c10e947a966f20ec34581e70682092c13e816f0bc2128c59b8a9514d22a5cb8d8b46966f2cdc9b48ccb15460f6c5ac4ccb8a9625ac4848c3fa10627b2340c267001e1d640098657107a1f6c3fe86e70d1609f42f084a30d0229a454b8b4795362a4c5a38a2696b32a945358a2915422d1c5544b379482400c52449c19382178ca3d88a3166d270613387590cae20f412186e70d162cec1a246e7805a00c412191fd06920d040e580a30dcd106e08b8d7908351a0ea3d89c08837003c08b87590026459c8a1841b078e00cc29c84f70c2651ec1368e15042608744db81cb23a20d0220dc1170eb2003c01780a9083603e4341880f13ae2d6434c883310760864a3d4b598d1658124ebc75910991a0e00781170d061ed4b7c493f9482293c51f8a3b149228f45238a1f0182113420e8727127d1a0e00781170eb22134341826d2df11a0e00780a9107a1a2c2f1468193f6168c83389f8883702a43ac9167228658f40438109109a06fe3469604833f003c08b874d033e06fc32d865d083600cc3408683216e08ec1208bff106a1f1492f46838d06028c90787d12966008c29f8c3f17fd1a0e14a8cf30692455411b8bfe89bb08ec41d449580163c2220dc117001e450c0cf81bf0cba196c3a680131afa00cc20d826717fe137405186130c72280434190b726a2195c0e7878d05fa125442088430bce128c4eb4683822e003c0cf81bf0e9a004c6be865d0cb600cc20d826717fe1374051868293af275c5348a3f196a289a4ebc8411f1629045248a3d149652ac3f48769134a257a341d1430066099c426884f0d0a0bf441d8243069209f424aca0113e227a44f989ed0a960e8497d89fa88371ebc35b9084837f067c08b874d001e) (ReplayFast.packedGroup 6 0xa40e341f5833a1a140fa4203801e1d3401985390cb6071c0cf8e150f8a1f44a3d811b21d9071e29c865b107609bc1f0947b0d31061608b800f2286039c0c28031005a071c0c88a0106ee27c410187db0ffa07d40cecc4b033a2a0a0fad369079207d44fd8ec913122da461093b08407045c0738185038e003c0c88031005a450c1bb89f1140211c413482030e4614b4246878d13fa1a3c32b843d02de074c125468f8fd227ea32bc3c926d2195c0fa89fb18463b220facaa10a9607d2342c6af13f507d65508ac1145e07d4523465795922a949158ac289ef0cd42f3448d84d220e429f92c32cd2046c344868f0046079c27b4377861e2c2c5e1963d0109080e13489bd107659a4348884c838f09a4007874d17fe59a408d87d11bd621320c2c117001e450c073831d030a1f6c0e381910406371c91b8657006614e428987fb06ee1c8c40f88270386586c96183ef0236008c4fe84f703a627c421ed369087a0f244d3848d0ed513deacb93e0891b4da4745879515422b04517854b03eb09fc0fa4377822e003c8a1818501ce48dc32b80330a260ddc2f08095109910f69b48999087a312c37383c8887b2a845418ac1148e53bc50a43c9879228921bbce0907ca213a0e3c00f11ee1d3400981572852203c29c865b033e2ffc70a92c311ea1f420cfc26f28f61a641f3884e830b045c007914301ce06140c8819f0e46080c1bb92372c7a021c6de80330a7200a43c6882d20a6351c0e392c306820fac13e82a11096003434994410bd648946d8844313e24da41e4843d15422b049b38b46887b27ec4fe87e924510f265428a3d150e2a0c7558a0a838f008430781c6805314e401481c328f6574c34c846f023659c4011437792e257ec423923728fa17ec019420385360c3c5e182f321e2480a0cfc00f030a450c5c292372c7a067c0438dbd006614e441d883304de51ec3eb81c7aba612c4665419fa46e17ec019853916b220ca0c8c759002648520c2c00f11ee1d340098157030a14fc961819f106a064413789c902ca0a841a0419f8a7e4b0c3e287d1105e51ec08d80a3221203720c8c74d1ada0f243764185907620cc13787c30fa251ec961811b0146037434c960500da08cc32d853482af0c648f88d2a81cf045c007819f030a039c0ab8295091a06443fe824304920d048aa853f0c1e4d0427b4191801e045c0cf818502ae12340738223228606441cc823b0482071c391820306ee14fc415915524be07dca508141087a4da49e989c12ad62d944c88b231126277443a956d284a2f442a585a70caa0d8c20c8b06887b4da454d8acd149e28740bc938286ef045c007914301ce055c0cf8185091a0644120823b038e080c97e90532682090414a8377231e3d1c8ca821d28f6585c34c4377a2aa0cbc45184e30bc9080ea9d820312e21b0c8aa918f0019071e4de883522aa497c8c7801d06ed06460188471001e06fc8aa853f087a18e40c8852d2b51064600781bf22aa14fc14a8190837f0a546798341014602ac8e79194832300c4238883b106608dc0df8341069628044e0956b0322312c0cec1c7158106469e9841d2ade27f20abc0e7030a045c0079143033e0c740ab87db0ffa090c1248247033a371c4e0956b27a621ccab693b71c8a48aa0abc1910c723b2c0ab468386362142318c83b05571a1442641578322039c0188471022e003c0cf81570d0a2134296863082af064431c80e7006211c408b800f2286067c155852d2b52450c14d96651ca20bec11f823906820d240ab88388a5b07ac4b881bf26065abc055852c855720ec419823704c606fc82987d7136e138c2768341231e211c15095e8837f1ecc703844101464d0c296419d853634ca0c8c0e7030a045c0079143033e0c740df872303220e641de82411b8e067428e93ed10561a0c38289c12ad64f4c3738e7905561eac3ca87a921c22f44b1d8a328e0b14740188471005a003ca5f89d10f0a003434f884701562c948c785eb0d160d2c42882fd0e0a2a545348a27216a1142382c93f0e0a2cdc20e805500a601c44a18a7314d638dc511494390ba35144ed8a3114522664a668942833b0ef41cc92fd0f1a2d644e0956b27a61b9c65a82aa832306fc39180e7006211c40c28117001e450c0cf831d2c7a10f4418853f27da14b40c88dc7138255ac9e986e713b60aac0ce85eb2565067601881e7049606740058cb0855729cc5048a2314ea3aac51d4191822e003c8a1819f2c7a039c01681850536280404282fb1a9205bc11f81910d8e10341a085e1069617ac155885d13b626643739393152a5c6cb6146e7931a2664764939285572a1453e971d150e2a0c15593c6887b13dca3d81dd04c620e412588a31bba0d0414d819c837f039c0c28117001e450c0cf831d037e371c21e851d0dce0e6411d88350f1a1a0c5ac89c11cf255aa341ca3b143e48643414e79a6d21c14625841d2732445c65ac9db15ca4e1a373c00f087a14fc0df91430dce2d06345884c8dcf079c2f180a30046098c41a824b136e37740ce452d9d222744006443d9076098ca3d84f6837f00b48a1829b077a58f404282fb047e08e41a08349106a055e05189b681cf06140cf8117001e450c91b843d037e0a542468157104a14b41e3963d09ee183c309915501ce51b2296c81f03862094017865708e2203c07c820312e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61422b80e70c362c4c2b284690b3216842dc8d3112f22cfa2b2c61b0aca1af43e84565962e186c0f48d49109232bc1508b1107224c3c60985dd1909115e59285e312f20e464248d4905424c3ca2541858052061442386bf0d820034055963d164a3f2458b4185830a00c401780e7005234643a3845f188a143468383912c7a115c0058b4f18ba452222bd20b08ad0e4668385eb00520614018802f1a321d1c62288030fb614b422f80e70aca25c45a7884904fa0a8c22b841112b627f41c886a313d230cc5c58a689a33061407380291a0e2cfcb1e8d1908ca34ce0068b1126f134660738b3f006200bca4894412416103a59fc029006200bc30d844110920a841518b112dfa1194a208b3e9a1b384c0f485629a0f061465a949099973d9c5434c23984647bc61987c4996b00c401794410bc1308e5208a450c8a39a2407ca2f04fe291a0c2c029030a58f44bc818501ce00a4407856318461d1c2fd8cb49847039c0c2880f0ac617ac7728c231c4e486c6a4959326fa597439892471a96107441f917a984700a42fdc5fb21e600ca407c1850052308c4078747196b321422d9490990b1c7438c82471015203e407846b08121782407c18501ce308c9ea80291a9221242f18295015200cc4078c4b8e92063438e4c23ac7a00a42fd9193001a30867488c0b900a00ca0c2c029030a2ffe35e81bf0c361f466578978837f00a45928978830b06140148d4910922c440df87470d5f116c94841bf8d5e07a430d80e7030a2c4c0df8d4913fa203c7b187d113d9177658b81e9081e1774add8b939016427249fc93f16b32a643ef8a96927f3e1c626893f154e286c5628acf15120534351841d2a5d24fe3ef8a87158610746f88d168d5f00a449f87470d5d2d1e38d8193026a55cc019493f968e0614073893e92871c8474281352ae524fe6a48849052a2cec435878d101f3dac4f689f713fe2e4c616880e830b00a44a1818500521d245ac884903d22c4422d893f0e3a063421241e98c362c4c58b861d15de07940f44b5980521d24357c8490bc2178c3578b10968f2124ac68b3b166f1efc4354971862238920c2c029030a250e35e8979195e186c59247c38fbe422a0c2c0290e92039c0c285eb0c3a186c58b84411a92212413e82a105460034382893f084a103c0c6825f08861c6c00987db267a1f0a49fcb170812177438c95bb10151f0e3e188f594d21f165388a750d4642b23e1c7c3154e2af47688a4c8f871f4440787c30f8a2a347688a908f8b3b943e28a9f15022aec2a58731083a442a3e2c7c51dca1a8c8458a7d2cba44d2407ca3f148a28f45258a470d4646023e8d0870fa22a9c7688abc8fa31f0c3c78abb0f8b3b4455247c395423b4455b470595de341a0c2c749164a06142f085e30d5f102405483578e3a47f438c418588d62d3c00640e780521ad439e80e71a924d8442482a3001a4c3c38e871928d24a440c685130982202a073c0290e7a1ad41ab963d109e039c01780310a5a12ec22f8185188a2d3c0ca812d100639cc18d40e780521cf41ab884f0d6a039c80695630635039e1ab80292c7a12ec39e86b51b561abc90b8e230e0a3fa437686eb02aa039a382d63d1b960034373c45b08522742357d63d00521cf435a85e3015200cc0c693610bc21c74342c409001912ee01485c316fd0d5e014873d0d6a0d5c01780310a5a195c25d845f25821434342856522922c94219818516263772342c6b51c1e178225dc0310d6a12ec2b285e08caf144c28787188acb186c589853b9a9245c2296c71b0a2e1c721abc02906ae1cf435a852d162e33ec21494908a5b178c0518bb90dd621ac2198b1286af00a439e852d06ae00a439e86b50c362c5c6a4884919f610e4a0c929086af1ad459285e301462ee437686eb1d7250641ab871c8a5b00a439e84bb8d6a4ca47078b25001a574c3e68eb887bf500c4f4431f8bd202ac19c831e84c3113484b4203817a00ca0fad71d150902f61889150815b008430786fe8053003c01486590b6e02b417c80bd170212646e88b62817b003c0148659015a02f432c85b71ade126432c923f1ade45d42f485b71a924644b0b85390d3502f600780290cb202b417c90450cb248fc2db9361017a116461a958316c502f69b0865905f248fc22185b71a1a45d42f5861328f6162c2f480ab001a44ec2018d4919f61c8c23884bb27ad00a6007802903ea02f40568c8513ce196c18a8d191ac243642b2826083eb003c014820303ea1d5c852865b205a413a0fac00f0406386c01481f5208a0ed42e090d924b20ed41db83de83eb003c01482030b82310436d81f48407003c01485c117ae080a26ed0b709ba0f1a27bc6a90ed512363968cc688e329e46df8a4e887b2b4c8088ad087c312d427843c9959a339443943779e8e463c799424b8e5a433a101c00f0052080c0fac1f52089080e2e0861110d20df4589853b1cfd07d6014902d001d0616073845682af51ec26284f6822f0a8c60540e788520032014c00f022e00a405e80ad190a279c31c865b0cba0c548ef856514ae297c52a8a53006629742d387270d423fb4b068eec8053003c08b80e700520a5460c836d062a0b240c283b323be004c9078347239e1d640ab4185a41e2bb2014c0e7022e003c8a1831d030a0edc1d983b5040606446e38033246e27c40fa87fb16b2) (q (ReplayFast.packedGroup 6 0x2cec2f485eb0946039c42e89db13ba263468d89a9169218dc7af4b4990e64a7440a93e5169255da073c0e7149d18de9c4840b0c6e2de2342c0ad01ca0be40148c852ac6061400683910806102422d860f28f610942f4802d0e0a302c67d87cf0d0a56549618ccd02d11a1607282f90f9e4f54014871b047a1f6ca3d81dd0bd6558c3428341044209f414d814102d2004c0e782fd195e28049f5885913b626344f6835f146a289c5199147144932be500885d10e6276c47f82af1847567c4f64685805a1a12605c1dd005a558c11c818d1e121f3c0b482210d0b446c4244637883a2a242fdc7df150d102e437959281cf29e41d0843c815b2d4c01480e70e7a039417c80ad2ca2102c2fd8b252d3a00cc45190f28bf7302c00684c11ab9102eb28801d2ac60be420540e781ca0be401480ad2ca2558c00e80e7081700b4460800d00de4952073c7052c7a17ec00687bb098200cc4028d5c81cb00a407284f301ce1b0435e897901562c940c285e9242e00c42588636830b02ac0c28b2481cf00a4072874301ce102c0058c770d0a00bc3ff8c3b0a5a311438c819525ba0f1c41d83dd1c3d1a1601480e50e86102c15084f30d0a039a609c01f1c41102e01480e50e86102c3ff86570e3217a4232940a8817039427980e700521d0c38283b701520e6420585e9054600342048d270e3118de31b81f101b6463a072c0e500521af4073839917ff27fc80889fc927f12fc49f4b5385422cfe9bc802896574f54713921b10b212043e8887310ea1074a8a8f7a92b321644ed89550ace10743e8493f90062d4a072d1ed01c909960f08346837f143c84e40e581ce0394b3188492bc20032072c02901ca1af413281bf01560616b6b8cae81cb039cb498185005224fc39e874901ca2564150800b0052558c20593db02da008490b8cb092b300a449f873d0e9203940c282a10052558c205803327b638a4879493f81ce0394150818500521a1638283b70815159651d8a4f2b8a488a205d56326dd03960739693030a00a407287470e7a102c3e793d501ce07243a4956302d2159405480ab065e00cc5f5800d077a528439095d308864c3c2f58ee513ee24fc61145658052558c07380e5081607240c285e90bc6138490b8e23098a3eac20485651725102e014873d030a039c20580ab067600348c9856315fd102e014873d030a039c2f485e309c213042b186372796036420540e5830a039c01487050d0a3214054956301ca17a42048b108d0b02a4342470586ae2fac5aa871a8d0b558c2f185e91c4613842608637001a03641518f4724a906160148bff01ce00a45c58184839309244054185acc606144248d490672178c2f4861d039200342048b9304921596122872083931c140064185801a21241c883390c3a17a438284091909039e01480e70e8613ccb1e856512f230ec5c581c90309159607384f32c7a00a43a189790aca1ffc38c846523da00322eec41d14f91596279963d00521d0c2b281c9054231dc01980a906862e1442783e525010726279963d00521d0c0e4800d0722485c84983570066116c134880112351596279963d00521d0c0c282a118ee00cc0548fc906860d2409a856501b6178a2b2c3972366021c595418589e658f40148743039200341c88185081210942f4880101461c6c31b823909de139c41b43918bc2178c054868506ad0726b1e85fb12b2381a0c2c4f3242e00a43a1871d0e3220048fe81f10152558c711834481cf00a407386ff2c7a09940c281c9005e11a42d08d49010507260148b8b0052039c37f81852c7a09940e48565241617741c885e28acb58f401485fb0ac617848c987712d75072637f963d0e7a4d841c8930f0bc62cfc64241858052039c37f963d04ca061490b81c9005e00c42b28d0d1826346429687490e8e09d4568910707dd34660058c5d0dfe37740c492c309ce2b44683c45f2291304e1328029001a482c56fc46515bd159601892170e7a14b42b28fe90dda1bac09684eb03e257222b2c8031d223b7c232800c84cb25e401441c9830a00a407386ff242e58f46098fe9196a072400582a104ca1d243a3846b15a2250c1a082431015099601486ff242e3fa465a93d5190a110c2b289fe8393304c01480e70dfe58f40c292171fd232d49ea85eb001a424c019956303921d243a38ee51c4e486c42c89df0902260c3e8841d151a2a4454c8e8121f907269ea8c850886116c77281e71c4e486c6a787d113b626340b581c9189a12048c6841d2b39072618c818d04ca072265ac73d0dda1bac642840309d62c4400692c31be9304e0c2802901ce1bfc59f85630bf52cfe37f85fb20aa028c89087790bd11bfe5db86da830b039c0148b25037e061465a800d0dfe1782568ce2724364f541a5836d26ba12043e8841d29f62a323e8ca7d15022a248f38a868dff00c428986570962143c65b8749258645c4390456592b6079c65f8457ad3e27ca0f3c457152d06160738b25005217842f180a9030a00cc0f38d3288af2aec55291b715a1079e0f391f72ba610241b78c8518960d0439e948f0f9e56520c2c0e7164a464c95886fe81cf00a4073818508ae1594b1e8563241625e459f8e130fa12e2e1509378967f00a40c285652c7a25e4073920b08ae158c2fd87d1a3da177690b800d261e103c2708637224256fc0f845658052) (ReplayFast.packedGroup 6 0x199432e80290402307c151800d09823ec4373856308061bbc3758f0920aa228c18c912107d21dcc6fe4563a5220c642e18e2a897713042078cf71f610806056840b01ca041c05481e71baa2bb408284bb001a0a8c0299037040112ee0f384c1015a102c32e802901ca041c37f8ade83cf02b420581070cca039401481e7005a00bc405800b054218dc8358b4683cf00a407280ad0816041c37f80fb0cca197401681e70e921cf43a38ad120fe0fbc10681f083cf02b42058665005200b408380a908822c4415180e50dfe00bc32e8639190a110c22d84091dca3ec44f885eb242e3fa465a93d51c4e079c90d887112b21f7c9d74425a39e0d1a205c0e50ac63ddc0568029081618c439e84bb084a24fc0194425805202b407285631eee102c318873d097600cc7bb873d09761d2421295708c6307a41ab866d08ce5242205c0291eee196c205873d097600ca205c65b0e0a308432d840b2b4917ee4388cbf1ebe26fc5ac4563815a18e417cd03313fd0396056802901ca1d0c27981e905f2002c1508c7700661974054810704023754ab18e23182632aa17cc029015a03943a181e909e618e4ab182f90ff219cc342871b08864d5c0b780a30bf619743328943001a130422d8fb10f063b942f58e230f1a080414d8563248d159653c83a1149d158e2b18bb10aca21646148a788ac724244af86311852158c53791b714d518c652084af0b0d17ee382840b00650be601480e52ac613cc05682f9005a19740548943001a17ec2048fb1242e388c0f8907e8bf700a405680e50e8618e42efccdd0e31158e51b91d714f10be63a181e90e0a0be40068033087b0c7c08b42f98e8607a40048033164a20041c9863083d3145428c871881cb00a45c5843d2cc6039405685630152041c00682f903d22f2a2b1c029015a598c4248563001a00cc49e866d261e4cecadf85df2b760d1458b85fb1625177e01496630bb6177c7a6840f167713b49bd493d8c2232cc589911b0bf712d42f34563801a2c941ab8611081232cc88d85e6887b00a45c580292ac60394056843d0e7a17ec17c84bb006602a44a1800d09823ec42b1878303861c3c4e845fb805210f439e80e5015a0be4ad284bba1e620140f5878b0bbe130449e8376887b03940568029087a17ec42482a3001a2c9433284bb08b610a44e88c84964b19b498783568bf710f407280ad005217ec592866d06ae1c14b21930e964b17ec21e9563015a02a44a1800d09822b7e7d885630f061f6c6c14943820a041ca2b461390b221743cf93ea8c1f19b47b883568bf710f407280ad005232142fd802d1cae0c7c3828117261d17ee07280ad0c7200cc97495928a772c44220d285069110f601480e5015a197438295a505f2102e40281eb0f16045c7d142f99a920be21c9c23d04721c6a18fc23f04861c6a17cc0ad037718e4ac940e5815a00a401895710a2a146438c8749109235248ea40ad8052039417c80ad0d7e1b0435e81bb0e860c7c1c98185830a00321c9c00d0ffe071cb1e431f8e86213c35e86c10d7e0c7c3a182f9005e00c400687ff0a7258f497b83c705ce0ba465e41bb81ca00a405686bd0d6a1b0435f884703762edc18f82f9005200bc0df800d015658f4592951b0766184c60c806f247106ee01480ad0d7a06ec18fc18512f106ee07282f9005202b435e86b50d821afc0178031001a02acb1e8b250bd20e641e385eb0a26143c0dd87230e921d1c386928b10e6102c7c341bb8e3e067e173884e815b039401480ad03761d0c3ff85390cae20ec419821928f61a642f2819f2c2d098e3ef89fc83772d4c0dd41bf88d248fa0ddc02901ca02b4131803105f206ec18f873d0f9e070c56f800d015658f42f483b30a2606fa18fc031005214b432b85e10bd2183ca3d80ab25860034232840f0e32143421e8441063e0e4c29d443d8b82127c6208010837700a405680e504c60be40dd873d0f9e070c56f949088173d7c5bc93d5087a21644ed898d271217ec20e814d141506ee07282f9005202b4018852d0cae17842f4860f28f602ac006840b08ca103c38c850d037610966a4819883771c643ed84110bd6063c50081bb0882057c376878d10b2276c4aa89f1084a2904340cc3314d51096ad78cc08377170424f81bb10a50ab64c686d5055a22d2131c4bf10065bb4a3d85e0815b039401480ad0e86250c131800b18ee00cc1c8c0a90f31098e0728029015a1d0c4a18185001a1a041c88263084a102459d42638e86098c5a08c5a967700a4056874301ca250c0c2839108161c641ab87db0152212414d884d0d1a021cb46810892871fe4b28868583ca1ed43c246378542002c003802d076e202c4a140ad96a602b22fdcb7910e63d7c073d18d199502b607282f9015a00a4342873d0f9e1d24ab1818502d200340738681004256541b78033015257dc59d440ba61e48fa073c0e505f200a40568185001a1a143a4873d2ac605a43e793d50e8e1c8c31b88490536039c59d80a9067a00cc5a485eb28f6216411089e1049a2254205929d146a29dc50d8a4d060642c2205c85913ba346c4ed898d102a3d7c9c4840b16f210742fd4b49aba61784110840924612cee0c2800d0e921cf4ab1816905f21f3c2f485e3081251ec5c981dd29420d1231bc0e505f200a4ab180ad0e7a4f543a387490e460d2c424829b0666))) (q (q (ReplayFast.packedGroup 6 0x3a2648580c09d0b16cc4d98ff91e7d3a0609b88470a5a1c6c40287711f6200ca73cc6b720aa1bc40b1815b18ea4a0a107c20f25e539ce61089b3005139a60b7871e9c8b198c2308c849c6f437c16c4e35a32e4bc44ed8a19142a282c4c691468317062c54c47b58f6a38d441a4e298e823e0205ac0e10169389e3d290949c4b120c38f4e238b463b147724e2193b659f270fc7491975386e4e38aeb08b645220c5c18b1535382684891949c031024235470f8e1e335239dc6b50e761c626fed0c1147d371e32192f28fc729bc6e38a7682ff1f8c0bf4df5826a06626f5c1e50f0d05fe0bf91b49bd3063c9924ae195222b8455b4dd1869e3db26e3ca671a2e29c248fca67228e29c2323c647123d30763c98c1c9b7f48349904dbd8d4633226d8c6b52589360e39e86b506ad35861a791d29ab749445334d478d7a1d2426e439587d60fc49618b61043e034c1ca41ff83fe28a26a2c31b1f9d34ce55d8ab7145a31cc5094d319d022a62370c8690dc2219268cca8d153229ec8388a949a1b2ae45488a8129562a7a67bc0630afd33d600480a7006532f665e85e89997228c953404b8096003265ec50f08121e6226bc6b51091134626b84d10ced32d65198a351bde28da659ca5314ba519c52b4cb182c63cc2657c6b719f532ae7fc843b0f0e139411b8836993f004c0e541598d7605643764c7795922a9454394ef14311b866cc9040814f029c3cc432b8d6a195c6ad86eb0dc20caa610c6e303852d1e5a3871e98171ad45fbc42f26c256125f5c1c3208e1f3a15dc2bb17970194424937925cd2e4e08783d296f701944bc4b598e9221325a9c73113dd2d262048e4e968f1afc2354b3b801a1afc4244b2b8e92213a592cbf712f12c2e14e937895bf1c3417b4ad18d46321a50eca79143a2b1c5328a3704ae05341a689bf85022f8a4b3c30513c925661af896681df4fac07749438d6e30f249fc73322f524f601991fd19e9125e2a3849691cb16fc5e945fb9ad6276c47f85fb13cd1f0e2df86828dbf3fe43c38ff90dbe1e2a3a2c3172cb11c3e4ca90c28d1327ec61589e48c6f54dc52f46318dbe070a307d04727cd17ee1af82ae8a77185cb548869208e44b42bf45358b7e49f2279c75116f513764028c9e89ab11ac1ab443996ae3c240b28021087112060c7831111ca3692205c65708120d5a160c74922c908060148b3b038507269728bd482af29549d28a5314ba298420e934a822f1e3437593d481cb20143c540ad8d46422a055c029015a039435f86c10d7a02ac0548107097502ae01481570e86045c5c281c9022e055c27980290e86039435e86c10d7e211c05680ab0cc625e401983bd262d02ae3368e57001a145428585190156514438f8441242e063c1398fab114620da0e4c1170052055c3a180e50d7e02b432c865b21d648dc2358801032e1c7a08bc02902ae1d0c07286c1015a045c0e4849b16ee21344bc82010cc6164c29a42018cda395c2e181990e89072608b815709e600a43a180e50d7a1b0435f8847015a25e4055843d0062200472b8f470392080438f8beb081508062cb859100a60b0442941c99826388caf5419f8d6a11842dc80112371045e01481570e8602b408b8201246d045e01480ad02ae1d0c155865b09ba067c0198117046e316a0cfc02912f203920abc02901ca1af436086bf108e055c0cf83b3061e54e400680ab0881067e0cf81570052039435a86bd0d82211c34f80ad0c7207243a4874709aa198c4bc80ab0066546c1da8f4718321bfc1a593d51c4e4d7424088710bf63dec7af8b59159e45b454344d5805207243a38749033e055c07286b50d7a1b0435f8847015a395c00680ab28a2546c22085eb18320e645958c4f06e638048c741c98052039435e86c10d7e02b426a86630392164442644d5833e055c01480e50d8202b43368e570a2a146438f8bb70331067e0ab802901ca1ad43608847015a196432d8b0b176e02244bc80ab2a3600cc0298c1909a9055e01480e5015a067c38689790a76055c3318ff7053d055e0cf815701ca211c01486bd0e8e1ad44bc80ab0d8202b472b844107321a7c31c89ff16f2467c2b1c9f713de1f0c4fe443d878e11020abc02901ca067c38687490d6a1af435f8847015a196c29d8979015600cc7a380ab00664a2c21e83bd1826045c7e481568a7702b401480e50d7a06ea21ec6111626079e59e9186833f00a407286c10d7e211c05681e7033e145400680330cda02ac2cb85911e8e014c42982c1206d067e01480e50d7a1b0435f8847015a07240188519001a1c7c0558441033e0f1a0f3c02901ca1af436086bf015a196432d90eb08d607260f38beb03921c7a0f3c1e700661c7c006840b847e045a0f3ce650486045c00640e5815a102c32e802903ce1d0c07286651bd2041c054802d1a9210f43fc8dd5213d10f601480e503ce102c01680ad0cba199405481070e8637a46a4843d23da12ee016853a887b1d0c00581990e3a116c2e18be6881700a405681e70e8607a42058c770065102e072802903ce1d0c05681e906ae102c33684670e0a183c21e800c881707a4ad28201900209a462d89bd0d1259a20f3c0ad0816041c05481e71baa00a407286ff0cba080439e874710920a8c00684c109763ec438792170c861e0a100c0ad01ca102c6a481070152079c6ea8aed01f6) (ReplayFast.packedGroup 6 0x53a2177cc99062e0c2c42b80f105fa0afc3a18b7713ee0bbc84f89ea85df1a0439d874316ee2164177878d0ce61af43fc8e8b08121e0a84fd07117622fc49dd89f31ace2e8c4f45095850e2e8a794c3271e520c92849c63f1569422e35e9562a10b25e438c506b953e2aa42f88a9c9fef3fdc54f46818d02419e1858c98a09f2f5402381c89ca30a4c1858e571b0e46cc5df8195237600247285037852a21244bc960b1ff2461a7fbc5eb155217c454e95d326c51a063408c65862e3262340c5eb0d0231943a1857b0af24034032800d0dbb1afc36e4c658e862ddc15f868113ee27b44f48c2d1acd1b762018c648d031a0407886dd13e217b44fa4fbd81e21b743a182bf16ee3d864f68d7f13ed03c634080f10e862ddc710c9ed1aff27a4532d1ab13e903c63a18b7714ca02ac6bf8e21140203c44f54e8b8d7a5162078c90b0b0627b48388e49069e238c4f48ae913aa0a1c20089131d4603c45e88f609aff4b3c3404c9b95222b84776856694cb0afc4fb89f30e862ddc4f68c2d13d1109614a914106f2219c5fe9091019e10924dec9e910ff27dc4f687ff985a27ca340c9f7057f3c2c15f43f58c9a3f3215fc743078232ec15f800b0d7e319420483f50ff21c6c0cc831f0f150fd639d8743109a16f42e08cbb07822ddc1fa80ab0d02124c84246818e8621342de8b77078232ec15f800b0d7e0fd40558a01109e0bf4845871b02de06647fb89eb0726276c16188350f1a216a1fac73b0da61cec3a18baf078232ec42685a30b8216f415f800b0d7e3194221904114021ffc1fa8009109e0bf45bb887f0d021f6c38d816f03320e4c4de88350fae414c10f946d232a41c413e904920cd21fe51f8a47140a28f474590850e6a107443f834b22d65432340c5a3208228044f88681186629c2340c6811866299a340ca6512be1a047e68af78c9a27d2532c41d13162e4486484192666181c2fa8a11209e2bdc36a47ff857e1d0c35f939b109d1b4e4fe86a313f1124e51d9169149d0b0e1a789ec857f1d0c42685c119762ebc5bb87ff09260afc36091e8857f1d0c39d83c119762ddc5d7884d0b821ffc2498fbd109e0b0c15c82bf239e050433982fd0b7a168c0b38c6500421b4c10e869f2e1a20f478582ab0d1617848209037193627c46bf8a5d14a6281c5328735083a35442fa8a58a06f0d1c1a080ff216d40c61cc834120e13ef638c871f0d8206648d78239043a20d23ffc46b25ba00c47de44938e8621342de8cbb07822ebc5bb8673201a31944238493015640c43ed87ff100240dcb468440a06f483cb0b82cd206e228c87681010cdd40c638f81990472091411f89bd2b31353e0cc871e89273c2c3a183c11976403463288470d3e19cc42782fd109a16f42e085a3175e1cec5bb8c9b06960b3402a8d4f092635fe4f6834f149e2aa42a590929a9f29745298a55140e299453093a50f2a40c264dc73b0e8621342de86730b8232ec6a78a5d14a629545038a6514c2326c3ca8735083a35fa6a7c73b0e862ebc65d884d0b8216f433983c116ee421442782fd20d6022c632869f2126353c38f8199006208e462d82ab0f3241026a7c7db0ffe20046a78d1114d1353e6a780330cba1e62849d071050e2114488909320cd41ae842907120d6424e0b7871f21171f6c7b15085947e291c5258a05147a293c7458735083a51aa838ce6d298541ae833890917622454b608c9b94ba299464d8a609d173a2c52750679d3627aa827caad156a1e545585047a18a15ac545841d158d41066a789f0a06f0b349ec8375206714fc9cb406b80d603644365031883a1cd443f500d852e4de2801ca43074229b239dc6690e753a76801920f10e218e42f28e9ca0074f647b14fbd8ffe4bda39dcfbd0d6a1d0c1e08cbb109e1cec201939b18ad40062a989f49ff729e42fa8a689fef242c4f58ff59cda3a6a631c39318b51cee35a8c630e753fb601882729f7b1ad4a3f4fa58cc216dc2cd4f938eb22e3a608c523182200bc1194f7d9f92481c1a1436990b2217426780b906d12e9e72f863916ba01c47be95230bd6355402a8ba69edb291431f8a42974f3db45d38f929efb3df44ed4e998af615f4275843b0012100c74c8083020a16627d1cc2913d13e4e6b589e705620d7c1aa8a509f0324ac4858e5f1e26458a798c59d0b3204147984f339e6608ca7bec90b1edb35ac8c24f639b3e530c4394f3d8b663cf27a6c5eb1365099615082648a4716cc2914f3f8b6614d43b088510ea61d2418b83111e7b3c6c79e85238a462d7279ec5b31e623cce017810518224b52798c233010615ec004862908753c6e2be9313008e00245ae95110b393c1e3d091ac9dab21a43df8d8a95bb04b4773444b829a1ccc3cf8ed4888f111c2258adc95372e0c55a8abf0bda2a6a776d31f13ed167e32f859e9da3219c432837b1b15305e1af8c1696f31af43a48480927348f45bc44558cae1312001c88b1272152c79e8587118e000c22a426b839e0734135816a881f211c2074ec989de18ba404cd4f101215a26a7c54d0a962a72404cb830bda2ad2154c98b231a051c4048bb10d46353c64d961f05520d9c4b588a1051a157a39fc6b50e7e1baa746c3151d193b16139823704760d0275cc38310cd3aa6312904a9b631ad439e852d1b613a561af825721760f420d2c35f0742348406081a513c1)) (q (ReplayFast.packedGroup 6 0x29fc51e864d008e5464617404785260c5c1c18307058e07040db83eb008e2dc24cec97f12fa25545d8904723e6431a4a3ca8915162a0c1028a8491db4d6c29348c39b9e004a293cacb150a254c56044f595123314562435b868e0d0407f83c6821b043433b809709ea251a03bc9f7199a01dc8b389e913da02ac532420ba2ce3d8203bd1f100ee05ee18889e880ef27dc055807713e232248f485eb1b6e27e44f789ff12a627d203bd1f113e247a42f58077148a2a7c89383110b1a2a045958ab7130a2ae203bd1f102f601dc3a48ef282f7449c4f44077a3e227c48f480ab0bd601dc5578acb15462a1452485291b66163490340779dca02ac82091f113e247a4666862d025e17ac67f8a8914fe299c51e8a2514fa0c442c6884f15061c8c03b897f12fa25540a7ccb90ace00ae20b802a80ef44cc086922100ee255c591814f17523a3a03bd2210a42043429391230d423e542b3841711da01dc0a7898d041501de582817b1186267403b88f121b5082e4dd814f0f460d6c1058989102a08bc4ae88c721b533fe904898519fe481c2c68a4ca4132a74520920912fe16344aa8cc5154148266698aa6a40f2a845628cff1581480e4fb89e713fe27d44f7854d19a625fc4c18955215633144fc87531df147f66cc8866a3e347a4666887523db0e844f64981930219da855c9e913f627f413f90aa983b27dc13f85ff13da27d44f789ff13f627f4320872b1f3626e460e51e98156475e4fa863f13ed333605589f513ee02ac3168bb71bc613bc1b98ccd07320c6431780d507e609c44fd89ff0fc221de31f8876a3a718fc43851d18c3200a28e6c37323ee378c36d87bd199946ee2de918f0af63ea4a5c51b9984e25548208ee51a1a202494451b595222a3c69891eaa35f498c5fccbf9218946b635a8c57253e1bb20c1c84b0b661cf40c151a9ad02047a8cfc1ed2ced46562f889011bad3c3e3558f0e927b4bbc016893c867f1afc23385990cbe0d5a0f0c02103c2455419f43578b3a0d5c2cc518fa51a4baa5e0c6ed0dd6058c5e0518780ce188c2bd5185843a059a8c0c9f5223a27ca8b7c63f152145b655b863f155943961db83409c271c6c296880a808f011c8724d65820e3592189c7490626213a6fdc09d0bcd2eee96183b707dd272e6fd87ef1159190e5dd84bf0cc6178406788030d7a384c4e596d115de190a2d6c6bd0b5945ae74f8e5e8baf18fc6fc80bf846a02fa145c2890516221425485d6a2d30024989516389d6036c31951519e3e1e2a634cde918d2063c56b8b5502060bdc23389c688a74abc229423590e208d443a514b8e861d2400c513b8a5217c41e651359da22ee4313837d10d1401e326945a9f4b0c5442a4cb3924e27e25a0ca6d200e28420ffd1a70f6218943138d8b0c22219c10b8211161a1ff43fd80331f4a32cc5a08f0b1daa288480a8a23234e18445158621144e1ec4312862710ce362c10b8211161a1fe451887fb0ffa17ac949884b0e9a1d5c3ac8a2f144a44d40ff864d130944d60199027225b1a6c07b859a9f4b184431090410b6e19847d28b4101ee1a6a659ced5196634a614089ea99671ec48d386250c4e18444338d8b042e084458687fb0ffa00cc3fc87db1e163b5480a8b412526212c3ab8759225a1d343c484c30012002c694884905ca3e944b58845132e241431b8cb313f2249c4f6512d8f62469c31286270c22219c6c5821704222c343fd87fd168200cc3108f0b00de1b0c362800d202a3ecc34d961701ee4cda5a0c82516812c363c38b0d1072103429c84c2a237535c54c511780620f1a882c59b0b724642704c4ed0af10de62bc857b09da2b52097c37910d238240978f978c2e02aa704c37910ce21a4277910b052a001c7048f2300463e5c02492a89c13007406c9100825f0de4433886909de442c14a9105042636340118e0901b204bc880495392a6334a889c5b308c21d1c6a08e972381254e4a98cc4a2170a541bc886710d22df45dc87cd019e42440ad9318a1fb27e44f889e928ca27aa786ca4b228e291a6f0c79f1bad1fce1c488668e0f37845494501981e1fcc28087068e0721041418285110a3c3445687f50e0543b63ee848c9f771edc35b8fba8e831d0435a871ca1cf3d247ef4ed59da22c5476a4bbd85022ef2869c64d19f9338e0a68ce2a01f170480750cb87420bfc13f8c16a1931934614500f8eae403a7c8c34d1f21430628a845d093142ee2be84eb1aa942d606d8634a15b0a4c95043578b2e04141ab4f5793f217b42a68f65263e42b420e8567172218fc7ab50ad9eca27ba5d0c293062a46cc5d08195209d00ae015887098b30e6462c4fbd99320c2c7de4ebd8e920a4c75e92ff09013f2e2308cd91f96143464250a7a1963a4a743c6b51dbe366e947871c98d32b5c233818f0e821ad42968de9053e003414e8d9b1d0e31a2852d16f005e3a5c08ec6930d36035408e509f8c421bdc896886ca06f0c4471547eb894e1fac3b44c418b8231027b9c8a301b61b0c37884eb080a3dcc0114e8b885e15fc45186f0984316cc4d9857b0a46304411986650b31223e6108d1e8e7721644478f2a85df16f444b40f1803a18ca032cc99062e0c2c42b80f100ca16fc5f34065857e27dc3a18b770e763264185831710ae03c417780651c411a068d589e880cb558c35f829526f2003481b80652a36) (ReplayFast.packedGroup 6 0x16e44f389f9208227ec4f28e9f185626245b4895d126222c40bb8283050a27cc2c38589209a03a42e889f483e706740f9884313f21c5c41089e518c22a145128a6721d2294a410c29b06860d1c6a4813d1f551c5e55d8aab150238bc54841f38b4607cc14d8343073227e44fb88210c7e1c5a410caaf14fe322c5474717907a2a54a118a968e2706749b4848326ce45b443d4483915e2c8c3688e472b3907ce2d18da9007a04fe52f8a5319162952029cc9b109e04dc5fe80cf0f921ec44518b5f1c2a014c69489e680a704dc3d887c911462ff4067884f16be38545c28c9b109a036406a8d8d162e122c63787c71876170c0b68e9f0cce3894029845b090611fc41d8c5b169a1c4c38b81f30212386c09f807b80f60032029d06d104239f438f8e4f12d20bac029482190422d348a4810923120bac38e4e2587320b9c7128fb38fb621ea712ce25107530ee3e48d8d162e122c3d88c6f0bd61e3461d4e1585360d0c1df83471f560b9c5a6813d0e3530ee2dc8c3b13de27e4630c9e51c2a31844f34e158d46391c54b4c618e6a053436889911326224c48289ed196629646628a54987716e42c18abb145a284c5408c6114de2b4452d4b5f9936213c426813717fa03543e48d8d162e122c3d88c6f11461e3418d83ef073238542c185b918761f6c5a683b71ad63ecc55d8aab14262a046308b5f15213ece7d98877151d3ece4fc8e4793ca27d44fe89ef16bf1a8c39a8b5e9877246c018846918761c7c36081989c2b170c70a883b090639f438f86c1264538561cc8d738fb63a7c43d4cf58d4627f264dc84d109e0bf409b87c91b1a2c5c24587b118de2ff43c68b77061604bc6bc85a30bd63ef48b585b91936276413e9091028206749b4956b13f21b446a88989083a2bccae34c9b9ae655aa4ecd36920e222dc42288931222326c72f863f1eda4304557483d93f6322c4f7480193d227ac4fd89fd0f830e9ca1145f3862e0b221c6caa30c9a2aba095c12b15590b8e50f8a4713b2281209bc7c110ca219c06d884f109a0e34011904b17322c4c10b883d106a385434587db1ef216fc2418e79008219cc400871d0be621241718137054917ce2f98cf520e218e443d47c190ca219c06d884d071a008c8258b99042e20f441a8e150d163de42df918b090639e40208673169a20044bc8fb319e90e3642780db0042391c312862909ce0f8c9cb80771af20e32245c74d0f82122c427886510ce036c10b83e3004613ac2738d6d037a4e5a245c7c10e9a20f4426886510ce1a2c72380db1ef2008c245821b1ad94416123823910690d5e2dc874708c23f1c28c8356a1fb4c6c4f350e5944a451c513507ba67e40d26d6d297003e035492743b9805a0ee23a7c74f1b5940e614d903905e52be61348af89dbb35d44f84d9b9b361c62436c38310d93b264348ec910cd0e2e1c591fc9d530e0c7598eb91e461efc76e437786ee3aa2714c6b5062e058471481d1043241ea861c467265d41ee0b0907a9e3316e43a88cd908c23c6428691c0a1832c8450850bd80161aec9c042c58c7e33f2035c2c500d53bde36c8d349d6b0c5475a4c5587062ff43e4882d18aa392a73cc8651dee219a5bec6bb02c92d9e88587b7227e2df45b380db1cf142e643388690f9a362a030c0610019412639b90c29fcf434c5464fbb88063a1a7b9c6b70f5e24da7b0c0d11de70fb41f9823b04e93b7606c83151b56392a754c6b70f6e2df443280db0046086c7b98fe6961f1adc3c4931513922c4c03b8edc8f7b1af439e932b192a1edc0978b130dd621aca2380771f710dde3de8865167a13ac7dd413b86ee3d1c09d8b0e97df11ac96e8bee9d37002c3608ee69d1f16fc4a14e3f8d6e1bac3769315139236de81285130f090a8e35b8fb5183e3c241518e3e9817302c78444958a5a1c747739419092936ce412869d01f61a4a480c90110b133fe3a59164999b00bc88b4c2f9456288c50f90c91451241e180849184fe30ac4838b2089130a541a343b58636072c00984890922103a16ec28720923a6a065c29505ba2c7c06542dd852a00c40f58f4706820ef41248b0105ba0b341648fb510920ed40b391850d8616cc01081df0156130a5d4c7850f16138c26143b580620a547da88490b3a059c8c286c32172008426181de85bb0a547a380491ca64532065c29505ba0b1c16491cf06820d1c07f80cb00650b761da829506160d6c8e781ed059a2124361800d284e01241a182dd0066041c8828d6485bb00bc1e340cb8092032c90780af0b66198c77482dc876b0a5460c836d062a473c164834121ca0d1c1d983b500660124065920f160202bc2d9859d0c864302545ceed1ade256a43cc3bd2179189e58986292281182e23481e925a90f16017803107890a3e142828f145a04bc52d41b79522296c55c8a45050e4662023c7490ea60c5c02381b70b7744fc754903c836f16f40db8d8b0c4e0e240e0c5bb0fe506de9b485830b7a00a48208723025e27bc432878d21f9011e3a485bd00520c5c16882930382369c0db860b008d07063a487530b7a0a4c01486710eb20c5c42b8bbf05ee0e640db938b2096189489f92d910f6193496c8a8f1566070453f460b8e9200a433887590ea60c5c42b9437236605741cc8d8b227e21e432692d9151e2acc0e0caaf0c162ab2023c7490eb2160c0978a89150a)))) (q (q (ReplayFast.packedGroup 6 0x285a191c27f007e1d643a1946e85bb20f42634211845600fc3ab87430eb2122c8a191f71bc6218c3c687b107321c4a105c181018600fc3ab87430eb22424487898b172223c4105914323ee378c77292890bd61e340d6856718561074542420b830200fc484890f11e223f45c8874304fe030c3ab8759091607fc80a8eb31c323b949448d0d0bd60d2cb6281ad1f2a17fc75885670d9a0c041fd8fac83ff4da44b541ad9416283c6468a168303122c4fc40c3845600fc3a187590e46122c0618a2f142a291c5388aad15824db41d08ac3234e1ec443391ab10f6036c55b87db1b16189410882171619030e01f87430186292453981811d46297a0c0c03f0e8608ac557914323562ae2061c48b007e1d643a1875705ba215c0d681ff0302282451d817906023fd452880c303f6595a0c0c1ad03fe122c01f87590e861d5c16e8c290416060451c420b807e1d64502814d0456290c3508723228645040fd8a450bd611442a6841d0b5635420ffc03f0eb208ac5018a2b143e288c6bd8a21228646ac51641ad8d4200fc3a1820b04561d64391890d133606b45158a1f144655248d5925b03fe28b20d6c90913161a84245803f0e461d643a1875704160b740d6836b070e28146b5814d03f62d9451f41ad921a266c448890913161a845048a3b02f243d40a68301064606b21c3c90911fa262c245803f0eb21d0c3ab820b05ba48641b58a0505c630ac1a58d8e86d71a84115803f0eb21c8c1938a11074246ac43d87e9142628640ffc5b703fe2142193c90d13362244484898b0d4205e487a814d268a0c8e23c889a85bb2a0c5128a0b14ce28f4542827f029a0c040bc83a121061244484878d11fa330c4334261952629545068a95144e2ef4534422b807e1d0cb368028841700fc3ac831b10a200fc3ab87430eb2122c10585c3228627bc4fc89e91ad6279c4f889eb13ca27b44fd90df1f21082e01f87590b7a4eac0fdc62718fd06067518a3a826f3ef44fa89e9026e29448d58a5a826f15349b4907105ba0a1c94c85ed13b104a62e989f481d328ac2a68a2680a727ac4f989fd13de27ec143942c807f014c8a092c7007e03a487c93aa81d303a401f813717fa014c4348387258e45043d8878d091627bc4fc89ed13ca1cd40948a27152e2b4452a4129883a4e244c9890513ce249c4f540e9909a213c17e803f026e2ff40298869070e0d2c96391410f621e34245966d0b6616fc2de83232a32513ca5386a3025203a45148a0f14ae321c53540e9a89e1a8c2a9818114462824528814d2ce603a20c0c39f13d504a6536839f14b103a647d8d5280fb28645059391141d00fe8b3813700a621a46ab92c722821f1c245803f0a6a01f201fc05322824b1c09b8bfd10d20e1c8b3803f0f621f1c066820b0082179c2f18511098a1afc6b1403f807e213402991410b6e16f4820836b0cba00a432d82ab169a310c019403f826e2ff40298869070e45048b387b1109a213c17e92c701a60d2c059848b025243e42de803f030223ea01fd0711ad61e344fc89eb0da622d4457891716460c944f88483028204940fd89e9116a245c1928327108a24440d1878d05ba0b6c4fe816f01d200fc64f882f0d3218e4830887b1bda272c46d86fa8253014c8a09167109a04a42dc89e913ee27ac8e58e5a830335ac36988b0825304dc5fe805310d20e1c8a091670f6221342d1884f05fa4b1c0d1834b0f1a122c13085c30b061b4c4fc86890dea41c46b588b5108a245c48889e913d60b6c16c8327064a00fc07481290456060446e88c900f11a266b5802913ee27c44f788b7112610742b38ded0bda1c9c55744838daa354c78e4261826e014c434914122ce4b1c6ab87c7091601f20f9ca2114ae297452f8a5b14b2294c31d826080fb15fc88f91771ac5014e02981370f92363458b848b0f6231bc03e81f300ee09c48b3916a83e7122c09b87b10f922c5c03e8d8d00a62ff406788a30f1a120c0f98c9b10024da4820896b132e1a245178a33140628c450f87291e051a264fc88af16461a22400c27d1ad63b141a183dd109d07ce0f98483891604dc3d887c918de2c5c03e8d8d00a6208c5fe8c991f7a388c2418273047608dc89093aa89070bf474f9041061e0f7436d89f31eb235ac4f589f913fa0e9c3518dbd05ba110c734407d826e014c417882317fa035406787c91b1a2c5c24587b10f8e1e346b7884f109a326c410830f093609a41ee86db1eb2120c4c3807d24ee1c7c38c81390331120e6b58483098f289c91e8800890706742418a2f146628ac7178a24890706749b484c70a9a120c4fc44c795622ab45578eab142101f64d584c71c0600cc084859500fa4212410c1370f922c5c24587b118de082c64d884f00a604dc3e48273063600c4016823b03e64c5c4bc839280a704dc3e48b1709161ec463780530936082a400ca951526241c5064053826e1ec4245805319361f246c68bfd01aa31bc45187c703e62004410483da6d221ecad58767083a07d2410c84f06360fbc41e93a9109a20842e1483d9aee246a410c3ef2cd22eec0198e172cca020c2d0850916aa20ea400c7b10916213442787c917fa035458b8c6f11461f1c2dc8e9f063620041f7966917760e6401985371f6620ea0f9c1370f62122c9b48c9b109a168c3e48d8d17fa033c58b8c6f114617ac3c68b8503e6) (q (ReplayFast.packedGroup 6 0x4cac0978b0e80ff3cfc3a98baf026e01fc35c81d70026075407487b7192a1bac2168405161d075e00580091b9e16e422c83110b321674082854e83ab3cfc4f88f3f026e00a409487531e7e2ebc7768e2d007e04dc014807f0d72004c07489fd13f6075c0ea89e713fe27d43ee85ed0b1a480c4f4863d1839075e449813700fe1ae400980e913ce163485540e98ea635f418b90ac80ff32242c680e9026e1d4c79f81a719d601fa0d3c6bb264d01fe0ea8e2d0ea604dc2c680e91e7e00a45d781a1001a00c4016823f08da19aca25934300fd03a67168753175e069c07489f6834f00fc1888dcf0026073c977823b1f1e0a7c00640e9834e003407489e8834f3cfc3a986bb02aa32245ab40e98ea638b409b81ff27ee07cc0fd8d6b1e7e00fc0148baf006a3224009932b13fa069c0a08b5703961a7c12689ed03ae03a45188a352256289478a820b9a3622ba0ebc12913d639b41a6971307a1069e4f68eed1ad6075c47d89eb073627ec0d386a901d222c203fc02900fe27b20ffcd7d062e230a0fdcf3f13e107ce79f8753175e01dc95f41d58ea62ebc4fb41379e7e1ad409b966303aa0034994818916e9075609b812f1e7e1d4c5d780770d6a00fc00584671c9e0d5c6a48c4b03aa1ad43de87b7085a31e458c84f083ab3994405802f1a6d04de35a8e2d0ea63cfc01f81371dbe312c56b8b4f06ae004c9958e291cca16846b18887001904de01f875308c21ad409b84691a4a004c49e831103a9075e4f489e7291227aa0eac9eb0fb606020d3c8fd12520d341ce8903112623ec48988ff13fe2f8c1e9832513ea04a44fe825104aa043c0eb85ed03aa18f420a418195d227a209bc4611e7e1ad43a9846716ae06d4595407f93d632b44fa406b85260a649878d9a80a700fc2de86d710a100fe01f8c81030100fe029806b034e00fc5f285b313e100fe09b8053034e01ac03f803f0eae1d0c3ac848b04c216cc4288f1b0a460b940f941b7807a281a09bc06b026d069e035807f045600fc3ab87430eb21c8c24581b7228610948a081fb15223b945138a9314f62a3c5068a95151a18ec956814d0d421134696895f0fb6262c0d38e7900422cf4273883904e608dc3c3971a836f27ac03589f1007e1d0c4fd848b007e1d6403f8c1b00a600f42de89f913ca3b345de89e680a7014c60d818180d627c2029c06b00a604de0fd89f080a701ac03f822b007e1d5c3a1848b026e28c45248a951e7a0e34029413780d627c401f875913ca279c0c0807f13d62ef464089ec80d701fc01f87570e861d64391848b026e01ac0db820b228640546b581ff1212265c8af89fb042216dc42882fd13d20e9c59089e4842327ec03e89fd1e0627a2105c181036e01ac09b855d00fe00fc3ab8743151627ec4f4820b1ad609fc8fb8de3144a17ac921420b807e1d643a1875700fe27ec0c086a100d608ac4fa813712d6082c4cb85eb0bda3acc3978a80841700fc3ab807f0aba2a2c16e8180836f00fc09b875909160c541c18c5510cd06b617a900b05e501ae09b830f007e082c4338865202600fc09b830f041621945c0855d04561d0c3ac81b7077239e459e84e700d638442c980810b2a00cc883851b104e0fc2035c48b007e1d5c03f81b70eb2157409b830f0e86121c035822b0416378c43285eb1702168c1cc83bb035a1f6c95a936910f645b410882dd9aea1d9a108d65f0c7e34a4515420b8f8e20b45cc8bda836f157409b8b8124da00fa0d6c1370aba08ac43388651cf20f646b441a990ce362473c4137807e1d5c4f781a90aba06b401f87430eb2122c105813706160a4c84091e2826f06b478589ed035a04bc115855d151600fc3a1818100fe1d5c3ac848b1c9204dc89f85eb0d0206da105c1ad030204bc03f822b007e1d5c3a1872304220b747858e9f041508462ae803f0eae2f9478585c284171574772820b04210b7651d8a7314d6294414386a10c9a169ca00421195722a7c350844d130a401c2f5913f1575082e2ae85ed198a25444ae8cad2d8906b624589f9045600fc3a189fb13ea00fc3ac89e500fe27b44f3841d029a2ef444d89eb1322450c8a0889313ee17ac66241a9845627d203fc22b00fe04a20b8d16f151d04fe557854d1529030e556854d152501ae183829318aa01ac6c0407f845601fc0b88b810b66030a03fc171007e1d5c3a1813f0b662f9478d852300fe02040d686210dee427c93481a883e731fc4248d8922ed06b609f803f02e216cc5f281fb1df505c601f87570e86122c391875903f63204115900102e2306c79e41758b3216747988105046615f20b8ca6b154229f45208a0f1546295c6bd8327183628a209fc22b018740044f94053818604fc01f81fb0e4635c43a1848b26d21d5c029413f807e1d0c13f818101861d5c3ac87230916084409f901526d207fc45789971646457c63b87c1150a285c6488a94827f030c13f803f0e860844105822b0eae1d6424581ad027e17ac75981ff02e104fe245803f0e861d5c115818104fe030c10881ad1dca082c3ac8175027e3acc16e41ad9dca0e9c0f9417584fe05d45068ee1152905d6772827f0d9605c6772827f12be34340d6830116423ff416c82db150a191c224858702ea05c40398444827f122c01f87590e861d5c0c0827f0186084477285eb041604fc26383a706460c045058a0f244e) (ReplayFast.packedGroup 6 0x1c745a684091f6107264bc917719ed06f600981cb04da4abc0de84e325463e3494341bd982606f442386bf206221cc3ed871f25ba20ca0dec71b1dce20a421583e0832f06f420d816b00423de2034ca011d36004c9ea81c9039605046e192ab02d60074034884703d20d6c6b5819702ae29bc5358f5d194d01a6500871b1dce1c743ed8009080601a42bf85eb27aa21644ed898d10e61f44438929d2aee4d7c398918c83d300c442386bf206211ac693871e8393072413b8031047a2d1c1c941c9924a097c10b8e13108e0d6c81884c513fd06c63a483110391063e5ac814502de063c4f3805114024fec4f489ed0b7a16cc02881b11212242c5d8835f10b630a41d08bc50f2a4d7a0e7c3a1144507065228645148106ce68f860d2d41029e05385e928364c4a0aec35717d905160ae849b02ba00a40e081e9028a3f1c96f8665169905160558029028a07040eb90710e92014400981cf049a06cc17e8baf14025afc4f0889513ce42c44f641cf802607a40558145005207040eb874900a2073c0e582fd02822ebc50096bf0bf627b20f4c0ab005205140e081d720e235ac3a4805103d106ce0558029028a07040eb90711ad61d2402881b3039a07a60b78baf14025afc4ed890b13d238dc4f341b382ba09b40558029028a07040eb907102d606cc3608d270119075e3a483111b9e2c2c00981c98e72075c63d41c1828a00a43a480ab00a2070400981c90622063c39c8c7b1d36075e10a816a8393279c8388a0113e235ac4f683df13fa27bc4fc89f30182305c3518795083a152c15641c180a205140ae8029015607042e08be683731c6c0dc883a838327e450094b50d461e544f889eb13ee279c4f98281243d05760ae80ab13fe098c7a889ea832f288c7c38d11144105765db8028814f002401780a682af2b941af83df19f1051670f802880a3121c0ab8b1700a2075c1c4814502ba0c5c9c582cf0532440a0a2c48702ae2c5c02881d70a6a184430e803f005202ac0f481c9028a065c0e0859b0b322c0465e41c18712212c0e041c986160a4c58581c910921c3494541e98022121c0ab805103ae14d4308803f005202ac0f483c5109225e42489533181a3944945920f0b861c546df85e88923055c243803f0156184429a81e9028911560188d4e878b0a4c0a241e980a2075c243802903d2211c035c29700d507a601f848710921a7c0f484ed02ae01443088535015612420f4c197090e01440eb8535005202ac18582932a662c2c0e48807241e00241e28798832f121c02881d70a6a00fc01480ab0cca198c01981590616065c9458293161607220acc9fd0a7627fa028c1570c36184430e8b17007e121c01480ab0e7a1ad43e686eb02b2153c008884900a207a424b8c851e32100c636405180a2100cb818c8480a3115400680510bd1125e72b81e91cca321438d8403138e06620ebc487015627ac2c9853502ae184401f8487015627e44ff861b0052165426281d713fa27c43ef89ef015a27da0ebc0290e92075c7e384610b72317433184968b2b0e64838944f073e0c446d287df138e2bac47a45938a6a055c308803f090e02acab0453582ae186c3088b17189e2e6410c8535062a055c308848700522edc2c3c0ab275514d61f983eb01f2441a0a2d071028a14d22a7c6b51c1d14ee8389010828b41c426281448a6b29848088a6289db00fc24380290e8e3f1c0cf8e44898b4044a5a449193fe27ac49c856314e23d7c688440b949a3c3451e41bb862242ba0abc40b0012121c014886502ae1cf435a87cb177211542624157807e121c014815701561b8470f886510d2087c67094b72a6606ec6ca4157807e121c01480ab18a6313c5db878d1b3221a46038d9506962e6459e84ed09d2179c7d88d390116484c42481572a3e4eaa0abc639176e14d45db8c4d098e35ac2488156898f0c3c56f8b8489231a7c5db84c7170a124229acd0721ee19b2248cc4d0921131e34f87230e1a124418782f68923124425785ef074e368448b898d13f221ec368814d1f0d124645a89171b4227a2205c487005225e420580ab281e102c24884c58bce03347c24491807e102c2488d991abe21aa248c40b090e00a40558d391676102c24380ab1a722cfa205c865007e121c01484e308161cf43e9821f10d1102e2058b4912d21152245c4671c9d102e289880b2e1a00b44bc840a890f079c6cb44838142003223cc03f13fd079e7cb80ab10d22c4c0f3853a88a34afc6c687cd1d411136501908f146510b6511827f08591116338803d2a160b1452c442d9412423c53a44258dea10565118f8918650f4639b841d07a10fee13f83d9860a06921e9c30515ce0d7c22589da87a31e7c39d43bb82822d5a0d3c753034d0ee60a689e4873b2e0c5fc8d20870f126c01e4377874e2e921b5d31f06c3159c76e89f8823300bc08c8661252d0c9e9a383e5216a4c02191ce3114f10c1eb418acc85cb287456942dd8bea3a5215cc9291f850a7e3d3836120ed09864f6896713cd09462468f9f21fd08ae77589e484232134854885083ff29145098abb2aca2af20fdca3521ca28ba0f9c9fd29e627ea0eac07f12f604de5b3837681d31edc03f8baf192a03a409b85b310a6307c15c813100962c447f88e3e826f1adc3db86eb192a4caca23812f1f7103a635b87b70dd63254217842d080a))) (q (q (ReplayFast.packedGroup 6 0xebc14b85f704a62c142fc8ada84a7094c1b29076852f0eb442c83cd10e2277429288c51a363f6c582425b84962a141628a7e8497092c2f585f1155e49cc54e96630b663ea4006424b8a5221641e689df0fc21f9c3f2886f1306292433d8df91f4d06963db878d0f5e0274033829722ae069412d8565184641c494e8399276e400c3f0824b23a629bc156911d14d50ab682a86230f762c246e591ba84b70f24737825b159628d450d8a4d04c205e4156425b84b6287c5028a490fc2433a12dc4151a7e01c443a863910e62d7412d41a5a2ae27fc23b83c91cde06945218a1f140a28fc90c82dc834b39bc87088731f121f8413f8a17054a069223bcc23092e15949db90030fc2092c5348a091476299c7fd926302f20f344ed84772e21125e2b28c23276e1f84801824b14d2282451d84e31ff6498c39683ad04fe05e41808871243a0f344ed86ad0d5623144aa890b110215b401b91c684971f841d0824b14090a5e3d787b700ce125c3c6809d052e4cb403386b70ea23c24a9a86ee852f542c183907128e60a5c9a487e11ec513b65248a1714e641cc52f44e394da153453444dd9946331c53344c58ea23a3a24bc31b139d12464438086890f188c8dd43df9c9227b21e2c257214d0ea63268a41074229aa033c6b72ac6027482a87b90f5e0ea403383c51d1a0c545b08293059e1ba42bf8e3d0c4616cc11d43c5875241543d783c505260c2c1ef43c5a0e20f149e683e18b661d843718e3c878b16f48c343a98f6e02743d7878d07c20a4c2439071078a1d4c1d443c5a7a20f1442744878f722d8418a87bb20aa1ebc5bb87530dca3d8416744538c7e2aba20dca130c7e28421f0c7b7013a1ebc3c686b729c20f141efcd43109d0f1618a830b20e20ea61838297054a0f842fa8ab31cc22962152d34915290a5e42c887313b627847b4890b112a46f43f08a5f1492477450b425b8fc20e3211dce9f29fd08961f9823b07d903968cb89ec81431cb4508409d8f760f1403680630142027400740a180c601b41e287bb0d6e028439e809d1a2a039418a8fcf22a6003437385c281cb1eec1e28063013a1adc68a873d014201b482a87b9109a0f042e186e7001a0a5c0ad909118ae11fc76f87db0ee23a744fb409d8d6e0f7c04e40a18d6e0284260960108ce5704adf80e481431adc04ec8490cd244da031c6b704b602743dd83c507be3f44957806d20aa1cf47e0884908363a0415280a100c657c42bd934f075219b204ec3c513d601b401e878d0f6e0f1403687af04b627dc35b87bb0e7a106c2e290550166351c019809d16fe114c2e186650bc617ac500885913be260c4ea891313ba346c4ed895513ce27ac4ff89ef044a27c2229c06d04b62dfc1e289f719fe16e48e58e76883712fc40191510a590ea682a809d1bf6178c3b892771dbd0e2626e8388844b17f42d5852919a63e5433f864b0c92106c3f383a9103208943b6441b95b63e9c466839f013250c212dc7af13fe00a43d7806d078a1eec82a86b7255e0f7c229825b2b823efa12dc41b14be28c49bf801910ea0e64a8283a70632292412d8fc488a71eec1e283df255e1edc036905500623f0423684531cae4ddc3dd83c507be415495785e3014200349de808b0f1a121c52f8a3114920e9ca2644878f760f141ef9055255e01b420dc41b1fd5114e2d9934f18423edca60441b8fc221c457486390bc63efc05081c1277a00321f0ca99247a2f6454a43df898210bc229406d8f7651ec82a86b700da001c00480a10bc653d48dd86590cba00a439e90f709a901b63dd947b0d6e01b40069193098248dc8dd80290e7a0c7c072406d87be01b414b8c1e87bf1eeca3d87b90d6e2b5417780290e7a3a04424406d8f7651ec2f385e329ea49bc3b8865900660f7c014806d05dd0f7e00581931b6101b682a80d10f7651eca7a87b90f5e01b47e085bd26010f16055905501461eec95785e70982531a1c4c033100631121abc84705ee04e48ae423b84764b8212ecff91c66447c3c141ab84fe1a84180872919c505de394817911be24244cb81ab213605dc280825c855b3a248984299a0c60ada060c14d018109de3228951172225545e4897d1b26364411a8fde84d709fc0a68f7484cf301415740c181820d7c70640e981d20142131c00b08ce3a1a12fc38107d1067e0cf815c812324cc49a88e7115221f400d81f90c82156c048425983d21d7211ed2af0af215ec99c843115a9044e0898ab8845b05142de89d703d10856034868e831f37340c78ca883d301440349044832f1dd443a418f8c72110c96a40698e9232ec03440c7908e34f44bc40698e9205145ac85b30b7e004c0348319031e062424d83cb0346065c0e8814102d607dc2d9805127aa16f42df936b018e27fc5a989f8818f16f42df85b30fa227fc2d985bd13fa1f7c06381bd956e329c55040c78fbe46344c48b2313162d144ee89b910e642849f888592a1e1e4c11680c704b1065e0a28b590b6601a4028849b0b7a09349b585bd0b66065c7c38a29194e28b20cbc05127aa16f42df855d032e3dec55e8abb15022adc39882a92a59065e4fe8d6723ce27fa0c7ce9b04d501a60a28b590b7e004c2de85b30e9201440c78e9b03622cac034819700d2004c0e582671d3609b40f881bc83932d3438f41bd8026072c13692af037a008c0e4871b1dce) (ReplayFast.packedGroup 6 0x238a2c2ca95152e29ec3958d1889ab16144f34193892a1f04018802d032613546c184031e111f0677884948f7b466c4fc4795883a1e54999898f1cb91eee2db8b808f73006451147b18d7a35223d7c9db1bf2227a3d3c5f10aa646543b2921c837b27a41a98b851702126c3a185b3037a1e9c5098a1714324e8c50741bda6ce06f23d3c9fd13d22e143a18b810b660d4c24d872313f60c3c3d387af145200f4b0989eb13120ecc5b48f531fa91ebe14991b1132e328462c91588f4f1fa4470479993162ec4367885908223d323c9ca831416299c2ff8a248eeb197c2d847678cc245fa39dc4eb22ed1ce600f853f09d639fa397c5b306163c6a38fc1c31a3d1c562d98bde8e2702a4576450f8a2a143c2f042f1996e507417886bf0e411bee2d992d10c351bde30f8d548cab19548d046e98526583a373c9fd0f2a27e2371cb6107da0fac08d826f004503f637180fd000d1b8e02680fd001116be2d784690b311b862d687b51e3d1b7632883a510e91b5e1af90c683af3af40eb46d3862231a2365c09d0d1e083c37646ad861e2152240c749090202bc14e8293002606c2355c5ab16dd1a5e2de8be68d1f1af47e846898dda2f040b1815b090d19a61858293032a19a233fc2931616212435f94208cd30bcc5b886658206021232ec5bd17be26cc8c38e7f09ca1512320c73d265518ee3a3815c815f02bc5bc446188c219642cc46278ea23002312d41d0a45151e21a94d50a8e3004379802116f918767699115227d06b672b8d870359186e2d98f9309364fec5d34611a62a4e522ffd5b515c9052e39887a302963d9a2fdc19500f517be3f383a310e5169e31c859727c621c22cad0551781164e3c887df227515162a285090cbe1662282cf370a09153e1688f8082af0a9c0ab45498aba3d5a29dc55d101114d642b96be8a031ff465540ef90ae03ba1ffc6a107fd138e4e38afc89770c1474a44ab80161b7224bc72d1c39069e00581a688ef1aa43f54445814a12ea20dc5a5236d078615081e0882b31947de417f8e4a05fa1f8c29b10f10fa62558050815f2bac4e3409f9eee0142006c09f0019013e027800c809301240064035806a0032004c009015d021e0048086800f001c0574083800e020a042c0070109062e54a8a552236062a1f0c9f113ea431c50043c9942217d450643959ff629b21b2c9ff13da279477589ea847702743d7823b05590c9e4f682dd90e60e844f442ad93e627fc4fd90d313e909d64f9824fa16627d211dc7b714021edc04e80c90476019c3d7878d153621644ef898319123bb40d291b48477019c3a98bae8193019c3a9876100ce1d4c5c380c881a72acc5579273153903264fb87af0f6e02744ff806701921e3450089f313de27d42f8863b20d103263a98e8e80cf08ec26286b70f5e415404e80d30476093c6a480c900ce1eec16e848704ea0ab216ed43d04b61934515801914b10ab600385bd0c46415c96a931101a2142434c427581a61adc3d78d49019218e412dc8712a3a5112127c7af20aa034c11d80670d6e352412740c98f5e1ee482a80d30476019c3dd830f06a603249df85b31c7a1b8c429424f87c24efa11dc0d30f6e019c3d786b704763524a1f40c9861e0eccafb92c3019240e41f4423b81a61edc04e80670f721ebc3c6823b146a28ac5188f891406289c93188730e5a27741cc8d1b091a2054511824d061e0e5211dc0d30f5e08ec4fd89ff013a1e348a287e1049e433c4f2424f8fc23afc6ef90d904973a7c438423b81a6027403387bb20aa1ee43d7878d22ae08ec54c8a9528e62a3c5068a7b0fc2433c89d8a6915220c3c08d92c31de508ee3d7915701a602743c686b713ea498c4ee8d1b13f600644ff823b1a92281a11dc7e105a2433c40a824f13f603ce2fc801910e621c40798922834b27bc4fb91d71e2d034e06987af13f653e443940d3834a1edc04e806720aa1ee43d786b70732092c11d80d304ea3bb415692c31b963c2421c94470806096c2a48a9b0f1a042c06481152b0e07ac3b980330a3618e416e885915a633f456642dd93be260c33c89f684eb1ebc033824b034a034c1cc823b20aa046caa7825b8f761ee43d786b72586372c1f78f0904ea3cec11b94470f15034e11d824b07320694033809d0f7641543dc87b70f5e1e3435b86e301a64b0c16e811b07de09d411b8ef32242212c12d42dda5861e3416e83ef019204541a19587162207ac3bc8033081e118c4ff8e9f04f50b7654d82751e7608dc018802d06821e2c3358c7d094641bc82089ff1d3e28044808ea481a70e6406982ad02363bcc1f7884b04ea00c44d18dac81a70d2c85a80d305ba0fc442593ab064e1a74285869685bb455c1268275006200b42a282dd0d3a1a642db866e85bb4144a85907714010ab601e9051088a296a11dc067034a0e643a882ad013a1ebc77785c10b7208ea156c7b90d6e4b0c6e58297983e4174588424b898a06943db809d00ce415405987b90f5e1e348ab82970496554c4e189dd1a3653fc7b680f310de106c1d396071fb63d1452d424b8f5e1ee482a81a5052e0e641e58067013a02cc3db878d0d6e4b0c6e5824a852f188c2de825b823640ea125c24b159a2ad467291d3157d092e1258a2b1f12094e8e98a2c8497455c1298a131436092c5054253a2ae27fc12d8aab1572291454087e1075a)) (q (ReplayFast.packedGroup 6 0x1adc3a880f313d64d8414b40f3a1ee00f2050c751060e028407986b702ba00a4033c75100ce11c2079c3e901420c1c6ef831b00223dac47880290d96280416889ff0f721fb40798a690cba2a523f6ca6d0cba2aba3dcca750cba2b22079c5f51a12276c4cc87b9141229cc39687ed01e51ee632e89fa8d9728dc5118a03146a289c5159267146628c49318daf21d9028618380a11ed61b2c05591808d973dac4f58d110f71028605087510d6e21bc01480ab0d9521be183886f13d61ee4a1e801914561934751486f8d6e3524050c3070ea2279c18d801913d602ac0508471233608ea238c6b70dda237c37540a187d20c1c18d886f0b823f3c05043078ea20f041838f6b08e223860558f6288e30c1c3a883e90782004447088f10143240c47a847101422aca481c4711532283454a872d079123d623885f5100227fa478c7510d6a3f2a470c75107820c1c7b588e1075321cc1d4900291c30c1c3a883c12b2521be9008e9f2b250c1e3a883c1060e1abc60f43078d6e019c3a886ed0dd6058c0ad886f0866008c2148ccd060e45540068cf2860f0fa435b80670ea21bb40b1815b13d60c1c8388e6f0f0a1f6c688486f805240949ee430793d600a40e98f1f24f646cc18390711cde0d3c47091bd15322acc437890891c30d3c470892d142d238612b89d32bfe3d8a46fc9c9086610a428943e9a4021d4446f83e911c23dac816824a91c31adc64a87b713921bac6db878887d3237c1f4858691bf1d4409788df2482014246fc12f0ea2237c7b58b7702b230342dc918091bf1adc64a87b7262a1bac8128433085200c4888851291bb0a6c2be84a11f1a14dc7be83f12611236e6c6837b053607947298d49068e1b14024857c85330534182835f1a4217fc13389db0f560a1414188ff053244f2357c2930d5e44e2464c10518f9230e21794c6916f1af4a484591a18e1644862489f8b662f9c38a8f1a901316cc96a859d020a20220d5c1ab132d226e07f80068a271e143c485130985224e3a390448b271084875874713d627fc44985c10b2624b44f6489380321092307c60f005119be9858340887f00c4016866e884315043ab85c10022403c25084030e72108421f86970ec24292210c5c11dc5028601483c901422aba0ffc1ff1571024604884208a8f0c5c715411f8022151a07cc31507060fac1f980f9221a047a2fdc30f2292341c22d92f9138e54e417982f50bf600ca448cfcd2a4a257a443c5bf263921f653e8aa9151a352c55048798dde04b478441fb83f627f239dc5b31aaa1cec2be486f9762431a27ac5ed09e921ae2d9868290d316f45ef482994da17c453c467f8cfe54ca402c68f1f6e3fe421d94950c4a008472c8e571f391b4e14d8e530da51ba66728acc8da735247db93ff28160fc42f3905b0066499469d459394e62b2c6e98a1704ae2134578875114620984560814d0b2640f476a834b13d654144df459395964b6498d8ac884c729345258ced1491097e2db923f0b3a19841d841838e7a098a040c86300521ad431d86d304be02044ee8d1b192e060a178c73d1db1060e4ff89fd13de39ac4f240818b6602ac4f585b7001e215c2dc885d10b20d2c3c682f12a42501c9ea808124f2060c35a915b0dd50bc62d980ab0b6e003c35e82f0865727d412f88630b6616dc2dc85a313de0cac8eb8edd13fe27c44f28cd313f21cdc4bf897d0b2625545d889fd218a217435b8055069649e46a4954e8b230154414432b93e215342b38b9112fa0692178c5b70b66003c2c888690d1e485c3658dc684bf16dc4fb4081861e097c01780810dd1097e149830f001e46a412f92f92a7200ca12fc293061e02ac018866308d216846d392e104be0bc428985e5241e484c1c0927884bf0c3c0558ba104be1cf419594428b2316cc2db800f10d2164440295c123261a3a434c5b30b6e003c100868f08ce27422c8c6bd0e36122c38c81950b225204a6885e290c716cc2db8fe113ed20f635e8849227201ac26084670402103a414c34b24f120863fc878483af1b4c0eb480b8fbe4582395cf8d1ef9078e39581e285970b2c40582ce8223017c00081108a8f10d43a885bf0942127428485469017211c74591388e1717c4aab46f796622c8232ec9fd092e27922d3c2572a1e27f22cbc15f03950bae10283d3142d0b962db82e5247e167433082eb101608cc37b42eb85ca48fc33085b70b3a1d84428865d0f760c44175875d0b2e187c311869d0afa45dc2d3469da37e4794a6045978b6e26cc82b92690d3a4cfc2a242e58b6e214417e87610cba209c02a870b0f760c443b3875d24d211a42338711252e00cc4e3859705f60e641de89eb05ca41ec4d942e58c420b944fc89ff0f3e2082413c5b7207d1c2e3b0865d1052100c81a8c11003e1c2c41348298b6e1d8432e8f1b1c7a1c2c2338827a3ca012c4244821a146279a32ec5b70ec2214432e8be5062e187c3ae880b0e16430a405c5b7247e1674330880984660ec421d857c900f455406543c9a5b220041e48395054a095c40385f5186628fa403ca431562543c4ca8f029003200451d8a051492292c9da918321d920069eb93b7074255dcaaa8ec08fd709fc1d093f515c91f4e06b83448fa3084c1a244259462109450f44978f22125a3e5c3b108d90f1650783c5154d1f263cf91968f8f1e4487647c18bea) (ReplayFast.packedGroup 6 0xfdc3af84db1bfe2e2400d8915050205040a68147114a222447788d10652022c2f186391cb6034c7db8035013200941d581db0ed9034e51d87e7140903165d880c5299e27fa062cbb106aa21748ec84db0f1a02ec2ae88fd050207f40698ab9156e2af46f78fff1cc62aec3a986b70ec21bb454f8141056a0314869855e81a707f45d8835510ba17ac8ec878d017623f4140831d17120f8473187530ec2034c379857f086e10bc2b086b70cba1bb472c8e5729d515865d8856123b24ed47b58ae88ac327fc1aa8bb1171221742f591d90f1a02ec47e8def0ac22abc56490d71fa515861aa8281063a398c3a9876101a61bcc2bf842f1fa649cc55243e197620d5442b885d063a2e242f591d90f1a02ec5568ac1158a4fc464e90d71cc6537c9698805136649cc62441fd93ee27e44ff80bb06aa23f435a8bb123b21e3439e86ed02820a0415a885d0c06136c2ae89151bde3ffc300888911ce22fc08840bb976202ec0fe90bf13ed07f605d83e100522ec41aa8857063a47643c681fd0d92533c9ae8a990d7a1fe43a186e10f0907f65d8835523b21e3401488fd15261cf435a86ed0282354c17e919a817727c40e283e1005223f45d88b9113160a0415380bb233607f4a67856110aa168c2e085b71dba27fc4f789f30322152c66089e5083215ac4b586070e6a3cac02c90748ac31d0c4ff41fd838a0f8401488fd0f7a02ee17e8319061e2db4021814113f21cf435a8c5721ee02ea0e2c01b13d902ee5ab800b1f75010e63589e4803724545d8828115ca0e7c690878d0eda4ecc0e981fd00361b2437386090ac2010c54a80290d421f54547404385022ec46908ae50f1a24541cf876d03a607f400d86c90dce182447e89e3276602ec26d8919054e0c742e485c50086157c33881b680870e7c48a8bb115ca006c36486e70b920a046e893b3011634842f5905b0b8a1e343b681d303fa158405d84db123223f41aa831d0eb21bec31b85bd0cda27ec06f86a112d6227402181c48c6f214c2bd82fd1bc917265d88d2115ca1e3448a839f0eda074c0fe801b0d921b9c2b093b307961b2c36488fd05020a9c18e8b410c6e172475646cb83fa0c743ac86fb170e1b2a37dc7590df51b2e74f8ea28c1315741f080290ac31af441043e197620d5442b83e0803707f44088bb11a4224541cf93b301762b9426d878d0502246447e88570ac22db44528141135a1eb43af86e71e5e006c2ae802922b20a9200dcbb115ca07f44088281122a0e7c48c8d2109b64ecc05d88fd0ac222944d687ad16da1db43b188d9024a05440d1801b12ea2ec46908915073e4ecc05d8ae509b60a04731896b0ce21724304456185fe259c4f4858d13f107f65d88d21122a0e7c9d980bb15ca136c3b68281123223f41aa86cb00722294450889d11de22f4465805f0f82158404c802503fa25aa365c2b1056a0c1409289ff114a2b9c36547e79a561d6418c82710b7e36e23eac5c912d51bce02a82b502824e5437986b72961120635e84808c6b008400e86348f734abca4d8fc916022d7239fc4270e3b46fc2be463da8a63c842f345218a4218f433b46e985262c7a32ec6b70cba4e522f0cfb10cda1782365c8d902a11abe31392bd1da5189eb5288648bab036c06b8dfb098251c2289c60d1b69120e00586c50a25058e10d8d2e82b71adc9ca820f1fa2056c4248131009615f40e1884c82b716cc35b8627272a4c5425f820f08d627ac25c85d50cba00644f3816302b6120a32ec15502be120e01184832be1175635b9395262a12fc1078e5722221e14406873d23361c74a2c81b506350c1e030830709d33d94822430780c20c1c44983c0860f018482284e9060e3a7c08b8e5f21160be2274c11700521d1c35783c10baa2382183c3070e8e1abc27485d5963e3daa274c3071eca045c3a383c1099723841d4c3a910e10c1e0308029060e27fc43894af0fbe1ba43f0813f2692285c5578ac10f3e13a448089d51262105e20b85d0860f0c1c4ff441f8f5245e4b0c43078c720184a578117064600a42e0867108ea17ec6e0865d0d964d2450b8aaf15821ccc328864f0f3e13a44ed89dd13aa255468d8931198e20743f388a915b6252c295841f0996175409f83068d97018408b83230fc21b2c6198b028d970c2c61a91c92d1a46ca32ec117159a557c1858c3524a627ac8f181332ac517ee624812b071a19341028ab4822f24ec08b44e9840a1e7c9a48858882f1e7c42c89db12aa21c443a82350fca03ac56d8945060e133420b84ac860f24fc2b680391efd045e0308b770e8e00a4183811687173fbc8b684710c7e424c1028aae860f0e0c754838b1d91045e030889316ed03ce97c8ba080cf0e645d040618ea2028403380f3062a377c0308117060e0fa674f9566860f17047d24117814203cc18a8ddf00c2019c32e40618ea203cc050831522a6377c1f480671ed600a405586b521ee3f3c4f580611d0e110c23f811714020c1c4fb841b13e10c1e5748a4080c31d443578315235a058c030873f0bf613a43ea40f381e6019c008830711e2197687b8f6b049511c6559863f15790c1e0338f6b01421d445c29201060e28ac214d11d14510c1e4ff89e920820a5e13f81f280cf0284a3b806701e700a405580f313d5019e050947700cd01863a8831522a610cc2148b610046018493c406780ce))))) (q (q (q (ReplayFast.packedGroup 6 0x363225ad4210af5123e29489ee890f200c3c5444593de107e4ff85291302328a206c0311092475429643eb83624b4c0094391a94259ba1b2c9eb073e0d92165c2cb0e66319a165ca1b0e522b2a159c9ef0e6227fa10ad3971ef23fb42a1420d8fb637a20f8c9ef0e6e27fa083cc291411041610c859681ef05848a783171a2615d416540a98fc213e443840a781ee029c082800b056602a401681f10c72041c9748441108e4adcad4959310e208540cc8743173d07c601680a901ee03ec0538513020a178c2f48cbd0c3210346a48087024204241cc887329261f6c7b587431c9d03eeae08cbd25a903de08288c109821b0c7d892af03ca526410f907e814f041400582b30a2602a401683b70e260e44220884701f60a6c2f195f1197a185c30a836f2b0e084c10681f101ee029c2d083eb063216fc4258f791b364e120f8c3b7015203ec2f186152b0e107caf840fb87220edc3898105001602a407d863d0afe07c400e91be81f703ec1db80a9255e1854ac3841f841a2eea1c8c3b7020a02a42608fb1250e4abc0f2958683831b9c42c4105815204142f186172be22c447e483b70722079424383750a260efc08183990bd60f0c7da947100aa280443a81c1083e180c4ac8c2d145904161c88b11020e0414a4d848f1f610e4658880a9005e0e4408383492afa1112247c0a906863f2425c8dd50baa008a0f8c00b005a4abc0f88fb10afe41fc25a8b1301ae4b0c1cb42b3815200b49b082b3255e57c47d8810705a615fc24784b50982008c0f880d720fd123e9b094c708890b4e21794c726710ace05482b3085e2c44a6394631f910ace9b080a905663f24423829519f61d4c24786f1043e1f42159c0a90732041c2f182b30e7a1d343bd94c527ad0ace0178cfb195e1ae41c841ed83da5a12093c79d0f362272039c55d0b7e27bc4fb85f10b5201cc4af8c27176225fc42e870b0bad01ce13f85f10b520ebc2a985550892436c323807304fe2fc411a856105a622b447f88bd110a049c75382b306ce017a2b0c97f0ac10ebe2a990b312d622d41d7897d0ac11976279806086bb0d745c946379452154c515460fa93e27fa09bcef90ea604da304c6291b1a2e643e68866817702ec551436992de276c2e885cf1cb60da2303cac5007e2b1a301caa9219628a2300d3b721662aba2fdca17040a2852227cc490c9a17ec559441f94de1914535402b99ae19342fa911d10ea373411a86dd1116252420f8c251f9a2244015895e883f1a8432685f50df2113c20f84ad1202173c3d588f913be43721fdca29141e29ac55483fb14810f665178a47101e29c450a83d9158d17de0a68b6a8bc30bdc33282f28b9b15e439c843a8b932dc433291b28b6b213c42885b90eb90e263a586bd071115ae1a2856581fa16722afc3831de6157c3f942c986da0a5416442d7908619145f882d70b11158611a8d9321cd105e2fa854d0f3e240442c89d5126232fc20b455f87e60864779454186162eac8f145018d6e08ec46788330a7240943c144db805216f430743218ba20c8443a41ff83fe28b226aca8d0bda2a7a152cacd054a594a243c02d005e19bc1ad4461874215946ad8a7087ef2bdc4f943e18d7a1c64b758e011ab90e563558a3c87270e4c52740c58c260e5457380c487571bbc2018b56872747e4523435585362de2194cd0b11ca251a15ac75502c20b1c423897684e30a6c95d420785260e0c9d341fd8a9a26720f7c295194a46cc096819b006208fc33741db884e15e20e2c46704bd068e1c193c482bf22ac07e41558d7a3e0a0a8c6eb0dda10dc0aa815f090e008a0a4c15502be46ea0a3c5b508c104962238bf281a71adc9ca40c5952617d455640bb8d422a82013c833106a1c6c38c85390a820e4c8e18198804b0c64715401b804a071405d801b0b7a214418c8018803702ec012801b004e03140888a70818b009405d86970036009c53985bd11fa0d5414086a112d603145048c6b06023b3451d40c58b7a0a9c3ac91670ec24fec53582b10aa6015444b8a6c804f009405d86970b7a245447e835505020a9c1a98d2b018a2db4158814100aa225c4f28c6b02222ab40698e391b420e9c013876c822316f477140d39e1e3c445608f731591009e47e83530b7a34ac06282b1007202dc0a1805502822ec40a48885099217dc475885f0f1a1e6c013822f10f617344b5869f126e16f444b835302562ebc6b7882710110316153809989aa2792012c9f7018a02ec00d891517620d5442b82811bfe476442e878d09b617ac01286c9013205041038d6d1ee6229446c8e6303461f9c0a88829024a3fcc99c4099818a00945d8835510ba17ac8ec878d017623f41408d53056a015417e89cf054e15fc21b809904c216349fd40998e9a3de41388e62804b2ec41aa885d0bd6476426d878d1bfe2e2406288110176006c48a88fd05021b9c3af802514e22ab44d7820712320ad41d38055148e15fc0e18b84804b2ec48ec86e70ebe0d5442e84db1bfe2e2406280bb00360fdc0128a6d114a222447788bf013205040a687e7142102662ae891511fa0d541408111056900965d891d90dce0d5442e85eb0f1a031405d88fd05020c7486b8025056a01542bf8d550af6070c2df843b1ff21404a4a801f004217849438fb10a32468c0f786de804b2ec48ec878d06aa21742f590d70176) (q (ReplayFast.packedGroup 6 0xad4689843316c1016e4f485fd03f2016c4f98c39194e37e411a897d0fca3f7a0fcc5fd13e6152c13b8cb883cf0274289944705e104a6793801d1ec1030e77689ef13e227e409489f70bda4662023c0d1024100165008047018600144f389eb0b7600fc0f3417b8e7a2eba002c0c3008e2804002817b13d600fc2b081f92656079a0fcc753003105ee02380c31402068c02989f913d600fc0bd81e79ed634420bdc9eb007e05ec0f381f9090200620fcc39f09b609d20f3c9e913e630a486486391b8a27d20bdc5b710a20bf45d78281073e05ec65983110e9227a426d89fb174604a435086cc82f716dc42882fd05020e7c47e892917463f0c0bd89e4834711e450040c3808e280401f8ed51ed60b7450081e713ea44d476a812f008e001433881a30186079c4fa803f1daa3dac0299135025e0f2c54c90d506222cac4288a950b6e3f9a0d1c03f1ed62a245438a8321fa282c1888851223a317a061ca01226a011c4fc81e713ea3b5401f841d13fa27fc79289e5062243bc6418850808f28040028047018627b40b9c1e706e6057a061c12f13d23e2c0f389f500a6174c097913500a63b5406181e713ea3b443c681a313de00fc0b98723189a1cc4427831914ed068e89a89f882e738bc4fe40c3952629a40618a26808f280400289ed008e31444fc40a99c5a1cf45c38192808f027c4fa901513d600fc36480a910d22f7c5bb907d062a0e0c2d187232082011c0b9827d050e068c6238a3f147a421c0a080550df5011e434809f20fa41045bb872317be168c1c183150d92405401f8293040e07e4023875d0abe19a4346918510d907e63648a7d1eb6155c54641738e46168c364817314fa3d6c46b8a8c82e71c8c01f8f6b13d619344fe86a31dba05ca054c053015105ce3648ded10f60e9c84340a98d92027c4fa803f202a3dac4f580a91532289c54b8a7b0e0e1cc414086a3018641042db87bb10a248f418c959d0da226242e5887a8187405454b86a3007e2a64687896b141a265c18c8bb710a216dc2c240a9813e27d480a803f0a9a279c4fe89ff1dba0acc140934c800b1704426875b13ca280401f89ff007e02a47b585c1027e2e04578884d0eb61d4487b8005159229d45618a332a123c143c68ed08153170409f8b8115e221343ad8ed50b2500162e08b8115e221343ad87510e4643dc26d89f508ea19c43af87df26d2030c0028283050a0a044f58ed10f1a05cc9f28ac1102a02a465f89bb137219444cc89a50e061c041fe876882e71f7c639898913162d144dc880b16a2129c25484a5110222144a688eb0a5607e440b40c38fbe28bc87e8a22800b1f7c2e08b81109a1d4487b800514e64c6c56040058fbe17045c0884d0eb61d4439190f709b627d423a803f000a29c4aa285c1109a1d4487b875f26d21f7c39184db1da2014c3c680c30416331a002c78f18e6343c4c485530ab2156c5b48b4517ea05cc23b8004827f170442882fd109a1d6c3a890f709b600fc2c08bdf202a3dac09f87bd07321b6c4f58d6b074e29345259087143e291c5028c2b208626c23dec03f0b0240545ff45cb968a22c42e5880a827f29245608a17159628c4564827f029a31cc6878993027e241459490188b0343dc2e0885105fa21343ad803f063604bc2dd89eb1ed641c46888a7514ee28ec5398a09050e16023cec0ab0ef60c1caa7414f92be2e440a7479b8fb630c47b541ed8dba08d456d4187830e07b23bdc029090205123b6c5b3113e168442647639c0e0794a05878707e212fc019474b923a22a4b14465da226350466c8747055506ae35081ab19a905764478b86828f051c01440418ea2010435a815c804b2f5c012865c8e6f08fc6fa4733825a066a389cbab0ec20c643ae470b97161ad439e8c0a89bb211c26e46fb883a2e5c7b346f9a2724d945ce905f07d9171e3c889a713b6399c2e38858819b033407e46f7852a27aa26ec6b928165912238d3591b75056e04e815a88a70a5439e87470e9202ac424863116f62c94425857c84cb13746518a0a81c7038c23887e108a502c63148d8d0c2e2c4c058826481231f7473384f71e5a024440a448390ce3664764430186160afc30c91e282ef053413f8301055e26c447e87ab02ed1176010826f03ca120ca08415f861e2f0c1d9815f260905563cf8257219904062df829b1ca605542718fb708ba30d4a0e866b005a0efc08046f3807e0c541c1855f227e035476446ef86562f92370c81d1e023caa0d8cb0b036118864d986211aa90fae58583ea88c716cc4d98e3d0c65069e204846282c3069c0098160839b4b5c239416182c21d4c18b81cd03a208e47149119194a267a080c1012409118e23193dc826f25ec09b46cb881e2c42358c6b515ba1bb2332c9ff24e627ea323c5a913dd18f6afa863922e5188679985228c170e9c4f5418d9cb63c4c20041898c1606240c690270066495c5ae46198b7a2f922f0c9bb1332063a14ec29d0bc118461a4823f088117562d98543206e127435c842f1a6a3c6a24ec9c7283a4572239c435093a128428484731879168627590351011165e1a789d28b031bdc35845618c4216f45c390b90b0221922aad07f0cd5047e79f803f205a047a2a1c543085e1cba2a1c72f277a1892078c02101e1034e04e80d28a5b1adc289c09d0c2113e606b91be81f34b2c07c8c070432) (ReplayFast.packedGroup 6 0x2ac41e89eb01023dac020855d1a221f14033c06710e502060408b7e80b727dc2fe855d0136024c4ef898300b63d942c381a48127016c04d804113ee17f47b280b906562dfc0e086bd1a92024c4f540b98aba02ac4f5943500ea024a04dc04103ae016e4fb855d005227d431f8384809f33f456040418aba27dc02d89f5015627ac01485fd0082105401e849b1cbe548ca788e6d13b6275443988ff12264fec28289e680831574020804f00b627d403a8f6b015606044f5407580521ad405581e680b727dc31f854d009e01042fe805b00ea3adc862856700aa104404d88cf05d9026e43887db2bea559ca7f86b704761bac37887850ea6272418a82c880eb27dc020804f00b618fc2a686c90aba17f439e86b510e21f6c76f871b08860eac09680750f1a0bc4208931f0acd01d631f823510e221d42a685fd1bae465420d89db13aa277c27f89311306174407588a915b624cc46680751cb6021c2b6856907f213342d58422810f00e405b809680eb1f6c37a863f0a9a157451e8a410b56334c2458567149a48cc01a8413082a1d944408af5143d016e31f854d0bfa25444aa893113b6216442e80598412174405c85cf099e21d4438823501d613fc583404f808227dc2fe805913ea153431f804f00b628f45238a49013616ac8be895112aa364c60787a90f5624c45828875046a17440758ada80b727dc31f854d0bfa21d44388e5b07321f6c4f5805b12a2255449889db0b9e174442c80bf0381016e4fb863f1cb627ac43887db10ea0e642a685fd00b6021c03a896f13b6173c2e88859017f2174251808b0f1a0d2c68040878c7e149c3f084f480eb27dc2fe863f10e2016c3af8df9046a1534408807515062b042d5841923b6159c56d8413128a25b425685cf232a23e43d689df0412217203acdf90c7e08d42a6855d198a2a1435091db115a4c7c03a405b83ea33149b3404f93ee01644fa863f0a9a013c02085fd0dea016c408808713b627544aa89310b9e026c6fc8e5b23a621d411a923309fe1d94456828b1169026e51e8cc5148d021e3a1885903821e3424d87f90b5a20cc8828507033204d43c3405b80b61bd431f854d0bfa0be443882350ebe021c04d84f5149a25446fc9232813717f442e885904121f946f08e27148e28bc6fc8dff160d021e2ae85fd0a9a276c4aa836a80b718fc2a683cb0aba17f41538315082a21d41cc808700b627544ef893113061744669808b147a2bb4305405b9bc2016a043c63f0a9a17f427a8a4d12aa0da202dc5fd10ae217442c82090c7e21d45418a470b56175c1d386f703f90166027804113ee15742fe8029015627ac4fc8059082a021c02d8f6b2c0e2ba41ca405b8052016c41e40878aba00a402c841513f202ac4f5804113ee17f422b8e5b271e28f49288a4c80b70c4c0144059809e15744fc804100b227dc2fe89ff0d5627ba02cc0ab070e27aa027c04113de27e44fb85fd008201644fa804f13be260c4ea891313b625542ae80ab20e227ac35585ab083a3d247b18df70ace15bc421855100b60d3c794405b93ee1574020805913ea02ac83888751ec617f402789d51226276c47f89eb005228ec53b841529e2288c86f850480b317f42a6863f2b2201642d58cc512a22e444aa893112fa276c2e8867910b221740708209017d016651e91ab14cd013e2ae885d005202aca7884152dd10106020827513790106020855d00b200a413a866713ee016c0fc875713ea18fc2fe8b77007a256c4f5887110ea1f6c1cc889904de09a40438859218e1e341a58833009e14f429b83e70a3e00ca043c63f046a15744ad854d13b6277c4c189fb13d227e47a486a11bf201d4456404f90b207043c68dcb106614f429b80230066026c0848343010e013a020c9f700b601640fc87570aba00a44fa88570c5a01040128b7717363d044f585a30c7e15342fe887110ea1f6c1cc889904de09a41f383e31bb61d3c01182770f1a375c8d789d500aa24c467380dc84ef50ec419427580b601646b781f98aba018411840599eca1d1c02d88570aba115c02c82f9060e1af4aa780ab03f2117c22d887129521f6c38d8ba903d606620fcc6bd0bbd016622b80590e8e016c4fb855d0bfa105401e895b13d602ac4fa81f90ce61b9c0e089f313b6309c4f489fd10e20b5c3d341f98886117c22d81f90f1a1b9c87985ad0ff2066435e8135175107e620d89f280b301643a3805b0aba018435a8025082a35bc22b88710fb61c6438d847f10f101663a3805b13ee215c2ae85fd00b2018435a84152402115c1fd8e5f0b4a30e4055895f13ea21c46ec83f480b31d1c02d855d033e1d1c37a805b08ea27dc42b855d0bfa115c0fc8e5f060e02ac1fd83d913fe27d482085a51bc21e7c4ed9195185e106c02c91ae83f31bd442b855d0bfa10541fd83d91cbe16942a580ab13ea053c1fa84430ce61b9c0e09195185e46bc4ed805980b22e3475d405b80b626f43ad8bb480b73d944fb855d00b602ac4fa863f10e2183c2dc8d2b03f1082eab38d2b2b51016e02d89f70aba27ac1708e770c7e27d401480690d7a18ea02dc05b093601064fb855d137a010471041f98d0227b202dc9f700b648044f687ff13d1016e3ad89f70796009418c85a30b72115c0fc805b13ce2d6ca7f405b93fe016c103c6b72acd07e61e586b503f227fc02d89e683f3))) (q (q (ReplayFast.packedGroup 6 0x3b8caa781931ed6559c31c859b247e110c8ab85f51332098c9eb839913fe0f240ca885102320f341d880830a3a11b4349869b006218d463683e51fd205946ed86f0832b27fc2a6829724cd064e2db8ee30d6e08eca4881a704bd01662fa854d12de276c02c414782f6018c4fa85f50a9a00942ae8195028e064c77185a313e619349b8895f17622594863805980b221620c9c17b00c627d40c981959c5a02d20c9c17b00c600942ae8147055905ee0bd873d03261d3403182ac832705ec03189f500061eec4f389ed0e9a27fc36b89e1112a277468d87530e9a1c8c0c9829b183e3dac2d389e4832727ac7e189e482f705ec5d7800282f72e14168806313ce27d401289ed0dae276c4aa8c270dba17d42a6855d13e627bc49090b30892438c7ca83a3118d018e012855d000600a4055873d0d6a27ac03180a9032605ec24a819510f210e42018edf0fb63d420bdc0030aba05ec0144193800600942ae802900c61cf45d781478d6a1cf40c940a98d6a1cf45d78b850151018e716855d015627ac014802500c6459c64c80810fb6367a040c6b50e7a4c9476f81b50755018e2ae80ab1c5a009403a8f6b0b1a3d8a012c8570aba000c2e08081139a3b8c03080251ba6081c0f389f50052051c26586b50fb63dac9928063036a4e520f3c0030aba02042e08ee300c200946e980b513fe079c8f680030b820204771855d00c2374c4f441e790ea21cc31c87e115c627ea05ac9f313da43244f44081800643e404089eb03ce00640408003016a215c82285c115c606ec97641e78006157442b85c1040e279a05ac8570aba000c2e08207010227ac0f394f1016a342c5178a35144628a43a387c9073e214c6888ea313b60bf43ed8f6b0c9a242c0aa86bd13ea280c38d877b02de47d450f40b590ae157400185c1040e02040f389eb2a9e27fc00d8929000619c411889f913da06ec3cf839f27f627a480e88a717a202d498641e790ae157400185c1040e0204620954e8103000c2ae80ab03f243e40408c410115041e87b8d0a811727d44ff89f9011619344f9408b882e2792040c55d000607e487c80ab010227d44f689f30c9a0be46148231090227a2040c00310ae157487c85c1040e02ac4fa85f508ea19c40458d0b0646079c040408b8006215c2ae81f921f2170410380ab13ea17d404081070536022a040c261146a020453b408b8aba02ac4fa85f50a9a215c30989d5126209d432690b3223a0be42e785d107321f6c35e84a301161e0c1a1830d136d09d6514820d9542283c1e98a6a820f17d442b83fb07b2193420b81071409081e5e98306810334841af89db010227fa0fccd6f03f107f60f789e883f3215c27441ef84fe0e8417f8ba281fb0c3c1d9815f05ea0bcc1b880fd1baa0fc40cd41e79a42277468d85fb04ae0bac25d8ac1193a0e941d1872d091a17e4454881b0f4a40a20d2c5c117a635bc183412d91360d1a086c9db01d725541b040e180d6212205fc7490e7a3dac0e08daf0e461cf43738264817341644fd408193f2112c4f2405d892e27f2001c003008227dc2ae85fd00ba2e1424d8743005227d431f80b9007a020205cc9f70aba000c020805d170a1d0c01489f50c7e1d5c5c085a3093623dc18788570bfa0a4c0fe867902162be405c87331d9646ca05cc9f70aba000c0208b850e8600a44fa863f0eae126c1878857194a50bc2a0834b00aa431c8dc89da80bb000c02089f713da02fc4fa80b9061603845f082a70c7e17f443a8871046a1b743ed80eb12fa19e47a483cf115a431c45e805c81d718fc2a685fd1762259459688590382173c34f878d1f410386833874d181a168c15385fd0c7e3a8c4f58875046a1b741cc80e10696431c4ef805d130622e47a488a881c30a6c14881ee80bb15344ed89d513be255449889830ad21744897803900b902e602089f713da02fc4fa863f1d4627ac14d80b913cd02fe00180410aba00a4055841513d600f4688820d0ef5016e498887500b621c205cc63f0a9a17f42ae88571a42276c4ea887112aa24c443a82350dba173c2e89099073213fc0458c1311522b6c7e48933119a2514011808701660e742b680970b560fe426682850846405c25640818aba27ac05589f50a9a0b441e5815f0696431c43889d5126221d402dc2350b9e174407584ff1245000e02d8457070a02e402080810582553c001830f04e21c346a4400393ee1d1c39e805b08ae157402088570bfa0204160954f0156410477286f505a227fc309887d046a276c4ea89df1792309c4c1865519a6000a05cc55d13ee17f4020805b08ae020416088570172213471185c300c21e74aa789f5208227fc18e861313b627544ef89551262260c29d93330b9e174433c852113e613441fc80b7007203848f3810d046a3e9a05ccb85008102060408e1f00b6157442b83070102010422b830b052619a42e18fcf209e3b2c5df40818082016c22b89f710ae15742fe8081060e27fc9e6887107321f845df8a85154601c476b8cd28103016c020830b08ae08c43a982072159016e02089f70aba17f402d830b010200a44fa863f0172373c2c688ec817300a4185829310ae0c1c1958c0d01371d74049c6d910910206020805b1d7a024c37780410aba3d947768ebd13ee17f441e8f6b010231343738444812701042ae8f6500b63af44fb863f13ea) (ReplayFast.packedGroup 6 0x215c0138b77062a2f7c83e85a301021e34373808d12de276c863834b0116392c02a8085208e059c4a882c7183209f44f588b10642193405d408b804209bc371808b0732349c41c4085a41e0d2c8cf966713d6046c06c832107e618e44188698804f0214001800b1af20afc2ae80270b6e0314180829306161ccc5b885c9209d0316001800b057e16dc2d1855d005227d42fa854d1af200941ef806301021e3404a80cb018a27ac4f688e31d46276c326890b29d9032e0109032818b0a546bc855d22aa0d6c0f28273106a1f6c2654027810a009400580031af20afc0ce8be5004e147429f85390066037c01580c5131a032c075880726d24f4c64789c081d7000c2ae800b057e00a44fa8be5004e14fc04285390066037c28e802b0196498c5d8885105fa27ac838909513d1032e0058d790dce201c8388bd11ec627ac00580031af20afc06587f5045208bc50b8a730b2e2922065c6e70ebe0314001800b1af20afc408888b136a1fdc485855d005227d42a689eb2d7a1a8481040c58016000c15f855d005227d42fa8d7910ae276c93190c703820d2c10480cb13d641c4152939d1ec60d645e887a90fea2c1a015c00b00060afc2ae802913ea0094ad88081005608d426587f50719009e04280b90016000c15f8be50aba00a44fa85f50a9a35e401280b52b62018c040878d004d02e6005800317ca21342ae87db104a132c05ac0b50cc244b205ac0330cbe0472042c0250016000c6bc82bf033a157401489f50bea00b404287db256a091c12481c12366276c4cc8871223a18e49d885b7175e41f4412811c810b15740058003057e00a44fa8025010a0c545ef82690b46022c41c878d0101022e348853f1b91021601680310016000c15f8025010a16dc5f2808b0c7248fc3e5859a8117002cab18e5e810b00b4018800b1af21574045809905260c2c8328085209d02660128003001656c42ae82bf005210fc111802d13ea020401580950a3a0472015c00300160afc0128d79033a157401489f50bea02344ed90c70996082404c87a9005610749998957128227b423e83630dba140c58340958006002c15f80251af206742ae802913ea168c425808d13b6431c1a58095013304acac840958a9a00ac46b86a101764edc859402b8a9a2a14533802b14f902364fa85f50a9a00942ae80ea811715740058003057e00a44fa85f50a9a35e4012884d0782168c03180810f1a20d411b8784810317d42a6855d021a498a031c19d0dce27049e98c8b0f2a2b22013c785249220e2005c06313f2279c04089f50bea009c0059167004a022c4ed898d12aa27944f7814d0e6a3dbc14c89a0811727d42fa8d031a42431c4f5834b02be27b2040c0270016000c8b38063004a157401480ab17ce1d0c64c89eb0b6e2e1417e808d0dce27f4b5c89db131a23fc0218a2f1406289420e87351cb9010e02189f8804f157401380810156553a040c02513de27d42fa802700c627e44f389e507a227fa013c0250026002c03181b10461002e04080630016009c5db8230804f002c001808100c600942ae8c4d13ce00644f580ab13ea022c2a685f50b6e2ebc08c89ff0eba071445b86e713d20be47b583cd04fe18e4439921d0b360eb404188c5006a3dfc4fc400b8102018c01280030322026400589f50bea018c001802713b62754485809513f221042a688110d4627a4350909b13f648cc5f3864d190502562a68fe31169009e0318081004a000c0c8800b13ea17d42a681c124c6431c3c68209012a009c4f38cdb13f227a413f88b1115e21144c4899b1222426c05a89e4804f1af401340b5833a27ec26c8cd4812b000c00589f524c61e3403185f50382020401281910d3e02e4013cbe70e861fe42db802680170094031855d000602040c888570ce2171401480ab17ce1d0c64c89eb1ad616dc17e808d13fa02d44ed809511fe242c3ed87ef0fe238e472d909b001622cc34f8f38816b1b9c8ec89e6812b276c47f8ae91c71002e3a18be70b6e023464c87190e36009c8298095001610240cc802d18c64784155868b0bc902562db927708d64b745f781c707c60f9c04a8698811b1af43fc85ad0ce61ed478f922d16950206012855d0006020404682110b6e02d44fa80290d7a1d0c64c87f90ce60c6c3da81b928f60aac8c992dc811b279c04080630aba27fc9fd80c5005202ac35e89eb1ad641c400d890913d20b64574808d0031031642b855d000627d406280b5176216dc0fe89ec811b1f6c0b7808c8103018c2ae8081016a27d401480ab028a27ac4f3831b2296213a040c063000615742db8211010217d44fa80ab028a553a040c55d13fe009430989db131a07ec00189ff0c26276c4c68bb11ed600942db88732aee07f448f4063804a000c03189f50bea05ec0a385b71dc6049c71689ff0102064c10593d70c724edcabb923f0886078c4f74193810205ec0a380030b6e049c71693fb0ea6018c4fa85f50d6e08ec0c986ed13d6548c6b5907102823f945d88ba3143d020600181470b6e05ec2ae81271c5a38ac01280810fb60c9a093c025028e000c2db817b024e02a60548d44824f051c00185b71dc605ec03189f50bea553c0c995670ca2193c0ca89db218e21649f793d704120d9c9da83ad1152069c0938ace834f389c5834195800600940a385b710ae157403189f502f6)) (q (ReplayFast.packedGroup 6 0x16f415385eb0c464a34690887310e207dc4ed89dd074a0e8c31c864d0c9e26644d48adb11d201745538acf16ba063c68e8fdd22ad017602e8a0f143216643c886a909ee110c7cc8708805b009c01281110b7a2b2c50b825700ae27ac01685eb090a34847b58ac913ba1e4468d90cf10321c8c8ab8fd90a3a10d496b84a0805b00940888acb142e015c4f58027090a00b202bc01b057100b650b8acb1ed62b243c890cf1f82455a013c025022200644f5802b004e2b2c50b93b71492432c25d860100aa17ac82b8aa2805716f43068d1f05a63ea49b0940a804f0094088801913d616f4153885713ea009c2f5861f0c464a3469095f5176218e432683fb0b3207bc9388a4d0b162002013c01913d63ea45888027149a281424b8c1f1495009e86580550af5009600189f08017195c70040038056211c013800b004a000c2ae802d01061af43608f6b00ae27d4055822d13d6019c046831527be413c263406780060094015808300ae27d42ae80ab13d61af4016822d010a009c7b586e70d3e019c04a898d0d9e10745448e3514cd02564ed80e480af00b400580950b4627e45ef8056812b00b44fc854d0bea000c016802b01061af4373926313b625542b380271ed644742e2800b004a19c420e809518be41f402b40858006009c01580830d7a3dac016800b004a15743918c4d171e05142d185b713ea02545628ac3025632fa041c02d004e08c202cc255053d00b6015800b0aba1ad401489f5010a276c863834b00b200b418a96f116ed016602c855d00561ad401489f5010a276c863834b0132265c012800b004e02e435c86bb0616020c24e95b0810b1574012800b004e02e402c802b0d6a1ae435d8999010a0c2c05a40b99c5a058205ac49d13e5026601586b90d761ad4423800b052202141858357284e49e2042c02b0d6a0094013915700061adc7b5800b005a41f49d840598aba00ac35a802913ea009c35b8f6b223900ae005802500061574015831520fa56c4042919b005227d4820805913b6309c4f9864d26e101662ae800b00560c540018085233600a44fa907d218e27cc2ae800b000600ac83e8315010a466c014904113ea0094ad8864d26e60162042c9f90006002c015802520fa56c4013808513ea17d404c89db12aa08c49998bb7083a2a2453e8a0b0c9a105a04cce3b24c502562fa809524c61e7c88e8aa6812b276c4aa9333223a1772042c02b004e002c001855d010a3dac033408580522edc0558bdf062a021404582250d0e1be4424408586fe2d841c0947b0972503a033c55d015627ac005800300522edc5bb82010e460c54013802510ae1b9c3e78067131a039c0a0808b16c2021407984b10a62586a045c2cf058e04a489c408595d2581c52591471479019e2ae80ab13d6002c0018029176e2ddc391802520fa56c418a802713b64fc4574834b00ce292c51e84af0d46235a015c0270016009442b855d000600ac04285b7011627d401480ab17ba19648a789eb0b3206fc626883d08ce3dac89c808d012a276c9f88ae90696124ca0e92792036599a04ac6e700e2009c00580250aba263448580e70282369c17e830b0802102a046c6e7189a29c471a8ac48117000c04285b7005627e402bc9ed004a27bc01389ff083a17d42a680270016215c3cf873124c645ec82289db13ba453c4c689551a3627942b68e710bde1b740a58da30a4a13ec4548adb113a015c7bf4085810a022a01bc03705b5022e045802b004a215c2ae95b1011a27d482085f510fa0e4c326846110e90236013855d015627ac0468f6b1ea102364f489ed0aba02ac4f5828720e200a4045802b004e009442b8d110fb625cc49491dd10ea18e44f2874908e20f82045c02713fd00ae0058025010a00b439e855d004e0584070802a80eb2c0492b8f710e0a0c7c1a2402b93e60214012855d004e00ac4fa80ab00ea0562015c085004a002c016873d0aba009c0b090bd1d0e0f7c015864d052a397a042cd350015020e0058b9117621642040c9db184e018e87189f2805b27b401389ff0aba00a44fa85f5001600940138161100251d44f587c1069e34444f087e1112a13b2015c55d0016009485e802702c2132c3ed8f6b1a4a0664122823f00623024a0c89eb20e20bc4859878d14d60f1452040278016157400182bf005227d40138ee323be1d342db83c109961f6c28095a90c9a0f6c1c640278006002c15f8025004e00ac2db8be500c600b4041802f0cc2464491f40638b3a166c32f9190805b002c00182bf005616dc5f28085004e211c0128b0100c600c401691910762166436386391cbe21d40f595ce80c716dc05a8539232200cc12f92568057021401388470006002c6bc82bf0aba022c015830b209e0d5a015c0250006002cad880850aba0afc01489f51af2215c040878d00c6213401580990a3a02e441c8273003a18d473f40638006009400582bf1af2157401489f52b6202043c680270a9a17d404280630d86031404a80310ffa032c41a84c32c49022e01280032b62157415f802913ea17d42a68d7902661b141808062810b009c2ae800b00060afc01489f5004a2f7c2d180850d8a1b9c0404085804e002c5ef85a30aba000c15f802913ea0c544238d7917aa01548d7878d011a022c4ed8167163a431a013c55d0016000c15f802913ea17d42a68d79004a) (ReplayFast.packedGroup 6 0x29c412b814f13ea01bc5178ae513ba346c3d88ac31ed60584a8792d71fb105865628a1514e2095c5618f6b2a1e43bc626865d0419057e03785bd0e7a30340dd870a82a701bc1a985bd13ea019c0a990371dc613cc8ab815f144628c47c48a351406121412b9267146620542f0842882bf01bc2de90370616303436c8d4882a702dc4fc408d8f320232066c6970c760b9205bc06f019a02dc34b89fe829f1ec437340b7816e01bc1a9801713ce186403740cd819a02dc364806f06a616f442b8811040a053c0dd8017071a342c3a2928d205e0a6c72984b502a6061a0a7c2051022033405b86c900de0d4c42b89f5029e2a8c00b911d1a163ba47b5414f8d9201bc1a9867f102227d413a8143a23a1ec47b540cd816e1b2403788571a9203341a985bd13ae186434b84211e361ce48bb40cd80de16f43b3835305ca4b4c3ba8011006619741de80171a1646cc832823f019902de364806f06a616f44fa885117ca0c4451180670d2e3b1c53b82e504ea193414d8b1f197e29d2047c6ef140101be03780c48003348418289d510e224c43f780010ba2173c04181ed011e12a40a1888080df01bc05b803f10ae00147b580ab0495052e2f689f0828f2a9c54f8aa1151a13544a98a7c816f1ec405b413396262c5459e8782816f189c42b8005015604cc6a486c50d8604bc2428e4d016e01c42f5806f12b641044fa8e9f13f227c44f9814f0b1102de313829b28e2033c5778f230c5e0cbc19a8b3d05f61e1c05b819a80df215c002806f007e02ac08e89fb13ea27fc16289f6824f1b0c3bb800d068d01be0938147025e35240998857000a02ac14d8b1f1f6a1b0ca0e88671cf20df459e806f28e20cbc19a82fb21a21e1a0a3cd4910ae001401f80ab0536051c45184831d921ddc7eb41478c4e049e0998173025e00fc0558f6b028e049c8f74147807e215c0028f6b026605cc09780ab13ea04a40a0c63f2acd04ce05580c510ae001403b81410c4e04ca0a2cd491f6a1b0ca0e951309c5050605589f506aa075c4b883992166049c546413390ae00fc002813300fe0fa2099c03f10ae3dac0028173025e0c444fa8133157a29bc55b8a2d15722aec392878f1b9a3a7c3288dcf15c22a0438b8d59051e0a0c2f78446826727d431f803f05f1049e0018a01007e3dac2ae8127025a4602094cabd14de2adc5168129157504b63a381d7033d049e0018a01023a00fc0028d4913fe1a7c0934129a636284a093c56313f1047614d84d6823704b41a041199092101c087d1bf0afd04360288857000a3a7c079c03f2acd03be391884f109a0c442df8c4c81db363404b403b85260bdc8e4915c806f00ec01b40eb8c124972073c0f507dd039623481c8816318ac058409783b6025a070c1db0969033614d866f019a0d22065c755128502de14d8243048e0fc41a080cd05f500e61a68281125624a447f891505620c94a18822f01da00e405b8bce81930a84b4340c593e2000c50040c19f1a058c1a340b38032280a04bc5790af610c4a5d4091814e435c588940b0692416cb2040878eda1882005c7430b5a1cdc33986bd17ce4b342d9800b1695020e6908bfb06be099c7f282b710860a0c2e885cf10e202dc27f8086804f399c23b84a90121005e0138004802b27b469089db11fe019c42b887118520a9c05c803d13d609841af89f5002e0054089401790ea0e64130809504fa0a6c17180832be9005669089e1112a277c4c189db131a21c43ed8875074a08d41af80032ace40bc04b88a911e6000400a80170166043c1138cf10cf60f5428e874b08f60934060874d25e903069b386e726d2053436a400183da22ec69089db11fe0d7c04380010506017c1584097a3b61fbc56440879a4227544988875074a08d41af81ed115a233414685d1010e025a04ac72b0af602542be4097835e0a1404b40b980ce0a9c001941f13e249f405a863908ae166478d8621080613ac21d87530ec102d67d189ec813300cc335859b04662c042bd857d22c63d1a04ac4eb0c66033c593408d932e063a042c29b014e3ed495a86d31ca647443b192ae81071d341514067804e27b2016c9990b8e559a013c02d004e00942de82a700ce020c210885105fa021402e808d012a27ac14d8e5300ba16f46a485cd0c3e188c94691771c0e07942be8f8d06920d1c1df8217256a2c3204ac9f5073e0a0475190b302560304507408d8106009404285bd109a019c2108027054e3c6c39c9177206a35242cc908913d5021604180250b7a0a9c1084083804e08c2033c027004a16f44eb823080bb183468f82ef0da6539a016c027004a16f442b805d13ae08b49eb9567074200b4227405d80ba009c3738ae513b626644c68025054e019c21080ef040a3d0a033c19d00ce30ac50c818f00f9019e561818f2725017601386e715ca276c560805d05d6285c5658f4b0842067202ec027004a16f4153805d22ce084202ec22d13ea215c7b5911d18663124016cb0325a60b92013c025004e00b402cc75301921adc0a8402d804a044401385bd206e3dac16e4027804a04441af85bd054e009c016801913d600ac4fa84851ed6017403380831432095c396805920ee1e9436e85f9223a17bc4388b07154a18e40598ece8107449424b89db13324474507818f1f5e455a033c025022227fa02ec1111ed600644f5802b13ea)))) (q (q (q (ReplayFast.packedGroup 6 0x29c1cc83bd006602f47c682ef0e76020a05ec0fb20b6183404140b780c602c4000829b00de212401586b50a8602dc35c86bb2816110472b84dc816f0e64a49406381624b5c187830b0002014414d806f109216fc11e801d0e7e018c35d86b51fba1d44a05872b08e60ef407d406380de00042df823d003a02c418580b723ca15f403180bd0eae2faa031c00100a22804058806f061616fc11e801d016e4794177829b109215ec2f581c113ba26a42be8411027a04e45c581230dce07dc03d869f014e0c741a4949b05f60d048788599042e16c40318443167200cc3ed822310e2192c3248adb11d207643b58ac9158628643948d58817b0004058806f061616fc11e801d016e479417792d707324c2c1748e970b36020a05bc0b1061601bc2df8001047a007439f92d70536212405386c728161d1c7e483bd05d200cca38905b0aee47ea058c06f0d6601bc5d5806f00020a6c42480b70162213c35a80b708ae1d34ab340b78b7a347c31888528163000422b829b109202c436086bf28163b2c14d9539088102c603d8001053601bc42480a706ae020c1cc8fd5027249ac363408388ae21d203dc00100de4b4c188884f0ea61d643a4825880b7036c1cb40018002280401f812f02e601ec037805b0f623dac1f589ed13ca27fc4fe90fd13f1016e0008a0100de016c2d986af0219016e0008a0100de020c79f810d00de020c0008a01000a016c03d80b10536212405b862922ee236a05bc06f0536394c05e8f3f007e15eca1380c081070004500800500b601ec058806f02e604bc01f829b02d202dc7298083028a36342bd8f8d284e0fc4060c6fd294902de037829b109204bc36384071e360432058c06f053621240b9812f007e4b4c2df816901da0074041873f0d8d020e1bd87bf03ca08841c8827880f70004500806f0536212409786b500f6047c4e785bf0ea2073203dc29b00de016c42486b50baa000414d88490d6a307c0028e9f00f5016e14d8b3500b501ee0798a0080b72e2c02d806f0002280403d8f3f06220a7203dc05b00de0a6c0008a01016205cc097803f000a27d40418f6b025218fc03d408381063abc59b816c80f70004500803f00f5020e36280c880f752a4ab3405b853604e44244007940200fc165860715821cb450a40018002016c242830f178609c41d9829b000e212435c804d0c21001e09a8ddd06924d4c1b8800680b70004041806f05360b4402d849b01fa06f202dc001061e2f0c04180b710ae27d41c58fef0be2016cab3829b1ca63ed4a0e405b861e2f0c1d983cb10ae0a6c168831d18920be42a98e5300b6275442e834b1b96013498240018106050c1188143016e020c4fa806f05360c7403d80010b66507c08e8062812b2ec46eb4063a6d21b9c55b8abb1572284c00ac7290119000622b86e713ea1574438887502260e642f888590002276c0388c27002a0c2c35981f500c616a44f9401593ea17c443880e524b6436c2d180148003115c37382d1177e0bd4188815f13aa21c4000811280f7050c04180b710ae01bc14d8e5302c2352436280c1182601ec2188ff909ca1894333846f012a0d041a181eb009a529204ac3bf077a040203dc0c100de058442b829b1ca6020c05b818f00f615e404a8f1b09ce13841df83bd0cce11bc080407b90ae02dc0b0818f0182304c037817b1a921b1414d8e53010616cc333846f00f615fc7c6872b07e20d1c1df80330f021df40b3407b80de16cc010829b1ca6139c270807b030e0c444259396830f0a6c8b3915c80f743c403d83f102034ad4a4b40c180de058442b817b1a921b1414d80b70106040422b8187031e064400980c10afe18cc06780db1d960d0a060c06f0536394ca5c9427004645740f2826d0eb203040e8419180de390414d8e530622212c7bc8215042e03c40f28347009215fa0c7c06f0d6616fc3ab92d711b9061e037816110ae05ec14d8e53028602dc21d94a30d664b4c2df92d7012a0efc1de92b5006614dc24f883724e237ac139410180de0a6c7298083016e215c080862508c505ee0a1806f0536394c42b80b70f66381c0bd8101223e118a0bdc29b1ca6115ca548875109200341cc8777069105860a1806f06161acc6a4806f0536394c04180b70d8a54c4774873b0be6199c237915502c201ec10192b50966059e299851a82c30a6c5df832f28e1050e2428142829f27d48ab8141157a29bc55d8ab914261f1c86985e1153d050e05b89f7010627d408ec63f05d90396b2d8aa28107047405b89f500de053c0a1808321f60c3c1d9827119322c6c62687b11ed6039438880ef157a2adc55d8d3313122c8c4c58b4513ba26e488e90a110b24fc440a8a9f03a617ac431834b049a15ac887857a81df31346eb89db13ba27fc4c68d1b227631c49c68a2518e6282a072cbad2301020e14d8b1f13ea02dc0a7814310ae057c4ea806f01de0fac2ae82d1063a039422b89f7000324c413085f1000229ac2a9805a8003279c2f88083077228545508ac30aa600020afcdd710b628b41af8a6e81cb01bc14d85b3012a1d0c0378bad077e0ef417380e50065054e5168ab7142617fc53740ef816e050c0a789f500de3b1c07783eb0f261ec47b58129227627fa0a1c06f1c3e19fa05bc9f500de16f41a980b702a61a5c0af816106162c6c17281431541058656281bb142a) (ReplayFast.packedGroup 6 0x67405b8553014633242f88e432e02425c55c40b794522a8c5508a0f017617da04bc001006a211c0268e910132079407e8b11052a01cc2488667067a07ac04b857f016e1e0c25b84bd00464b6c01940b7809a3a4404b857f0bd6000401a88470132079407e8b1106620a540398081092216fc2d186671ae2280422b833d13ea07ac3c6877909de1b2c01180d5021200cc23289f30147154c6919370812f0134748809903ca03f401a884716220cc414a80730102168c3338d711402115c00083cb067a27d40f589e9085615c4719840508062b6401180dd022a00cc28d882f105601c47fb8899153d02066b88097085638cc56c8081004615ec06a884d105a0fba04bc5791c8213bc2708782810335c42158e3315b2008c884882d109901ce6b885bd251a2e1c2bc857b237e38cc56c882d221100d60268e91013203f40f581e50002394c4248c1f0d7a1e0407f8343010200d425a85790af6025c8bb84e5284e188423780a318264024039933f0ccd028e0268e9110921af400080811ca602640f28035012e1884237857b284e52e460f857922ee139407f878101fa07ac0298d710cce0484039c51b021200ca01ac6af0b7a16cc5008457009a3a4404c80fd13ea212435e80011ca603fc1a1834b183e27a401a94712a623df41e58071145231245518aa11022126c06440718b7a01cc4f340358b7a16cc5008457009a3a4404c80fd13ea212435e80010b7e168c72980ff06860d2c34f8035183e27a4038808901be028c57680b70be241ac516827f0181028e00089e90146154c2c480c12166258c14482d507420eb49db899b14e2299c3938124814730a45354081809a03fc1a1834b1d22394c04c80fd13ea07942f580db1b1a008c50084eb014651c405e857d00e2168c040885c816f280422b800113ea01344f483cb15da02dc408849b020228a431b896106d1040613f80c115462a84064c177141d03062a98c030b1102de7f78c491a1609fc1d740a3813207ac0518033009a3a4407e81e51b1a03fc1a180db004613ac94688490d7a307c7299531284e15cc7be90090212199c0648f1a81470134748809901fa07946c680ff0686036c011928d10921e0435e8c1f1ca6000401780c1284e15cc0518515016d0306060947081ff02640268e9110921af43c08e5301fa07ac0f2800d009202940118033017a040494684eb09ce15f42df80fe8203013474888490d7a394c024809903ca003401180bd03d60294019878101fa15ec2bf85bd0b7e139407fc46f0cce146a07ec1eb03ca029cb1892af0066144482d940d067a394a04cc04d1d220264058884711062c42058ce5328160d2204cc04d1d22026405880f39ca601241a440b18132013414a8b11237e3e343e940998162026427784e10f0d026602680b1224202646b892c30c660d0460a85bd1622381c719857c816315ec2bf85bf11861b7a04cc0230132524470586851c6615fc2be85bd0c65026602680232966000442386bd0d6e381404c806380f618ca026c6af000201346668062813315ec2bf85bf0dbd018e026800100c60cec19c8e531f6a502c024800d01fe42dc0588a0110921af460f832f13d202643c392a300460874166807b0716065a058ce070f0e333404cc4c3204a13842bf404d80c60ce47da88490d7a394ca0589f5183e0034026804906760cbc1cc8d712d26501404c80b101da4b3424d8e070dbe11743c38c750afd03b68598c48816316cc6aa873b017a167c31940999ae20e643ed8b430ff62d74227887a80c73ed4031406fa3a63fba031c06f000202c404c8e530d860cdc03185b3078642dc3c58405081238f434e857c80c7026472983370d8602c4031800101da1e2c3ed83a881db02640378399080a45a42de808281331abc0588001199a524435e94c7162201bc031839900f6020c2d983c3013101ee03d8a0081cb16f410840b180c60e640008d712d260edc07294c7292202c435e92c307ae12cc4288bab011216f43338d27014503966b8969300c627d472986c3097a0cdc3c58789090e1f6c5a187fb0a1a08ec8e98fef0b7a5182058c00100c635c41db96931622531ca4883470d7a07943bb87810efa02c4a3880890e76032696690448183022405ec5b3217502c6a5c94270046028c285851501624a342b980b7a982199a058c4f10aea53049f9866681472d7482292cd0a660e3a037c2951ca601bc1b69531280902162de869480df0a5472980011f6a558ca3a953128e2040c03790b7010a07941969100810b12243c392a322a901be3c0848922aa138426f857e80c70004053806f078e018c120848922aa12e4943406fad260c2425f8615255e17a496181e516860d1c42396ec80c71abc50080a70732000466683c7216e01bc2f185e70982531ca4886bd00c601ee2de80670422342a031c0a7000219b431085b300c501be000860d255e5954a48813b0d7a228c0ef85d910ea115c2d9859922ea018e93e87c280030a6c037800100c6394c369868f183e185c042904480c70004037829b00a202c4185830f017a1cac0318fc9255e4cd2031c00100a2280414d806f1092018c05b80b1061e0c2c05e872b0e760bbc22b86e700f6028c87882fb0272502c35f8407023206740cd857d0bd6054c11c82470b46212c44c82f8817b02c41858001016e018c14d806f1092)) (q (ReplayFast.packedGroup 6 0x27a413f800900a227d401f85531ed627e44ff89fd13de1a8c3c78731203e22ba01ac9f10006280401f8005015600240008037006a1bfc1b9969309061ad439e840c806f2edc01ac9ed13e2000c00289f7015600046bf402f997e1a8c011c5cb131100360128004801300340048004803b29a451382ff1bfa0d7401b805f24fe01e2004c003001227c2006c00d00120312006c01d000200346f1803f10ce57d443886bd0fb604ca00ec00d10ce00044f4800d1bc6002405589f50c7e29bc1d0887306fa00fc00480ab0fb6038c35e88490662382a006cfb5162a2bbc01a884915de189c06787b7162a00fc000800d0ee60d14124801d004600bc28c85172781008e3b9877116220024055880d0aaa011a00ec009001a2bbc31380cf162a1dcc1a28399015635ca006caef0c4e002403b8fb5162a00d401f80ab0002008c006801d16221b6c19b9693097a1e2a006c023162200047da8b150012189c03b8aef019e012401a87b7007e02ac39084090f1607ac19b86ff0019008e58880011f6a2c54004862700ee2bbc0678049006a4c1c01140498e6e4c8c1a240239622002431380771f6a2c5457780350f6e04bc01f80010b6a008c204878b066e473418d4023807e00240558001009201346b28022809b19ac9e04049807e0024055800116223ed458a8aef006a12f43c5833700474734011404788ce3f1c3cb840e806b211c093402393ea27a4afa863f01c6007e6198a6e801b27d474f801d13d20034221845b1dca051c8598df30742258c53489410fc5007674f95f4801b427438c4009801a00d43ed804d00023ed400e80091622531ca48804928161af43be8341003e092c029928d06de52cc03d401f806a3ed400e8009014a4ad4a4886bd298e007c0979044803f3ed4004801d009252442bd800d281600d405285bd1d3e27d400086bd256a531c4f486af140203b462483a100e1002600e804d1ca61b0c19e80090f12101400f91211e69007e00e8e53067a1b0c0048789080a12dc7da801f052a008c08786af0c65008e00e8e53067a1b0c0048789080a0a542de871c801300747298333067a003401a87db009a0004023912109de008c10c80730102018c17780e70011020603182ef075101ce026801d1ca60cf402391210145011e7298295008e02148df857a808f00d43b8801d067a00343ed804d2046011c2de824a803b3ed401a804d000202ec7298295003a1dcc3b88345043e228c58a8073085610bc01195870fb205ac06b8b4b0ffa208c40f857b03420ed4427407389f215fa00ec04d006a02ec729801d00e602042be80858b7a0212040c42b0102008a042c00d010a00d2039c04d006a02ec00e80b0803f03f457f401d809a00d405d86c31f6a0034000801f003a035c06c80d1068a024424881eb0efe01cc2138575010a025c01993011b662e1a04bc5190a1a1a52042c45719b901ce02680350176394c00686cb1c7a145c2de809700650076026803501760074202877f224215fa00ec00d009a00d405d86c3003a16f47da878901fa1f6c125401d806a007400687db0af64a34031c45710e1003601a804d00023ed40318073001a02ea039c5b31c7a007c042406380e63ed401a804d00c6008c05e8099016e02ee5888cdf292102de0318023017a02c672980a3852a46fa04cc0491ca61b0c25b958080c701cc7da85b3009a079403185791aaa03cc040c84716221014a4c4063809a16cc039808106f60794010800100c63f244238b1129322bfc204825f0c65018e02685b300e602041b7837b06ea07940108fb500020ccc7298c1f016222dc031408183ca0d041a288471622526457f84090ac901ce2d98035009a1dbc04087731612558ca488345008e008c5778e0720aa23540398f8d0af901ce2d9842708060b942cc85db01e1011e00e912106f100d6000809903ca00d44238b11008e16cc0398081004638f4042c427085e100c404408189de3822039c78315b212dc71e8022808f026401a833d1622211c0268e9101fa07ac0f28001008e1e0c56c84b7097a008c0198e3d0b7a1244333810901aa03442bf4047806a2c440428403013207ac040803300e60cf4423804d1d2203f400080a30afe15e42de8491008e025a051c035013207ac0408033067a211c0268e9101fa0794000928d09de008c06a8491012d021604c87790f1a01cc01a833d06622c4414a8847009a3a4407e81e500023b6c20784270856008c3578a0104ba02142b88210810b27d40428210812f199c08440858b4616f42ba845701ba042c0af89df13062fa44fb4081810201cc01a8b110132079400089e9010a100c2bf928d10fd021604c877900e600d45888295108e013474880fd00023b6c20784270856021442b825d01ca27d43c686670a36057c28e882b13be21344c185a323d627da042ca01000a00fc333944881031abc04c877900e600d45888295009a3a4407e800113d228040408e330d96119411d844f032d020650080550f1a211c4fa89e91d06036406880850102180c5354085881e15d410840818886100c28a85090af202142d18df31bce057a039c099006a0cf41988b11052a09f4423804d1d2203f44fa81eb03ca00044f48d71140201cc22b86670102168c2df8491012e01542ba91bf003e03440848033097a1e0c365878d0886119411d8d5d0936) (ReplayFast.packedGroup 6 0x414a8b1118fa167422c84031e35009e01b85b3009200240268f6b0062004400f803700823cfc50086e70b664da40008027157a2adc55c8a2d0e4a1e645e989971372188454088130bd641e48bd4027806e3cfc500804d003e00240f489f51ed600c4373855d002200044f48dd713b627744ea898d1332346c4d4893100b628cc5178a31146a288c0bf8d4d1b0a1c948ce817d004d016e4ee8d1b003e00dc79f8011008201340048a011ed61b9c2d98bd3171e1c8c73d8c7080a700247b5801100dd01360188011006e00242d9800113d2126c7c9925b039e21ca018c0371e7e28042d980110062126c05c4031806e16cc018804986322142018c01f001207a44fa80371e7e280400089e9054e004402086e713da0bfc01840419e7e28042d989d705ca11d46208067065100de4f8801113f6000c5008005025e02ac00f800113d232244f389f504fe030a00fc01f008e007c0558011001200040248041009200dc00f80ab13ea004400480011ed601342a68003140204bc36d81ff073221da026c01f13e1012600f80ab13ea0044004800113d200142db8baf00063b8c3918a97152a283454c802d1e0500de00f80ab13ea0044004800113d200dc024804d000a16dc0018ee3152e2a549d68a0d1532194c8ab802d19a901360248037003e02ac008800900020134020c03f140201040b88efe809b02ac4fa8011001200044f48f6b22ae031409789e713f609fc0268a99159e286c2a6908c809b279c13f9157006a15340f94049803e011a01bc01f006e011e03f80c4806f377c00f80ab13ea00440048001063604bc0d28a0100062a4432991d2806b2a4454a93ad141a29a43878a7a803f16cc00f842f0afa38f435c9563237d007e9b0801e8063004400085b3001227a401887eb13d900c692d8252803f007ca1385b30afa2c44a9f87608057019c4f3401f8b6600445ae859d0a2a13cc2364011803e1e3400886b5006a2fdc17840118022007c3c680090dce219c5004011803e1e3401a800900221b9c5008bb31625004600f878d002200dc01a86b5110e1cf417886ed086e10bc0b1821b02ca4b0c58986b100b6355200fc01f006a004401b870a803f00040158743003e00dc01a8009008e27d40538b8b009200c40298bad0cda061401a80010056011c4fa80a7003e002401b8743171601240188053175a19b401f8a0108ae2d3400886bf09561c6c15e816f0bd6013442c40538056007c00080370092004418d40318062103442386bf281610f2024c035014e2d345c58743006e000496680491076246c2848454809300d464c80a70e8600dc000826904de0f741f1917100664abc28781c8808f0024008802b007e2804024885913b626343a1801f006e00d402383cb00a6018a023c011006e00d4004800113d20c6c4f383d9175a09fc02383fa80c700fc5008abb145a284c55b9613259a1cd4540405380120044015803f1402012442c89df1306276c4c68743102200dc37a800113d218fc8e98df9046a1f6c0298be70b4627e44f291eb1e92226428e888b04de20cc4da87d70fee13243a587352c26279a029c00113d20044015803f1402474c31f80490e8600dc01a80090636279c53a8bad04fe1e9c1fd40498b8a007c015803f1402390c00885f1145a00dc509814d000227a413f8743006a055c5f387611d3e018a015c02b003e01c2015c02b13ea3d940248011006e00d45c58169001201443e780a70b66000402f8f8d046603ec2ce959508ce4abca2a85788093004401b8035005f0004435402b80123dac00f8011006e00044f4802b14023d940778abb157a28b455b8d3304fe00ba015c0351d8e00247b5801f002200dc01591d3025100ae01a85b3006e000436d817508d25a4a00fc0490d6a000401a80370022014c00f80090d2e3dac01540538d2e3d94172402b805627a2024c001006a16f400880370092221c0544049803e002401a86971ed6004401b800113d20334015c9e713ea09fc438911d02563d6c5528a0f154e008c639401f806a1a5c02980090c1a347c0158b8b28a651543e7865b0d7e100c0e18c84802300d414a801f0b7a00444fa8bcb112d0046000801f006a21a434b80092b26171431c8001003e00d4434869700123dac2de803700220ea4439865d038a2d742d792d50732461c1728b01231e1ad439e837503c201d200fc035052a007c1b68315018e212200fc12f1402000401a8295001227a40328f6b003e01244fa80a708a621245c5876116f61afc0448b32809300d40978a0100ca3b1c01b80091ed627fc26989ff012a26e44f281f104c900de01a8009006e04bc8a780f711ca319450085a30b6616f4373806908ae27dc4fa80950be227fc4be804880e3002422b82f8806f2edc01b406380e241aa01bc749006a1d8401b405f8b663a62024c48f0ced00de004803700d200d43a4884d0b7a012201bc035000200dc5008749109a16f42d193fb00be27cc4f3800108ae00d400489e904fe018c95b887118521ebc53740639216309c61f816f264a1d045a68443014e37cc4fa405f806a1d2442685bd08ae00240009592809300dc004800113d228044fa86e702be01244ed404d93b6242c00093fb13d221d461f827f184501264f3827f13ea27e44f980478aa633d445a4037806a3cfc02984511d8e27dc4f989e70002))) (q (q (ReplayFast.packedGroup 6 0x15244f8402b805e3d942d98bab17ca0aec02f4027805627cc0188027006e1d24026830b1402000c010808f17ca2eac4318a99107a02fa026c0370e7a1d2401380310002280400983df00960134b7485eb00a620f429a40538e7a0004742404d93d200044f589db1216367c0c6883d1ed5012e000802113ea18fc72f4041940200842f889e9000227ac4ff89e51ac2238a01bca0100061d844f840319eca00be4f9802b8056000401086450b0627ac01786e91b3900be00980011ed653f2015c03f004f01945004021802627da00cc013000206a200bc30b07823bdc2da4015800227ac143854f00522992008c03f1402009400885b31dc5004601f8a01000627c45d58015061600444f4401593ce2eac18d89ed0e5e10444fc89fb0002004c4f58351036d004e006800113d616f40098697109a214417e80170c3227a400a8d9d0c7201141fb4017800a004c34b802a802716f400089eb000a005c00c802129e2009c81b875313d241c46b593fb13e6153c5d18bb10036288c749824d005e004c01886b5038a05440c4810503964a340a44031802e00640108005000227ac2de8027206e35ac83889e927f627cc5d1801b29e22ec442b8059196900be42b80cb1969009e00b8019004216f45ac8026804316f40028857229e23942a382e51891006600288570b7a005c00c8547229e411200cc0170002006401383eb20e2093c2de88970c1a08b47c68bcd2c0a0e2200cc0170b7a000481b9071049e16f400088970c1a347c0a480d32961005e2de800113d600bc4f68017003200844ff8ef514661adc01888970c1a034c7d488490262012a018c00113d60e7c1274021802e27b401789e513fe00044f585bd0042303439e892d13f5008600089eb000a0d3c1cf89e907be0a1c839892b121644a473a90b30e7a1ad44fe89f500da1a2200bc02113da00bc2de800113d600144ff8031141e280c00b801b03f9005e2de8a0f1406005c39e86b5067e3f42018c00113d600144f6805713cd00860178037000227ac4f6839f00620f7c0208aa700422ffa020c9e50b7a00044f589e9230e0a1c01783df000a27b41a79073138a153c551873d0d6a34442ca8f6a806f16f41498c0d0616024a017c9ed000227ac002803713fe0d3c1cf802e806f27fc4f680310b7a0bf4429875d000227ac01b80b30cfe0f7a01bc00113d600141a7839f189a0b94181825713d227e44f991c510ea3dac326805d13e900c6002885709e600c417e8b1b208900c6002885709e600c458d8323000227ac4ff834f073e17ec0aa8ac1193a3442018c00113d600144ff82c3000200b4185907109e60014017c9ed13ca05544fc4027800a215c0338d0a8043009c2db82e50d6e00b48c3918f00421514297859519621cf431e8522805b0004aa74027800a16dc34b8067002a27a45f289e6802b35bc34b800113d600142db82d1050e0e9c5d18621176217ac00088572cf9004616883df007e00044f582870b660e9c5d18bb105a218842f5967c801316cc5d58761062e18843a985a11e35000600a89f3002227ec0008009245d00064fb8027002200140338003000227c418c902a8003009c1538009001a16f400081b3112d00060088005004e00345c387230002005400489e913ea00b45518a170aa600bc9b486e704d62b02017c011002a00b41c6800d170e00243a682f8805b27d40088005004e00345c387230b7a0054004800113d200bc2a98aa5141e0f6c0d58f0315421d340168aa6805f00440028027001a2e1c391800113d209fc00a8009005e4da4457899b00624b3463b8f0300f900c642b844f2acd00be4fa8027001a2e1c391800113d209fc00a80090e9a3dac4f2935b111a19343548aa4804f00bc01389e7000a000c43489f0805f00bc01389e7093600540088009052a30641b6831523be473ca49839907da0d1407a91a8804f009c4f6402f8012005400884572acd009e01b8009000247fa011c95f2559007e01f80c4802b00440048001003e00bc9e9801113f6009c004802300220054abc802f0062007c01f8a010dce00049b489e90fd205e43948a752aee1e64181890905be3c4c95b4015805e00c4004801f004600fc50086e7004e00449b48037008229d400a8a088083000416e4037802227ea017c02f0063002400f8023007e280400180110002009c9b489e90156194c5478a97152a283454991d30e523354ab58a91132e41f41548a26805f008c6b7801f002200040434023804e008c01b8a01025e00bc01840378012007c01180110002253c4f44031804600247b58027003e004400089e90062000c500812f063616d2018ca99152a28345498a690e0e0ffa011c0091ed6009c00f8011004616cc2db85b9015606740188a0127aa2a6c0018a991a620f32018c0ab00120dcc2414023804e007c00880090046215c028812f06e647dc36d8de3000a120c6c683c31b321c4c10980310e7e046c4974023803e00445008003295e007c00487cf14023dac013801126d200044f4803705ca2e1c434871f020e1c8c4fa827f008217ec0268ac9158231cc0118cbe809b4da41028cd5005a2b0a020c01f00124f54500801126d22b3c565808d158900de00f805313ea029c0048001006200dc5b1823d0cc657041b781dd2d260d0201bc0a7006200440008621093240143dc40318022) (ReplayFast.packedGroup 6 0x19f42948bc71152234c2d48ec2803b0004069809d041e3f4a00ac013002a27dc014800908ea057412c8b86802b0054ab3401980261d840144015802619c401480010c72115c02287608027004c4f8801913ea00044f5801506ee27a200ac007002a006401f8d71028227d200ac0150b46007400c8671000227ac500802122ce00f2010c01913ea17c431f8009000227ac01080230a5249cc6778a288047002400089eb146a2a9c00d8022804327d400c85f1001200044f58a3115462b2c00d897d19a1007600385b31702000400c89e913ea0ddc4f54019803227dc00e801313e100762db8007001211d400089eb17561d841a9862106323c6c30f85a1085e528caa6401993ee279c4fd89f513e600044f580050036257c00491a51242002400089eb000a006c4af89f513e646942d189090502001c1a9885113d20bf418c83a728dd004e001800513ee27d431f827b0006068a008c003009e181a004c9ef0012001c00089eb00221d44875801300c2005e8ef803c802738b400340118012005c8938021000227ac00880190079004600e8021000227ac3ab801310ae0042010c007224e181408b401d9eaa001a00cc0070b821ab200bc009002e001c00089eb21ee2edc75a803c802f27a400b8019002604fc0148e9f000239da00cc017005200044f590f91d3e396a00bc007000227ac2dc80171a562f7c87c803c802f001c00b8f650b7200044f5801300922f7c09f803c802f16e400acb81000d004e5008003295d0046002803c801f16cc5ef8006801327bc00392cd0b7e214400083150632553a003c009000e27ca004c01113d200840008c3713d5001e00380150012011a003c0150012003c37a802913ea005c0038001002235ac4f480270042004c4f59157004a280409b80191ed61e344ff86f5006a1534216844d04a20d34aa18f9b137100560098007000200446b58009001e1bd401480170081003e4fd8007001e00444f38009002e00044f4802713d627b41cd834d13fe08ac49588ff196633a439e86b503060eea007c9ed000e279c0008021000e00444f48017001241c40078a01004e27fc9fd89f100fe27e498f874913de3b7415991ab13ea07a43218d470066037c010801113d246ac00089eb004e34447518bd1203a1e6c01c88a90886324c1ae8f071a2e19d46f8400f802227a400089eb20e200242c180071ad600840018a2714d20bfc00d8c17121224a484d801c801327b400b8011001e1bd40048001002227a400786f5000e009c01090e1084a00541b2400f93f6003c2d98b7e801f003c00b8007000200446b589e913d60d3417f8031005e0ac2018c01113d200044f588fb15e60632017c05500bd005e64485b90022001c3414011802e00842ae8011005227d44fd82c50061004600389e7000227ac0038027002e00440eb855d025a00bc4ff8c4d04c2008498f828113da27e44f289ef1dba0d342948ccf0dc220fc35286a70f421e8c57d8b94805f00440eb80170aba04b40018a01004e1cf407489f513fe009c0018a01000215743208f6b0e7a001c4f380210bda15340038261000227ac4f6855d263e00bc4dd89ef2092279200bc01713e100c601389fe8023005c009800113d6004401480271d3e5472008c031002e004c2e181bb002100c600b803113ea27c40018a0100a202bc0084031802e00840a5801713e2005c3a3800f224e004c4ad85c5208227b400089eb000e0984013802f12560d92017c34d0502255447f856719663bf41574017802e0042015c64713e5009e0038013000227ac01e803f1402000c4f89167000200fc500861b0061005e009941f0b66115c0008f4f13d50046009800700024eaa007c9e7000f009c0038317001e00445d58036802335e4003400f8056009c000802f2a2d001e0098027000e003c008845700560004a8b400f801e280400180070056009c0008f6b22ae062c00b85b317ca3d8a00bc013001e009c0008a01000600ac0039157031600c41858293029e0f040d68044801f0004007802b007e0562007c2930616001c013803f01360f02003cdab000e00fc96680c4800f001c27980a0800f009c4fd8027001e27d4025855d0006280401f800706160a4c893803b209e472400b829c800f36ac00789f50096153401589e9004e4da400089eb050e22bc4cd80031402001c4f2400f8056009c0098001001e1acc185907124e9012e0258b2f13e1012e2e2804a800f4da442b803f1ed6001c66a404193ea030c4fd402b8056007c013802b006f008401489f50c7e000412d402b806e00ac018c013137900ae01584c5006200de01584c511ca009c7744031805616fc01891391b8211644648b72806300ac2df8e5501c2004c72995310afa187401880f11996070c01b403180024a54880402fa3960082015c61d005e009c010802b27a235e43328c48805f000401380130b662eac3b08be5062e0044838875d1cde056c02089f48057004c22b80271a0a02d2013c027005e00ac02b8749007e3dac0ea80530062013202bc7db007e3dac35e848b265d00ae0178027005601fc39e86b500d6135a015c027007e00ac4ff40538b663cfc7b2900d0cfe017c0ba84672841013623c8026805700ac01780211eca01344f889ef13f202b44fe404d805e00044f5804d03ae0602026c02b006300bc41e89f50042)) (q (ReplayFast.packedGroup 4 0x1418a8c991af2477c00189e91a0a06f2001c007000a0c544f88003140200fc5bb8383001638b404586e51d71002e006800908ea001c00289f1000628045ef85c3013e27d401f800b158a2adc8b685490021002e002800d000e27c40018a0116ee027c4fa854d001211d45ef85c30e460e0c01f8eed062a235c35086a3002618fc00585ed0a92149a005c007013e00fc00680051596002c5674013800e027c006800515722aec005cbb70de500160008017000a002c0018015000e004c5db9472802f004c003800113d62edc01e4015803e002e0098007176e279c016803f1402005400980070e862e1400586e719320bf400089eb23b2276c47f8042802b279c00a800908ea004c003873d0ec2466c17e8b8513d2000471686b5092a05bc8fa89ea802b001c00089eb1212006c0758a008027001c00089eb002600a400a849b0032044400b4019800e004c00a8029093600044f5801d0032183401e401d800e004c014801509360004aa54019802600a40048475000215eca738578802b004c00080150042007400c8045004614b42ec8e7280470054010801d002600a4003800908ea1c4a010c0130052002423a815d10c10076009801508ae13f400e858f14510076003809f140200241e5800113d6006c4be82351bee53fc00e8c4913fe) (ReplayFast.packedGroup 3 0x1002a00340028e1f0032003c0048475002600ac0058f6b002e27d40088c4d000628049ea85f1083d000e0028003000e21a407c4019800a0034003873d16ed005e00280010526005400b8848800300040088e76802f00340058003000e001418a86b503d22c9200ac0050dd2003600689fa8023000c00380050e2a0042009c003000a001c43489f68023001c002800310d2115a006c007000a000c0068d6717bd003e001800f0009003600589ff000e0014001886924e627da005c003000227ac00583a7000e001438a88690105002e01f8a01000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835537 : (runProg 6 (evenMask 217) (s1835537,get4 s1835537 0) p1835537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h58 h59 h60 h61 h63 h64 h76 h105 h122 h123 h125 h128 h191
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have u124 := (R (R (R Z4029 u12 12) u60 60) u76 76)
  have good : Claims4 f s1835537 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2839,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u6 Z1071 6),(R (R Z4030 u12 12) u76 76),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1659 1),Z2343⟩,⟨⟨Z519,Z3319,Z519,Z519⟩,⟨(R u57 Z1223 57),Z4105,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1828,Z2462⟩,⟨⟨(R u71 Z727 71),Z3568,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1377,(R u7 Z1976 7),(R Z2615 u59 59)⟩,⟨⟨(R Z921 u3 3),Z3761,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1519,(R Z2169 u122 122),Z2745⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2888,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1105,Z4049,Z1105,Z1105⟩,(R Z1715 u2 2),Z2367⟩,⟨⟨Z613,Z3375,Z613,Z613⟩,⟨(R u121 Z1260 121),Z4125,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1851,(R u57 Z2490 57)⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z3606,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1431,Z2019,(R Z2646 u123 123)⟩,⟨⟨(R Z950 u67 67),Z3799,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u63 Z1541 63),(R (R Z2222 u105 105) u123 123),Z2765⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u57 Z2927 57),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1150 71),Z4067,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1745 u66 66),Z2386⟩,⟨⟨(R u6 Z648 6),Z3422,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1307,Z4147,Z1307,Z1307⟩,Z1895,(R u121 Z2529 121)⟩,⟨⟨Z845,Z3656,Z845,Z845⟩,(R Z1476 u125 125),Z2054,Z2677⟩,⟨⟨Z990,Z3833,Z990,Z990⟩,(R Z1582 u127 127),(R u124 Z2266 124),Z2790⟩⟩,⟨⟨⟨Z453,(R (R Z3184 u58 58) u64 64),Z453,Z453⟩,⟨Z1191,Z4085,Z1191,Z1191⟩,Z1780,Z2415⟩,⟨⟨(R u7 Z688 7),Z3510,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1348 u59 59),(R u70 Z1940 70),Z2577⟩,⟨⟨Z886,Z3719,Z886,Z886⟩,Z1496,Z2124,Z2703⟩,⟨⟨Z1035,Z3879,Z1035,Z1035⟩,Z1621,(R (R Z2323 u105 105) u125 125),(R u63 Z2811 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2854 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1077 6),Z4035,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),Z2351⟩,⟨⟨(R (R Z525 u67 67) u76 76),Z3327,(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,⟨(R u57 Z1231 57),Z4109,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1834,Z2470⟩,⟨⟨Z735,Z3574,Z735,Z735⟩,Z1403,(R u71 Z1991 71),(R Z2620 u59 59)⟩,⟨⟨Z928,Z3775,Z928,Z928⟩,Z1525,(R Z2193 u59 59),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2895,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1120 7),Z4053,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1722,Z2372⟩,⟨⟨Z622,Z3382,Z622,Z622⟩,⟨Z1274,Z4130,Z1274,Z1274⟩,Z1869,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z804 1),Z3615,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1453 u61 61),Z2028,Z2651⟩,⟨⟨Z969,Z3806,Z969,Z969⟩,(R u63 Z1549 63),Z2228,Z2770⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1156 71),Z4071,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1751,(R u63 Z2390 63)⟩,⟨⟨(R u70 Z661 70),Z3428,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1318 u122 122),Z4153,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1905,Z2541⟩,⟨⟨Z856,Z3670,Z856,Z856⟩,(R Z1480 u125 125),(R Z2063 u72 72),(R u124 Z2682 124)⟩,⟨⟨Z999,Z3840,Z999,Z999⟩,(R Z1586 u127 127),Z2283,Z2794⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,⟨Z1198,Z4091,Z1198,Z1198⟩,Z1789,(R Z2431 u127 127)⟩,⟨⟨(R u7 Z697 7),Z3519,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1354,(R u70 Z1947 70),Z2586⟩,⟨⟨(R Z895 u66 66),Z3725,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1502,(R Z2140 u58 58),(R Z2721 u61 61)⟩,⟨⟨Z1043,(R (R Z4017 u12 12) u76 76),Z1043,Z1043⟩,Z1634,(R (R Z2328 u105 105) u125 125),(R u63 Z2817 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z2859,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R u70 Z1091 70),Z4039,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,Z2358⟩,⟨⟨Z590,Z3335,Z590,Z590⟩,⟨Z1237,Z4115,Z1237,Z1237⟩,Z1840,Z2479⟩,⟨⟨(R (R Z760 u8 8) u12 12),Z3579,(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,(R u124 Z1410 124),(R u71 Z1999 71),Z2630⟩,⟨⟨Z935,Z3782,Z935,Z935⟩,Z1530,Z2201,Z2755⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2904,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),Z4057,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1730,Z2378⟩,⟨⟨(R Z631 u69 69),Z3388,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1292 u58 58),Z4135,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1880,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z826 65),Z3620,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1459,Z2039,Z2659⟩,⟨⟨Z977,Z3823,Z977,Z977⟩,Z1555,Z2251,Z2781⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1172,Z4077,Z1172,Z1172⟩,Z1763,(R u63 Z2398 63)⟩,⟨⟨(R u70 Z670 70),Z3446,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1322,Z4160,Z1322,Z1322⟩,(R u6 Z1918 6),(R Z2563 u58 58)⟩,⟨⟨(R Z868 u2 2),Z3707,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1486,(R u57 Z2074 57),(R u124 Z2687 124)⟩,⟨⟨Z1003,Z3866,Z1003,Z1003⟩,(R Z1609 u64 64),(R Z2299 u61 61),Z2801⟩⟩,⟨⟨⟨Z474,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z474,Z474⟩,⟨Z1207,Z4095,Z1207,Z1207⟩,(R Z1797 u67 67),Z2435⟩,⟨⟨(R u7 Z704 7),Z3530,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1365,Z1952,(R Z2592 u122 122)⟩,⟨⟨Z900,Z3739,Z900,Z900⟩,Z1510,Z2154,Z2729⟩,⟨⟨(R Z1053 u69 69),(R (R Z4021 u12 12) u76 76),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1638 u128 128),Z2332,(R u63 Z2821 63)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R Z2883 u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1099 70),Z4043,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1704,Z2362⟩,⟨⟨(R Z602 u5 5),Z3352,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1252 121),Z4119,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1847,(R Z2485 u128 128)⟩,⟨⟨Z775,Z3595,Z775,Z775⟩,(R u124 Z1419 124),(R u71 Z2004 71),(R Z2641 u123 123)⟩,⟨⟨(R Z945 u67 67),Z3787,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1534,(R (R Z2217 u105 105) u123 123),Z2760⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z2909 u128 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),Z4063,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1741 u66 66),Z2382⟩,⟨⟨(R u6 Z641 6),Z3412,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1297,Z4141,Z1297,Z1297⟩,Z1886,(R u121 Z2522 121)⟩,⟨⟨(R u65 Z834 65),Z3651,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1466,Z2045,(R Z2668 u60 60)⟩,⟨⟨Z982,Z3827,Z982,Z982⟩,Z1565,(R u124 Z2257 124),Z2785⟩⟩,⟨⟨⟨Z431,(R (R (R Z3179 u58 58) u61 61) u64 64),Z431,Z431⟩,⟨(R Z1184 u8 8),Z4081,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1774,Z2409⟩,⟨⟨(R u70 Z677 70),Z3495,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1344 u59 59),(R u6 Z1924 6),Z2568⟩,⟨⟨Z878,Z3713,Z878,Z878⟩,Z1491,(R u57 Z2081 57),(R u124 Z2691 124)⟩,⟨⟨(R Z1025 u5 5),Z3875,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1615,Z2304,Z2805⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u12 12),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,⟨(R Z1214 u72 72),Z4100,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1803,(R Z2458 u64 64)⟩,⟨⟨(R u71 Z720 71),Z3559,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1373 u123 123),(R u7 Z1967 7),Z2600⟩,⟨⟨Z907,Z3757,Z907,Z907⟩,Z1514,(R (R Z2164 u105 105) u122 122),Z2736⟩,⟨⟨(R u6 Z1060 6),(R (R Z4025 u12 12) u76 76),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1647 1),Z2339,Z2833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2844,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1073 6),Z4032,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1670 65),Z2345⟩,⟨⟨(R (R Z521 u67 67) u76 76),Z3320,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,⟨(R u57 Z1225 57),Z4106,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1830,Z2465⟩,⟨⟨(R u71 Z729 71),Z3569,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1380,(R u7 Z1977 7),(R Z2616 u59 59)⟩,⟨⟨(R Z924 u3 3),Z3762,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1520,Z2170,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2889,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1110,Z4050,Z1110,Z1110⟩,(R Z1716 u2 2),Z2368⟩,⟨⟨Z616,Z3376,Z616,Z616⟩,⟨(R u121 Z1261 121),Z4126,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1852,(R u57 Z2493 57)⟩,⟨⟨Z792,Z3610,Z792,Z792⟩,Z1440,Z2022,Z2647⟩,⟨⟨Z951,Z3801,Z951,Z951⟩,(R u63 Z1543 63),Z2223,Z2766⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u57 Z2928 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1152 71),Z4068,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1746,Z2387⟩,⟨⟨(R u6 Z650 6),Z3424,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1309,Z4148,Z1309,Z1309⟩,(R Z1900 u69 69),(R u121 Z2531 121)⟩,⟨⟨Z847,Z3658,Z847,Z847⟩,(R Z1477 u125 125),(R Z2059 u72 72),(R u124 Z2678 124)⟩,⟨⟨Z992,Z3835,Z992,Z992⟩,(R Z1583 u127 127),(R Z2271 u76 76),Z2791⟩⟩,⟨⟨⟨Z454,Z3204,Z454,Z454⟩,⟨Z1193,Z4086,Z1193,Z1193⟩,Z1783,Z2419⟩,⟨⟨(R u7 Z691 7),Z3512,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1350,(R u70 Z1941 70),Z2579⟩,⟨⟨Z889,Z3721,Z889,Z889⟩,Z1497,Z2126,Z2707⟩,⟨⟨Z1037,Z3881,Z1037,Z1037⟩,Z1624,(R (R Z2325 u105 105) u125 125),Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2856 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,Z4036,Z1079,Z1079⟩,(R u65 Z1682 65),Z2353⟩,⟨⟨Z580,Z3328,Z580,Z580⟩,⟨(R u57 Z1232 57),Z4111,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1836,Z2472⟩,⟨⟨Z739,Z3575,Z739,Z739⟩,(R u124 Z1405 124),(R u71 Z1993 71),Z2623⟩,⟨⟨Z929,Z3776,Z929,Z929⟩,Z1526,(R Z2194 u59 59),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2897,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z1122 7),Z4054,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1724,Z2374⟩,⟨⟨Z625,Z3384,Z625,Z625⟩,⟨Z1275,Z4132,Z1275,Z1275⟩,(R Z1874 u5 5),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z811 1),Z3616,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1455,(R Z2033 u8 8),Z2653⟩,⟨⟨Z973,Z3811,Z973,Z973⟩,(R u63 Z1550 63),Z2234,Z2771⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u124 Z3098 124),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1158,Z4072,Z1158,Z1158⟩,Z1752,(R u63 Z2392 63)⟩,⟨⟨(R u70 Z664 70),Z3441,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1319 u122 122),Z4154,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1909 6),Z2547⟩,⟨⟨Z858,Z3689,Z858,Z858⟩,Z1481,(R u57 Z2067 57),Z2683⟩,⟨⟨Z1000,Z3841,Z1000,Z1000⟩,Z1587,Z2287,Z2796⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),(R (R Z3209 u122 122) u125 125),(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,⟨Z1200,Z4092,Z1200,Z1200⟩,(R Z1794 u67 67),(R Z2432 u127 127)⟩,⟨⟨(R u7 Z700 7),Z3521,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1356,(R u70 Z1949 70),(R Z2588 u122 122)⟩,⟨⟨(R Z896 u66 66),Z3733,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1505,(R Z2141 u58 58),(R Z2722 u61 61)⟩,⟨⟨Z1045,(R (R Z4018 u12 12) u76 76),Z1045,Z1045⟩,(R Z1635 u128 128),Z2329,Z2818⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R Z2880 u64 64),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R u70 Z1093 70),Z4040,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1695,Z2359⟩,⟨⟨Z596,Z3337,Z596,Z596⟩,⟨(R u121 Z1246 121),Z4116,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1841,(R Z2482 u128 128)⟩,⟨⟨(R (R Z761 u8 8) u12 12),Z3589,(R (R Z761 u8 8) u12 12),(R (R Z761 u8 8) u12 12)⟩,Z1412,(R u71 Z2000 71),Z2632⟩,⟨⟨Z937,Z3783,Z937,Z937⟩,Z1531,Z2203,Z2756⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z2906 u128 128),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z1129 7),Z4058,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1731,Z2379⟩,⟨⟨Z633,Z3390,Z633,Z633⟩,⟨(R Z1293 u58 58),Z4136,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1881,Z2511⟩,⟨⟨(R u65 Z828 65),Z3632,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1460,Z2040,Z2660⟩,⟨⟨Z978,Z3824,Z978,Z978⟩,Z1561,(R u124 Z2252 124),Z2782⟩⟩,⟨⟨⟨(R Z417 u105 105),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1176,Z4078,Z1176,Z1176⟩,(R Z1768 u3 3),(R u63 Z2399 63)⟩,⟨⟨(R u70 Z673 70),Z3469,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1328,Z4163,Z1328,Z1328⟩,(R u6 Z1920 6),(R Z2565 u58 58)⟩,⟨⟨Z873,Z3708,Z873,Z873⟩,Z1487,(R u57 Z2076 57),(R u124 Z2688 124)⟩,⟨⟨Z1004,Z3868,Z1004,Z1004⟩,(R Z1610 u64 64),(R Z2300 u61 61),Z2802⟩⟩,⟨⟨⟨Z490,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z490,Z490⟩,⟨(R Z1210 u72 72),Z4096,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R Z1798 u67 67),Z2437⟩,⟨⟨(R u7 Z706 7),Z3545,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1370 u123 123),Z1958,(R Z2593 u122 122)⟩,⟨⟨Z902,Z3746,Z902,Z902⟩,Z1511,Z2156,Z2730⟩,⟨⟨(R Z1054 u69 69),(R (R Z4022 u12 12) u76 76),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1639 u128 128),Z2333,(R u63 Z2823 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z2884 u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1100 70),Z4044,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1705,Z2363⟩,⟨⟨Z609,Z3353,Z609,Z609⟩,⟨(R u121 Z1255 121),Z4121,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1848,(R Z2486 u128 128)⟩,⟨⟨Z781,Z3596,Z781,Z781⟩,(R Z1422 u76 76),Z2005,(R Z2642 u123 123)⟩,⟨⟨(R Z947 u67 67),Z3789,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1535,(R (R Z2219 u105 105) u123 123),Z2761⟩⟩,⟨⟨⟨(R u1 Z376 1),(R Z2910 u128 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1144 71),Z4064,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1742 u66 66),Z2383⟩,⟨⟨(R u6 Z642 6),Z3413,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1298,Z4142,Z1298,Z1298⟩,Z1889,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z835 65),Z3652,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1468,Z2048,Z2674⟩,⟨⟨Z985,Z3828,Z985,Z985⟩,Z1566,Z2260,Z2786⟩⟩,⟨⟨⟨Z440,(R (R (R Z3180 u58 58) u61 61) u64 64),Z440,Z440⟩,⟨(R Z1186 u8 8),Z4082,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1775,Z2410⟩,⟨⟨(R u70 Z679 70),Z3501,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1345 u59 59),(R u6 Z1925 6),Z2570⟩,⟨⟨Z880,Z3715,Z880,Z880⟩,Z1492,(R u57 Z2083 57),(R u124 Z2693 124)⟩,⟨⟨(R Z1027 u5 5),Z3876,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1616,Z2306,Z2806⟩⟩,⟨⟨⟨Z512,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z512,Z512⟩,⟨(R Z1215 u72 72),Z4102,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1810,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z721 71),Z3563,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1374 u123 123),(R u7 Z1968 7),Z2601⟩,⟨⟨Z911,Z3758,Z911,Z911⟩,Z1516,(R (R Z2166 u105 105) u122 122),Z2738⟩,⟨⟨(R u6 Z1063 6),(R (R Z4026 u12 12) u76 76),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1650 1),Z2340,Z2835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2845,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z1074 6),Z4033,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1673 65),Z2346⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z3321,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,⟨(R u57 Z1226 57),Z4107,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1831,Z2466⟩,⟨⟨(R u71 Z730 71),Z3570,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1386,(R u7 Z1978 7),(R Z2618 u59 59)⟩,⟨⟨Z925,Z3763,Z925,Z925⟩,Z1522,Z2183,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2891,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1113 7),Z4051,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1720,Z2369⟩,⟨⟨Z618,Z3378,Z618,Z618⟩,⟨Z1263,Z4127,Z1263,Z1263⟩,Z1860,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z798 1),Z3613,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1450 u61 61),Z2023,Z2648⟩,⟨⟨Z952,Z3803,Z952,Z952⟩,(R u63 Z1544 63),Z2224,Z2767⟩⟩,⟨⟨⟨Z391,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z391,Z391⟩,⟨(R u71 Z1153 71),Z4069,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1748,(R u63 Z2388 63)⟩,⟨⟨(R u6 Z651 6),Z3425,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1312,Z4149,Z1312,Z1312⟩,(R Z1901 u69 69),(R u121 Z2532 121)⟩,⟨⟨Z849,Z3663,Z849,Z849⟩,(R Z1478 u125 125),(R Z2060 u72 72),Z2679⟩,⟨⟨Z994,Z3837,Z994,Z994⟩,(R Z1584 u127 127),Z2276,Z2792⟩⟩,⟨⟨⟨Z457,(R (R (R Z3205 u122 122) u125 125) u128 128),Z457,Z457⟩,⟨Z1194,Z4088,Z1194,Z1194⟩,Z1784,Z2421⟩,⟨⟨(R u7 Z694 7),Z3515,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1351,(R u70 Z1944 70),Z2580⟩,⟨⟨(R Z892 u66 66),Z3722,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1499,Z2135,Z2712⟩,⟨⟨Z1039,(R (R Z4015 u12 12) u76 76),Z1039,Z1039⟩,Z1625,(R Z2326 u125 125),(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2857 u127 127),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z1086 70),Z4037,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1685 65),Z2356⟩,⟨⟨Z586,Z3331,Z586,Z586⟩,⟨(R u57 Z1234 57),Z4113,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1837,Z2474⟩,⟨⟨Z749,Z3577,Z749,Z749⟩,Z1406,(R u71 Z1994 71),Z2624⟩,⟨⟨Z931,Z3778,Z931,Z931⟩,Z1528,(R Z2195 u59 59),Z2753⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2898,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1124 7),Z4055,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1725,Z2376⟩,⟨⟨(R Z627 u69 69),Z3385,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1277,Z4133,Z1277,Z1277⟩,(R Z1875 u5 5),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z821 65),Z3617,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1456,(R Z2034 u8 8),Z2654⟩,⟨⟨Z975,Z3816,Z975,Z975⟩,(R u63 Z1552 63),(R (R Z2248 u12 12) u60 60),Z2776⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1163,Z4073,Z1163,Z1163⟩,Z1754,(R u63 Z2394 63)⟩,⟨⟨(R u70 Z667 70),Z3443,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1320 u122 122),Z4156,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1912 6),Z2551⟩,⟨⟨Z860,Z3690,Z860,Z860⟩,Z1482,(R u57 Z2070 57),(R u124 Z2684 124)⟩,⟨⟨Z1001,Z3854,Z1001,Z1001⟩,Z1589,Z2289,Z2797⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),(R (R Z3210 u122 122) u128 128),(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,⟨Z1202,Z4093,Z1202,Z1202⟩,(R Z1795 u67 67),(R Z2433 u127 127)⟩,⟨⟨(R u7 Z701 7),Z3522,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1359,(R u70 Z1950 70),(R Z2589 u122 122)⟩,⟨⟨(R Z897 u66 66),Z3735,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1508,(R Z2142 u58 58),(R Z2726 u61 61)⟩,⟨⟨Z1048,(R (R Z4019 u12 12) u76 76),Z1048,Z1048⟩,(R Z1636 u128 128),Z2330,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R Z2881 u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1095 70),Z4041,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1698,Z2360⟩,⟨⟨Z599,Z3339,Z599,Z599⟩,⟨(R u121 Z1249 121),Z4117,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1842,Z2483⟩,⟨⟨Z768,Z3591,Z768,Z768⟩,(R u124 Z1414 124),(R u71 Z2002 71),Z2636⟩,⟨⟨Z939,Z3784,Z939,Z939⟩,Z1532,Z2205,Z2758⟩⟩,⟨⟨⟨Z368,(R Z2907 u128 128),Z368,Z368⟩,⟨(R u7 Z1130 7),Z4059,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1733,Z2380⟩,⟨⟨(R u6 Z635 6),Z3408,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1294 u58 58),Z4138,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1883,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z830 65),Z3641,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1462,Z2042,Z2663⟩,⟨⟨Z979,Z3825,Z979,Z979⟩,Z1562,Z2254,Z2783⟩⟩,⟨⟨⟨Z421,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z421,Z421⟩,⟨Z1178,Z4079,Z1178,Z1178⟩,(R Z1769 u3 3),(R u63 Z2401 63)⟩,⟨⟨(R u70 Z674 70),Z3470,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1333,(R u6 Z1921 6),(R Z2566 u58 58)⟩,⟨⟨Z875,Z3710,Z875,Z875⟩,Z1488,(R u57 Z2078 57),Z2689⟩,⟨⟨Z1013,Z3873,Z1013,Z1013⟩,(R Z1613 u64 64),(R Z2301 u61 61),Z2803⟩⟩,⟨⟨⟨Z493,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z493,Z493⟩,⟨(R Z1212 u72 72),Z4097,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1799,Z2439⟩,⟨⟨(R u71 Z714 71),Z3546,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1371 u123 123),(R u7 Z1962 7),Z2594⟩,⟨⟨Z903,Z3749,Z903,Z903⟩,Z1512,Z2158,Z2732⟩,⟨⟨(R Z1056 u69 69),(R (R Z4023 u12 12) u76 76),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1640,Z2335,(R u63 Z2824 63)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R Z2885 u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1102 70),Z4046,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1707,Z2365⟩,⟨⟨Z610,Z3372,Z610,Z610⟩,⟨(R u121 Z1257 121),Z4123,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1849,(R Z2487 u128 128)⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z3598,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1428,Z2011,(R Z2644 u123 123)⟩,⟨⟨(R Z948 u67 67),Z3791,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1537,(R (R Z2220 u105 105) u123 123),Z2762⟩⟩,⟨⟨⟨(R u1 Z377 1),(R Z2911 u128 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1146 71),Z4065,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1743 u66 66),Z2384⟩,⟨⟨(R u6 Z644 6),Z3415,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1301,Z4143,Z1301,Z1301⟩,Z1890,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z837 65),Z3653,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1471,Z2049,(R u124 Z2675 124)⟩,⟨⟨Z988,Z3829,Z988,Z988⟩,Z1571,(R u124 Z2261 124),Z2787⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,⟨(R Z1187 u8 8),Z4083,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1777,Z2412⟩,⟨⟨Z682,Z3505,Z682,Z682⟩,(R Z1346 u59 59),(R u70 Z1935 70),Z2571⟩,⟨⟨Z882,Z3716,Z882,Z882⟩,Z1493,Z2117,Z2696⟩,⟨⟨Z1032,Z3877,Z1032,Z1032⟩,Z1618,Z2311,Z2807⟩⟩,⟨⟨⟨Z513,Z3317,Z513,Z513⟩,⟨Z1216,Z4103,Z1216,Z1216⟩,Z1820,(R Z2460 u64 64)⟩,⟨⟨(R u71 Z723 71),Z3564,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1375,(R u7 Z1971 7),Z2606⟩,⟨⟨Z913,Z3759,Z913,Z913⟩,Z1517,(R (R Z2167 u105 105) u122 122),Z2739⟩,⟨⟨(R u6 Z1067 6),(R (R Z4027 u12 12) u76 76),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1653 1),Z2341,Z2836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z2853 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1076 6),Z4034,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1676 65),Z2348⟩,⟨⟨(R (R Z524 u67 67) u76 76),Z3323,(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,⟨(R u57 Z1229 57),Z4108,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1833,Z2468⟩,⟨⟨(R u71 Z732 71),Z3572,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1402,(R u71 Z1988 71),(R Z2619 u59 59)⟩,⟨⟨Z926,Z3767,Z926,Z926⟩,Z1523,(R Z2191 u59 59),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2892,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1118 7),Z4052,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1721,Z2371⟩,⟨⟨Z619,Z3380,Z619,Z619⟩,⟨Z1269,Z4128,Z1269,Z1269⟩,Z1866,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z802 1),Z3614,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1451 u61 61),Z2025,Z2650⟩,⟨⟨Z962,Z3805,Z962,Z962⟩,(R u63 Z1547 63),Z2225,Z2768⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u121 Z2943 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1155 71),Z4070,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1749,Z2389⟩,⟨⟨(R u6 Z653 6),Z3427,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1317 u122 122),Z4151,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1903 u69 69),Z2537⟩,⟨⟨Z854,Z3666,Z854,Z854⟩,(R Z1479 u125 125),(R Z2061 u72 72),(R u124 Z2681 124)⟩,⟨⟨Z998,Z3839,Z998,Z998⟩,(R Z1585 u127 127),Z2278,Z2793⟩⟩,⟨⟨⟨Z466,(R (R (R Z3206 u122 122) u125 125) u128 128),Z466,Z466⟩,⟨Z1196,Z4090,Z1196,Z1196⟩,Z1786,(R Z2429 u127 127)⟩,⟨⟨(R u7 Z695 7),Z3517,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1353,(R u70 Z1946 70),Z2583⟩,⟨⟨(R Z894 u66 66),Z3724,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1500,(R Z2138 u58 58),Z2713⟩,⟨⟨Z1041,(R (R Z4016 u12 12) u76 76),Z1041,Z1041⟩,Z1630,(R (R Z2327 u105 105) u125 125),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R Z2858 u127 127),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,⟨(R u70 Z1089 70),Z4038,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1687 u105 105),Z2357⟩,⟨⟨Z587,Z3333,Z587,Z587⟩,⟨(R u57 Z1235 57),Z4114,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1839,Z2476⟩,⟨⟨Z755,Z3578,Z755,Z755⟩,(R u124 Z1408 124),(R u71 Z1997 71),Z2626⟩,⟨⟨Z933,Z3780,Z933,Z933⟩,Z1529,(R Z2196 u59 59),Z2754⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2901,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1126 7),Z4056,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1727,Z2377⟩,⟨⟨(R Z628 u69 69),Z3386,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1291 u58 58),Z4134,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1879,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z824 65),Z3619,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1457,(R Z2035 u8 8),Z2657⟩,⟨⟨Z976,Z3817,Z976,Z976⟩,(R u63 Z1553 63),Z2250,Z2780⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1170,Z4075,Z1170,Z1170⟩,Z1760,(R u63 Z2396 63)⟩,⟨⟨(R u70 Z668 70),Z3445,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1321 u122 122),Z4158,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1915 6),(R Z2562 u58 58)⟩,⟨⟨Z863,Z3696,Z863,Z863⟩,Z1485,(R u57 Z2072 57),Z2685⟩,⟨⟨Z1002,Z3861,Z1002,Z1002⟩,Z1590,(R Z2297 u61 61),Z2800⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),(R u63 Z3231 63),(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,⟨Z1204,Z4094,Z1204,Z1204⟩,(R Z1796 u67 67),(R Z2434 u127 127)⟩,⟨⟨(R u7 Z703 7),Z3524,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1360,(R u70 Z1951 70),(R Z2591 u122 122)⟩,⟨⟨Z898,Z3737,Z898,Z898⟩,Z1509,(R Z2143 u58 58),Z2727⟩,⟨⟨(R Z1051 u69 69),(R (R Z4020 u12 12) u76 76),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1637 u128 128),Z2331,(R u63 Z2820 63)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2882,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1097 70),Z4042,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1701,Z2361⟩,⟨⟨(R Z601 u5 5),Z3341,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1251 121),Z4118,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1846,(R Z2484 u128 128)⟩,⟨⟨Z769,Z3593,Z769,Z769⟩,(R u124 Z1416 124),(R u71 Z2003 71),Z2639⟩,⟨⟨Z942,Z3786,Z942,Z942⟩,Z1533,Z2214,Z2759⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2908,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),Z4061,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1736,Z2381⟩,⟨⟨(R u6 Z638 6),Z3410,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1295 u58 58),Z4140,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1884,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z832 65),Z3645,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1465,Z2043,Z2666⟩,⟨⟨Z981,Z3826,Z981,Z981⟩,Z1563,(R u124 Z2255 124),Z2784⟩⟩,⟨⟨⟨Z428,Z3158,Z428,Z428⟩,⟨Z1181,Z4080,Z1181,Z1181⟩,Z1773,Z2404⟩,⟨⟨(R u70 Z676 70),Z3472,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1334,(R u6 Z1923 6),(R Z2567 u58 58)⟩,⟨⟨Z876,Z3712,Z876,Z876⟩,Z1490,(R u57 Z2080 57),(R u124 Z2690 124)⟩,⟨⟨Z1022,Z3874,Z1022,Z1022⟩,Z1614,(R Z2302 u61 61),Z2804⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,⟨(R Z1213 u72 72),Z4098,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1800,(R Z2456 u64 64)⟩,⟨⟨(R u71 Z717 71),Z3550,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1372 u123 123),(R u7 Z1965 7),Z2595⟩,⟨⟨Z905,Z3756,Z905,Z905⟩,Z1513,Z2161,Z2733⟩,⟨⟨Z1057,(R (R Z4024 u12 12) u76 76),Z1057,Z1057⟩,(R u1 Z1644 1),Z2337,Z2829⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z2886,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1103 70),Z4048,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1710,Z2366⟩,⟨⟨Z612,Z3373,Z612,Z612⟩,⟨(R u121 Z1258 121),Z4124,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1850,Z2488⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z3602,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1430,Z2016,(R Z2645 u123 123)⟩,⟨⟨(R Z949 u67 67),Z3792,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u63 Z1538 63),(R Z2221 u123 123),Z2764⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u57 Z2926 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),Z4066,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1744 u66 66),(R u63 Z2385 63)⟩,⟨⟨(R u6 Z647 6),Z3417,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1306,Z4145,Z1306,Z1306⟩,Z1892,(R u121 Z2528 121)⟩,⟨⟨Z840,Z3654,Z840,Z840⟩,Z1475,Z2051,Z2676⟩,⟨⟨Z989,Z3830,Z989,Z989⟩,Z1572,(R u124 Z2263 124),Z2788⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),(R (R Z3183 u58 58) u61 61),(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,⟨Z1190,Z4084,Z1190,Z1190⟩,Z1778,Z2413⟩,⟨⟨Z686,Z3509,Z686,Z686⟩,(R Z1347 u59 59),(R u70 Z1938 70),Z2573⟩,⟨⟨Z884,Z3718,Z884,Z884⟩,Z1494,Z2121,Z2700⟩,⟨⟨Z1034,Z3878,Z1034,Z1034⟩,Z1619,Z2317,(R u63 Z2808 63)⟩⟩,⟨⟨⟨Z516,Z3318,Z516,Z516⟩,⟨(R u57 Z1220 57),Z4104,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1827,(R Z2461 u64 64)⟩,⟨⟨(R u71 Z726 71),Z3566,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1376,(R u7 Z1974 7),Z2607⟩,⟨⟨Z916,Z3760,Z916,Z916⟩,Z1518,(R (R Z2168 u105 105) u122 122),Z2742⟩,⟨⟨(R u6 Z1069 6),(R (R Z4028 u12 12) u76 76),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1655 1),Z2342,Z2838⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835537 ok1835537)
