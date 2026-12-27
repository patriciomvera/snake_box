import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1672697 : Store4 := (node (node (node (node (node (node (lf 17314627618) (lf 3195139) (lf 17314627618) (lf 17314627618)) (node (lf 35737416622121) (lf 128656283091016) (lf 35737416622121) (lf 35737416622121)) (lf 128107132035269) (lf 61029808365639)) (node (node (lf 837756402579759250) (lf 3391797) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639465) (lf 13893198023) (lf 59930565189709)) (node (node (lf 55528088969251) (lf 3277149) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971885) (lf 123709622493385) (lf 140203773485231)) (node (node (lf 32438747488291) (lf 1376296) (lf 32438747488291) (lf 32438747488291)) (lf 14161600707) (lf 53332690051153) (lf 17248887001))) (node (node (node (lf 13691617436) (lf 3178765) (lf 13691617436) (lf 13691617436)) (node (lf 106114751766697) (lf 131956025983066) (lf 106114751766697) (lf 106114751766697)) (lf 58829979639883) (lf 9076870067985174806694)) (node (node (lf 12684861595) (lf 3408193) (lf 12684861595) (lf 12684861595)) (lf 11584834534455803985946) (lf 12396716465226540220488) (lf 139104127639781)) (node (node (lf 125906229469349) (lf 3506533) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117051) (lf 122060489244874) (lf 13577312605488510795824)) (node (node (lf 1053944579064430763) (lf 109963242962996) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 11953940565911115702338) (lf 1153045214564909264) (lf 141304224653501))) (node (node (node (lf 5704687637) (lf 3522841) (lf 5704687637) (lf 5704687637)) (node (lf 12148170899) (lf 138553901154406) (lf 12148170899) (lf 12148170899)) (lf 5436448843) (lf 128108474212521)) (node (node (lf 6510092321) (lf 3375433) (lf 6510092321) (lf 6510092321)) (lf 1548349) (lf 696403) (lf 9298226494919463764140)) (node (node (lf 127005338427555) (lf 3375473) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238511067168) (lf 53332555767837) (lf 132507057856689)) (node (node (lf 15906218155) (lf 1867876) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 15504023779) (lf 141304358887615))) (node (node (node (lf 3825475605) (lf 3424553) (lf 3825475605) (lf 3825475605)) (lf 101716973740181) (lf 1695823) (lf 131407546245291)) (node (node (lf 3422871587) (lf 3391829) (lf 3422871587) (lf 3422871587)) (lf 68723570810909) (lf 1531274456545771588) (lf 69826438291535)) (node (node (lf 101716168335497) (lf 3219847) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933595545776) (lf 69825364451407) (lf 2023651)) (node (node (lf 4228243495) (lf 139650460008506) (lf 4228243495) (lf 4228243495)) (lf 126457663250626) (lf 13134568224772871192612) (lf 141304358904033)))) (node (node (node (node (lf 13020446866) (lf 3326211) (lf 13020446866) (lf 13020446866)) (node (lf 62125695672361) (lf 119860995244116) (lf 62125695672361) (lf 62125695672361)) (lf 128107668971721) (lf 1612345298024710182)) (node (node (lf 2214830107) (lf 3522869) (lf 2214830107) (lf 2214830107)) (lf 12416622761) (lf 16040714439) (lf 68727060930661)) (node (node (lf 55528894308389) (lf 3342687) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697948) (lf 123159866671304) (lf 9372026984762366017710)) (node (node (lf 10994736874783114616866) (lf 116559507521576) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8338874188302428700867) (lf 1585320401457348640) (lf 140753999036632))) (node (node (node (lf 1695903) (lf 3293453) (lf 1695903) (lf 1695903)) (node (lf 864788446912544936) (lf 126458870415456) (lf 864788446912544936) (lf 864788446912544936)) (lf 12175328519692063703115) (lf 128108608659625)) (node (node (lf 846764701413228692) (lf 3522881) (lf 846764701413228692) (lf 846764701413228692)) (lf 103916399648923) (lf 132505178595529) (lf 139104127639725)) (node (node (lf 1026919682362613922) (lf 3424615) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 140200551866527) (lf 999919527894007962) (lf 132507192107241)) (node (node (lf 3020251173) (lf 125356405981236) (lf 3020251173) (lf 3020251173)) (lf 117111747289283) (lf 9445746397715736690848) (lf 140754468831420))) (node (node (node (lf 117110136283283) (lf 3277083) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 139653681234026) (lf 1482805) (lf 1482805)) (lf 6241787981) (lf 8855486620552901755048)) (node (node (lf 123708011454623) (lf 3490121) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311931) (lf 680003) (lf 69826572574827)) (node (node (lf 126455515504802) (lf 3482023) (lf 126455515504802) (lf 126455515504802)) (lf 141300197744829) (lf 68725718556701) (lf 141303419314353)) (node (node (lf 12684992677) (lf 2064508) (lf 12684992677) (lf 12684992677)) (lf 56630151028807) (lf 15772475619) (lf 1153061708850118878))) (node (node (node (lf 155035032059931) (lf 3162411) (lf 155035032059931) (lf 155035032059931)) (lf 103916265447589) (lf 7449747535) (lf 129207851638955)) (node (node (lf 11208532131) (lf 3539285) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 119311307530437) (lf 140203907735787)) (node (node (lf 101716168319113) (lf 3441021) (lf 101716168319113) (lf 101716168319113)) (lf 9445602263833815416992) (lf 140202833862875) (lf 1859763)) (node (node (lf 11879702699) (lf 123158187999296) (lf 11879702699) (lf 11879702699)) (lf 12101424440460528091144) (lf 130307497681061) (lf 17249050849)))) (node (node (node (node (lf 1376393) (lf 3482023) (lf 1376393) (lf 1376393)) (node (lf 11216124826914795126824) (lf 128657088397396) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8560262138234951729288) (lf 131407277777063)) (node (node (lf 2214830101) (lf 3473723) (lf 2214830101) (lf 2214830101)) (lf 34638710399019) (lf 53331750412361) (lf 68727060930605)) (node (node (lf 10773348927599370608674) (lf 3473761) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 1564735) (lf 52232909905995) (lf 9372022478413690945710)) (node (node (lf 129204227498147) (lf 126455112319016) (lf 129204227498147) (lf 129204227498147)) (lf 55530505150531) (lf 123710025179345) (lf 140753059381432))) (node (node (node (lf 12013707411) (lf 3244303) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564863656) (lf 139653010145376) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 129207314784459) (lf 15638257865)) (node (node (lf 12819095707) (lf 3178821) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 132506252353741) (lf 139104396091597)) (node (node (lf 25841275035683) (lf 3359083) (lf 25841275035683) (lf 25841275035683)) (lf 9371810785588751483038) (lf 53332555816989) (lf 141303419363561)) (node (node (lf 7315267629) (lf 138550545711156) (lf 7315267629) (lf 7315267629)) (lf 125907840344261) (lf 7181475939) (lf 69826438225983))) (node (node (node (lf 116560313360530) (lf 3227941) (lf 116560313360530) (lf 116560313360530)) (lf 29140480991253) (lf 7315628109) (lf 59930564976683)) (node (node (lf 1008911880453079196) (lf 3244363) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723570860077) (lf 14295916691) (lf 62129856897103)) (node (node (lf 10920724719606218145828) (lf 3391859) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691323553) (lf 6510338139) (lf 8892402629997261095088)) (node (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (lf 12027736546106405347394) (lf 15772442787) (lf 1148553160883421374))) (node (node (node (lf 120407194837147) (lf 3309867) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571364) (lf 6375989319) (lf 1062978719843958954)) (node (node (lf 11476983971) (lf 3473751) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 118761551708356) (lf 132507192058063)) (node (node (lf 8560118009301034123428) (lf 3359103) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 140202699612367) (lf 2023655)) (node (node (lf 11745452199) (lf 131954281152576) (lf 11745452199) (lf 11745452199)) (lf 114912455614661) (lf 128108474179749) (lf 141304224555201)))) (node (node (node (node (lf 147339658756124) (lf 3178761) (lf 147339658756124) (lf 147339658756124)) (node (lf 132503030849709) (lf 123159932829786) (lf 132503030849709) (lf 132503030849709)) (lf 50032947060803) (lf 9076870068535266394278)) (node (node (lf 6241361941) (lf 3162431) (lf 6241361941) (lf 6241361941)) (lf 34638576115739) (lf 62127843418185) (lf 132507057873125)) (node (node (lf 125905692565667) (lf 3375461) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 122610245066955) (lf 62129856716849)) (node (node (lf 129205167055019) (lf 139649252048936) (lf 129205167055019) (lf 129205167055019)) (lf 55531042054213) (lf 123710025113761) (lf 208915598639164))) (node (node (node (lf 945853788618653843) (lf 3375385) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 3959840803) (lf 138553766936676) (lf 3959840803) (lf 3959840803)) (lf 129207314768067) (lf 132506789388489)) (node (node (lf 1318945) (lf 3162439) (lf 1318945) (lf 1318945)) (lf 855787295844221082) (lf 1080987069898670284) (lf 9298240007368016167116)) (node (node (lf 1324114368627269666) (lf 3309933) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 35738356162593) (lf 68725718605901) (lf 141303419363505)) (node (node (lf 90673421238059478307651620) (lf 1638472) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1026932878649893058) (lf 6913024067) (lf 1720444884026638398))) (node (node (node (lf 466965) (lf 3227943) (lf 466965) (lf 466965)) (lf 11363464594523139899412) (lf 14027432133) (lf 13355938164705535279146)) (node (node (lf 2617548835) (lf 3178833) (lf 2617548835) (lf 2617548835)) (lf 68723839311925) (lf 1744981) (lf 69826438324327)) (node (node (lf 97318121824421) (lf 3539315) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728433) (lf 8523620447) (lf 811091)) (node (node (lf 7449485359) (lf 126456320278586) (lf 7449485359) (lf 7449485359)) (lf 127007486173379) (lf 59930162274341) (lf 141304359002305))) (node (node (node (lf 102815008776339) (lf 3211569) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 14027448523) (lf 68727060930667)) (node (node (lf 15235113123) (lf 3391835) (lf 15235113123) (lf 15235113123)) (lf 106115557138589) (lf 118761551593620) (lf 140203773485287)) (node (node (lf 8560118009301034107016) (lf 3473791) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 1144037465621479582) (lf 17249001657)) (node (node (lf 16040452263) (lf 119860189937736) (lf 16040452263) (lf 16040452263)) (lf 119311039013063) (lf 1044961022799544484) (lf 141303419248833))))) (node (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 62125695688745) (lf 131954818023496) (lf 62125695688745) (lf 62125695688745)) (lf 128107668906181) (lf 61029808136231)) (node (node (lf 981871590655615122) (lf 3424565) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362543145) (lf 14966972619) (lf 59930565189677)) (node (node (lf 55528894275619) (lf 3342685) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 15101272277) (lf 140203773452495)) (node (node (lf 58827831894059) (lf 102265856147496) (lf 58827831894059) (lf 58827831894059)) (lf 15235342531) (lf 53332689952801) (lf 17248886969))) (node (node (node (lf 647215) (lf 3195149) (lf 647215) (lf 647215)) (node (lf 132503030833321) (lf 138553095848026) (lf 132503030833321) (lf 132503030833321)) (lf 58829979607107) (lf 132506789404901)) (node (node (lf 10805813397) (lf 3440961) (lf 10805813397) (lf 10805813397)) (lf 11584825526706189451290) (lf 12396716473473078771788) (lf 130307900350669)) (node (node (lf 125906229502117) (lf 3539301) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117039) (lf 122060489244826) (lf 13577312605488510795824)) (node (node (lf 1053944578930204834) (lf 116560312827956) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 112713432342723) (lf 1013431976446263456) (lf 17181941996))) (node (node (node (lf 46732801187861) (lf 3162395) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 139653412798566) (lf 12550824099) (lf 12550824099)) (lf 5167996997) (lf 16175145161)) (node (node (lf 1297089473536073756) (lf 3408201) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 35738222026805) (lf 6107603027) (lf 9298240007367613317292)) (node (node (lf 95668787273890) (lf 3408241) (lf 95668787273890) (lf 95668787273890)) (lf 11806208974138999439392) (lf 68725987057741) (lf 141303419347153)) (node (node (lf 11879686309) (lf 1884262) (lf 11879686309) (lf 11879686309)) (lf 4899528771) (lf 15772459235) (lf 141304358756543))) (node (node (node (lf 1261038684136964104) (lf 3457321) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 103915996995749) (lf 5436465227) (lf 130307900334251)) (node (node (lf 3422904355) (lf 3424597) (lf 3422904355) (lf 3422904355)) (lf 95507501207548606221221916) (lf 1531274456545771540) (lf 69826438291503)) (node (node (lf 128105521160359) (lf 3375485) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545760) (lf 8523604047) (lf 2023635)) (node (node (lf 7449468967) (lf 109964048269376) (lf 7449468967) (lf 7449468967)) (lf 1646665) (lf 1603340847750348836) (lf 141304358904001)))) (node (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 123159530176596) (lf 62126769446957) (lf 62126769446957)) (lf 8560262142083443769540) (lf 1612349146650951718)) (node (node (lf 1946378261) (lf 3359035) (lf 1946378261) (lf 1946378261)) (lf 12953526441) (lf 16040845519) (lf 62129722662989)) (node (node (lf 55528894341157) (lf 3375457) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401632412) (lf 1794139) (lf 8855513644349823500462)) (node (node (lf 102816082665643) (lf 119858042454056) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 12986944728738600452128) (lf 140753999036600))) (node (node (node (lf 1695919) (lf 3326221) (lf 1695919) (lf 1695919)) (node (lf 1080961229026328744) (lf 128657893703776) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 120410416455883) (lf 16175145191)) (node (node (lf 10805829787) (lf 3547567) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 132506252353743) (lf 139104396091621)) (node (node (lf 1026919682631049378) (lf 3457383) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 864796144299262110) (lf 53332555817045) (lf 141303419363565)) (node (node (lf 7315234859) (lf 126455917625396) (lf 7315234859) (lf 7315234859)) (lf 125907840311491) (lf 1153045214162190496) (lf 16980476092))) (node (node (node (lf 117110136348821) (lf 3211553) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638579237) (lf 138554572243056) (lf 31339638579237) (lf 31339638579237)) (lf 7315529805) (lf 1925227)) (node (node (lf 123708011454621) (lf 3539273) (lf 123708011454621) (lf 123708011454621)) (lf 33539064504365) (lf 6107586627) (lf 62129856929871)) (node (node (lf 1384489) (lf 3506545) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 105180088500219139439820828) (lf 132506789224625)) (node (node (lf 15906218149) (lf 2080894) (lf 15906218149) (lf 15906218149)) (lf 6912811079) (lf 15504007363) (lf 1153061708850118846))) (node (node (node (lf 155037179543579) (lf 3195179) (lf 155037179543579) (lf 155037179543579)) (lf 103916265447573) (lf 5302214727) (lf 1071986469458690250)) (node (node (lf 11476967587) (lf 3359063) (lf 11476967587) (lf 11476967587)) (lf 139101174472891) (lf 119311307530389) (lf 132507192090831)) (node (node (lf 128105521160357) (lf 3473789) (lf 128105521160357) (lf 128105521160357)) (lf 4765294659) (lf 123710025195679) (lf 1728691)) (node (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (lf 1477220814650114056) (lf 125909316706469) (lf 17249050817)))) (node (node (node (node (lf 1638537) (lf 3514795) (lf 1638537) (lf 1638537)) (node (lf 11216124835161333678124) (lf 131955623329876) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 8560262142083443769480) (lf 128108608413863)) (node (node (lf 4093911069) (lf 3506491) (lf 4093911069) (lf 4093911069)) (lf 34638710399003) (lf 62127843434569) (lf 68726792429645)) (node (node (lf 99517145063587) (lf 3490145) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244527) (lf 12765570287955625001034) (lf 1974385)) (node (node (lf 129205167038635) (lf 128654135607336) (lf 129205167038635) (lf 129205167038635)) (lf 55531042021443) (lf 141302345490649) (lf 2072701))) (node (node (node (lf 14161191059) (lf 3260687) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 126459138850916) (lf 1466419) (lf 1466419)) (lf 120410416439491) (lf 15638257833)) (node (node (lf 14966579355) (lf 3195205) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 132506252353737) (lf 139104396091565)) (node (node (lf 56627600613411) (lf 3391851) (lf 56627600613411) (lf 56627600613411)) (lf 1144019871287591070) (lf 51133398294605) (lf 132507192074449)) (node (node (lf 4094009381) (lf 139650057355316) (lf 4094009381) (lf 4094009381)) (lf 125908377215173) (lf 6778806339) (lf 210015244632158))) (node (node (node (lf 116560313417877) (lf 3309861) (lf 116560313417877) (lf 116560313417877)) (lf 11363464596172608782372) (lf 14027432139) (lf 13355938164705535475786)) (node (node (lf 123158188531870) (lf 3260747) (lf 123158188531870) (lf 123158188531870)) (lf 68723570860061) (lf 14698569923) (lf 62129856897071)) (node (node (lf 10920724715757726105608) (lf 3424627) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115557171377) (lf 53332690034767) (lf 9445818464107209818288)) (node (node (lf 3288719403) (lf 119859250413626) (lf 3288719403) (lf 3288719403)) (lf 113812943986883) (lf 8634112179769926238370) (lf 17249067261))) (node (node (node (lf 102814874558611) (lf 3457325) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571348) (lf 7449731143) (lf 1071985919098699946)) (node (node (lf 12013854883) (lf 3490135) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 118761551708308) (lf 132507192058031)) (node (node (lf 8560081976655523119240) (lf 3383707) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644359235) (lf 140202699612319) (lf 17114783975)) (node (node (lf 12819226795) (lf 138551351017536) (lf 12819226795) (lf 12819226795)) (lf 119310502125765) (lf 130307497435301) (lf 17248952545)))) (node (node (node (node (lf 1417373) (lf 3211529) (lf 1417373) (lf 1417373)) (node (lf 106114751783081) (lf 125358956118106) (lf 106114751783081) (lf 106114751783081)) (lf 58829040083011) (lf 8781695141208057757862)) (node (node (lf 6241624093) (lf 3277119) (lf 6241624093) (lf 6241624093)) (lf 34638576050203) (lf 62128917192781) (lf 139104396091627)) (node (node (lf 125906229436579) (lf 3391845) (lf 125906229436579) (lf 125906229436579)) (lf 1432179870104240174) (lf 122610245066907) (lf 62129722499121)) (node (node (lf 129205167022243) (lf 1474612) (lf 129205167022243) (lf 129205167022243)) (lf 55531042086981) (lf 141302345490593) (lf 1711436585126035516))) (node (node (node (lf 1220629) (lf 3408153) (lf 1220629) (lf 1220629)) (node (lf 1378133375302656034) (lf 139653278580836) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 981897982156300482) (lf 132506789388457)) (node (node (lf 4362346525) (lf 3211591) (lf 4362346525) (lf 4362346525)) (lf 855787295844155546) (lf 1080987069898670280) (lf 9298240007368016167084)) (node (node (lf 96218610196643) (lf 3342701) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238779568176) (lf 68725718605853) (lf 132507191877809)) (node (node (lf 11879686315) (lf 1736788) (lf 11879686315) (lf 11879686315)) (lf 1026937276696404162) (lf 6913024035) (lf 1720444884026638398))) (node (node (node (lf 270345) (lf 3309863) (lf 270345) (lf 270345)) (lf 11363464596172608667668) (lf 15906513101) (lf 13355929156955920744490)) (node (node (lf 2885984291) (lf 3211601) (lf 2885984291) (lf 2885984291)) (lf 68723839311917) (lf 51132995625029) (lf 61030076833839)) (node (node (lf 101716168335525) (lf 3252619) (lf 101716168335525) (lf 101716168335525)) (lf 106115288670369) (lf 69825498701903) (lf 811059)) (node (node (lf 3154468903) (lf 128655343566906) (lf 3154468903) (lf 3154468903)) (lf 113263121064130) (lf 1603340847750594628) (lf 17249067249))) (node (node (node (lf 120407194820755) (lf 3309873) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 14027448519) (lf 62129722712141)) (node (node (lf 8338730055520019054755) (lf 3440987) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472885) (lf 778323) (lf 131407411994831)) (node (node (lf 1400875) (lf 3506559) (lf 1400875) (lf 1400875)) (lf 14161584323) (lf 1144037465621381278) (lf 16577798361)) (node (node (lf 16040583343) (lf 123158724870216) (lf 16040583343) (lf 16040583343)) (lf 114912455614601) (lf 1062975421309026468) (lf 9482770506746634698944))))) (node (node (node (node (node (lf 1597587) (lf 3227907) (lf 1597587) (lf 1597587)) (node (lf 62126769446959) (lf 138551887888456) (lf 62126769446959) (lf 62126769446959)) (lf 119310502109321) (lf 1612349146651181126)) (node (node (lf 981886983952621714) (lf 3473717) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288703145) (lf 16040714443) (lf 68726792478797)) (node (node (lf 29140078370853) (lf 3211615) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 14564368585) (lf 140203773452463)) (node (node (lf 58827831861283) (lf 105564391079976) (lf 58827831861283) (lf 58827831861283)) (lf 14161633475) (lf 53332555735073) (lf 17248755897))) (node (node (node (lf 18120032302) (lf 3244301) (lf 18120032302) (lf 18120032302)) (node (lf 132504104607917) (lf 139652607492186) (lf 132504104607917) (lf 132504104607917)) (lf 12175256455500821782594) (lf 15638257893)) (node (node (lf 12684894365) (lf 3473729) (lf 12684894365) (lf 12684894365)) (lf 105016045559979) (lf 123709085573325) (lf 130307900350637)) (node (node (lf 810742502202319010) (lf 3359079) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200686117023) (lf 122060489179290) (lf 1657386792661942320)) (node (node (lf 1417261) (lf 119858847760436) (lf 1417261) (lf 1417261)) (lf 117111478853827) (lf 1153045214564909216) (lf 140754468831420))) (node (node (node (lf 99516339626131) (lf 3195163) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 131957099724906) (lf 12550824083) (lf 12550824083)) (lf 7315497035) (lf 16175145129)) (node (node (lf 106113677910173) (lf 3424585) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026797) (lf 5704933443) (lf 1957999)) (node (node (lf 126455112851618) (lf 3441009) (lf 126455112851618) (lf 126455112851618)) (lf 106115691421881) (lf 68725987057693) (lf 132507057660081)) (node (node (lf 12685025453) (lf 1917034) (lf 12685025453) (lf 12685025453)) (lf 56629748359235) (lf 15369789635) (lf 140204310257855))) (node (node (node (lf 1269787) (lf 3506473) (lf 1269787) (lf 1269787)) (lf 103915996995733) (lf 5436465223) (lf 130307900137643)) (node (node (lf 6644129827) (lf 3473749) (lf 6644129827) (lf 6644129827)) (lf 106115557187765) (lf 1531270608053633044) (lf 110620845065368920025317422)) (node (node (lf 101716705222821) (lf 3391869) (lf 101716705222821) (lf 101716705222821)) (lf 9445602264933595480224) (lf 12913288357932669026382) (lf 2023603)) (node (node (lf 7449600047) (lf 116561118134336) (lf 7449600047) (lf 7449600047)) (lf 44535120453701) (lf 128108474425541) (lf 141304358772929)))) (node (node (node (node (lf 4899282953) (lf 3416479) (lf 4899282953) (lf 4899282953)) (node (lf 62126769446953) (lf 125358553464916) (lf 62126769446953) (lf 62126769446953)) (lf 7969930299079227113608) (lf 13208364209366475784230)) (node (node (lf 4093878299) (lf 3391803) (lf 4093878299) (lf 4093878299)) (lf 105565532881064) (lf 8781650092566125297862) (lf 62129722662957)) (node (node (lf 10773132750418941878306) (lf 3408225) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 9298010295745849426076) (lf 52233044189259) (lf 9372026984762365821102)) (node (node (lf 129204361732267) (lf 123156577386536) (lf 129204361732267) (lf 129204361732267)) (lf 46734143692867) (lf 1585320401457250336) (lf 140753998905528))) (node (node (node (lf 13825851550) (lf 3162383) (lf 13825851550) (lf 13825851550)) (node (lf 1080969475564880044) (lf 131956428636256) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 129206509478091) (lf 132506789404873)) (node (node (lf 12819112095) (lf 3391811) (lf 12819112095) (lf 12819112095)) (lf 105015911276715) (lf 123709085556937) (lf 132507057823949)) (node (node (lf 1026919682631073957) (lf 3506535) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1144019871287689390) (lf 53332555817037) (lf 132507192107217)) (node (node (lf 3288703013) (lf 128654940913716) (lf 3288703013) (lf 3288703013)) (lf 125908377182403) (lf 1859683) (lf 140754468831420))) (node (node (node (lf 98966516703378) (lf 3424547) (lf 98966516703378) (lf 98966516703378)) (node (lf 33538661834789) (lf 139654083887216) (lf 33538661834789) (lf 33538661834789)) (lf 6241755205) (lf 59930565173323)) (node (node (lf 105563922088092) (lf 3162443) (lf 105563922088092) (lf 105563922088092)) (lf 33539064504349) (lf 14698586323) (lf 62129856929839)) (node (node (lf 26940786663461) (lf 3539313) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389089) (lf 105181121531399715726917660) (lf 9445818464107210014928)) (node (node (lf 15906349229) (lf 105565599039546) (lf 15906349229) (lf 15906349229)) (lf 6912794691) (lf 15504007331) (lf 1153061708849987774))) (node (node (node (lf 87421711769747) (lf 3244331) (lf 87421711769747) (lf 87421711769747)) (lf 101716973625493) (lf 6375989323) (lf 1071986469458690218)) (node (node (lf 12013838499) (lf 3408215) (lf 12013838499) (lf 12013838499)) (lf 103916399665325) (lf 117112149942421) (lf 132507192090799)) (node (node (lf 101716705222793) (lf 3506557) (lf 101716705222793) (lf 101716705222793)) (lf 5033730115) (lf 140202833862863) (lf 135255098540210)) (node (node (lf 12819243183) (lf 126456722931776) (lf 12819243183) (lf 12819243183)) (lf 1477224663142154248) (lf 130307766132933) (lf 141304224686305)))) (node (node (node (node (lf 630813) (lf 3547567) (lf 630813) (lf 630813)) (node (lf 97318524526761) (lf 138552693194836) (lf 97318524526761) (lf 97318524526761)) (lf 8560262142083443753096) (lf 131407143297191)) (node (node (lf 6241394717) (lf 3522875) (lf 6241394717) (lf 6241394717)) (lf 33539064487979) (lf 62128917192783) (lf 68726792429613)) (node (node (lf 125905424130211) (lf 3514795) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956091) (lf 12765570287955625000986) (lf 62129856946257)) (node (node (lf 102816082649251) (lf 131952670539816) (lf 102816082649251) (lf 102816082649251)) (lf 46734412161093) (lf 123710025179297) (lf 208915598770268))) (node (node (node (lf 12013756563) (lf 3293455) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 128658162139236) (lf 3959857203) (lf 3959857203)) (lf 129206509461699) (lf 128108608430249)) (node (node (lf 14966841503) (lf 3227973) (lf 14966841503) (lf 14966841503)) (lf 7010609527555859234970) (lf 1008921229322191048) (lf 139104127590605)) (node (node (lf 56628003282983) (lf 3441003) (lf 56628003282983) (lf 56628003282983)) (lf 1144019321196232862) (lf 68725718605909) (lf 132507192074417)) (node (node (lf 7315234853) (lf 1523770) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 6778806307) (lf 210015244632126))) (node (node (node (lf 270357) (lf 3162407) (lf 270357) (lf 270357)) (lf 11363464596172608782356) (lf 13758980293) (lf 13355938164705535475754)) (node (node (lf 123158188531868) (lf 3342667) (lf 123158188531868) (lf 123158188531868)) (lf 35738221977645) (lf 14698569875) (lf 69826572574799)) (node (node (lf 10920724719606218145800) (lf 3473779) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115557171361) (lf 69825498701915) (lf 9445818464106941382832)) (node (node (lf 3288719399) (lf 123157785346106) (lf 3288719399) (lf 3288719399)) (lf 127007083520195) (lf 1876069) (lf 141304359002353))) (node (node (node (lf 120407060603027) (lf 3457327) (lf 120407060603027) (lf 120407060603027)) (lf 828761849185206420) (lf 7449862223) (lf 1941613)) (node (node (lf 15235080355) (lf 3539287) (lf 15235080355) (lf 15235080355)) (lf 139100906021021) (lf 972894631594852500) (lf 140203907735759)) (node (node (lf 8560118005452542083208) (lf 3408255) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97322144410151951708749891) (lf 1144037465621479630) (lf 17249001705)) (node (node (lf 16040452267) (lf 139650862661696) (lf 16040452267) (lf 16040452267)) (lf 128106595147973) (lf 1062977070778040516) (lf 17248952513)))) (node (node (node (node (lf 1679517) (lf 3227913) (lf 1679517) (lf 1679517)) (node (lf 132503030849705) (lf 126458467762266) (lf 132503030849705) (lf 132503030849705)) (lf 58829979623499) (lf 9076843046387410583718)) (node (node (lf 10805813403) (lf 3350935) (lf 10805813403) (lf 10805813403)) (lf 11584834534455804051498) (lf 62128917192777) (lf 132507057873101)) (node (node (lf 99517413531813) (lf 3424613) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405487) (lf 122610245001371) (lf 1657386792662171728)) (node (node (lf 837765199746654370) (lf 102266661453876) (lf 837765199746654370) (lf 837765199746654370)) (lf 11953868503918762827842) (lf 123709622460577) (lf 1711436585126035516))) (node (node (node (lf 3557007381) (lf 3424537) (lf 3557007381) (lf 3557007381)) (node (lf 12550840499) (lf 128658296356966) (lf 12550840499) (lf 12550840499)) (lf 1053955576194228418) (lf 15638241481)) (node (node (lf 6509830173) (lf 3227975) (lf 6509830173) (lf 6509830173)) (lf 846779546229620890) (lf 1080987069898653896) (lf 8855504637150434525356)) (node (node (lf 127004935774371) (lf 3285391) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238779568160) (lf 53332555767885) (lf 141303419347177)) (node (node (lf 11611234469) (lf 1785946) (lf 11611234469) (lf 11611234469)) (lf 1026937276964839618) (lf 7181459523) (lf 1720444884026638398))) (node (node (node (lf 466977) (lf 3375401) (lf 466977) (lf 466977)) (lf 103916265447603) (lf 15906480325) (lf 13355938164155175485482)) (node (node (lf 6644080675) (lf 3342673) (lf 6644080675) (lf 6644080675)) (lf 68723839311901) (lf 51132995624981) (lf 69826438324303)) (node (node (lf 128104447402149) (lf 3449251) (lf 128104447402149) (lf 128104447402149)) (lf 141300197695649) (lf 6376087631) (lf 679987)) (node (node (lf 4228243499) (lf 131953878499386) (lf 4228243499) (lf 4228243499)) (lf 126457260597442) (lf 1603340847750594596) (lf 17249067233))) (node (node (node (lf 120409073901723) (lf 3227955) (lf 120409073901723) (lf 120409073901723)) (lf 35737953542185) (lf 14966989007) (lf 62129722712109)) (node (node (lf 1351717) (lf 3490139) (lf 1351717) (lf 1351717)) (lf 139101174472877) (lf 778311) (lf 131407411994799)) (node (node (lf 32438747504683) (lf 3539327) (lf 32438747504683) (lf 32438747504683)) (lf 15235326147) (lf 1144036915530023070) (lf 16577798329)) (node (node (lf 8781505959783715651750) (lf 125357748158536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125705) (lf 1062977070777794724) (lf 3162371))))) (node (node (node (node (node (lf 1597603) (lf 3260675) (lf 1597603) (lf 1597603)) (node (lf 35737416605737) (lf 139651399532616) (lf 35737416605737) (lf 35737416605737)) (lf 128106595131529) (lf 1612349146651181094)) (node (node (lf 1286173) (lf 3506485) (lf 1286173) (lf 1286173)) (lf 12953526453) (lf 14966972615) (lf 68726792478765)) (node (node (lf 55528357437477) (lf 3318163) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697964) (lf 15101272265) (lf 9372026984762366017742)) (node (node (lf 10994520702001000833058) (lf 109962437656616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235375299) (lf 1585320401457348688) (lf 15638143161))) (node (node (node (lf 1433759) (lf 3260685) (lf 1433759) (lf 1433759)) (node (lf 132504104607913) (lf 125359358771296) (lf 132504104607913) (lf 132504104607913)) (lf 12175328513094859710530) (lf 128108608659657)) (node (node (lf 12684861589) (lf 3506497) (lf 12684861589) (lf 12684861589)) (lf 105016045559963) (lf 123709085573321) (lf 139104127639757)) (node (node (lf 1026915284316102818) (lf 3408231) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200551866543) (lf 120410617757850) (lf 1657386792527724592)) (node (node (lf 3288703019) (lf 123157382692916) (lf 3288703019) (lf 3288703019)) (lf 125907571876035) (lf 1153045214564843680) (lf 17181941948))) (node (node (node (lf 117108525670547) (lf 3244315) (lf 117108525670547) (lf 117108525670547)) (node (lf 837768498751226002) (lf 138554169589866) (lf 837768498751226002) (lf 837768498751226002)) (lf 5436448837) (lf 15638012073)) (node (node (lf 123705863954589) (lf 3457353) (lf 123705863954589) (lf 123705863954589)) (lf 35738222026781) (lf 745555) (lf 62129856929895)) (node (node (lf 126455515512999) (lf 3457393) (lf 126455515512999) (lf 126455515512999)) (lf 106115691421857) (lf 68725718556749) (lf 141303419314385)) (node (node (lf 15906250925) (lf 1966192) (lf 15906250925) (lf 15906250925)) (lf 5302198343) (lf 15369789603) (lf 140203773386943))) (node (node (node (lf 50031738724379) (lf 3522857) (lf 50031738724379) (lf 50031738724379)) (lf 99517816152213) (lf 6376005711) (lf 131407411765419)) (node (node (lf 87650737709102135901454371) (lf 3490133) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557187757) (lf 1531274456545656852) (lf 132507192090855)) (node (node (lf 128104984289445) (lf 3416479) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933327044768) (lf 123710025195727) (lf 1859795)) (node (node (lf 91277957943850287122169894) (lf 119859653066816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1477224663142154308) (lf 130307497681093) (lf 17249050865)))) (node (node (node (node (lf 145140367032329) (lf 3449251) (lf 145140367032329) (lf 145140367032329)) (node (lf 11215908654132681343016) (lf 126458065109076) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 8560226109437932765320) (lf 131407277777123)) (node (node (lf 6241361947) (lf 3440955) (lf 6241361947) (lf 6241361947)) (lf 1531963) (lf 1712209) (lf 68727060930637)) (node (node (lf 10773348923201055662114) (lf 3440993) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 9298023808193998979228) (lf 51133398278171) (lf 9372026984762097385646)) (node (node (lf 102815948431523) (lf 125355600674856) (lf 102815948431523) (lf 102815948431523)) (lf 55530236715075) (lf 1585320401323032608) (lf 135255501242552))) (node (node (node (lf 10403094675) (lf 3211535) (lf 10403094675) (lf 10403094675)) (node (lf 1080969475564880040) (lf 138553498501216) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 120410282221763) (lf 132506789404841)) (node (node (lf 14966595743) (lf 3490115) (lf 14966595743) (lf 14966595743)) (lf 105015911276699) (lf 132505178579145) (lf 132507057823917)) (node (node (lf 1368103) (lf 3539303) (lf 1368103) (lf 1368103)) (lf 1144019871287689374) (lf 68725987057755) (lf 132507192107185)) (node (node (lf 4094042157) (lf 131953475846196) (lf 4094042157) (lf 4094042157)) (lf 117111747322053) (lf 6913040483) (lf 2089087))) (node (node (node (lf 116558702747794) (lf 3195173) (lf 116558702747794) (lf 116558702747794)) (node (lf 33538661834773) (lf 139654889193596) (lf 33538661834773) (lf 33538661834773)) (lf 7315497029) (lf 59930565173291)) (node (node (lf 123156108132508) (lf 3195211) (lf 123156108132508) (lf 123156108132508)) (lf 68723570860085) (lf 14295916739) (lf 69826572574823)) (node (node (lf 89462576903014139050622984) (lf 3359091) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197744825) (lf 1826911) (lf 9445818464107210014896)) (node (node (lf 8707709976289488486564) (lf 109963645616186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6912860231) (lf 15772442819) (lf 1153061708313116862))) (node (node (node (lf 102815008792731) (lf 3260715) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 7449731147) (lf 1071986469458493610)) (node (node (lf 15235063971) (lf 3424599) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 119311307415701) (lf 140203907735783)) (node (node (lf 6789194545579406164104) (lf 3539325) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 140202833862815) (lf 2089207)) (node (node (lf 16040468655) (lf 128655746220096) (lf 16040468655) (lf 16040468655)) (lf 1477224663142137864) (lf 130307766132901) (lf 141304224686273)))) (node (node (node (node (lf 630829) (lf 3383707) (lf 630829) (lf 630829)) (node (lf 106114751783085) (lf 139652204838996) (lf 106114751783085) (lf 106114751783085)) (lf 1663051) (lf 9076870068535266394310)) (node (node (lf 4093878293) (lf 3277117) (lf 4093878293) (lf 4093878293)) (lf 33539064487963) (lf 53331750395977) (lf 110016382146554406048989228)) (node (node (lf 99517413499043) (lf 3539297) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956079) (lf 12765570287405265141786) (lf 62129856946225)) (node (node (lf 129204361715875) (lf 138549740404776) (lf 129204361715875) (lf 129204361715875)) (lf 55530505183301) (lf 141302345490641) (lf 208915598770236))) (node (node (node (lf 14161240211) (lf 3326223) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 131956697071716) (lf 3557187619) (lf 3557187619)) (lf 129207314800843) (lf 16175145189)) (node (node (lf 999903581619609754) (lf 3342661) (lf 999903581619609754) (lf 999903581619609754)) (lf 855787295844221098) (lf 1080978823360118984) (lf 139104127590573)) (node (node (lf 1324083581899038754) (lf 3457387) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1581121) (lf 51133398294557) (lf 141303419363537)) (node (node (lf 7315365933) (lf 1572928) (lf 7315365933) (lf 7315365933)) (lf 954875284611965122) (lf 7181492323) (lf 210015244501054))) (node (node (node (lf 172041) (lf 3211559) (lf 172041) (lf 172041)) (lf 11363446580124630417428) (lf 15906480331) (lf 109411845445267746617638954)) (node (node (lf 1335331) (lf 3457359) (lf 1335331) (lf 1335331)) (lf 35738221977629) (lf 981901281160872082) (lf 69826572574767)) (node (node (lf 10920724719606218129416) (lf 3506547) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 141300197728441) (lf 6510338127) (lf 9445818463007429755056)) (node (node (lf 4228259887) (lf 125356808634426) (lf 4228259887) (lf 4228259887)) (lf 127007486189767) (lf 59930162520101) (lf 141304359002337))) (node (node (node (lf 120409073885339) (lf 3178801) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 100949364644900102929465414) (lf 62129722712165)) (node (node (lf 12013887651) (lf 3359067) (lf 12013887651) (lf 12013887651)) (lf 106115557138605) (lf 117112082825364) (lf 140203907735727)) (node (node (lf 8560118009301034123400) (lf 3441023) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 1008928926708908190) (lf 17249001689)) (node (node (lf 12819226791) (lf 116561655005256) (lf 12819226791) (lf 12819226791)) (lf 110514274869385) (lf 1062977070778040484) (lf 17248821441)))) (node (node (node (node (lf 1679533) (lf 3326217) (lf 1679533) (lf 1679533)) (node (lf 132504104607919) (lf 128657491050586) (lf 132504104607919) (lf 132504104607919)) (lf 50033081278531) (lf 9076870068535266164902)) (node (node (lf 10537361557) (lf 3375425) (lf 10537361557) (lf 10537361557)) (lf 11584834534455804051482) (lf 12396644407632502292552) (lf 132507057873069)) (node (node (lf 125905692598437) (lf 3457381) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405471) (lf 120410684874907) (lf 1657386792662171696)) (node (node (lf 1053937981860438178) (lf 105565196386356) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11953940561512800755778) (lf 141302345375905) (lf 1711436585126035516))) (node (node (node (lf 5704491029) (lf 3490073) (lf 5704491029) (lf 5704491029)) (node (lf 12148170915) (lf 131956831289446) (lf 12148170915) (lf 12148170915)) (lf 1679437) (lf 15638241449)) (node (node (lf 53330676293661) (lf 3342663) (lf 53330676293661) (lf 53330676293661)) (lf 855786745484361882) (lf 1728595) (lf 9298240007368015970476)) (node (node (lf 127005338443943) (lf 3309935) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779502624) (lf 68725987057749) (lf 132507057856721)) (node (node (lf 12684992683) (lf 1835104) (lf 12684992683) (lf 12684992683)) (lf 1026937276964864197) (lf 7181459491) (lf 141304358887647))) (node (node (node (lf 2214764553) (lf 3408169) (lf 2214764553) (lf 2214764553)) (lf 101716973740197) (lf 1062963875027697860) (lf 131407546245323)) (node (node (lf 2886000675) (lf 3375445) (lf 2886000675) (lf 2886000675)) (lf 68723570810925) (lf 51132995510293) (lf 69826438324271)) (node (node (lf 101716705222823) (lf 3187075) (lf 101716705222823) (lf 101716705222823)) (lf 7121298999747529801888) (lf 8523604059) (lf 203416228479026)) (node (node (lf 7449468971) (lf 138550948364346) (lf 7449468971) (lf 7449468971)) (lf 126457663258823) (lf 1603336999258325028) (lf 17249067201))) (node (node (node (lf 120409073868947) (lf 3375413) (lf 120409073868947) (lf 120409073868947)) (lf 4362543157) (lf 16040730831) (lf 68726792478821)) (node (node (lf 29139809902627) (lf 3195229) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472861) (lf 188022797254726) (lf 140203773485263)) (node (node (lf 58827831877675) (lf 98967321215016) (lf 58827831877675) (lf 58827831877675)) (lf 13624729795) (lf 1843297) (lf 16577667257)) (node (node (lf 1450033) (lf 126457259802696) (lf 1450033) (lf 1450033)) (lf 119311039013061) (lf 1892455) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p1672697 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1db240ac815115131564b8881712321772629c6d90c0931464b4880f901e24742ee4c4f898214fc2718b950f393136060800d0506018a625c6c9183931260a6871e94b3296448e4c47893a1c72622c49d0e4d310e36c860698830e5c2ed4c3f871e0f0c1f54c3d89921ff261dc67f0f3930e61c584f6986f19d43d54c358cfe1e5a619c4c514f530c62d886810736176a617c62b0fce1e2a616c7e70f4530ae160827098531f4c3d14c278782103c2844c258b622a2633b85da94ef2a240124855803229dc42a4a6d8796127438e894112e629b232ec65d0caa11142124c23807a0952610c04116a9307e1e586089007215c400c803100130762ac87b29043208400c4c1b84f62a8a60cc80f11c6305e2608c158082138a609c3990bb5304618882b6981f0104606cb350bb5302e1e584fe981319fc3ca4c0785b21e62602c399127f176c48f84e08dcb00943728835120e24fa601c17f030a145428980670846107453d4bf3964a17723dcc3150f7123364af88cc86130de422a83bc860f0c2400d83068fdf1fbc5f94b9989622e6259cc2ff1671300622d84590be92ffe37981410c312fee5fd8bfd8d6a1e8a5fdcb4b0f452fe63e487cd064a2bba5fbc6f30ea92fc63d186b50d6e2fc25fac5c10bf12fce3d186b30d622fc60108bef85fe1e9a5f6c281001a018a5f5c48508f21d525f4c2fb04e52f9e1eb861697cb1d9c27a4bc98a9e1eda440cbc911012f8e316861897c308743aa4bdf8eae2f760f7874c918f25244634bdb8cea17d25ecc1c900412f5e3678bb497ab1e545e9cb2312c52f463748ad8979f19d43914bcd92d21e525e5c81712e22e2a5e4c96710bd2f1e592825a978b15645c58bc3962213fa477c95d11dd2f0655884fe977f25cc4754bbd841a055a5ddcb051231226e012831b106624f444d4bb9894a117a5dbc5b7176b0f2c3024bb38b861db25bdc46716f520de11e82e504e1202e012880b106d2ec6167829e975f12742c64bad973e1eca5d5c92512e623025d4c8e112ce24325d3c6e10f652e9603f82be97471ab40104ba185f61e9a433c81510cd21864ae8860973f2c8c48c4b9d966a2c0a5cdc3b30be92e66356875696e71ac45b94b9794b2220a5caca5911c52e4e3678b918b5e18125c7c5af0c112e362d786cf0c0d2e2e2ac87b697131c0c3e44b878f662e16591890a97072ddc41d4b8183ee00b2553caa712e12dfe315878896fb2ddc4504b7b88d21eca5bcc2870f192dde4b3888096eb230c48dc96712352dce3598020907f245441f4b718c861e225b7c3af09e1210e4af884296db191c5944b6b8f6e11d43da4b69847a0ae25b3c02500d620bc422c96110892d963448b0096c72d6c43f4b618872149a5afc4ff08e61eca5aec6d50f652d6e40b89710f6d2d6617882b890c709bc2fd481190c60cec40888a496af0ed40104b55898213925a9c2c90f312d464088862969f1d7c43f8973129d2d3621b852896971adc0104b498c662d1e145878a968b1bbc3e54b4392ce25925a0c7f70f112b465688970967f0a1c3c54b3d8642299a59dc4cd0a45222640a888896730bf401048139026239a59bc7eb0f192cd6272891f923e25244724b3384ae2cc64738b2f922a221a596c8c31657259c4704b2985121e3a593c5df164b2ad44424b2392e625c2590c52f0f312c7e2d785de963b140c3c4485992b6216258dc29d1117205c44548659192219258cc6250f11232640988c8962f1a843d24b158a0a1e22589c3cf09fe11d43024b1191de25744bb4b0f850e2c363fa878a917b20c44ad88bc9617131c2ae83cf09fd2c263f9878890df24f44374b07846a0b3c1294b0592e62492581c3990bbd2c062d785dc95ff0be457ec2f700412bee261875e95f3074c0c34af786da110c212839f15eb23344af88b095e717e42fb845d0d5e0082578c5f90bee11741db4aef89122b6a576c705091200b2575c19b0ce52ba62d886770ca92b9e09e86330c392b96373867295c71dc43b64ae18b6219fc3294adf8b6219fc531865315bb258c498c97312612b6e0fd802c95b31dbc3ed87c895af115c0e08020959717145654ad58d8e28a2569c4570a4d2b464b9885c959f115c3d14acd8ed60aa42914acb8b8e0022564c07d00592b1e194832700592b162e3876c958701044d34ac1929224aa52eca5d00012afe01d84e2957b035405b4abb857202d42914ab980fe148a55bc48300592ad6408891e95670e642704ab1954e23aa53cc10314f12abe2b98aad8ae200b2555c7730b921db2400c80100012aa640688e109c52a9e40b88de954b17ec2fa863f02492a8e020825494f300040858a789543149c54fc4d5153b134c0044a9b85ea29aa54cc2f505e6008254bc243152b09140044a938cda19cc0e68a9188ae0082547c07714d52a36218802095171bfc0164a89905e2a1e00c8a859006208a541c1f900592a0636386068ffb1ffc3fe800094ff173c21c867094fb173c2e8800894f7000453cc0190ffa29de4af882094e729cc4164a758ede1f4c3e54a7392be2362538c3c109fd29be40b83cb14db24943024a6b8d521a9c0104a69886e15c42904a67847a0b9415c4a658d12298e16c879694c30f4c52fc43307112976012880112c220ba52dc82f00492966407896894af0df41bc866a94ab04f430e4a53822609d2528c09f0041) (ReplayFast.packedGroup 6 0x20ce4aa875e88ef235c23b4375915a0dd2415c8af06e908ee43e823a83cf21d40f341b990e606e2073c84d01cd009641a8024904f20cc012401990560062412c825003120264138018800320240004807900e0002402c80500012bae2e88aea95f716c457d4c518d123142698c5af1a61323601a8c8c9b97170c6e54d9f8d8e2eda5a2c77316892d1e31f8b4696b308f45ac4bff8b9a2ffa5a4c77116912b962e48ae495cf17345734d9d837a36726c2c7eb1b3d20de1438836850b0a146c24af9834e2be2699c4551a6537c631f878e9bdf044c08e819e9bdb06ec1164deb818209fc19e4de9803e0c3a6f3c4370a41379617587a69bc732943da4de1886e19aa6efc48b08fa1d526eec74f08fe1d5a6edc4370b921bec3354dd9886e123249bc949126d375e09783c10c3937565918c6a9ba71994293488392ba220a499c9671265374604e83629b7b1dcc3e5482f8ede1f2a411cdbf0dba00944178961104636f434386850031373e0c581fc9b9b0ec42fe4dcb8d4619ac22a85f49b9302cc15c4dc78962169a6e2c69d0d3e00826e1c193056d37060e0819e9b7f151417087989b7b1e5c3ca82e105be150c00c4dbb807a0b8412a4db981320952414c019120e20a26dbc55f098e13fa6dac76b057136ce33c87969b6314bc5044daf8b3a1d5a6d6c74f08b61d526d5c49d194e30724a3c947129224426d4c0af06cd35c66b8871c9b4f31ac6d2cbd31979368e0658364950b083c00c8a8510f122d64ad88b49b4300ec12a48b392c222ca6cfc2eb0f493676075812a9b37123c1e084129b3303cc07882b69b2f1da42e185c7033e0ada6cac6c50782185a6c9cca50e3d364629787949b1f1be43e84d8d88ae1afa6c5c6d90f6529ce2508a73004936260cd82b69b0f19e45084d85824220da6c1c2c106c1360617283629aff07fc6bec12f02dd35ee055809d019d35e6064807d016d35de247840c994718fc3c54925994624926bac4c7141135ce38f8d718f2e35be5a189429adb0ec42fa4ba3857e0adc0508a928d771abc5d146b98d72007c35d4c8d806e323245cc95f117135ae2ee85e30b660e726b4c7b51acf0c544db4d65803a006c35e4d63899a1e9c59d8d618a4207340508acf00410cbe2a889a4865b0cbc013832c9abf25a448785450f32024c2c44d5d8eb624ac3da4d5b87b611ec24487509ab307d40cf4d578aae163423284fe9aab007400f83049aa7127436386790e39354613a8271014e013a6a7c9db059227ba6a6c45b096930162d78c0499df0bec6774d4b8c8a20b249fc4c3127d25464a8875e9a9304542fb4d4796ea0faa6a2c6f71a870c9c3e54d41843a1bdc3aa4ab389862aca69fc6370bf934f611a89b495f70e6457d85db156a255269ac1091a6a322a678c005000e33c269dc5230a4a0e1421e4d398b5e16c451e4d378142149a69acb2504a534ce1bc843c9a6318145dd85da9a5f029c5b948e18ebe238427f4d2d846a094a695c4e1123e177a694c39907ce2cb42704c19983225da693c4e312e301542c448e392ee25c44ae897311c6242c692c5891a47015462d4d158fa63452690c76f0fb61e224b2c96512ce243463b4d1f841a1c9a68ec26d0bf1346e00683ec9a332d4c68bc04112da204c62d4d158ede1f22689c689073234463ca8d0f972a1382686c95d11c5342e37c87c889fb13f41f64c5198a21e5248ec95d123934263d983c1178520f64ae883c925724ac4bc4d078fbe1e32682c7f516fd340e146878e9a031fd45bc46698cd214a267fc689172632ac3ca48c592ba231267ec04904e533ee33482be99f300d40404c138b5e1a246094cf78d8a19b267ac68919bf259c66f4cc58182163a3eac7d50dde3312679cac111e133c6123876c99df0bc41954ced99ba22925bfc77116fd33ae060833c99d303041a04ce799061eca672c13d0c31338e36287b499c3189430c4cdf92ca1e5266ec949128d336e1e58cd9893a0f9a66bc2410ed933564b88973121631da597c5c1024218a42fc48e791ce2cbc12a4cd3862a1ed2668c3cb1721333e33b8c5e999b1b3c1e58ccb97861eca664c003000e135a418c8310049331e31185f4998b1dcc3e44cc38796330627f88f1125725244958604997f2e142c44913922a244a65ec6790f2932ee56e865499731a242ed4cb781fa177265accaf0b1132ce160879899630b3c3cc4caf977e242a656c6cf0f6532ae5828962995325bc4448252994f1c74652c971194725cc4a04ca18e1e19aa64fcbd30f3132765e987b2993716243cc8c999686243264bc6c70b6e181264ac0650a29324e188871f19231b143e54c8f809209da646cc7b0ed9322e0848b00991319d42ed48bd917a0092643c04104ad321624e8586990725dc494c95d125132064bd881309c131fe2e4866a91d70f2c40bc49d09fe23ac40b890b0b0d31f631e850898f7000c00285d291c323b44b38950901b2384406890d0b112ac626083cb073213fc55884e097832f0462d4c79841a055263bc0c10b1131d6106871e98e715a42d34c7189821382637c49d18db15442c34c6b8d921eca634c6c50f65319e1e0840e98cb16c433b8bad8d922eb42ee4c638d8a1f22630c2c10f5520b6144878a8fff1ffc4168024975f03045d74c5f8b62177262ec43d0a51316e26084e298b31f543d14c5798260e6459a48a98ba6)) (q (ReplayFast.packedGroup 6 0x1e8a000c00113353abe312863d13560f2c4d04ead8b6e330a000c001137d3a9e31b85f69d13083413e833a917f189431e89fe8003392c4de800113011eb62db86d9115e16fe4ba87b280033a4c45f85ad1d1216dc2de85bf1d4e18943b8878b00021aac2fa83b50f5a2ce41464eab89120f6a000c64b098e0004754c4ff10ea25ec70d40018c4a1dc41e08e8d0c3a1b140fc87b30e1a25dc4bd84611106244c00089c69d4f22fc2db89ed1d4e1fbc51f4ea78b6e131c635897712f6220c477891309fe0f047558ea913fe14141d98ea69d5316dc2df85bd1d513aae2db85bf0b7a18f44ff8ea9878e0002744ce891d563a3e35587a29d13131c744897712f225ec4778cdd122613fc1e08e8f093a0f1c1e58c851d5214c42968e8d0d8a1c94101820914ed3a3e74789e313de0ecc31e86a10be93a3e7478505076618f4753c01108213a3e7348a00917f131c11a88e1115e20d443983c112ea21fc43e87b70f663a3c36280fd1d1a3a9c45f8ea90d9e3aae5228e6913e13aa64f68e69147922fe3558637117e34fc2fb83cb0766170c5004ea798d61b6445f8a3e9d1b170431287710c2d22fe35586370bee17043f789ec800300043fe88bf07a23214298852d1d1a04144104ea58d5617d2751c4cf075a0e22750c4c713793a7e2e085f49cab39544e04e9d862a3a6e1618dea9d330c6453b4e559c9639544de4e978c561e2a743c7711d0d395672a89be8373041c162820702fe06e274ac80510da062272ac99b098e08d472a8999132e3a5445789750f6e0c544c28e6913261fbc63589949d2b16c44c98e69130a3a4e18a8e9185863a2e5c58e6b92fa20546f54e55846a131c0848e8b1caa3a445278b8b12ee39ac4264e91846a131c74888af12ea1edc4e54e6b8b6216d42d985af098e25dc4ba891d11de22b47354e55846a131c72a8835115e24644ba87b71d2539562968531021216cc2da8e91149e2e2c4bb8883050239546964e918b623a4474a8a4912ae09f41618b770f46228434d833b041a2932748c109171625dc4418e909d17042411a84c71d1620d443988af11c2246443f887d12ea3a3c749ca4f021239942ee4e8f86321ecc23987ff1d1e3a36298852d10420b2c7464e8b93923a2c5bb8e929d1f3a3c28a4e95949239a44fa4e9382123a463d382c11d193a3e1498e8d850234b2745c9750b62272c744c28f1c4239a44e24e878c621e2245ec3190f6611cc45e83d09d0b04d40998a5c9d0716bc2d889d90df2276a740c551137939fe48984ff1cfb22e42c34e7b873e000445b4e798b7e397245cc37308ca13841f28447117139de2d785b1141e1be45084e75846a22ba739ce69142139ae289880511a239ac27f4e718ede1f32737ce4f00d139b6402884683731a0c0dc4e6b88d639742138397088a178a734c7a30f4e0bfc53548b9873e22c445c87fd0b760f42733c8af12e9399633a87a29cc734b4730c2c10f4d397e4398813182d397623583d1000222fa72dc53d0736138272cc427100a234272bc5af115d39561658a7a9ca7343460a4e519a1a23ea5b1c31516c6255a727c84514b5255e16189569c97392c726c5590abe2862725ca310aa22892724c18d0cdd391e23e8487082539160cd8ba29c87126c24a8a769c830ffc20187509c7f012c17c82729c7b271433f89c09c7728c42978a249c7302bc0674e37876a17ea71ac1f503f203ea719c1410c4138c60cd8dc50cd938be6e2866a9c5b00ac2418e2b8ce624f40ce4e29890e120c1c44e2788fa12ea712c48707c1310e2db8c429c4728ac2978a1e9c4326d470fcd670f6d385670a8e1d949219fc51d4e1b938e31ac4e24e198d8e194a70bc0b3010138565248e111475384e69c867f0bb538462d885da9bff37fc522867f146d346e24e8d1a9c1f122c38780270af538362e88579847e1db22bac579005215d2705c4cf0b9e1db2704c3a50819381e2e5861695ab2b545154e05847e1db407782709c0709cc13c823f024d380614189809bff19e43448a349bfb13342e183ad087213dc335893d0a4e1a8c5284df7938225844cd48fd91fa37dc3ca4dfb848237e6268876c9bef1e5c16789a70a5e26926fac22b038e37ce0dd866c9bdb0de41d4896692bf000c120895e97f732c43ca868913512b9e167868912c22e5c3cb4973803a02024b3c66b127a1b0a483c0eb120d25860848b0692bf01244aec27504e60724093495b899a10e421883b909e123f647e879492b31414318878e92af08d413e89558212094a4a9c5c3099a0eb44a8c4390711253e28289498c7a1e3a49ec66b038219ca48ac0c105060d0a483c1bd024923fe52b85c3076a10ec33548fd93aa14bc4e948f9820e2c0247bc7f117f523ce3b88ae6913b07a46f64019913a0062000c89d0001207e44e881e804b241c0124827927a209a404c93d1011201e49e880691a724f4469423b92b608ea402c95b100921464ad8850903b256c40e48d792c223fa467c961119d21ae4b0886a909f2584427489992be2262434c95f10d121364ae884c81cf257407348af92ce25421bac96706e922b64b388f8911b259c446483592e620d2455c97311ed22564558894908322ac420482b922a20aa43ec91511f921d648a88f288ef252423b41e79292079a0dcc94903711d7e4ac875e90e7255c3af484d92a61d7a41ac94f0ebd) (ReplayFast.packedGroup 6 0x2024424806a9e7708d41678f3d16d625dc4ba8883168622347278ec519620a7c2a38f3b1086208279ec235059e209c3ff88491e7a32c43cb85470a92208458dcec503562c6c43f4f3d846a25a44b1888311163cec14f4bcb9796258a79dce4f00d53ce656088329e6f31f43c64b5f8ac62d7a5e1c56317862e9a79ac53f1e67345c65848bd8ab622f2000c00113353b963d187a7099a3b946b04f3190420e4c3fe4f2f8ee21882796c5b113593cae4d786cf13553ca64d686c9135d3c9e01f80629e4b233c52d41a98b6a16cc400400180020a3c0d48a2f1e4a34dc5054f259462263411a850b1e4a27a4161827d15462d9e13e82c3062a08d443f8b7711162c8c450829f053a1ed43db833d03be11d40448b669e4b08d45f88a2702121e8c7348675145616c42ee8f239232130441a4f21945a1b2451541a983522722262cedd182a13144004f0b910e20fc4098885118e2ad4020800d07323c2c5f6858507dd3c7e1c585f89e3b170c2fb4d6381e206720d4cd63000206a44cc8281133208d478f80411e3a27d4165c2c305953c762608f1c9e3f266411a84c100823c744fa82c30626030412a887f110e2ddc5df88131226228462d8d57122a150429e87ff040e208278ecbf117de1e8c51d8a6b0212292412b85b1169d3c6e4738c5a9e3301ac14f4f1587321392789c0650a453c2e1cc84e10eb22c0a783c1d903c6054245ecb7b0b0d06a60d4828103523c1c78588bd0ab23c4c3f78e691c353c4e11a8e6392ee220c64348bd9e0e15640d48f0b0f46398c4bb87b7062a22f478989ea917b1e9c1608d2d10fe2efc4428ab50352398c4bb87b70cea08d469a84c109fe20d42d988bd1e1f0e642f14e639106398a785c1091e1e3c2c08485591e293c5e36789ec9e2b1edc18a89eb0f463c4e35086ab13de31ac4f84f1193d63b5431b86cf13e13c2e0848f0b1e1f1e8c5f78bf10fde29ac786ca370d9228d2785c97d102a042474e89eb0f461a843558f0993de1b244f84f078ab21ecc4bb8883046a1e9c1608aa29e071c7c38e82031c8539ae31b878a835315640d44b7d99ba2392165c0411bd62df412a41918ba2064433641a983520b2c437ce6b13090b2e3f789950d923c1a0d4c7b312ea22344bb8883046a21bc16581a9008209620d4c2cb046a042c0d4898f053a2fc418a898490df1ecc4bb8d0d10de15040218c5a98cb1304426486f90de3c0c13f898517e21fbc4c7899518ca3c1e73489929e0721bc3d9897919ba25dc11a8f031e0b09fc4c2486f8f6625dc4418e4f10de398a727c235059a010c12a486f92f233744ba888d12ee247411a850b1e06261418a82c31c9e0a7c14e802301b601ac423884910a221bc404810f18620622781cbf10fde263c4ca81031de220844128ed7109a16cc4024e4f92fa20544ba888d046a0c54161829f053a0cec03581d31c9d3c0605783649dff0954045829e9dfb00340aa4ecb8bf217d40748eca9df7211443581891df301ac1514ef790d6296a77ac00d07dd3bce2e086230bed3bc6345849b0e393bbe08485e29dcb0bfc59c8acf08ba149c77284f69ac700046b189c89ce725f440a8e9c9ac70a3c6b18d37142d358e6b189890ab239ca776c1df16cd35863d387a31ac2148a739ce73141a2fc44f28e6b862a0b0c73587b69ce704245b189e50fde284c6328e729dd729ac3d24d63851e34de3d387a3039a13346b18d370d421ad401080a1014e149c27b8ee9890634ca773cb8b1dc20a7a69bc7a70f4607342668d631a6e029c0108acf0a4e3b960178e169a6f073426684f309ee141422e83b900420de469b4ee38dce185a770c89512f93b7e686838b09c93b762a0853d150d3b1611a8ec4986703fc0828c329db70a04599c0411666305276cc62517e93b5e26287fc9dab27ac31289ec9da71274364871c9da3190c52643e587ca161a296c52d1d9f125c2c34ecd8bf217d4765c1cb02493b2660084b49d8f083419d4ec585963b0e08282529d83055c0aa80d902713afe10689149d67132c52e4e55948a127450043d1919a2082000ce5500020f444e44e7f898225dc4bd8d0d11de39fc4264e7997521382693c9130b0d0f4672583d11462285c51289b30a56130411a8eb31d62292473c85b7115e20d448688df1a4d39e611a8a17098228c42958a430ee21e24284804107c6316c46f8bbf115620d427f85130b7a39e240bc6cf170e32121e8ce4b102e266c4de83d1137d3af61c580fd17e90f4611a8eb11c96131c1e888bb8f5a27121e8c4c71c963af41f183d111da2cac75c89ba87a3270c3b885c1098e08d427f83c11d1a187436281f90f6625dc4268373028607e42e080d701d217dc40086a10d5622ec386846107a13af64e187711d5f14243c44e538286001c0748af0902f18dc31e8e531346269c4d28eaf135e2684260852b102d3aee6578c849ca718f431286371ca628244fc8a21143a39f62608ccc9ca718f43128637098e394c5168a29199a27ea729c4c7046a18f431b85d51ca63aec73e84fe9d7723b443a8b2b12f61ecc3678a131d73010429584e29cfb131c1e589f7140614ac36787b312ee25ec686884d122639f2729c4c70c4a18dc50788bf147e14ac6428e53121d000672a800113913ade40a897c9d6b333450240018002272a759c6250c7a290c50383cb11c216dc5248eb18d42))) (q (q (ReplayFast.packedGroup 6 0x2d0c65885431e8e13247b6884c91271edc3d98c6b0daa0c6411a82811ea639cc4418ec51c86224c2978f9f996232642c34f9d8a5e32c2220c23505023d4c510852f1eb632c418c896912c625b444188ab1646244c5838ec501fe11027cdcbbf11813e6615180ff03113e5e3b889c29f2b0b3c6588dbf0f2e150c34a88209e9f142c26d82cf046a0a047a98f4f12ee25d44418b43111a2c1c7628cb11ea21e5c07f854306323d0441082a310d2053c45784c91e8d3d3e28580010fea136c3d987b7138e31ac36a8893110639ca449c281160e03fc76282cf046a0c647a98db11c863e4c77d85431a4e224a739c319046a0a047a982cf12d232c43cb87ff0a861a44410486f84fe3d3a26dc55909b600044cb87eb10dd136e0008e7309b627227c6c4c109fd136e3f587e709b5139e3648efb14b5136e11a82811f1a3e544bb897b12fa220c489881518463a744f2855900820a044418d0d04ae139c1c5810913d603f412a82c109b621342d685f91b723b543d689ee9f2b359c5c54f8d942627c418a8f4e9ce739cc7c689c892b31dc44ac4f938502308c7628a869d130b0c7444f91862a1eda7c6c0010fd63e344be88151d3a26da296c52d14ed3e3e23d84b89f1b0a043f387eb1ace1edc3da8b6b0aaa279c5108e9d1ed21b5c451882711062124611806a9ce739cc4e44f89893a3bd2739cf891ce53e2e70b85269ce700043f589b71ce63da43db80650a9e2cea7c4c00113921fac6b34f878a0a3d227b8cf710a413e1634c85f49f07241c3384c33920e17da26dcc3309b6126c2c344e789ce139429e8c329ef314c47bc4f81893a321404a858c9eff1b245164f7d893219ec38e4f7b8ba21db261bc2c1186d3de603385149eef00341f54f75816600e27b9cf6b0a4d3dc605985269edf163422485889edb0dcc27f4f6b813e00bc0264f69846a0b0c6f5829f1ecf22344504f6594d61eaa166c235059936e635087aa859b0b346dc4f639dba296a7b0c451150d3d7e52d8f5d90d60622611c235059a308a7a7c23505953bfe0bd866c9df30b443cb81ab053936c618c8a5a917b1a5447c444b862a016a000c001133510663db83190f321e542c388bd05a2112c53b405d88a612d202dc2c919d5000600089ca804b1064289400180b600040128db1131a262c2978555196225b4489805d0b1136c6140802492e314fc6d8402580b608d400082cf004a26344c5852f0aaa32c44b4896d1106244c4b88254804b00944df4eed846a0b3c29a8f4e91fb17045cd402580b600040128eff1eb623f443f8889164625bc77c87b691fb3d6c77f8235059e0a3c77687b712ea2d0c44688fd19620a7c2288f40804b0094444896f19623d5e29789bc9e972a1c7ab4025863208d41678d2d1d8a03fc012852f1962258c4b688ab1646244c7ae4025804a3d2a7aecf530883155445e858714b62a1c40084410996144a7adc52f0aaa32c45e987b69e9f32c44b4888315450fa6167823504aa00ec77f8cb10a8613cc27b85050716281c0068f4709920f0c1f482351e9d016e02d89ca9db30fb41e58ed914853d660eb81549eaf296c5c1c491078e0fb2415c55714b5194611a8d2d1d8a095407f8829007621c427984f70a0a0e2c503800d1e8e13241e186511e820a8c1f4c88f118a23bc1f4858109fd19460ee8189029e1944415887280b7016c4df4b1b846a0b3c658879708a22c6c480808f01320a7c12a8883111d220611a82cf19621e5c22888811202025404c8dbb1706018a480c54b10122402440c1051d8a06c4440815680b7142c11a8001059e016c2ac87b712ea2d0c4468cb11b7e1e5c14f829d0a8606ac79f4f55910a231c1f34f519ea23bfe11a82cf1dfd3d4611a82cf1962150c2ac8f510f6d3bfe6df896912c6220c4458efe9ea736fc5cb8dba9ddb156c11a82cf1df2258c4458b23053e0a7477687b49df3156c11a82cf19621e5c2a18b1b150e20a452d89391df21ed47a8c97712ea220c4468f4f9e820a7a77cc235059e1b7c0ef86d7053a1a5c447888312c12c6e11a8b1a80b7016c4c04ecf92da244c2c4485b8a863b3a411c05707d9016e000828100b5106e52c879680bf12442c6405b8a16016c012c2cf046a220c12a8dbb1a5a03fc76288610632208c4b5896312da24dc4458b231226106c3d980251e82208415188691ea21ffa012c7b3062a0c6411a82cf0a8622f42c48587004a296c02f8e4310b621ec7a78efa88370c6411a82cf0ab61ec44188a5b100a2a1c77d841b0d0a16f43294823859e08d44418dbb12c23b14696831919621e5c2a18f41104220a47a387ff1272156c77c82a3112a25f43d988230daa1a5a77cc8831b76150c410886901fe053c264884c829f193c0c4405b8a16223c487896912ee3d2c442887f16a215643d98bbf059e1e5c65885431b7e0c6428588231df22dec23986d50b1a0c5418c82cf029e04140d8805b02ad053e11a882110522094421887b1272084c34b810909fe016c264806b029e201406f82a29df30c644138a5b109232c42a182cf0f2e36fc11a8a8703563be27a5c9691e953d4636e81889e9f1b64109813902a93d3626684f29e9725dc4478cb10a8636fc18c8235059e34b47628f4101fe2a1c41482a314b621c42ad818910461eca7a4c3b309e13d1e6968ec51e8b03fc53d4f43875a13c27a0cec51e7f) (ReplayFast.packedGroup 6 0x1e8c3d38d55039a0c1405080a50a4a169c23c84b689cf08d42b1855f13ce0c54161827d1f7a228c450889f110622345918d2d04aa3b1414f8fcf0f6a03fc04584e696cf08d44f882c31f26140c5098f4f0abe2d9a7c9c7e90a9e0a3c2d287a30f4e029458cc1cd0609235e4e489c711ee2c6428385030fee158c2af82810afe3efc3648f93110a21fc4438ab519ba2c8c409883f199e3f3c50689fd14b6010460b8f7d11ae2fb404a854c9f273e4c4bb891d199e28347ef89fc9f271b247e787b51f2604246678d2d05232464148893115d13e4e50689fd14b63e4c7ef89451ef93efe7df8fe1110e204c7348a1114023c5626080411e292c663fb854f16313f867df87a702120b046964b198f461e9c2d0845b167113f63b88b188187030c27e4fdf8982010414082351a1a220c42684e504ae308c762839506de3d1227ec4fd138d3f762d285ab08fa12da27ec9b704fa13f27edc92911de3eda061c001138e27240618fd91c3625dc48e8fd9138a2704667c109199d3f663fb8e68962f2cc427240c3962e386c4bb8979018624a458b8fd9138a1b244dc8bb71385030e3fb87710c4a1e2c13d87890a06337458b8fd9066e15fc4e286c913723df4441883d137601046118f9301862fb258bc7f7162d3f663fb85071d0e23dc4e081091cd23f5469c8977123a17747ebc67713893f563d98c6b0d9e28f247bc7f717de23da612cc25173e31aa0efc1df1f793f4e14887b49fa32ad44194fcf86321b5c3da4b4b8d6a2d2a7e6c3991849212e33a87a88187212c0614fcb92861c727e4c6c90f693f1e2db88ae9f8b127c7e1c01911b93f061cd868b1ddd2c5e58b82ff11ed3efe7348a3489fb0c547de8eb70f6d1266611800d1d8a158c7df87b50dae296c7c9849909f93efe3d88e9909321c742278ef49f7b0b0c7634fbb92ae286a7dcc97d102a3eba7dbc3cb1f6b18143ac84fe9f671dc4315878e9f5f0a0c2254fad9ed23eac41085430d1e1e527d5c54505a61e627d4cf8110b629da7cac2090e4d3e264878d5f10b620827b4c2d11e971a443cb4f418b12348e6868d2298932e343448c491601349668689131a493b6664c87949b770b443cb4ceb92fa2054674c28319d130ce346871e97cb16ec099860691fb30cc3364651862a2e2a2dec37907d311541dc40018002266a1e1cf6b09ed081e18a8cea829f189c47e4001800211044cc8fa9050226641678a31046a081c51d8ae702122584526888510fe221c4448b770fea2ad4445891312de22844fa8cb11b7e1e5c7ca884310d228c429f8a170a861a5454380c100b60c4c52d814f0a0a155c02f8a06829f38ec518853f142e133434a852f09e20e2c03585df054616d40a74207859e28c41e1888511122ddc463896f114232c46df8797146214fc50b8e3b099a3e1c5038543059e266400683e900b6245418982071e950fa64cc8e3b146214fc50b84cd0cea27d43fa8a4d0cf229242e183e8892f062414e43e987d21e047c485f487d33e2427843c393320b3c11a8fb30786266458380fd059e08d412a803b17ca281c51883e913ea15442ab8dbb018216f42a18497196232642c745bd9f263d0452d83131ed10fa64958b0701fa0b3c11a825500762f945038a310fea293424e85510aae00341f48cb112d223147c48ed887d308d46dd8b0701fa0b3c12a803b17ca281c2a184f71f263e2452d88c31192080c5a1894b188a19441f443c393321e4c7d589f50ff61c4c4cc8b0701fa0b3c11a825500762f945038ec50baa28c46dd80c11f5a150c4148f47127213241e184ff11c223b42de8b430d2e1e5a7d6cecf19613eae3fa8a4d160e03f4167823504aa00ec5f28a07146212747cf8e3b0a86151426684f71f1223047a38bbf1f492f96282863d07662f942fc4fa9888226645188001149e1fac3f389f5149a0b0c1068faf146226643f589f50fce293410682c31f5a26643f589f504fa0b0c11a8255007628c47d487e7149a3eac7d9cf4f142d3ec61e583e69f572664518892b1f553ea64cc87eb13ea1f9c526820d05863ea47d7ca3b1f5a255a7d4c9990fd627d43f38a4d041a0b0c7d68fa9142e26643f589f5058608d47a74fa993321fac4fa87e7149a08341618fa91f5b2ddc45089149f5326643f589f50fce293413e82c3046a0954696803b01fa3ea47d58767097e17dc2fd863d0c4a0e2c5038a43093a0f2c27f8f9b9f360f9a7d4c7eb13ea0b0c11a899904fa095401d87e7149a083433a86b50d421adc5248021010e3eac25f8fa9113e24527d5c20d09ee245445188c51f113ea6161823504fa2efc106883509fe16f42db83c11e8e290c24d8e8d0d8a245467687229f4f01941514fa58786224a7d1c0bf013216227c4c38b07663e245034fa18b5e290a7ccc0e5029d3db644182549ebb0b3c11a8f4f111225bc65887970a8e152434885631d313d6e11a82cf1e9d136e4148871059e08d426d4441888226fa0efc8a31142227c441888d16463b14696829d16d61ed407f81df1ea7296c3648f5c888311044c04f518bee17ec31e83b6972f2e5c6584f4f85022a8a739cb9704a9136e5838f411f31110626d84410ab239ca495c4cd1c950f2637083c912562e9a739c2811ace3d6c3db897516863d42449c4c909fd11062ac84db00023d3c3fa82cf046a0a047a98441112625dc4ba888311de)) (q (ReplayFast.packedGroup 6 0x422610682d91ae542165a188a083c30784842508781c20364129508583aa0cea841c38d14f542063ed8b7ea0ff0bc413b507d8a6a1e6283dc4c30a6a138a83cc7f316fd41de106849d0e493b0e16a8ec2a0eb14fc658462f8c5e1862839c7d3061d41c60fd8332a0df066419382bea0db0b6419d4f45820a3d12835c48f0b4141a6319878ea0cf0b64020853f04aa220c4b48c0680bf155c02f50658c8a0a32831c78d0f1218fc1464f0b80823c2a830c7f50c861e4258bc109162d39ce7398796a0bf1b24574505d8286186282dc1430c41416636e87fe9e970b7c7a55057899a13da82ac5550f6e145418880650571414e13a834504ed41461b68424a09f0d342d248978ec61f22171c809112e0b8a826c1ef0455412e3ec8bf8a0931f5c3e45047888e11246384091a08a0cf404a809118b5411604d809718b503762b180dca087086c0fe50418ad21f3281fc7f10f4d40f60cc866ca07702d405982baa0731fdc5bc50378c2e40d630e86f3028540ce2d985b50ff93c2e0848f0b04ad40c60ba817903d608b258bc3991606095c3ac8b16a05f1b3c6b9502d8796003402084c1110a21fc44388c7177e20fc1f68c0b17da123c2a780b92057169c3c085a2a053151c53d5027821208347a988a3067523ae26088eaa04b03044068c16a047186431090218c620f6a80fc0c105b2163c64c879ea03b0c843ef87cca0373b6464250199d0a182280bc54f0f994056323878ea027042c08180431e630e6c7985011906a258a807c31510dd40362db8cc0a017120c293500981620caa803c0d5019a165405687cca00b156471050038d2a0b6c3cf4c5f8216317a800c6a50d4600827ffc01d00361b02679ccf30c113ff65d583ec9ff7190c20a4ff9870211ec1f04ff7879a0f3c52e4ff586020c0c0104ff388ba1e8a7f8cd370f4e1e8c17982f508ba00827f7c0770a4d239e260804111ce13927f6c4b308253fae1bb83e09fd312cc2d54fe78d8a1d3a7f2c76505720afc0df830e83b70ae40df82be81bf076c06f81869fc72da415e81f31b813f8609085f69fbf0b6413e81091ea53f462d687670e371c6c2ed4f5d8d1208344ba8979168633747ae87269f8b16c436485db1f7f31d47dec91b12853e4e2d88fd1199d3d7e16e80bb06853d76344879705b60b7416487951eb61124231846908ce24044108c75098e210c4a188ad00d2145a7adc7970f2a0b7416d84491f893d4e48e88830bba1d6c1294f3d899a3d347b5895b0a4d3cee3dc8ca518e9077e3d187a7039a077c010845b0b4216ac1aa8efd815e03320efc0a5014e077a1cec44307393bee7e885da9dc71a94351827104ea33fe0538020999716d411b884c9893172477148d985be1a543cb449f8b6a08dc45744718d1216bc3678c490f6a3bec23886051a6233fc4938929089a246c5a1894516021e5c38e809b036620845bd87fe88e31b3c62487b51df61ecc2d7868908e225144a1891d16862c042ed87950f2e113404d81b3199511c63678c490f6611c41e587b51df616bc344871d0ffe236477e85db156a25ac3ca84490b02127a77ec471088e156424f4c498d9e16bc344897712ea25e448e89291686337458085db171a31243ca87970e3e06cc06c844d03aa026c543882910f2214c1078a630219332e5438cca9df71b3c34481e103ae2e34759c9250e3d2cc6167853504aa2cc42714e2b8b9636c62e68008999711c452d4cc785b209fc441891d04b6094c01e875b046e17742ef86930d2a0e3c53d4afd9c7e2bf2540c5b715012d9e2f785f108bd2c6e3b48e2a91031b9c30c471b871613c22b0c3b5198d13ee2b18ba689b7130c28a43c7844a1d4a18cc7ed0f4d04e6012898081bb1b541e38cca8187037408740258186000401289c706320a0409c4499811e240209cc139059e08d424c8f3d027213ec43f84da89f732c429a8efc89b73d6c09c44998046158479d4139859e08d42bf84991e7a04e224cc56116d62f4c58d4319938e00942bf83190a06141c1408f5d13ee157c006888112d225ac4b18883118a33745918498863300944e38f5d050200944e382cf046a26ec18c89691106095401d8f4d083f157c4de431986320b3c11a857f19621e5c7b4868f0cf2107c166808f10fe222c15185631b6221ac0c480e508ef13ec41a441f9202158474c41398abe2c6a012c2cf046a271c01287b712ee25d44bc8b43111a337465887971ed20a7414f868f0cf20a044418b0701fe023c430857f10522a1c43888db0312008c36b820303b62d9c3924025938e0a0418c82cf046a04e44b489631106222c4558b23160e095476287b318d603fc36a8a5b10d60624151808b150e3bec40085391d66009209cc2cf0f2e19e43478cb11ed20c6411a8f531d32209436a88590f6625dc4ba897910c2220c4468b0704aa136c07f88050996107c42683730b7211dc09c871b00ae05527a9c319046a0b34047888510fe2d444458b2305461ecc36a87171ebe03fc06f81509e7b25a44b1888311162c8c5838ec5053a3f3c3da80ff1ea53bf65918fcf16d63cf25b3cefd093d2a8e4b188ab0a25235e44a896e8187030c4c0489f902621ca273c27f1545077e3f484f909e616ac2d2876308fa11643c48401096d030e11a80010186235c2738a4b13e60c54161827d03bd139e2a7828f0fd22d9c7c9850709ce) (ReplayFast.packedGroup 6 0x3972716c48b1c59314e2db8c529c67173471951338ba244ca84fc76f213d438637c90e0873b0db41ce4f998ede272a0d5c1ab1f313a8e2e28ea29ac707c46b145e78bce455a872c0eb21c9489e4378a28a44b344c4dc522384fa2b9a5f3cbe7005948862dc83cd0c09487e001811b1aa14876260919ea437050c30e521987963dda90bc55907960f9c7da88c0a42b090c3b652138fd61e8a908cb2b18e1483e074861ca41b241c15b5173893a1b1c8b9520b89ee099c3b65209928a347a903c38508754816001804c9ec71b4c7b14d2592d234944b652038c6e2c3a900ccc90ed947fe1678e7294ab0f6c52a51fd859e1e5a8fdc7730ed947e60798142a3ef18943b8878ea2cf16bc8b351f581d6049a8f9c2f10f5547c601d8278a3df0b647ef91ed92d21e5a8f5c33d0686075c10851e98dd21f8c8f3c3210f9547961c083e0a3c3000c8f051e38fb22e828f0c0e91aa1477e4568512a3bb0e648edc53f22c547662da80d90bb9475e01d905697c71dcc3778be2a3ab0e2c2ed51d389f213cc26783b8a3a300c43b651cf96f201328e6c0050099472e64187baa39315647a051c78a7e1e528e2c00d05060304106849d0b1a243c4888861118a33740ab8ef50bb231128e1c559098214fc66f84fea38306c40db8342a37f16bc30351bd825a03ea850c27f214146ee33f85b1186a177416080fd04e146e607481269bc71b246f18c74a36f1a6c3d151b583c6296a8d9c4c70abe302a6f6c3ad1bd946c6001808099bf337c47651af85ba46b62a48798a357151c1ca84e0a173081485c51a98d22082c38f51a78c4a1e2a8d2c3cb224623028d1c33301e20afa8d0c4d30ed92d7e5df8b2316bd2ae626a8ab8977b00341418bbca33f25dc4ba8d0d168613848cec79517b70e2c5ed519b972a41ea8ccc2c90f2d465e0278276a32b119c23a871ca3271354027519188721482649cc930675463e1068342a31b0e0c1f0518b8fae1e9a8c4c07f0579461e33f85dca30b3894207518385b209527e1cfc30941460646d84a0a2c71a248b14d118cf234428b9d1730e3945fe8b98d52a2fb2b044bc8c1ca2f70b0412d51798a7e32f28bbc37d077945d603f8526a2e725144948d9ea2e3354c29f916f92862d0c65e516d893a0e6438e8fbd0bb545ae64187b4a2d30f2c69851678a7e45961cc91638bb6458655a896b0f29457e4898c84a2bb0df41dc515b8a9e45662608cc2a2af0df48785155873214d46955153898e399c84e51519b32050a098c203026205528a7cb2316b945362678f42a2970e2c2fa461f8ec2187a8a4c6e314ed451e2ef875b04ad45162098feb0829450e11e89b722830b244da4bf382122fcc4ab513f85e244f611e82b6a1831dcc860513b8cee194a1f4ca5707d144e64be8815067544de002804ea26b3d9c14e5133833619c2895c27504e2029c8955131847a09c4897c2ed05de0082896c23f0b8e09d413885f70bf2029c22e912b839a0082894d1290a42148c21b807d005a066415b81fb0cd944a689481992256147421b82b9016a00b2895c66b0a4e122c5645129857a147433851278c662ca2892c7950f321a3c1698820a2472c145df8fb509fe1b843ac84c920313ed65828bbf1f6944861448010a23f142488ec011081d446e1438c171335446643e897aa22f171c2fd51158b8617244e084711385444e23889ca8997132c4024827915a144c26d87b708de022c0f288271062296c4248805035201a411c88aea223145c289808f1cdd443e3d387a305ea2dca886ca6b06061e9a620c4f70be609da44cc13f0c3112463498c40818b1fd42488363018a0082248c7f5044a0d8218dc2cf05be0c6c44c88208127216c2c385890922024c53b510b864a1f32884c7df1691441e3da8b6b03b2296a49dc01912761a5a882c0490096020a805c4cd20162cea881c04321fe2ea462d48d3884e234c4245101893614f486d50ff817e15042c44ff9882a3fe420850fd8066014287dc0a7009943e64d089af0796330487bc6c7135943d63c3816ea173082c53b489386d6224a262c0410182433c85c8063098a206c00750f3809a13da878c45d07713ab63638eaca1df157c3d950ed8fd639a2875c455087543a60e2822ca1cf028404050e5837a0672871c0a306c933a61068ce8a1c317243b98620a1bf09cc13b8289024d43763238508a1b715642c350d98fae1e8a86bc2d90f3d29e61cd839314f1435606685a6a1a316bc86988f91e0e435247ccb0111f2434286ace8514b605440d88a869e0f04d47838606a1a7041c868c10114f5411626084e50212433c1c9825704b61d6c82285dd100a06dc41250cf820608dc12b50cd8c8642ea865c5071d0d43262608b1780822c5a863c6450f2143163228b08972f2e5c58350c38b921bf481e50c18df21f2a85fc55f18d542f639685a6962f0e6459a8b16a177141c3c450b985aa042c12d50b7879642d6263855109fd42ce1e583991eed42c666e8c74a15f0b0c11a8d34a15b3fdc27f50ab85c200f412d4b1782122c5c3ad8b02a1531b643da45b3871e16cc2ef50a7862237aa850c53f2141429629f90a39a2e301a850d0670eba305284fc5030fba1e3284ec55f0f6d426e29f8c70a1331fac3c550978dd619aa84ac5070821424e2909091891619aa847c6ff0ae21f42846c7d10e621f32845c04120f5)))) (q (q (q (ReplayFast.packedGroup 6 0xeda9c1c23d1ed54e062248900a6ff01dc05382bca6fb00842188e2ea6f708f4336869d1b8a4a5e8979296a6f307dc19953778b623bea9baca410a6a28729b9c3cb09820f9c4648872a6e3007400f830ca6df091415f519189a6464236dc1350db6181a9b6c4590b5548e62db9238a6d7033c1b2507f847a41fa768c67514760c241de866b08b2292420986771da14da6266900b26cf34cc2935365899a1e9c3d186a116960284053900b0a4e34cc27b53638ea61d340f481bb0c7608a29b0c7611c5e37141f45271822649c29afd3250ed94d761208008a6b71da413a53598a6a34429abc5c10c524d5608a8af0a6a71704314861880cf019c53d535183ee050a9a7c309081d4be62e092f8a69b333c33b8fbe91af0b3c8fe88d7053d4d2e410884300d14d260678366a09315b4824534781f2370296fc70325bd18be377862e966301044e68b3113e54d160f68752a6871e8c985831895b7122c05a8ada9e4f02ec79353418eaa1d340e3822890a32144412533f841a35ca99ec0a501994cee17c80cea6730044209533782ee05d40e1822ca66b1bfc3e8533380420ed42785331a1e213da997c1c304554cb623d83daa657046c13a4b6784ea09cc4ae8b6715fd4ca6091912b0bf54aae2b592aa970f2e1c2c5532781e603b40b9532584824c8e11f8008a643130447050598dbe4162883c3250f951cf601580290042020c21b873d045e1ae40e7473d8e921cf40e74a8d951a148a7b0c4cd16762a3629080771519025616c88a312d225dc836833d14c6301c0d89107012a3d8298fc7670ce624f46b1531d89aa00226e1c2f31b853bf62d58efd0b414c6e28286431a4139e629583991cf231b298ccccf164a258298bc287213d4c563b8863121314c4e08a85f899cf1b646738c42a6231a8c3128e8d0c324ab40788672a61f044c138530d8f4e1e8c985c6b11fe92d3e4ab85af169d3aae30c8eab0c390a5614a8654a61300442064197832e00b2983c5770fa14c163b58117060209da981c6210c32189c1ed53018e0a1f2a71bd30106020c0c71b5301a5fa2d2c3d547478e8e169297fc2bd0162020a97ec76b009609da97dc2e905ce008297cc62717cd4bde54c87aaa5eb1e9c3d182f516954bce20e8a769c6f1d9c0108b4b1c6d4bc63b38aeb0cda2a6c0e684570d854bbe3f6910ea5db16c461a867f19754bae1e588e0a5d3063c15b52e78f961f340fa92e5891600b2971c2b125694b8637586ed00590b8e0db82e28c5b18b437892df87ae186a8c3c5b1230d4b760e4812aa5b7172c00452d9839609da96bc57300593b0e4008a87046e3b0a96ac67f22c94b4e3b3845d09ed4b460908fe10bf2117489552cf8ec63d22966c1cd039609e2842c44b210a4662965c53f18114476318911ca59329ac33652c785ea0bcc15380210862149285ec72b217931ce29a853f131631cc4c652c5824209d2961cd6f0e39372605a8dc8a5831d943b4861d1c0e4afe0fc8142a57b1eec64191bea3971b3c8e58b8ca57719c433581f503394ae66648e0c9867082c61952b78cd619bc2e892b583e60672886d10d0f454ace0e58020a0d31dc483452b1958225e43678c1ca55f15646664d078ede341a863c28b0fea431a7bac7690ece3dd2956c48106fe10ea955c431004201c429152a98ee218cc30c52a7822a38d2952c24300114a8e38287d08e8716943a185a2a543028c066529f8cf226b294ec6230c314a6e29a8794a533189c30c529780ee0af294ac6d913594a4e05a92918162148a947c2c920f94a362db8652a51715b4944c6f50f9148b6192922ca50f19d4247874c812f14fc2ac8ab1098225dc4ba897b1a1a23bc5a1891318e2316c27f87950f32436c1cd8097079e1a547e14ed98eaa1d3c24786751db2161a942c16d00214a0e23c805ca5031304689527f87b6185a93ec4b70b4149ee23889aea4f31d3c93bc1bb045149d66698bd3233149ce4b48d0d18e149c609e8174a4df0e64698526d890e15ea935cc9d1811074e29f8c0912d624dc5748cdd12d2247433f85b122c6177438e871f0726036c24a81d314b949a61e592678db234c2932c99d24c74664930cbd31f211b9659188ab0f6e1ecc28981e508de1b9292fc43724bb10e41ed525b8966141c2d05259873245a292bc4c1180949564f689e913e227ac4f285af0a7e1a24929c4c124a340443ca524f93ae04244c14df79bee2602926c27d1301492e4ee868913ad33661cc8cd8a493491450752478b5e176a922c9ab145242844f650f7935e43dc4d5497192e2282c29a8a1887f70fdc1fd845ea48723141f35241832a0ada91fc521247b11e422984b8a4770c2429052399e72325a406c0c1101a305291bc0a7061d48d637f87c8a4671c043e54f9b89820f2c1cc849d1f36302a918c1fb0e1548be208841308b20ef2916c323005948ae0f68176a4531f743e45005a0ce26da7e2c9710f2922e63ac88b886370b6418d402582960092785c2811e15384e33b8fc49663130c5984c5f866e401209cc7af0271110612484408e13192c709461f8d06317a30dc61f0c351c1e383802b0e110c6e170831aa2cb16bc8b2502784fa409a012c7af0049455e3448d72966308d45984139849204e2220c7af088137b61be8deca27716c489d50af84fa42ba833c27f20cd3b0e13e8ec28ac31ab42b04e5d86e2) (ReplayFast.packedGroup 6 0x19b2a04c0011369501e3b5852081a308bc9ff840107ea100c003838b077a0c249fe801d27f6007c001802d010207ec292866b01a2149c3b1857b0c8e04b481c832ca80726645278a3b1486278452489f5149a083436382c922ad4e7e2ef8919156a2c8c4b58fd5149e285c52492cb146131ce3fc875281a3000c0408525005a07b40fd831106461f0c3e285690a4e1d4c71980d1097e1e8c6398647025931ce07e81131a7231cc51c8a4b148e19dca014c739a7237fc9cf940318e5501640a8ce898e728d45068a330d8e31caa01c5db124620544db89bf280333a44c053ff800e0eec1db85c70be2007422a93fba7f64ff605a80b10a494fee001802d170202040f985270ed603ea9fbd3f7000227844eb89d908e227729dac09f010108be014822f00564ed419a41a1803606829fcc9ab134e26cc4d792b127dd4fde00089dea7e32c8c8544c1f9486307c50353b5a76a13341178029000615c4290900b090a020404f93f0a7eb100c27953f3846a2ec29f8c4cd09e61dbc3c087c8924b24946a953ef935626b46cf89a0a7db1dcc31093d981e61db29dac007276a171c2f893d908563d429f5c20d0d8e19e46b953e9945227644f68e9b13554f9e4ee89f1135e21bc51653e5898226ea9f1c4c114254f8650885b7141d4f7e5098c21135d4f66117802b00524f6419a53dd898227429ecd3b50be2171c117802b0052001c0018571054a1484040876b003a006c1db83f50802189c320848d0dfe06849d553b5845e00ac014800700060ef4184801d01020a9419a50b1a162283231dc7ab06921e8a152c5710a4908be0158243045e4ed480582b1054a171c2f8863b0c464eaa152d3b5099a08bc00383110716190c31583b908aa44cc15285210a9e4f649eac0fd13964f549edcd39123a24a42ef93cca7b31334290862b0a9e44cc322864320160a9c3d5831127a24f5e41b89c913964f4c9eac9770f6d4f4e48e8929279e4f329e8c02b00520cca9e7cd3927954f3651a8a3313fa0f2c62953cb8bbe1c244d6810913254f0651a86d914654ed611780070c8618dc1dd538d8a7e1382152c5710dea4e32117c24300560a9480584cd0562101c11785c70be21cf631f93aa845f090c15284cd080e402c15387ab00ee0ac439e800307164f042a784830ace44cc9e484030c8e0ebc2798021045e03f44e489c71bfe272c9da8fd4a7934f1c9de530f85124c3a9deca05277a292a9e3cd391bfe499c9e18fd512ee247449485db146a28cc6cf89fca78b0a2413853c39462281c5248a431c2a3ef46a952679bfe293451f8a45146e4e9c93353c1854a133480582a700ee0ac400380030a4210ac1dc80210806191c279822f022e01329dfca4f0ab228ba9dcce7708e24e2273bc5591451184e5268559145908be01581cf045e20dc02644078b9a2b8a152c73d048600ac0038311080e171c31e85f10c4a18fc1db861308aa153c2b391331cee12fc9dc8d850f560a9407d812f201a4efc76886cf0f7625dc4948c430c160f2c50053bf948627b45148991147a312c75bceb719d14ee62a7863d0c4a4ee29deca4f148e28bc52092b11b3d40365268a3f148a4e9c36c900ca77728c45038a17148614fc47553b9a77228145258a471d5a29029dcc3111da21edc9dbd39712f14e9e51f83cb14053b465038a4d14923ab45214e778486149c15893aa880f1cf4121800706220e2c1de83090776007400f84592266100c20383f50c62191c38393a50a9e159c73b87671a724e9c9d98d8523e61eac09682c1054a03ec0978ed1276e4ee451a8ce714654ee68e589ed1322384c51e53b7947e291451b86d925793b461dd8a4d133228ec76889b3204e27d29d9ca4b149e291c51c8a2f0cee176c9d6cb9f18954e9e69c854f276534e669c8a350b6e28ca73bc5670a9e44cc188852705620a9c9d680fd025a47cc4e48dff1cee4e9c3db93b592ee24742f189c0a75b153c121802b00064eb42d687ab009e09dc9d989b11496291c51c8a150cee130460753b39bfe0c4473b93a70f6e25dc9d8c91d275f176c4e053ad84864eae0a380faa7533f549d3ca312136285a9d2d1330e0e1232309c5f10b8e1cf41218007076e184c22a91330a4a1c1c158861101f54e8e5cf85daa7431b246d5539b8a7e26fa9c4c559144d42c629f8a269cef237c4728b23156a1edc70a473d848600ac00385710ede1cf42e3863d0be2189431f876d028e133407d83b705621154292473d8ae24e6c3b783210486000c73b900b099a0ac415380770a421db4215848501de45743e486470e7939de003857127360c84121802b00520c441c583bd06120eec00e845922661484292938d080618c43238767097e0ac43e09389028e034407d80fd139237fc362939f18e627945068a0b1cee26242ed8ce9102a248a639d3a118e6138468888e513de42c44c94c738a7e31cc51389e918ea3ef458f53a1945228f40e98a32a73f28fc51b8a13145a16bc29f8d2aa73b14fc688539ba73210ac97b53998a4a0a9c3d5539799ba4e564dc89c7138a270c6a989be8c2717c42e38243000e0edc22a84590a4a123415883dd0c2603ea9c9cdff16864e46531879513ca4e3e29f89e897131dcc5c4538d8a4213341de83bb08b20fd4246538b85ea00829c4c1fb15b6168c2d080ad0f8200b4383843722654e1e1ff938588b2)) (q (ReplayFast.packedGroup 6 0xa469993fca8e308d4161829e9ccf16dc73390a8a8df26bc4d589a1134e26b48b889a2a8db00044f0546b93de42a44f6545781a22a7c9eac5230a4202c46998bf380560caa3f8c76d0a46148401a8348866303443f884cd28560cc49b4807f054e01dc15787ab069214845f9831d06424e8c2a7838b0af60024245848708fa0e941d4837d0042416ca2883c727912fce3f884cd066203449b4807f069214842a782a700ee0ac4a15831107162fcc199907126f207b40048377074a0ea41be8021039e3cbc9ea4bf3864e513a1a4c37900110cc63f8942b099a2fcc3d593690f464ed41a48f4d080616f429087c30b2650d41984bf38fe250ac2668bf3066a515ca2d942b286a0cd29e1ca4f27862932927d24f13393b4e4fe8a35144e3b4c51b54699462281c5268999283e12745bacb751de9519e4bb9465923a24a42ed93cca8c713342905295a52a26aa934c67f24d151869da84f2a8bf28ec5278a071c3a45a4521545b8a06516aa2ec04900110fd61fa9452a8b713cc9da93689f733ee47c854578fe2133401594559a661482a29c37707b5504652391bd8db229025f9c7f1099a03449b480b1237a153c2b887c70f8615a43e28b81282200b405893b506220e2c0f683230ea62fcc0028377074a0ea41be80810c4202848e9876d0f0e091c4e48279282f03f46ff8d39282e27042ed94531232278c4f7945713d9514e6ff8d390bb6246455a8b0512d650e48cc8d4f13b2367c4e754179bfe29144ee8a3713e250cc8c34bf380ca002401a876d09e632342d684030f0e18cc4ae9419138e34f4a0b89df1472291c4f989970cee2fcaa0bcdff282e275c4c189cd28930b648135419935e26a44d0897f134e47144cf54179bfe235aa08c40108b212d28dec7f126d202c49da84cd0a4211541bc91bca747159c01647f18fe20c249d180d1282e134ca08541786124f6e98e852727af01fc00453a3a7461fc418493fd045e0344188838b28a64f5c9ed854f283200b41be848b282e416e319877120b550662a7838b28920eea9ebc0d10fe24e8ca29830927fa4fac188838b0c86191431583bb077e134c016837d003e149c290848b024e0abc2a794510ea64f5c11453db86122ae454e8520a7471fc418480d1062207ec0fb831d064e07b454f85270a4201fc15382af00121eac1be93eb045e0e2c9d186430c6250629d1c54f28aa3cbca2c864927461edc9e2897701fa4f6aa2cca49149a507c5218a071232515e5828d9ea8ab1d4ca28c7750ed91fc606887f128a1514e18493fd289d514618493fd066a0c24a27c02d289b15c4a25ca9f0a41511651c8a470b624ecaa1eca3b142e29245038a4f149a28c42d891dc8fe34fac18480d10056009c54f85270a4225cc201943d288a512c2bd87f10f520d1e1a385aaa8970c240688a9f0a4250f419694458f861e8aa1ec0270612034454f852712e614842a78311071650f4a2294498c62505a9dac02f2769511e04e80cca88b009c4b98a9f064615a43e28631139234e41c58dff191a51141be8008a88b1db411992551382510e2ed8efb156a4f74a20c96b233150fe2ed8a0d238e289aa1ec02703da07ec01593eb0ea61f0ca1e8c730af550f63e1832ca87734e49d9861308e239da544ca39148e2a2452554399bfe1e5aa1bc027286b00ac2bd543394b24662a18ca3b142e281c5278a431c3a459c518542f8e122702a0fce15149d50764ef89b113e6255c4cb497387760efc0028972a7d7100422c83be9763007400f830a845f0fd41bb83ba81a308bc068942b005a2ec4a0e941f27d550762e385f128354fae5d8822f01a250ac016832726d20a9c3d584cd1a6614842a7807704860c740f681f303f60c441c5840727d64e8e69c941d0c8a50bc51c8a4f148e292c3db8677274550be6ff94230f6e25dc4ba891d1686176c3cb942d93d60b644d45423947626cc52689f51c2a2964532541d9392272c3db89c112ee24749e753eb880e001c9f593fb261e19241d78021022e073a9fdc6430ea611641dc53eb8f061dd47024b9f973e461a5d8c22f01a250ac01681ed03e607ec5c08007062250742e385f1076619b407d94231a6608cc3b2823f26d24fec03280a1013a1eac1ed8e330c6e18fc3c087870a060da44e4899b138e2ec47b3c9b7136a27144c082c927d52ec64ec93e91ece2ec2a15c0b5285302c459d5427841a27aaa12c0cb0041508e266800309e64ed49b4542187b638caa0acdff282a28e2a0ed41d283f1744a05541d804e0344266800700064da404093b5003a46f69fa83b881a308bc00380d1237a171c2f88ac7283600b403e80b50a4a34cc218819b076e19b431386390e1d506e12181f72827065407d540f865200b28dec0d1048608bc003831107160ef418483bb003e44cc1fa940f016a00b45c08195064e18c43238643283247cca0991bca833153ca0bcd39139627043db8977123a176c6ff9415948e19dc52554138ece50463d582a70a4d503e899824306224e64292852100fa0ac43b38763005a2e040fd831d064e03ec71980fd0c8e190c4e593f19a7227042ef940f1232291c9f88a40a81f177c48c8b23281e4ffc4c8540f88e242a452253ff947e28f470989ec81a3001c00180d10ece17941de8309003a3e2c29040d1845e4ffc31e80d0a81b1edc3da86130d9e39daa05c1fb03e6) (ReplayFast.packedGroup 6 0x546e1de8309003a007c2938f711c2e000c707951aaa8719bc015819caa83285461089b0aa1f009c387950eaa23148421b84f307d25444013870eaa7f277465889ae831b1c040c6866caa7b01ec004553b8d1247f26c7c7731b1d54e629285a301560202a9bc5db14b247f2a9ac7d12a461482a99c11d04e154c648e94f8aa5f270ca96c9c92a572704a94c471138d549e10d8360aa4b47f44d354fd942611c450747498e924da4a7e84f2aa471214699552186aa16aaa8fc74926d213cc2b993b4aa3b15644df551b8cde50d40ce55198ba2065c3365517848200e2a87c07100f6543aa8ac9f5183a27a2a87d50f0041544e29094fd0a4d54462918a51005e543e0c88008aa1b13cca85c031001154260238008aa0f034c05455059482302c50255039a7a266aa80ca2b29de2e2aa7fc109130153f605993b498d32c8c634541f94762924527941f14b23022a7dc40308021682a7cc9c1138a38f470854f793ae0c544f554f58b7a1482a79c9df062a27caa78c6d919a553be4ed831513dd53b66bd83648e9314841f480291a65174e2e980f9005a03d437b87cb0e9207f2a75d4990f3230246a754e9a9d21b3c3648a3ca9d328fc36c8a44a9cf0a1c13954e58ace1232a6bc23d29ad538e31b8643077153860f981ed039d4b961be837909a619c4a058a57056214a405a92e4a9bf064c3384cb99476293465c8a4ea9bb1b2433c8daaa9b70ccc9ccc0b52731536654b876ca9af090c0944dd98ae21bfc6ec5175847a45d2a6ad40b032619b433884370e1d534e8998008a9a307cc18f802ca99f271433c89c6a99b44cc54f54cb997a27c2a64c6790d8e4222a63c18f0011531665e89c4a9871dbc9ae54c1864a00b29aec76d1c1a4d725f8c7eb17e152fe4cc8f4f13652246a5c88910f2952f66fd9322a977130450a54b9996252de4d78cbd1359379e0148de6a96b1f7c19553efa7de26baa59ca47140a29046cf8a4aa96307ec3e454af99f214a2a56c34d069e16a2a55c0fb001152a64e88a170272268aa53c99b059e2742a52cdfb0011528e6fd94a19c1a0022a4fc2cf0592267aa4ec0390011526e2d79162a933275c5a989eaa68b07ec9a253ff92ee24a49e643c78fea0f1a9d8d4150f2a4ec44b442eba82a0baa9ccc029016234cc2944de780560cd2198c99127fe28ca175c91b16861e5454440d181a20bac1988de70bca502c9cc83ad28564fd6a398b5500114e661758de70bca502c19880d127ea02d45aa939929070e9c0045399a7ea0cc41759487273145d689782769bcf379ca15833127ea45d45aa82eb01a2520ca4bc3a50011520e2de9398a90325dc8bbc929176945d66f384cd06620bac06881fb064e07cca05917522ee1da403f84310b7a0af420184f3008e008417986431392272c88a89c6a8e72ae400453f581a20bac1988b5b95722d6a6f3c33105d60c246f3939995b645da95bc6430c621c3a8bbc66b0cde1d9c1588526a2eb07ec52b80089bcf14842928767056219c2198c2eb06621794a0580d11bce02d4716802c9bcf0bac19885e5281603448c88e49001213546f3802c9c9302c400484d50a450fd6a4383f5076d2d6e8c8800886630cc406882eb16b650ac19a80d105d62d6ca158331099a29a401643e9899a148429185bd276a4fd2198c0d105d62d6ca1584cd005607ec0f981ed0662295c1f484310012100c20084f3276a01240238b3b004239242bd86470252073c1a38efd0fd252021a3c7f7068d392602481ed03e60c8c3e187a32902191c0944b5b86124ff4198802d153e1484716848b22ee007c95b43f5803e4aea198c1fb1c924ada175c0d1066217c4a3983f522ea2d6c3d187ab05e60bd4175802108aa4e643e1833296b7034419883f516b6513e1d693d726d12d6e06883310be20fd48ba947306220e2c31b86250c7a521c31d944f0012134c016945b0ace153ca488b5b277a237c4df909b137551fe64190a89d67083436386791d65518e55c8a9d28b72ae41a48520a2eb00ac0f981ed153e34cc31d852700120a9c03b83ab28fd2d5601684830c7713548ba43f587ea18eca39948316aa133419a802b1a66518ca2d857aa91f2bfca45c241191d48665008993243228f25aad48307ea51cc19885f10bca0344188833500562a7c69986370c4a18fc31e8b550eca522c2934b55a91e2d54a4ad48d13952d562a79473066a00ac6998a9f06220e2c143948915fe0eac004824120a600ec4dd947b0f6e25dc6868b54a9271e6429f8a111b66284aa48ca49149e285c5038a4d148645c4518548f953e1fc2a45c065276a414ca45948d933604e44da548b93c2293c4d987c511af08d446b548984f24ed42934f299e5226ca827c34f209d521e22a8379076d52164ec86cf13b9520e1fa833101a20c8c2f28a9f0ede51cc55687f087eb0fd419654818092011c183947f839e0082a3ec9df149e04e44d8547b9492281c5268a43079613042db86c7198151e60228038a8af42a41e593d59906314a448c9db0cf227723e2ca490cf229321fac3310bca03441fa83ad099a4da49ea87c50eda00d400443f5a8e60cc42f280d10622515c3e185710f8e15a43e287a31a662e041fa86210c6e18f454f876d0a4e08cc03289c9137626d444889e313de27b4a3bc9f122e227a2448c2c9053e4e5c448547593c627b46cf89f0a8e7))) (q (q (ReplayFast.packedGroup 6 0x285a7aac7650efa09d20dfc1bf0c7e18dc650c60f29292de6266951326d234cc01493b4837f2de41da85f1037e0a1ca478aff264609c20dfcb79099a189431b85e50c1e06fc3f884cd0be24da47b895131eaa55ec279878704f11fc6aa29093194106fe30785e50be218dc312863d16f20ed426681bf1a6600a424184790fe2464c277878704e9464e279804b019a168c846d3bd139653a49db95149eab13342f293690eda4ed43bd84f2837f133421b84b729461d943bd87750efa13cc138804b2a1e0c2c77e8b3b037e383c3364b798be217943078f51003a18f4a43863f0c6e17c45bc94950c7a521cae285f1050e09d48c9951296f3007431f863717625254593d5c5232e09dc26a95128c1f03443b78c29164e189431885bd07720eec00e84cd2b8a544c3b684f30c1e4232593c0d10ede2de47aa922308062c9c3ef949a972f26d4a9b8a37132a26bc0848b96aa6f2feca5ec969110637da911c4cd0ede16f41dc94f5003a149c2b985712a26385c01684f3191a1c04846c7810f952c9e7aa80d116f24234a5e838b0c8e2c9c4ef8a392bb22902593c0d116f23d545934bc7946626444f6895713552c9e3238403211a52f4266838b09e600ec59389d71306493c4ec89dd133a27345b282d904fa2f1a593cb27147e28cc4c889ed244626aa593d537146e26544f88b27135d54de4cd89c10b5e1a24a9b55c794b2176a846c76f0fb64234aaac7cb0ae615c437b802ca97b1334a5e85bd0772192400e8bb105125714a898272aaa303bc4ae54bd880613343b78749215f13cc706945c9eab2de426680d10ede17943b68f55297a1f7c3c390af2b8a374429354bd8ede1f7c068949b8f961f342b8857329354e5e9cb896aa937133427995132aa621427aac76f16f213342f286370c7e1db40689041297a18f41c58f55215e57142938075048e03dc4e3867113924dae7b389c29eab08cc26684f300763d544e7898313be27544ec89dd133a27341e5849d05b24daa7aac9c9138e3d544e150af8ede1e043e687cb2aaa21427aad49f007626fc119899b1eaa261c4c283cb093a49348574f55936e09f44dc8255079612747aa536b84fa42be7aa825496f30344820876f071655441de83bb0612007400f84030c86191c85787df16f21f343e593710ae641349b550afa15e571cae78a0d142a283ca4d8a12ab9f573c51c8a41132e26c42d78109098234aaae7d2732b7d571e8578bb1003a571400f95d5003e1dbc3b684bf09aa571c07e812701d619c469c93b1147234ac50a50afa0825664ae795d7141a28545078a13131227944d18689215d575eaa495c92bae14fc51c95d9932e27cc4d88b278b5e04245938956abaf28bc513898d134e488c4f455cf97620074ae2801f2b9e57563b3951304ee03bc86f55cfa082566400f876f0eda1354ae380fd024e03ac3388d392b9e283450a8a0b13ca177c1648a592925573e69c94152a925724ae7853f132e27cc5238a89041a1b1c48d95d392861c7aae7ca2f144e26344f48ad5059208348ab55518ede03442f285f10c6e18f47a89487003a57143b695cf0fbe1f343e585730ae25564aa8870aab9f0e2c06890410c6e18f43b785e5290e17c47a8801d2b8a1db426a95c7097e573cae95569939e277c4ea89d913a255a44ee55d3aba613844dd55d391ca343446389692b7e336aae8d549141d573e06890412b9b2724ae5d39b13755726525853f14595526aa48a40ab8f00748cb8bb1050e3542ae2c76b0a4e3dc467c50418ede1f7482055c38ae615c4382802ca4c349845a955c196a62f4c6694cdb9482292c5178cdb140956fe3cc95bda93e559c4ce55bba4e62d4aadcc7990f2a353c33c89dd16a627c2adbcd69136956d67c88f170f6553c651489d529e227a2ad9c9db148e28ac4f78faf132556be29295af010156c65238a2b21362842ad6c7b72b5a53baad7c4d50a4156b636c9596ab5747f44d555a98cf21c7a3f8c765047e1fc2ad3c03b04ed56964ee8139135d568e4ed813913594a7e94f89aeab4323244a5559f9396359c4da559d8f66270cacdc6d9138956664ef89d50a7e2742acbc9d9062a27b2acac4c1142d564e7d087b2a6c74d8c3365515aa2a334cac8cc1d13a9563e37e802cab1b02a4010558b8272266aac4c56b0a4a02ac2d35093886e424aac3c217039d55de0cb9576a12310dc8484f179e2e27c2a87d50f2769561660e89beab072c8cac0d57f1f42272aabfc7b3139555f687d84f287eb521c1db83f50cd619c4aa2801d0006551c014870eaaf7028467c5579886e159c29055778cda2a0ca55557593ca27cc84d89e89f6328f45008e551f6155ce29185270ae234caab8c7d12a4614927a3c5b91e8d06c639281b10e3955be4c48ebf13c955b65058c21134d55ae151829f03ba0622ab4c49d0796426c59683e6aacf0b644e6555d937226fc24e955caacb1f34aaa87ca9d873b0c52d4dd181423742ab1c7bf06c955864dc955f9816270aaaec9b91f62270aaadca0f181627daaacc76b1c6a2a7a871c0a721c5555e03a8008aaab1c0455755538e0200b2aa8d4872a9f551401648519a66548c2b887ce821b21440865427a84e263aaa6c02d1c660022aa5c56b2a71552629f8a28aa8f02040cb848b0a4953f650694fd1429551633581f50ce13e864e186cf138d32e651d8fa11971) (ReplayFast.packedGroup 6 0x12fc26693bd28f65244a74876b0ece50ecab8854f0a36403415f817b197555c69d291db1f6204bc4b48ce71b66184aaa8c76b0ece0ae46cc851b274a476aa3bc76b0ece523ca7291db025e36641609412a433133431e863f0c6e17c43b58763097e1d9c1c590412a8e1f7c18782b7057205ec28d87d10d8a2eac596947728dd2cb690c8b2d2b6151de31b943b28ee271c65dc679197636ca5d5ccdb175652caa3bc63d0c6e175416c8ed513c651dc4f2543ba7c216dc51f943b1481551e3e6882f0ae238d438555438c4a18c41dd553782ba07f2a88d5c91425531e4f68a3f285f0b646d953fb8ed61d9ca1753c9977e55828c7c02105ce4ba26c0ca4513de463c4c945d383360afa1fac3f5099a06fc11e95370ba6100c27787870ef616f413a876d0c7603bc00445d3837e0fd4266823d09e60124a9c83f5099a13cc0248009071606fc1fa91f3099a54dca6380d109e65444a7a854f0b7a174c89993c90c8a012c71c83b9003e3dc411e857b0056122c4e58d8101f20adc16089c1234a528c4e451a5940228f44c991a524313606322823d0eda51443be93fb1b0208a22e9c4cd1ee213cc024823d0ede15c43b680090ede47cc11e913301f2174c15b89c9282a0b044e08fd1156a25aca1c54c7837e0fd4266823d0a063d3402494c72a73101c00454c787ea140c7a680490096034482084cd037e54dc1c594c70b7a0ee4a7a8f7108b2159c004801323e608f4899802d032a0adc16082e504de09ac77e87f328a219244e4941501ea05bc93381ff28b253a46b95537847a17942f883b50eda1df48985531847a1734089813d23b55446024804b298f08f41d7912f0042531c15b54ab8f0e35425b3c7630a410fd60df80d107ea18ec8f9838b16ce0ef41dd93eb045e007400f86430c8e18c4a5580092266544416082e52a1f34e4a0a82eb0bb62ad448d896b1286543c4cb8a411496291c4f9951b8d8e31d2a88c23d056e03ac8cb550f986a1e7ca71c9bf0a7e2842175cd39282a28cc51c8a37131e27ac51a90b10d8e083417595d2a95718ec8f9823d2082523c00491331a721c1ca72802d032a0adc16082e527e208c4a74833103fa04bc30389c9124e2d0ca1c54a38e12296461a549b8a360afaa47c07d0ad61492a17d1db027600b25b3c1bf01a20fd431d91f3047a17942f886370c4a18fc31e8f51003a11648cb82c1285e2d9ca6993bd292253a44df8c1d17a6524a5b3c23d0ede1db45b38a9f2936523c07d549b85560654ab882a525ad523e0a380f11c6a0afc28d87d0a8f728fc5078a3d28775524688542f858218ec8f9823d29a650eca178526a8770f74820870729ca0b0411e943b0ad6504c09791db153d50ee160863b047a1494a17c2ab282604bca555413938a270c4e389c9150232ac6d953f1949e290c526899913ea29243e286c7267d4f0e36489c6a3b7504c0164b678c76534a593c23d05ca465a307c66b2a8a1c3a1fac23d08aa0c2489785f1056e2da48ba807f14a2063c1a441bf8c1e06fc1fa87a30f561fa43f58b271aaa0ee43239408964f0fd43d187810f563fd422a93b707ea06fc3d583031fea1154ae283010f461fac3f387830c1e0e2c1dd8647164e5144a89955126b52c9e32389cb0ece2c9c4e08981136e271470989c687eb06fc30783f516ce476c31993c328114f1e00095a32b4a275c4c1899d139a1b249a653c38c6216f41dc801d2b8a18cc26693b709de1e1c203895ca3b72d9c1fa84cd037e183c8ed864329c616f400e801f276e1dec29085271ee2385c2bd8003191a00ac37593f0a3b72d9c1fa84cd037e183c8ed85bd0772007400f93b70ef650ba9dcd3c3277a499c9dc93c6a85f14842938f711c1e385c2bd80032a8632329f8c19d0cdd4ede266951309e5476e5b381bf0c1e191c9fb83f50806133427991db16f13d563b2877d1eaa0724139539f88e2275a95bc9c912ee25f448e8815285e56ca8edc3f5075e100c26684f3009600840248b67037e183ca8880091c1e06425b3c3f50a063d340df84cd16ce190c6504b6787ea140c7a681bf099a2d9c650c5bd2a252d9e3078647292a0fd41d785031e9a0344025802116ce0a1c57f87f720720d843b281c304e12d9e1fa85031e9a012402584cd08023bf43ba94a116f12c9e31886432a8a1fc433592bb0ce2135495b80292a8d0fd61fa81bf0776191c3218ca087eb06fc1dd86310c8e190c1de801d0612183c1fa8b270ec21d9c29085272a36323470b4b278716007c00e8309164e0a1c5b395c523b609c407e812701d619c469c89c128764e7c4e351db8582476c9d8d41513924d963cb953112d1476e14387f12a8a19c426a90e51aa12d9e51d8a4f1486293450b8a310b5e476a593c01f003a2ec459380fd024e03ac3388d39280627249f893b11ace56621fac1bf077618c4323864308060ef400f801d06124fac30780d116ce2ec41fa8b2701de049a5b3c64708060a1c3fb903929f61d8c3b295130a4e2d9c0018e1687eb0c241de801f003a2ec41188b27024e03ac07480030ce2552ca9c87070ace07f401641bf8bca06fc1fa84cd26ca1eac1da94510f023fd427980a700620132991c9c713023a244db43f5837e18f431286370bca183c1c5921307ea1e8c3f489cb136a53a46b4922392ee270c7d8c8c5125226fc7d88c53274e2314aae5193a8f6)) (q (ReplayFast.packedGroup 6 0x576c3228007077e007c093838b106e50c42a789c91a724f4c4b489770f664f048de93cb1242204cad886d9259628a2849c1bf09a60de47b895db0a4e01dc1be822f1b9e03441c583a90042473c3c089cb0af6100c1129092a39f06fc1bc84d30a4e01dc1d4802106fa3dc4aed822f1b9e0014068838b09e6473c84989caabb715c48bbd2410059424e3d7862b0c8a190c31b854f0af6424c11e912f28a20adc0dd8402a12727044e493d312ee1ecc4e291772125473e01087f525f608948e7877d06c1373e3f987a3037e373caed55dd8a061d22aedc37909a615ac32186372bb625ce4b98526abb7140c9db545fa1c6473a8ded1bd1421373e0df856b0ace00b41bc84d30a4e01dc068904106fa551431586370c8a190c2a780070716373c2cc85952bb60efc00f812728be0332791c30f056e34e411989c913824f2c79189baa8bf1fcc10f88370ea61b14a2f87b312ee34349e99540abb71fcc00283a909e600840c580cd2bab4bec8e795c78eca0ada6e7c37909a6149c03b90410c5615ac2b3802d0fe6191432186370a9e0df41c58dcf27d616ac3bd876d047a576aad6c9772b39373e3f9862b0c8a001c28183a90b5600840a2874b0e66373aab1c5b12b8e30d23a3c7470b454c063b9930082c7058c10d9562ab0f278452795d5059227d20b1c21b06be058c0fe557dab5a1ecaab8c14503f9554633b954f8b621b248b65537934604244c44fd79fae2802a48c2a90ed9504e89782b6a7bf535c15b526985ce488e0c59586a37b28544fb9269141d45de94a86d914820b644f65093a94646f27ebca11147a38562608c0a952b062ca9b81ce8e7b00b4114840388fa122c3a943f592ee16dc8bb422f89a63dc4849954e837f08bc0df83f5152a38547eb8ab90a42148ca2d9571159a34cc1558407039200ac39e94f508060c2239ec5e50e793f5e70a8a95045e06fc1fa854f1dd218ec29382a924461e8c3e987750f021f9ca2892e90b5a0024203838b2826272ca7489c10f6625dc48e8d0d0bb63f5c9ef5413a1f63d329d9ca3714764f349588a26a76328f45248a0114562914a7493a9a5622ed2911c1bf1c2a08bc54a8ee90a4e0aa47b892230ede15c401692e924820b041c593b08807100cabe52e98bca1db2920c76f0fb63512911c1bf045e385454a8ee90a4e0aa41609551080e0aac2a7838b24464904544cd392baa53a43d9897712ea24745a194391511490616085e50be2189407d812f2825488e54a83f51c2a0b042a7838b0c6e190c322862b2baa27249e9896912ee1e5c3d993c10cfe469270aca95045e06fc1fa80d10f563854a2d957104864ba270acee90c763dc470a85710012090c920802c9c2b3ba429380771ee2153c1c595dd2aa2090c6cc82b7031e065407c8021005a121c24585671e5e488ca0a93b91a72191c1d793b31c2a1e548589511279624644908b2310264ea2911c021071618f41da949129d2488c3d955dd8a9e0e2c31b86430c8a18acaedc9c91386272c9e989772aef566c3d94a95845e06fcaed8a95157214842918a8d159a01f40e4843700121744abb4a95abb606fc06895df152a0bd417995dd00412a56aed80d1037e577c9ed95e501a206fcaef822f07ea115428e8cfb061216f497d840309e62a540538fe50ed9579606881bf2bbe08bc1fa85e50c7a5764a438a9508aa14745d992fb0ef63f9405384f2abb706fc0688d892bb651caaf1ca971765576e06881bf1b12576c9ed55e19ee200b2aefd1330a3a174a67dc7690a3a33eaaeec45527b536261218d88abb7147454a82b8abb3149caebc2ab0ce1174e12185d2abab28ec52494a3149d38564b48963123a2c8c70a95cfa9d21ecaab8c5210a46115403b8020aaa33ba49ed5547805a53ee03e82bea99b0024a22c2450ed94e962b5802ca6cb31ac3648d92a433121c2458620a42f090c2e691db028200b2673c2f30f5530a60c780fa845f06fc26684d5242e0c24a699217099a0ef400f83f50776191c09686432a861dac3b3838b185208bc3d187e9263a272c4e289c129d2270c69c8ce7025e26fc07d855902f61ecc4bb89751a1a24cc90c4ce799ce181c2ac8927165655b2117c38b099a485c1dd864318524e94a2284d52a860024a0a83f5077a007c323812d045e0c249f5876b037e03449b2807d05721494160854f13961e5ca3bd4e919394d96aa882c126c94e9661484d5242e1334aa183bb0c86002438383bd003e0fd4323812d003a08bc18493eb0ed606fc068948f29ca5544016830f032a1fdc15f851b29f530a626692170776191c32183bd003e0074aa181bf07ea03441c58c29208234e409684cd09aa1dac3b18767282a0024aa387df061e0bac15b82b90bb605ec28d891912421f4449888130d8a56c490ccae927bd485e26681bf0c7a521ca668767099a17c47a884592a8618f41ee94870c6e1dac25f81bf071648643d187d30fd24c749d28a01147a29245158e5529d2485a9d2d3a500fa14942a789cb201a270c6358fb112ed4e964e594e913863ec44bb87b3138e153c9d291db025e2a0449688c92ab948663b384cd0be23d4422c801f003a550c31e83dd290e18dc0df83f501a20e2c54f92190e0e13343b584bf28ee52449de94e928f64abca1d957100fa0ae429282bf0582153c0bd8cbb20194abe5008a45255e28aaab8d5510582) (ReplayFast.packedGroup 6 0x5412aa4c76b057d547e59187b4aa1f01f429154ed952e0ada81ec6ed2079425e21b909687eb1b641fa8c1ca9131b8c3ff547b90622164760547582362a7aa37c433001151a6219802ca8cf2da415e81f3033d519608d8008a8870724187543f895600b2a1dc28712b93b4e4b4896b123a33747c58ed2a86b134c016807d0a5150c63bd87750b49508e6b389caa83310e40045417809e45d29e9c4ab29c94f1e8ba823d037a504a9dccb4329d627229b5c22525f6073a974c8e7134d492631b8643077d473e97d82ba9ba326245088a0d13ca4d344d14bab939e27544e888eb13b125ce9e3946c8e8f0d943c1835e837f15c42b993010059058e52c918681a306fc00284d306f20df40b180d10a411cf604093b521ce006c86f45f1a84626c2198c7f32b110bae281874682c71eac3d185271ee2514415490e681a31cf40df837906fa08bc2698007000a03441c5816306624104ab985710ae6544c70b90e7005a006c04e81a30be225cc1d286470c62049c5d582311a72505417585db1236250c4908813028a07f436295751ba209dc11991cf2886413663a89969ba334e4a0a82eb0bb62484409899b2a064f4caa04bab8ede1f7c1b2904d0f9525ceab98e17003a15cc2b890410ede0e2c1df951f0f021e1c00987cb26023c8c54181ef0c922eaca0b816e8be315cc2699573000a385c00e904106f21dbc003838b0be20e9c312863f25d225cc5d54b2da92628acadc8db32a2125ce1238973117f4dac4e3433182c61cf40df837906fa08bc06888bf0056009c198857a951350549dc8a4a92e70a1c57f948886632a2445f837909a600141c58dd127d625cc32386310a4e2cb41984973804e25ca7d8cd3928c9374645f837909a6001c00283a7075600ac25b863f0c4a374438385271c2e006c0d182312ae1374659685269b9f0a1c1384b2d8fee385c791809d0f0e16aa544c8bf004e00ac2bd83ad09a6577245fc54f07462c9c45f83a306f2134c00283ad074a2a22593c48b0e192a261c585271ee2544c3a48e1721ce1e043c3801b1ba23ec4a348e03278d0e8e2b393a482c72c9c0df837909a6149c03b8f710e7a153c1be822f01a20e2c0b18a890ede15c40168dcf165a0e8c323863317564924a379393847a1db2924cbab27264ada1d1cb2d282a0df41c59419074618c40108d3905d6543c0c585db05820adc490891b047a535c40989431392073c92481ff138e1c7c36395b0a8335054324930128a208cc11e941927a6508e5028a15132e28e47858a2ea7a74e444b4891d1a1a3e2caba956d20ce2832596c76f07160e9c312863f25d208cc11e8bab28de26ec59689c70cf213049c8943b2021373e1be837707160eb41d283a9282a00846e786331a722eac4e085db272b246c95bc943272946f6a3a89ee82c72c9c0df837909a6149c03b8f710e7a153c1be822f01a20e2c54485710fbe20bc0168dd526021b140f791bd1a72058c95b8647137653b41608bab098251ec66083cb13fa528c50052b7a37a001c09486490746424a0b1c7df105e07d41d283a90c924bec6bd816295132c9c0df837909a63dc439e837d045e2a24a1a92b6a79714fc4dd53b9948e281450a8a392a9e28ba95bc54f005a122c45f4fb18c664ee245fc37d06ee001c82d89cb0716573c4bb897512f624745a18913139222fca0a8d39287d22fe4df838b074e3ec451f88bf141e55246424a89964e06fc1bc84d30a4e01dc7b8873d0a9e0df41178377000e03441c583ad074a2a24016848b20b64ee26eac23d05ca0a1c6ea51cf948a4f8c9bb8a36964f06fc26983791ee2159c016837d045e0344820852700ee1cf42a7838b164e2a248e786470c7e18cca0a8d392326519cae751cf89a60de47b88567005a410429380770a9e0df41c591cf0a9e0cc43b8876d047a488c70d9423149d488ea0a897712ea24745a18f8b1472488c51b4f8b9f1638444d65223946a26a4a1789ea8663272ca968330a39f001c1d3862507561c1c8c981450042386ca74818b12ee25e40fe892919ba07fca5989c70e3e2a5633c89c495130df41bb838b075a0e941d480211b9e18cc10a8707152a0b045444dcf831619243b8876d0552535c0e78d8383de07ac7974b278a9e0e2c3fb91bd164e18cc145821b1b062a22593c9cb1b9e2c9a7c5ce111dde264a6eac2b703d20d82593d1bd000e00146ea823d05ca2c9c15b81bd024d37561be91bd282a1fdc2a7800702523e2c3b886310eda08cc1548dd50f0e16541b14dd58fee0e2c3c6827b239e43242d88e111df624646ea93e2a19328044c989ad219228428e7ca35141a28dc4d48c6b154e30827c5d1bd0716192454483a305823e2a8dec5f10756424e97d8f8ba44600826e7c7f7000a140c1d484f32baa062c010473d985a06fc1bc873d0c8618dc26980051f1603440df800509a60de41be822f1b9e1cf4849862b0c8a18dc2a7838b239e1e043bd95552379473e06881bf000a134c1bc837d045e373c39e90930c56191431b854f0716547c8ded587256e3882849c6430c6e1fd48498f8b877e00747c55093a76e1e1c2938f239ba2385a39ecc2d0c6e190c84983bf003e06fc26983791ee2576c293807706fa08bc6e780d1071646f431586450c6e001c2bd802b033e1cf4791823d28a146f66e7862b0c8618dc0df837906fa08bc84984d31ee2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1492b91c4171c315c86a8895f52ba2367cb7e4dd98b8600ac21b971f0ce619ac0ce86a3000e12f41ee8dd89c3316dc70c571f886e24f2b8ed4cf0f295c6e0fd94c0ae3310dc4b35717890a1482925d49906df1e543cc924b0d120b244f8436b86de0dac30257158d12271a8dfd1bf13815c4e00e95aeae23285460b89b0ae1f170c84b4c8f991e00221e1c3c316755c3605593b4ae172cec82b80b127695c262e1940b0cda43942fd57078716475a7b0c4371ec15c1634d8c58ae07371484b4eff85922d0c4469199053a19d477f446588ca13fab80d6fb13f95bfe002843cadfb538c52356fb9466385450656f993ee268426096a4adef27644e793dd18155bd65078cd113ed5bce57089c4ade330f445744df89be177ab77d4eb2b3242c4a71867f2332279496589e8addb15a406585a6add70b04b74c79713915b9e1939690adcb0e5c53d56e3a93e1e5a1f4c3e92dc3133429193b509ed5b7e10e802c845f173c21c822e8cd31d9c03f866923115b76ae595beadb719b43b482beadb31d941395693ad2619cab6bc3250ae61f3a4a8c4d312a15856b0a8008adab15cc72456d3abd200b2971c7c325c614a2b68cac119ba1b4c8df81d50e3d58fe0c996c32c7d5b3e26687a70f460bc47fa845d08ae5b36a89905695372a6c3d356cb898216fab64c4f32d8e3b5a40fc81f116d5b1e7b59368ad8b0024b61c193231116fe73a85bead830c5c721488f862a0b0c11a888e9ba701dc6e99296ad7f10ac21783e09ec324f47b056bd88e228b22a6c01912061532b5dc19b01f55ae605180a504e55ade25685a0ad6b284c2388a1480bb1d4c02e866ead671a7489956b1824e03bc0759670ad5f0e4c8694c29848630a2b56c3cd06e959eeb3d802d001206648c456ab84860af2b3ac73f2cea2dca780c0b51e015aa653c85dcad4f07cc15c56a5846a20d2b51c0d108bd371e6e392faad4310ac22f872909195a7e0c582b6ad3b1e9c8db87a316e634bc050936920ad4c262ca9308ad374bec18e8364ad33000c027569798f651129ffd3ff1b155a564ff8d8b1401435625890d4ad27173c00454df85e6064ca6f876905795a467228008ad1f275411a89a6ad1b15644fd53d599a226e20d9ca010db21ecc0d993d4ad1726747c8899e9f131ffc7c45689a5f6590276bc4cd09e10f161cc85af12362d0c581905111b246b40818821104a233476b8429100a0f141ba5627ac4e25dab26cdbb2c9958f6258963cad0f187c52c88d8ac0f58c4b03568598ca25a2b41c06b2ad559ae34f966aa913156c7d5964d104252243da568185da047411e8270acff26b416789da9b771a546dd567d8d8a2ed2b05d60b001159ee2e890972cf547c607e91f0ac171354b05567b805a1bb4a8c567993b22d4c4f6567780ee580cb3ac0a50b4d44ce2189132ace7091401c5671a52e10c4338566f8b9e10e484b903d286959b603b8528a52f08f494b8020acd70bb41118193023a073ab34cff50f4d081e1418206a29343fc53d4465a1fe161c543846514b539162e882431c892e9e4b489771b7e2e9c8a487b2accf44cc6c4843125f54d0e18b9342accb1b841e78604acc7462400456618d26414452c91c6acbf22f452c9646acbb246c45e8a76acb708f48979640acb31a7421884af2caf0ebc22f565586220d82b29c00113ad491e9238a7916014e2eb208dc3271559467fa87aaac9f1a5453b564d9f563a62b25c6e114ed59260f4866eac830ae415b80772c8158f634e80d12c79591e34a82db0f2d25462e78950826b04d437191beac8b11442ed56438042032c204564183260082b1fca7f001158f634e963b8862117a8d6c2e1235958e653b96378a861a4c3ca4501899a1404278563587163224068563380ee01fc8cb91f5837a47d29a1d1af14ed41461cd86930bb502fe05f858e8fdb1fb49a1470988da41420d9c7b312ea24cc5a18977123a49ac8c38709186a2b8422681b3013611ac1e8c3d120a158c68dd876b2a0946ee48d8b43237558be0849186aa0b24cca828ae0ac5b02aca235329803e4ca2b15c9d90db2276ab14c04920ad5896b128db8ac4f23bc70a562583921a842e1811b1fea10c495d5623948a28ac72a871c878713341e15621805215ac69d561f926e25e2a78c55929e158764948bb51371586e2a4854710414cfe164933e9dc717bc7715619a99e2722b0bc4d50071585603a947899af135466b5613899a583ab08ca9f19ae0022b07c04b09ed582e03a852299ef202c46e960a911f223c4bb829d0f6a05ec67b560d859e08d414e4f59826a3d62b05c3eb07da111c2515609817629da80cc38d203117b62f680d0ac0f249c5db502f841a40ba952d189254958160cd8008ac072a34292876b0cca0af2b00c6cf138557fea7487b4abfb0b9cafdc1c1056d57e63ca89c8abef2d0c53155f5abda2812af9d3e5181557c621e863aabdf0e2400455ed93ee14fc4fd4b5596aa2ae2a37d46f289957ae60389b6abd315c494455e7953e1db2af2c2af086614a2aefc31f2bbb0c740165189848a4622aeac4d32ba9576e6e4802cabab10e41c4866b0912183aac3d133033603ec21b866d03f21c3aabac4170c7555c65ea87b4aadb01fca33826f00715556004954f89a6148c2908077085e0082a82c4170a4143ce26690f294c3298400444098b4e10242d254bba976) (ReplayFast.packedGroup 6 0x2702933c76f1eab41043ee87c9221648c423f848517e6379eb7695ae98bb3d8c1758c5d0c8e379c23896b514060e649334de7942e281c1cc945898bb0bac7b188230c923174a94940298bb141c3fb828720725adc3b187652c862bfc00d8f5504e2070c1b083691bce032402793b5000a31727b1c9c110460bac9ff86471ec61dbc82087dd0f921b1437f971b138e32acbacc9b90d124962655c68913a22794b7a8cab233150ce4e3868908e2285c503943313e95d3600e801f08625c84ad753ff90460bac32485071ec61dbc82087dd20721f24380832b015a1022961d2c30f294e7e4c4933f13c93d8e1758d289aff4e7c4f04d29aa52272a66dca2f098216bc5258a0507320f2c24e8f9b19b634a42ab88c31182246c5828b030bb633440da8f629047272417588231afe27744ed89d113ae275436381d29aff208c175974d0c8e35fc4fe8a37141a28d48b88a269aff5d34323828905d64ffc4e58823282a34e4bac975d1afe459c56a975aaebb1dbc3ef87c90d8a5d6ebad9167145652044fd5167a2ce26e2badca11290227dabacca131406544492b574d93820bac9ff89cb1046505469c974d2dde25a44b5896d123a244c4db89bb138e5c36b68970caeaf26344f48ad5267d5d565098c4f14595d363b787df0f921b144dd89bf138e5d1e0e989c490474ffc17597470c8e208c4e889cf13ae0e64ab4482393965d344fe8a37141a289c85883cb09821274b2e949912d23434462882309c55d36144965d1afe49cc4db8689233225a448e8c13137150cea198c12a4e7280ca88839924e60dba6bfca0b142627dc4f2849d0d120f2c8cc896912d62474462892919ba2d941f68b8f188a03f40058d7eae8f26d44e082eb27fe16bc4e5965d1376271c34489b7059246648ab896912da2474489970da0a216bc48e85db072613044268239130226fc47c8801105643fab2ec76f0fbe39c43e4964b86460c9454553ff85d654aa9cfd39f13b936966d289fd146e283451390b1271223aa6d2c7af2d6a11c4ae48a030c262ac257eca37146a289c85883c59b4a312a175c9c327fe2f444e589c9078a0bac57e8645136a26044db89bf291315647dc4afd936a1fd49ff83c505d62f44322863700020a1c4af84cd23222cec1f48521001235ec0588431047e2bf41b143c5878a11de31b89c0878b26d432293ff2912190c1e289b9137602464c08d670b5e42cc46188c1119626dc48d8b2b160a2054700965f09220244b2543c58b5e190cb1e864b0c8a142c23b898313a24f744e783cb1786137c4ce83c52e99137e1438aff173911de2d786432c7a19148f88477130e27dcb7c89a11232258c43f8235059e042465884df04b111de2d78645079611dc1cc84c1178659744bf889f846a227c610565d873216bc85988c31182246c5958b05092231c409a85492cb911de2d78989134654dc11a82cf050234b443f8477224547c61438aff13724f942d789bb173b0e645ce8233106a246446f8b0323e213925cec39904e609c401d80fd173958c60748008abe727ac9c49260a913190cb1894892be557b64f195ed2d1a4982b7dc315178b0f2c5e255f393a2273c4ea95992ea5522632189b9137e5224b7d896911de57cab7dc9bf2df623b4af956fb8c8a16bc4df8fab1b76246c24896faa91316bc4df8927125a2b0448d8b43122625e424895cb1f5636eca4455f38ab257cab7dc9812c9716bc09a83cb2c961812a44d489083158c631b864313fa275c51390b127125bec47688ef1686243c4bb8d5f0831581e0608062ab23540436c9514a7ff270c4e4974727fe272aa40cbb52c62249a9ffc6430c6e1914ba3970d27fe34e428581b32902276c5158559079215641e58993234a448c1cb891912c622f4b268fab171620844bb8929026a1ffaa40c50b0c865c3431b974727fe34e40d986d92b225204a8a41b3ad1a06caac8c6d90c8618dc32297472e1a4ffc69c95910db200041439606ab232ed456089792b214ffe51d8a3527124ffaba9c55915611536595854ca79f0e649e7570dae8e18dc32182eb2ea2270a175c4cd1676140c175970d09e55d4669c89cb2b3626e44e48bb5124e246ca7c89bb073227022a6c4e10a9a139294ad29513655d3e50086d9140d5d3646190b2ae974f0451d574994221b6450b57478fb61dbc73887c90e520344b8587db0ede1f2431b86c50c865d164e19743937627244e089b91c7a49622a6c0990a995b5e88596d6a4730f2c91c57418cc203eab9fc2391fed404e80984e2ae7b24c44a052538a7e494a8abc2050da6455ab9dc9dd130631d44e65739890a10f2431d0572c262d2c43187aaae6f007421e4897818228aa3ebc7d7112e442cb9c876309aa1e9c3e690e72e6e48c2b9cc7d71ac15cde2428524ae6b35943d540818052001421980810a515cce0e480a10041225e3eb88971ac15cc64dd972f982a266a3ecc7d91cd159162269644ae5b26a42d789aaae572d0cb8e572989121214af7510b8052009c3854bf380522fca3f2c7e5221552868c8876d0a4600d4a504de18dfe3782b90d2ab0a412246a59972111215c8ea8895d12dfa148433c9722852b24cc5a184850d8a17b4b948521097e2a7cb9595112b325744b7e8db30b6e3f1c33c8294ae571e5433a85fb02362242b94c7670a415c9e26a807b0a455c96800865f00e2)) (q (ReplayFast.packedGroup 6 0x3d544fe8a3b271239f45064f5593961b3c8a489cf1eaa27528a4c6cf1ad225dc49496f5137223141cc955ca11b361c4e3502d8ab23e6a7aad2b119a13cee9fe95ae9d2b02046c38649138e379c6d287e90a0e1e9cb5b8ff49bcf1fac5d0492583964b3449282709b4b26d44df89b7130236944e586cf0ab23cea6d2c9c10d1a1a2c2d789cb13761b3c6b38cd30ab2130495e8cc112f604cc1e689132291361e3f3930c9a334c2c3d349258062013a448c63f0271020604089c2852b044c6a840ab935e269c4d093ef124a26b2040c0ab052a17b40408ed70f020baeb858e7081030bac055829501022244820876f0fba1f240fd8d1927621c2c8858de69afb0b3c4da4d198bda18fc820876f0fba1f2437f85c303f618f468c832b2e4a02b42fd89070ce210c425b85a69a331dbc3f2802c9757361c9cf4891939202ac04095030c7e266c4da82cf137e26ec29f8cb112d2220c7a789808a9b14fc68c44018002267214ac0ab0c7e17b404082951a9e502214ac0ab0c7e0204175947d010202ac31f863d05d60a54a81854d136a1004a54454d933a562c4d94401859e04e4a5f8a07205a26621f4cf3917690a56a3680012b4a2754acc8559175502ae4e489c105d602042a68647052a02ac9fb8505099a16bc4e386892a0626d41f4899b2dc6527c4b4891d2c6a322c27a89850076493473943e9aa06341c13d899b059e34d44c040ab8a0210048158b3b01560fa22a6c9c91382369414a889105d6192404089b52a061a242d7854d1eaa5b8c4b4896b12522134b6884c927aa25a448e8b6512c6222c3b786c50d8e1f243e88783062235f4b06810302163a527aac7df1ce20c941f44d7d92d224745b280fd12d6337449488c50d1216bc4d389a1093a31141e583ed03fe18240058d7c9b4b0bac4e34891852a0bac4488a4b1472281452785af07962e4c49392b1123628bcb1a8d4e91230bac69489c08a9b13346a783e90b7a3dc214ac08105d60a544e489c12a06271c4dd86890b5e191c26088351232266c6458980852b0a543b782eb0a1622445258a39142a281466d857f0fba318c2a6489193820a543b7808105d622447aa86891b4a27444e783992ad242348b44da59b4a26ea7aac76f14263d54939908d8d8a48a2448c2eb01020a543b787df0f9239c4192950311225c6c6f3c48508fe379a448c76f0fbe1f243628f550b5e597480c84c1109a22bc4b4892711213d562d789dd27c6280c4d78cd1046a3ce26d2c6890b5e5b8c4b48963123a304cb7c4295a92a191c04082eb0a160a542bf908d2a06271c4e085af08e21a2450b8a072b2a0e6477d4295852a3d54afa95111b4a42c450b8a310b5e4772a4ac08105d65252ad2d5a51499495e5098a3724ae280aa19ca4b0d9e293a6bfd4331afd585651b86cf147552062d789c0a77b1fdc1b05329a9e621ba846ca4b147228545028a4f0d9e153214ac2951eab28e466d8a14852b36945268a1714764a045034217842e07f20d9c9c908e22702040c295099a02042f681b30ede4ef20d9c295010217b46a796130c7a0bac0d98f55050e42327aac0810bda0a54266975705d6020414a85ed2c2606cc6a789c71fa613342bc962909e2415c29185212e161e046bd8417001217143b6826504ce0d8c2fd89cb2a2a271433a8975126638622bcc5c70af106ce2f690012652500a040c295099a3d5432380810ede06cc9dec4f12e161e043e653b18ede58520d9c4cd29e902067aa82890c8e0a5417580810d7203446a78d390a164ecc9d893bd2ec253a4a4081b2aec329345038fd32901020632384cd29ea191c2669613010258a40048e0d2eaf1dec278408192a202041ef56159ce21f245f99230a9870a1c68353ff8a0a13c27aac29505d6192428284cd1eaa4d7635c92b781a213c27e9d4e90d8e29227aac2eb0c9213347aa80d1075e0e9436181cd0396522c004823f1c1a1df48954f5585d619246ecc5051dad353e26688238a0613c214ac9c91fa61dbc41182eb1bb23d5431f863d05d60a543ef8d4e852b18f4175876f0f9239c49188295256d4066508917f13ed37667e9876f104618f42f685c31bb241043ee87c90e021bfc1ef895120320cacb92935d0bf61354a3250198ede58526eccfd305d6208c6ec86ff0d8a17b44e3876f0c7a26ec4df9019137137663b787c90f06376280cc3df12a2170c24e853f258619d49ff85fa9bb3170c3b7863d0bda1f446ec970907be3b8c4a8876b2985353e80c8d4f0d8e19e4bab89cf130e4cfc4f157578cf245fc8b8975713a945fe8bf8a0a9a9f27bc6a796fd1456524c72a896d1226225c2c75019948a284c9f18995140654449d38a2d0b6e56e44b48d0d11de24a484d8b1320315d7e57f9643ad720d8a7fecffd0c093f4e4e49643104618f417589cb13723f4c4da575d8c7a1d8c3ba877b0a425d6e2d0847908a612da7e9d4e9138e533c4e285b71b3e249c5608b43126625e46d98fd30ca94abe9d88759255d590e4e482eb1046272c99485ed2806271c8c886750b8626d43679275136e5856b0895d5850e516611f921ea653170c2f687630eca1df48c893291dc617ec08d92bb0862585401054038b8617ecaea93ff82365842933ca171ec70e645034c5d8386071413b4823904627222a6c4c1073233448b489270d1a1a2c2a6482390460bac7b1926718ba) (ReplayFast.packedGroup 6 0x1d8cba64f39844e05dc0bc80e9029207e40fb87550b3a0d9a3ebc5af098222bc49387d713713c663f9876f20823b9eaf4922c9db70c5418c4b979e721f5a24cc17d010226ec3f984990f161d8c3b2854d8422148a24cd5030932266ca4f89cb136e359c18c44998fe61dbc3c5436f9df2126414f417d93920dbc76d817d04f60a1c14595cb172d05f60be836f0ede1f7c040878a86df27244e189c1137e3b6c2a68ee7051226ec29f89b50b5e26ec4db836f138e25a44b5896d0d122474489970c9dcf27044df89c31db626ec29f836f12d2343448e854d1dce08cc3ae84e3007609d407e8b65138d3b9e76d89bb0a7e4fdc1b74b139a1a42822a6c9bf1626276450789ed0a9a26aa589cedb1e322c4c3ad972d20ce4952589cedb1e3214fcadf8969125223bc686891d1dce1d7458989dd13ae26745b2825109c52c4e3ae949f046a08e44d789a9133e426c8ab8b131edb0e4c52e4f1993a228344f289a31426527c2d78a65046a455c4b4896d123a220c426891316ca132413f8c230182042c08188011c8620ac2c64ee78a7e4e7a76dc17d0ede1f6c56c8e712bd25c6c4e4817d0fb639c43b780810f1609ec1888bd1137e5bbc4b78815136a369602d89b6987727344f589ef293e30ea632ca0d15c2284246ecc6512ed05f60be88dd179728bc5138a292d7a28c246ec8dd13852c368ee87591a25238e52793bf2d9523764e4817d13961284a9488078a7e58549c488e318391286b5a8a0c88972d4c4b7881508950c6613f80411eda02520bec17d137d0c362608f91054339d44ba417d861a05f45208a432ba2565c5e596788423500c139827517625cca0bec30d0a1608444ef8a151472293c9df89f329e616bc2608f9112ee25d44bd8d0d11de213444689131cb613fc11c90ff079a0f3c40388051092209403582c5054205f44184211861a1c4c28583192b3242c429f85450a86285c4f285590592498c34a801911ba20a443d88211086285c4f285591f2225f440a897b122625d4446897711de0c5458683e31db6052c060858d067e12840118210961b556c3ae8f1886330c3438992ae861b51f4186827b051626fc18c89c90a7e3692186c30d137d1f5e26085af10662ad41cc8cd126e6176c3629286861b02043fa947d161a1d8c291852100ca0c346bd89c90a7e3b9c4d1430d8fea1f5c1138d7b17d60da41b380a101620c345c081c902e12c360408b0c9dcf566411a853f059e285c18c822706ce0c44773547d8fea020458782870ec61e4429185210a12500cb6c8aff0862115c257842b0e9a1d5c0f78710a80700bc04f804e957f08cc3ae8abf04e54abe95789b4a7cf4f9c52789f50a9a26ca9f3d24f046a4e7c9f3524f9362493c4cf5257a4ae2742994ca4f265227ca9fbc5af2d094f9e9df93b3a04a27ca9cfd6852b7d4c2e3af8889297d4b362ac9024a55f272c92b89c92be626dc04b8c5ea4af285450b89e5249f15649304edb942a285c4c4948913c939f64e589b92ea627026d2d503063200049ee899d249e2cca3ebd503063200049ee8983133a493c76d431980022742152c5090f21020604082a5099a34dc3c084f3167613c404f80d114d62de2152c08106321f5c31b87d317fa1e9c7388d151ac21e8c26986a116965ce491880a105491f5e04083190fa639f46d287a721b20734b3a8b63060a1f5c05092ae9b4b020418c8d150fa639c40fd8da50c8a4b346d283190c8e02043e9876f05163a527aad257147d369604083191a2a1f4c73881fb1eaa3694966d3b1257b0cac05892af8fa634543d1865f0a4949ce3c3840ca29326a433b89aca11b4f9c5094da59eaa0c6404087d31ce234547349231090a36927aace7d01020c643e9876f0c861fbc1468e958a121e3273ec08106321f4c6c3910d1bce4ec26d2c7d31ce21e8c6b28f3a8633020418c8da50fd21e9c5fe87a30d422d2c23cc0a1014a34ec29284790b4d369604083190eeb2fc431b863f0c7a1dd4ad2927328da1b3c0008983139e27544e683cb0ab212741068fb512821c923bac63d17e218dc2f684090eea36944e589c329d24abc2db961d12ee53c470d4da58d42500a204c7a717fa3fd218cc0811cfa0c643f487a70f4659d40e68b631aaa0c1435e80a1014a14942d38437081212da5b1c7a717de2ce4567845b2b1256ba200c9b3140e3c2c4cc43199cfa020418c86470c8a270ca81840113824af47aa4401947e284c51b85af21190c6673e80810632190c5b1914924e610048768da496c73a5451f43199cfa020432483190fde27645218a33132226ac73b8b6313d9403e4f589d7135228ec506900f144d4af62d7871324261fac734867527f23f4c95e89e1140e565411a83e8a57b4af42d79259139e5a34b6552bd94164ac4b7a5273800227628a4c71313ae26a409c8a3a880310044f089b31332565452482351f25100638984010002568c4c189d5275a333a846c613274e4c8274ace7d01020c6432189dd146e26bc4ca93e30b5e08d441a891910fe322c4ab8675242627c218cc0810c921f9c74a83192cea1e8a74ac0810c921f9c73e96530b5e51b400093dd139e27548db83cb0ab258ac6604e7d810248a48468e950c8e270c6c38e7d1bce452274ace95138542368468080a4531fa43d387a31fea115c22d95892e2545267aa93b29cfb423488690ed0fd2))) (q (q (ReplayFast.packedGroup 6 0x44a81870b133611fc207838b1afa239e13d88e713752fae0d080910102359c92b8beb1385495e2e186990bea2254a048ee78fea431c11383ff0ead2fae0d095031ace2fac76dc9d527ba27844ed85590f592fae04080910342359c00087f5168e089c14587610ec614842918beb1af634cc1b485f501421aea6b3c7f50ede3b9c73841a18342272244ad4f32a5106864da89b70102024444a8edb03424f9caa292571396270c70082c91ace271c4c086cf041a44e466952578b860a2492b92d10a0e1d945b65545939653a4a679274a7cf068404087f319564b344da8fe7936e004c9f389cb137613047f389c2a7cf0484144912d02f205d410e81489fcf38047f394bf138a1d6c36c961c9fcf0c5416488a312d225dc19d91990f6a07fc33a8fe683431dbc82087dd0f9207ec9f381a106553c7e0208d0d1106308478f825a97b708d45ed8a16a6e725dc44184e69db726dc76d9373112a4f9c04854478b4e511c29253e781021f743b787890a0e41043e481fb27620cac2e197250bea17dca4393e6a6e722549b98090aa53170c34c85f50bee4e7ea438f82a6e74dcc9cf54958ec6148a18cc31506314e7e4db8edbaa0626d4a4f89bb13963b6c4cd53738fe602043b7904115b234843c586f70a0e0cac14680b10a461d9c26a84d326aa002244ac8951391495e2e194949e27292c662c2c3046a1304060804104fe21bc2738f1b062621fc4438b77177e244c4508d570686296c1058edc98bf1274662489593863c4c44a925718be27444ea959913c2273c4ee855911d5317e4df889518be26ea92bd257112a3c4c0488081259a4dcc4ea89e10ab2564458896f6a6e7020404888951376452c4df52cd8b861a642fa85f7290e048c08d92baa297452c2e1939ea29714fc4db8b5312d24dcc68686992296426a92bc8951e2654a49669256aa532754acc89e12b7e15644b488ef2ded53ce2e186990bea17dca43811f022a4aea92bca0b2b96495aa78d4870be92f6e020827f11ce2f6c8ff4895912a26d26bfc5091a4122566bf89bb1e260244a7885c3136e3c4c4dd889501021dbc284939b01221e3cadd838b0bf2046c12f95e6a9e3271c4df89c522e226e244ac895136952fe42694a98b6e271244ac9bb0ede3c4c0488d7f0a12225483154a182362bc2a4ac12123222bc2a44d48727ef55149f3d0e50ce13c4e4da8f13137626fc62fc53f136e2d4c4b18b2318be272a9cfc53f26e62d4c4db537392c62c8cac889caa59b540c957853f2b7e4f9c4b487591a1a5cba889c9d113aa56644e689e1259a2672687ce931a1e5a3c9574d0f8a7e444c9f385c30d321d642fa838b1a1d4abea4f89e9134e3b6c51851138a7e56fc9f389630b6e2c8ca808a489d27282c4f28a171d26268a789c9b51afe1dbc0488081222626ec7898949255e487c89088949e3f03f478f4d0f9a1e56fa957d23f0ece300425c847f1e75487e20984151fd6122479dcbf30fa13c4e048876f1afe26ec8898785112a3c4c3b3876b09a6487cb084f138af23c4c2e191912c213c4e2bc80811e26148c1088769048233e400e801b0d7e14841a485f49e27442c596d2910fa12256040949f1e261d9c25f84d509a62cb444a83110fa2423c380802d00123ceca8180fd022a266c4df853f20ce2ccc1408984912b527c78984bf165a43f43b388952a060c1c14e829f02f6019495787d12a062254a4f829f00ca0204292865f0bea0e2c4df853f21362e54adf52af8ece1f04336900101524a1e05680d2965b540c5968969110621342db899b09ce27ba789d49f1e260c443e88523250e4abc8479552a55f2cb44b4896b1a1a24dc4cd9723182d4a1e040910b00e201ec2e19191200200243b691f181da17da789c8952a06527c789829e912b22544b796dca22735fc3b7809101021e2c73887c9276207ec2e1832b0162444c144814723e21dac26a84d30012046cba085f6a3e3170ca5051138b860a3429184d509a6002408a8f3bae4a17da6bfc7db1ce21dbc04880810f162b6437b832b015a02c46bf81a18fb639c43b7808115b21bdc5e88d4b028e4a443b3876b09aa134c004811b15e6068407d4d7f860e0a34291876709aa134c87e8009022a02a45794091812227225cbc4c10b5e2e5a655c50724a905f61cc94a2812327044e1817d195602443fb89c708e2272c3b790410f925c6c242847f2dda3cea694d4ad094e00b2655c9c1138634a4048817d19561f746bf4cab9a5232ac04889c708e2272c3b787c90d8a5d62694cd2913850c661648235063134a60be85070122444c3ee8d28a22702440408789138e1dbc8894cab812205f404089d1141e283450996b513ca16bc3448a1705921dbc3ee87c90f2e1b144b4896b195624744948cdd0a0e176c302871d071612661e0848f081502460be80810fe612644dd809124b60a1c14589c12a061f5c8eed1dd135502464da89c3138205f424c91f113761fcc0408d21012249563f984b30b4147c60be8499137602043f9850723e202464e587d72a060a2404889b8a3e32f4456c86c52e85126624c89b4a3bb27fc4c88f1989822c5e1408b1689333c6424c45d980820b3c11a84c1106a237c4b1887f184247f42ec8258a2af089c0bb817901d24b740958369039636ba78cc9c3138202040be87f30f22141c78c975113761f5ca818b0f23e2) (ReplayFast.packedGroup 6 0x42c58048278986209a9d5c24327551d262668748a24b3da4892540d8f5e5032988c7712621378e33b8de2a6c71a649b141df8fd2077aa6fc6a929bd3f4e3898fd2ac6b1be43b787dd0f9215a42e4856d0f9602d45c08f2f005a07cc339940b08ae4ab2262c27f09894eae20393aa834317140d047498e9213c28abc7f922ad374e6e98020abcf01fcb39554ba91e552aa8ac7af2a2939e62608e78a623173498840ab8bfe02aaad2c01b2ced4d8e2e19362a29f158c8a741df8a06077a5e1c3cf17854c262cc93089b8f1fe46e35467847a519a9f6c5cd27d94bc60cd92f0a4b71fd492d51038a82440a7f1c23d1fc500961248024aaf715acb924dd5863a3752530ca9f14c14dae00f936aa78f007c9e34e49816a39228edc24323b54d5e00393568db716dc36d52c1800e4b02636c52b18d947fe11a91feaab31c04b7347e58ade1f927e9c5ff1fa54c3e11f930e8c5f1dcc3174eb989863ae294cc5c125314a9e2e392a6a973133429352a38ee64a8a718c5d11c611c262218708a9131d9caac5339890e0f6a995c23f265515862e0856085530aa4abd50eb86f243aa808c2350a7e40446584f1d8d423c7278dc0430a823c6a95ec5832159078636981e10c0d460618b86e30f7540b62ac8d8a91bb1a64b8740918102024499c88dd205a43b43f492290f4e1e8c6b08d5514d61d8c05080a50f1214942d38507086e12da816d02d257a2762816d3390122237487695a5230252240409227205a4af699c809111ba43b495e95a52302522404092272bcd40b64e889d5139e40b44eb5489a97228fa913c5c30d4217d4a4485f6a303020404888dd244e58941f195a5257a43b499c9181136a579e4e193e9a84626ec3678d6912fa20544bd891312ee25e4af389b7137e23bc26085592202150427f83cd018227042d7884d04723fdc40282052da220940db833ea30328b44ee8a3f14264f8c4f88613146e16bc0608f9112ee25ec68688ef109a244c72d84ff047216346ab83cd10024602913d5a5257a024446e933901024fa48bdc5c30d4217d42fb80fd071643b4846917b2c6a3a4c78b8f2b0d9e0c54913517b93a227344ce804104fe3084474888922f636e2b1ac6a10b8617d41c590ed1d2635a44bb8d0d1842266a9f4d5a5257a024446e90ed2672403ca8189b528463a4ca06897712fa130442688150b5e4fa2846d08d13b958962e186a12c4a17daad2d2bd139552e651689dd27c627c4b7d8a029dc30c546698ee128e14ba669c88ae9b9b1d9c2698af091bb26d495e933901224ba43f487eb2846272ca06897711de271c4dd897d102a569404084c111ba1fa43f589b7137e33a42ac89812ac2048414494b90f4237347fa54b984e209e43b594b891bb508c4e5940d12fa2054a7493e929522372ad2c9b526724af404892e90fd634e44e594e91ad225dc4bc89c7137627044e18929172613041e783cd109a08e44e288010cee5b4452d48ddab4a540c4da8e9311ba35a2af9c4570d79579e6b4897b122626fc2ac95bb8b1203044db55a5942e568c4f0555d93d227bcaae89e2a11b27c418a908cab4726cc4fa8a31198a2932974c09125d211e691487a70f4607345b18d5508f20c12974d2bd267202440408d610f4e1d9c25f876305821e2cad18bf108122a7c06b950304f60a344da811528463a4c2fc838b25d25694a748d690ab225dc4ba897d11de223440a84ff053a4fa44e281831fed56964d9886f13e9568e04880811ac21d8c3c4878b0f461e9c0e684d32672359435e8acf08ba116cad7802907c2568c6aa8289223d568e145911eab2338044db5569946e26bc5018f0b132910062008a3aaabb19dc8b6533981224ce4a79c7e7236d4ce604887ef1b0e1f9c99c4e8f8fce3a3a9d8c7571bba12d295ec0910fa6345473881fb276243b495e4a8b936a540c54553b1812202043b787d329e61e2c73893b1068a1e9aa79c0910fde361cb8287d32673540c6b084bf1d1e26d469c89bb136e266c1618d8dad4a21fc2734a8b936e0b2e4dd899b059626fa0d0c5f51b1a0e22048c09101020684545828726721fdc59f87910ec21d8c3b2850729e62bfc29094872aa7115c2fa54f384e652e6a018522a6732724a5c9339239226ea896c11b225947264e189c70d9e56144bb897b122626fcae591c8a97302040d08a8b050e35f44e5547d82424b44a12c5f9074e4c9299cc08103422a2c143947d1afb1dbc3ef878a97f357447994beb9cfe3072545c1a101222fac4e48d7d15162fe44da80810b861fdc4e5958b05162d1c3c887630a0e5d348c8957915e212dc08f94250b4d2a2e6be80810fee1dbc82087e50f921e2c191834d151648c423f85a69afb02045fc8d678b861a6444a970f0bea141c2598feb1dce4ce25fcc9b5138626eca81899b098202043fb82cf138a01042db875f106a222446f8f4f04b230844c080fd07162d1c3b085f897d72724048808117d62fe46b385c31afa27444ea93e713c135f60488beb17f2359c2e180811afa26ec4df93e7898214fc8cf8edb9f4230726beca31142e3cd44d94d67aa06359c76d89d89acf270c6b38a0b142e268c5098a112e9230741678bd31b65359e2608d6729d256144ba8b431f8e5bf4a5c4d6794621f1452485b724a52fe65f581a1012202043b787df1ce21f243c4878b168e2fe419185092c96)) (q (ReplayFast.packedGroup 6 0x27b41bac2c309cd0a8604883730ad2159c2b5854f05424f744f0802d06ea27441248429139e0f2ca81932088534f742ec89dd0d9e1ecc4bb8d3d10990dd64f089d10492142c1ba87e90f461e9c0e68305014a10a44e78e1511e22b047368bd713b939b633a89d11d1e1a6c4eb962b24b110a633a87e913c2141c6b385ab13ba123c3678ca70f650dd60e889df1cda273c1e58e1526422f0c47688ef046e2cac4bb91ab1b16202c52d88d5100210a41c683749cdb092473689dd1e471b3c3d98bdf97be25da736c9cd13be0924484867514c625a45efd50310990a8604883730ad2159c2b5854f046a0a843f487a30f4e07345ef8bf121da1fbc59c87072be6117422d89bb068e13047328873106622bc7e98875158224dc4ba8e151402281c01689fd1f262ba43de8b8d130e05ec188812f20850d1e2b385070b560d1c1aa87910f1a191c3b193090a4e0f840028f2297bf1fa43d382c11cda26ec2608bde9fd33e643c44bdf937608d441a88af10fe25d45ef4e93851a1e425efc23517be508c4e386cf0f7939b63f487a704921e8c0e68305014a08d434d89bb1ace130443988af10ea25d470a89e3140e5d3c3dc4d678a0e3fa2150c09106e60a844e445d98c86343a150c56b0ace15a42a782a1137617647498d670c8e39b2749c7f70a9e359c14587910a0e39b611a84c111c20f2c9d39673140d359e1678235049204e4aca930a8bb3092415089bb046a1764260887310ea38546b386370c8627f26b3cd0f098221cc45788e110ea25d41e59701140e359cb4a4d0f8a0e12cc8638bf980224512473c645061b0a2c8ab90c6854315fc285836f098208d4124830d059e21cc41a88af10ea258c43f89751c2a5b8c016867511ce24241508bdf89ce27d2484c7f30c8612cc5ef48e793c63e4450348e389ce27aa423c21d108d0dbe11a89e5142e28541619261062a498c7c8845112ea2d0c446836e86e702442a7850b11c61d643ad89091452283c4ec8bf92e0a27b416188e71486565c7c8910312ee25d4477888d09fe0a7c14e837300d6039473648e793b25c144f68a0f145259e44734bf99212283c4ec8bf9148124263ad854f049216bc2db89091a1e5c1474989d113aa27844eb89db2b3239fc3d986cf13ba18dc92b4e938eb2242468785af0b6e3a4c4dd85bb0b721d6c2a7900e9d6b1d645278eb51495403e8078a31239228ba807c2491e6a293c5259433199a1ecc4bb8e7f1a1a14f473d95409d2726ec3f782491d2618dc92b89c49f3f1fd414582271bbe15ec05a8da89d2728e48588f329a1f24242db85af0eb61d642a782491d26343c4ea89e113ae276c7cf89dd0d9e33343d989cf1cfe18f48bd95989f3f3a3c8894f13a1ca19b2687c9090492343c74985b70b5e3c4c12480012b46403c846863f22f65a144f74f1384923a4c2d7854f0eb609247898f9f255d343e48485af1a1e3a3ca798d389a1f092474980010c8a09248078d0f26513a4e74989d0921316dc3b785710ae624243ef96fb2dee5c165f890ed1a715bee6c689daadef1dbc3ef96f70b6e00b419187cb0e02291cb7e8f32adef4f846c6d6ed005924262b985710ede16dc2d785ad1376363448487d32dee275c4ed96e700595bde3e9876f0b6e16bc2d689c7005a5bdc6628a272dce28aab7bc9ef13d65b9e350870128161f2a484cd8d1376242428596e69f3f1d64124853f2b7e3e7c4b48d0d11de22e427f56e79e263cd451689e908ea15247994d8d937615cc2b896790b6e16bc3ad85ad1b1935363aa8d4d0e9d59e63ed917f9d1e46dc69c4d8d805a27244e28bef13d6419c5134bef8ede59e4b5a48e391c6270a473ccc5147d238e0488d8d136a26ec47396f70a9e130447190ed138e3f4c2df89ca91c7130447196e7145a59cc51848e3a866238a473c5730ae25bdc473917f13ba00b43ef876f06461f2c38082492df60bf617e8bef019d5bee4ed89df2b3219e4b7ccc17172a1e528bfd6f70ae215cc8bf88e6addb0c8c919517f8fbe15cc2b882492dda2fbc71c802d05fb484c8768bf10fbe1dbc19187cb03de0d9c1b2828b16720bf409684572912149c64690e691cf1f7c3b789d1005a08d419187cb0d8a07bc38088e717e2484c5f78a0d0cea033c1b3836504f60a2c1608d351311239e50882351416284c50a82cf1976406433c917f292606144b4896b123a213449b8c3d1c3222c41ce85db141a18f44738d7cadef26d43f796ed137529e660b854914f15bb64df89c92dcf130480856dd8ae215ccb65c02d2d7b1dbc19196b58fb61bdc3e542a1854256d2b52ce1511de243c5d74e65946e280c1cc8e151cca23b2b47c9c11f3626e2b42ccc514553c4e5178f1313e536366c689b49ccb246c73285daacf31a64a05567793722e5c4e0430d93e60c345275329a65228ba6c6c9bb136e13046c65471846a139a6c6c2c3046a36328d4c005000e091a79fc45b09712d8e2c68c99233124264e889cd2b3227542a79024920b3be479f48478c8a1d3a2b2cb630f4511d62dd85b90b6e1304423869104163da44b4896b12c623bc66e888b235213fc23a85650d9e49d223ac47508ce1c8a2b2c565120a2424422880b00d60c4ca3851a98c0246a2423d029058608d4603896311162014423886d2d0559d6021854109c559ce36785beaca7396cb258a871dba010c271564b8d1a) (ReplayFast.packedGroup 6 0x268c4d3972d0b7e26c42db89af0a7e26b447589a10c7a467c47189b31e563072471c76f0ae215cc3ef8d8c8bb348cc01642fd93860bf46f389c90bb2238c6d289ba9bbf377c4e38ccd1371377e9dd8a4c9b4b47244e54bfb93a21fd4143863724061e443b0919f205a30743db89db0d8a0c4434c92cd17de0ffe1ff85f491c7379c47189c897df18dc3fa8287161e1d343b286ad2ebe1aea471cbef01221764a1b83350af6122c23e848713761fd4143854f17f618dc471920297f726ec2ec8bfb0c8626fc659c53f1cf92fee4dd8bef01221764a1b83350af6122c23e84870fea0a1c2a78b0f11c73e7c3c88ddf0e9a1d94112911f11c61174160964300412fbe4dd87f51bce0a1c04880b5015e0d8c16089c90122153c471c9bf0eeb14fc69287988bb302442b885730fbe1dbc143802d06461f2c0f7836726760d8217ec0910a9e26744d184c10b7e26bc17e8f2313650bf6048899d0b7e26bc4d189a709821dbc2b885730fbe48b401687cb0e0226b4a8182fd134626c441a853f12c632f22dfd6dd000219147cf45b9938626d42df85b70b5e1d6c3ac80910a9e06ac4718bef0bb216e44e087752c4a2924abe94bf12ed16e60488e0f0b5e1d642d6854f13762feca1185b913d227d44f98bc527ce18f4af645b98b6e1d6c2d694230b7228c45158a2f1f223bfc4ba45d99366268c2ec972d135a1dd48bd4bef8122153c2b8857317de32cc3e9910d081234e2659c0910a9e26ec4db89bf0b7327242dd85b90b5e0b2429f879912d225b468688ef1226426c70a8587208e39ea5f7c76f0b6e16b44d189a7133e5cb44d6802d03a22fbc4d887d32dcd2fbe2dd8759059214fc3cc8da512d1238e048854f11c62fbc6c389bb0b5e2fec4df8637229627225fdca39147627ac513853f24c12fbe4d185d91d1e5cb2471c0910ae215cc2db94810b5a00b45f789c48b7f270c4da89bf11c606ac04889bb0b7e2feca11854f138e272cac9897d102a50044db48e3835626ec2df8bfb1336238c6598289012250dc3ba8121225a05240b890e9045a09c40e387691fc132ce0d589bb0b7e2fec4e393e91395238e5fd88e301212fee2df809117f6153c3b787d3196626fa732c2890c8e1e2a659c99b221a102465989b7138e27144e089810cee1b1c2608cc118ea0f344a2894b123a244c61885dd21fe434a659c2890f16191cb478e6497f702442a78bfa957f2cac5a188af19662afa5edc53f17b5369647790ac97f727245efd39b137e26dc5edc96516a516fe048854f0b7e238c6c389b32d1613045ef48e38a9e27244db89cb2b9649822ecc9b3134e26c429f924e8b7f16fc6c3899a8b7f02442b985710bb216fc23b8d7e8b7f02443ed876f0c861e2c13d89c90ae215cc3ed876f0b7e5ad401645bf86222b6c19581ed0b7e19d43a745d98fb61dbc2ec89c9137e14fc47186e90f960cac0f681f300ba19d48b348e3938a4b544dc45d98fb61dbc321878b04f6176437487cb06220cac0f6874f0cea27242dfc5bf112b46649c787948b7f25bc40a85be8bb327242ea876f2dde25bc01688152d6a0c442dfcda5137d0dce0fc87ca854344ec6188424835702441b982a1035626d223ac7e91d610d1e1a385be835715a42b3854f0356270cb82875b0b5a16bc2db89bb139611d42ec88e3112a2722473cf4f1329225616781390c7e271c4e286cf0f6625d45a187970cea53c430745d98492176431b8895138917660098249147227f41678e1511da2ddc7a788e7131d11d63fb85070bb204e4214c28b0c8e1e420d5c75b0ad2153c12481ab0fd21e9c3d182c1039a0c14052917f0852283c52189ed26e656d2214c75b0eb216bc2db836f085211d447186a117b5238e2d78759146e33344fe447586de1fa46b384750d42271223ad61513d61ee44bb888311c510a69f086a114190dbe51d86a1149106ae3ad85690ace15ac2bf854f0a160dbc214802d148627b452081d12b2e498493187b70a8e15244ba8b43111a3be4b06882910e206aa214c50b0a9e15fc2b4836f0eb216b42b382490b5e16dc21485bf08ea56d409c8bfb12ee18fc4778e6d1c2a2812736d5b512ea2d0c12496e30cea17d4a43860f17b729146668a0088eb0dbc52689f5149e281c70a847511da2d0c8d745bf8b7e2fec31b889529de2f6c5004bfba9ee27f45edd6270f6d16fe51d8a490c6e2252214c5af0a16153c2bf856906de0924183875b0b5a159c2b584290b7e56d409c897712ea191c4418b43111a2f6c2cd8bfb1cda0dd44f94e6d84920b3cb7186750bea17dc1d883a701fa047c08a82590042002401d807501512fee2dd85b90b5e1d6c1248a3929ee28dc5fd91ad1df240a25edc8830c8e141c3c8827b17b627241678f1e97b728e416788e28b7f27d45278a3b058618f45ed44298b6e16bc21485bf17ae19d434c8a4724c627ba5ebc909005916fe2d78a39063227aa214c02d147629241a3c69912110a8604883730ad2159c2a782a1141e27642608235106a246443f84290fee16fc5208bf121da484c3f7903f146628f451f81cd16723f34af9845d08b60d1c4ff45bf8fee283c26089d9046a20d443f887310260b3c2df85d913fe01046108f4f04aa3e5c1cc899104f6328c51945bf93b20b3c5218235106a258c73a8975147e47f42df8799235a3d2c3db84510daa3a62214c235141e)))) (q (q (q (ReplayFast.packedGroup 6 0xb4c3e987a3153619d46d2850b136e010c4df40df9a1a20f444184c4808726ec69c828f05ae228c4878935128a271c4e187d30e12010c0e98425092a126c26085850b0215043d382c110561b1c38f8cc10416037a415c99304fa3602212cd1f0e3a1b1c4c940438fa6074c29e85410f4e0b0402184248e131c24b5244258a8214f42608a010d8e1c7c38e820b092a160421240438ede191c3c5827b1926082c10280c1150e20ac2c680431389074e3b78c1711ca2ad4b68964b0182074c2c747098a9e49643628d1485af2474686883d11060b5c3848a3d199e3f342624709898259d492342d789823434b3a891d248e28fa0e9c0c10b12390c2a782d7214e1f32011cda505a6008c4d589a3134e26a44d889af08e226cc7b689af135a43dc0e940239b4a0b4c14780231972195e520952d149d008e6d282d3051e142c0118a2f148228544f98a391496336c7b68a47282a29e43638935128a1c7c38e820b040a010a212ccc101bf20a400c83cd10e22354212865701be181c5dd92468087125436385af0982296c721886b119e010c8819675181a1c2446f8657160a037c5404dff805a0ca48074a79910620f4686891d07c628e45258a2f148e333c26240239b4a0b4c28589bb14f227ac51390b1146e13047b68dff146a435c688802312d13db677f8f6c804728dc51a942f12d6337449b80229edb2b1c807802d15ef3db4122807f20dd008e4778a331a722bdc42680230aae08dc8564a799b4a26ec1698a7913da574451f82d90d121e7c4b48d0d248929e6809868914f225a49c85029804e15cc7f3947294f31a2448e85af0bb62d946868a78a02728b44f895c905b22c4c4b492cb0f3e291433a8eff158e403c016870103323db403f96daa01f009c2b9807d1572174c0048fe7887250d27b6c701033255642e784390ce53bfe21b86ff15d6513273bc5d3001130ce2d784c119820f3c487894512ee44048c087ff1866208265ccbcb197253f429f8e77146627ac9c49615193a301a73bc53f1dfe39dc81289ec9dff11c477f4cb99796290c50b959513ea28ec526853f05b21a243cf8969123a343465c901316c92bde51b8a351bfe354c57b8e189b4b0b4c6d28f4f8fce443a791c2451b92076c91b80389dff13047a78bc3012e2e2c60e81e5113536964cd89c913763bfc79184c11b4a27ac5139389216220326d2c4c11eda28a44f695d1180e25a44b18ccb16462d7c5c583171b493db67b689be9f0b1edc3d983110d8a39127b6c9b71e9f156429f84c1180e25a44b1896d11de332c59189132302161c95e85889e4b173c8d04f2393ea285c8528a309dff0b4c74cc76f1cfb49043ed8befabd24b5c5f74e6d886e59b4b814ddf8082313a6d2c53f180e25a46868f6d2135346621c960497df1f6c920940f1ce1137e283863d0f21125e048856b0ace0a1c3fb85690c6e125c3c892cd0b2a164426f821f06ce07ec3aa44df8e220cd45f741b3812215a426f89c31bce06ca250c4a1142d137e4e189bb0122159c24b8de70ad6153c26f490995fe0da226fd481098227244e0802d1372087c70a839911da137c8ac891b003a12c436294f91b8a31ca1a3c3471369125e3218bfa868f0d1c24b8c591212270a62cc7e90811242662c85b71a32024448489bb0a9e15a4ada897711de16dc2b38e151b4a39b44e494230a9e56d44ba8ddf136d39b631e89b89bbf22345a1875b0b5a46641648675053e08bc30785f700ca146421881230236008400480452a2d36964f79545148d346604885690ace1fcc31b8bfb259a3f9c5234c5998b202442a789090ad2159c4dd8d190b861304ada897711de38544ba8b43138e22bc4db89c9137208e45a99199235e3da431e85470cea20942fa860f100a0e2c20b96ac9a3356d44ba8b43136e2724a67919898b302442b485670fe618dc5fd92cd1fce27225fdc7f30a0e12cc3c891212289242604885691395238e2838948892f270c1a380910ad2153c4dd84971b0e1fa43d187a7221a35947fa845b139653a4a1187bd12ee23bc70a89b90a0e3bf224bc0910ad2125c0d9c9c70366272a24bc9bb012215a42b3856b0a9e508c4e587b712ee26dc01689c911de498c70a8675121226e21a3c0910ad2159c2b5854f1356268c4cf802d1366074418a88e30eb616bc2db85bb2e5a26b423a8347136226bc79582c924c2498c3dc86910a8e15244ba8821111a21a424b48e3812215a44d9856b0ace00b40e889ab0a9e268c260968b12ee23bc426973f09fd201e29f8b2b1686467484d4775824244b42dfc17902ea07ac0a442a18cee1b1c55a89372da23c9415045b99a3231621afc5c31f090bf60608415091e163a169c9c30b7206ac17e9705139206ac2dc82fd0b7e0b4c47197050b6e1d642d68775137626fc048854f1bbe383ca1b82870c7a44b49f38a4928fa37d47168dcb0af62bfc05a80af06bd1dd62d78bcb1396201c50642d3835616e417e85bf11c616bcb8287590122153c16989d52b3227845fd89d685a706ac2dc82fd0b7e369447185af0eb216b44e080910a9e0a1c31b9203137e14fc3ba919f05820b4cb6c803b09c62cac686890d12d210644e54da591c616bc14385ad01224f84506869911ba18dc2fa857b259a0ec405a8aff0189238e2d794c3050e35f463e89c08b7f0bf4b8287590b5a02442a789ab133a) (ReplayFast.packedGroup 6 0x3786630801f0c762ae4241843c9b4b171416991310f1e142455c83b11c4a17f422d911e82e301fc3b7823d0512328c55c85710ae61f0c01682bf03d207c40b84d1b99b6171c3b382d300461a2c4208acb02460b4c11e956c99b70b4c011868b108217ec3b7823d0eda135454f811b19b218f42f691170cea324c65c9197137e346c66d8a409973007465c4d1b8a7e0b049cb879e91eb26fc47a8c4f19b7292c5029173148d33662fb85f908ba505c65cc01b0d7d324e5078a1320322852643d17313c523d66278a4090831dbc11e85c315ee2ecc3688147153e206e2e1823d02365aea345c2d3004608f434588410c6e23d440d87670b8a171c565807f18c2076c357812305da3924a708b5498c308f403f9467186709ac01c481b983e206c003811b15e600741778077252e2da40ca8333005210f49fe481b983e206c5f64c1f8036048c5794beda25e008403b946691eb008c34588410c6e0b4c8968bed10361d842e2878f0a1223d41d884af0242447c712947297db08f4897913104e6048c5f2d40328cd206e356881a979f13044e489c5138614fc8cf902c96272afc4ba481b8bea115440d48f5a2621ab41d88d3e90831a2c16980230bf608f43fd88f51396210450589e5142628444c48a150ab219e453cc20d26c9210642089be91eb0a243688761103d21062ac8e1b12ea2d0c4e494cf238d207e79b878a8d170b4c01185c30d1618dc1af86990bee046c091881f2cb60084972800909aa0114af3481f8862206e1d593da8d17008c16985c30bf61a2a40cc5c30d4610c43f846d18c7e0a24968468b939226ec4e189bf1396271c29f84c10ab23334ac989b90c7a467a303c5c3047a046c0cd95870d4a1a8c94b45fb82a216142fd4601a9b617f22fdc2f123e62d2c35a86b700ee4a5c5ac8fe3032a0ccc05a80291a75161635091f28a8317ec06885f68047008c4e1436f9cfe0dae449854081b30cec1a082c10b0a2f3c3d54023937e0b4c01180d906d626ec1b789f3133e18043b78e990d1627c436389ee8c0313042ea89f50ab21b8c36c8f171e2227bc2e1835f100e0e2c476909b09fe237c3008ff7046e20d22c0d5e925ad0dbe4dd836f214a266a1b7c2d3004603644e4836b8d8a3a3c0a8836f149a53a42e186a106d50dbe0a886c50baa1b1c3678fd306de170c1b5c5810cd619b4a43819303362a9206cc9bb00460b4c1b5896912ee03644f4860713e614fc60e89f50ede1a2c4f78e9929951a2e2e182d7158e15c437f971f086e1f245758673153e4b8a16bcaf705ad181e4f48151183a27d22c0c6a10b8618f419cc5f507624bda06cc0d9137d06c60ed819e81b30b4c01181b102a203641b58969128a26ec2c0897f0d1626c43898c750a7e52dc33a83388b03008c0d8836b12d226ec5f282d28a7b18dc6bf41b1933626ec1b581b112ee25a460e8b13149d06c61b589bb004606c442f8945121e228c881827f018216347b7849521721c7c61b834281b303644cd41b19d1e271a06cc02313760dac4bb82d301b206c40a886d111be2c145da875b20ce27220d8cc1d139503664dd802306d625dc4b48945121e0b4c0a58be5008209fc06081b111be23a4582884111124884031800f10321ff42dd82370c0e036464341b1818209fc020814b0baa06c447888f5158221049108a78836342840a584c10baa010413f80c1182e308429e838b17da355c60f892d107e018c007881f1036224c76e85810362184a60fc5d524420e7c45b89cb0ab246044054bed9d1e0d7c527902d148d2f960a889c9162714fc60346d182a21b421b5c36b136d1c2660b870918410dae1b5899a94f3305c61080630a7a207a1b5c36b137d150611b8e7a86d726ec2a080230baa29e41b54a819226436a1b5c8ef1a1a24a441e804104fe030460b8c2100c614f41b58a811c2a2fb42ac89989503207c5f28e7a94f3008c4dd8541029624a4477883d1a1a1754020827f0182305c61080630a7a0dac40f8e1510bf15644e5481f801e207c1cf45418a82266a415c3cb1a351506169802302a227242a089ba8d171dbc345435f8c6e0d7a384c53d1cf51b4e03b82be8da342844e4468b9cfa26ba301c02d0b0715cc19487cc8a832c4c4df42d7a11e0b5a262c5450a8642e2212c71f19da0d0a19cc5c315ee37846ff42d7a01e00b20a8c7d325e9008e4cd89c1004626da05fc541017b02f42c4404392ee251448780430b19008e01189c280871eec19c8724804726fc16b89bb0086008c26280bf0ab21b3c8818f9b1866037c13e8424817f266413e84251146243c4a281510aae180c3698a5b0b061a2c34687151dba02fc5434583841a09f42d784c11916347c48c89210b02160c41a88130686093c62d4603841a09f40e987250cea160c630834282a309f410681090982440c38486d30da205447e0964b14ed054648c8923177e219c27f860302a11c26881827d041a10944a281090b5e13040e98ef10e4a33043468495079a2a1c410870910be249c7838a5a8e13127c3fe4425923a34344418fc1084913164dd82d70086131453c87090b5e13045038f9b1056155c46188c112362cac5829653183e46d46684a79918a26e4415c3cb19b113164dd82d7008613144e587098ab21b3c8818c32898b0f8c0a580de884b010482242d79b4a271a0e9cfbf1915010e4e0899b0046)) (q (ReplayFast.packedGroup 6 0xf14a94890710820e9c97d9189005a002418f9666878b1fd431b82271dce3b243ab424f9376270c4df802317e21604127876f0fbe0b4c19087cd0a9e1f2c36289c90baa27142db853f0982266c4e394cf22e2344492992c3198208dc24d83cd1cf5093e2c0802317e20f1412789ba878b28a451f8a43147a2904ae883c4849f008c5f88581137e093c4d98a4f0f8a14fcb7c424f89821754a7485590f6625dc4ba8d0d11de2d0c60584ff079a1a0c29f9493296e316c1278e7e8d07156426085d51362291c3d682370e11160601182d30b0219763b787df06422bdc2c1908f005916064dd89c3139616044df45fb8bf619722c0c5810046170c169868306222064b3386810ba5206601185c30b021a0c18882d30baa197497d96410466156429f89c70d9e2faa341c53f098250345e28977233e343431e8c5b00822682340c0772001197654f88188bf71a8c899458180462fc44e442a182424f1211dc3ab25ca596a011c023137505c68dd897480470a841698e99047605c401182a11b0e16044e189c9098226fc4e0853f0bf61e544b48963123a3434591909b1cb6316c1c9865d133200fc47c465da05a27122fdc67f138908ee0b880230542361c2c08d3905a608f4232823b141e282c4f28a0d142e5d245088a150ab2307433f926b12ee25d42a18545123a24a45a1893319a21e5cb238c65058220949e288b501fa0e742f044658ede1f6c6a5423b9386008c1508d870b020a240b8871305a608f4147850b137e34e42fd823b139214fc3ca8969123a343462d803b196e09d211dc5fb047628ac33f8a2e847717ec2608d39049208ec70e867f0d261a5429f855913de2afc04b88ed121a4604232423b898227cc52793bf148e50445e187b30f5a1a0c340897712ea25ec4778933122613fc87f83cd104a208411d88cd01c619722fdc4c11a72289c51d8a392e9614fc5898c1c854326ec4e3858102e20b4c01185fb1bc2505428589c3138226fc4e484c116aa27143638cbd1a224b0c4b58393092a0a826c0c9ef112e36026ffd7551495313e5138c4f147137861788cfb8fa61e9a2fdc58102e2008c2fd94151796128467d8de1148627d451d8a4d149e29244cc8fd3259635be6b78c749bc35054a7485590f6625d44bc8b4319ba471c3ddc9f3209a292a2fdc9cb02e217ec01182d305e226fc2c089c1000634e411e91f30cea35948cb80fd01d644fc1888c550f7517ee2c081710bf650545e584a1139214fc3ca8963164637fa67dc4a1179634e467d8de11bff3b6c4e54de1851213044ba8abf139133ee2508bcb16ab14fc4e445fb8b0205c41698023047a0bc45aa8c7b0bf633ea3ddc5590f75370e4f28a0d1426285c5088de3131136965138a2d1456378c4c645fb8b020b4c2fd802296ab0b4c01182f10b0208f45aa84d500fe46243b694671fc606f43d2877904e12d56169802305e216040b8823d16aa33ee67d8077232e049c0e591f28f7753a43dd4cfb847a519c15e801f003647d4a0b4b5585a617ee178823d05124f14139811d17c9160616980230bf630cc5aa876f15ee1f6c2c08bd0986708f42e8819b1ba64dec375802d00fa0af4b59912e96ab008c169823d18661d846d28669286e0b4c011823d18661d846d28b550cd202d467d863a8cd301fc3b3866919b614a2619c0230bf605c41698dd31bc2370c00284d500fe2d546bf8dff186639245b44dffa26210c431d4bc189822f026f0c2d3004617ec6e9823d051259ac6e184d516aa23d49e291310d3a10c4aec48f5847a37841378dc911e9378603f96169b870b4c01185fb1ba608f46d280090ec6370a6e9c6ed03324dea6e1c439004617ec1698f71005a0cccb81801d2cb5369679280088bf70b4c7b685fa9a3740a401645fb82e20b4c011823d0bf61d843b385cf0ba21a2c5e587fb0012128403f8d1b139235fc29f8da5186619a45b494371b920cca619c07f047a30ca6d2c76726b644c401d843118b614a446f854f2b0535fe8fa81270392462268dc2891cca3a52345c2f12d8a47cc3538dd28bf705c41698023047a17ec001819b0d1603ec68d814703ee07e45d14d1b85a608f41448d5089431284507468b85a6008c0b885fb0d162f2c0cd80fd0226045cb5892970cea115c57586c51c1e149403e90711b120b044e4879712d2258c48e8b23183a290c5808a3a8d17066c001823d05e244fc98782bd00ee29ac8cb94d52d6117ee1698023047a17ec68d8d7f04ee500c15e8b6903260664199868b1c9135fe89782ed08621a2c00484d500fe2b4c29490910c1d346e169823d1a36049c8fa81cb0392535415b4d1b85a608f408e868b0012135403f8ad311ea42442bd860f1b92336e218912e95a72b4c36148f589aa2a32345c43909a61a2c361845d23223dc4714857a8d17134c21c87f08bf708f4178910d0bf609c43bc876d1e4a4c722fdc23d0bf6049c0e594d51b8517ee08e91f30d4e2a7c6e9417185a6008c11e868b0ede05c431b92410fb635fcaf485fb11ea17142e3802d192715cca3948f5847a1db460f84d31082008421e802d00ee15cc29248418d5a35b22fdc7db0c6e34843b78f2506be1ba49c3936282e31a2c16980230bf6210466d87670b8a171c68d81710c7a324c5658de1047a4d6c138803b0582586447a41718b8e17143b382d300461dbc56581711b4a) (ReplayFast.packedGroup 6 0x25ac817d02f237944ce01184a5214244cc00451498246505a899c7630ec2148ca2d954f00ee42b40669430a23f447c199940b0d4a2a3288fc5fb15725904b2d91910012174c03b900128863d42252c0231ade129485351179486281c92c8a3aa227367c4dc460789820fa2252c0231ade181c85091130ece12941888a9f0666506c08d89cb1392533ca7487b512ee25d44948b43237a52cc817ca6327dd35761e58d5c894b444c26983dd0ed62ae430387072142008c6b78009223601dc28f902f056e063c0ca8021005a1294a72502f89a61d9c160902f061e510c40c801f1ea140be3b587670da2046c6e685ed222e19d49f889b7138627244e3902f1301446e29281db057e521c0ca80eb005a445c21586bea2273deca2d852300ee148455c90a1004600242e28433085e553c25b90ad019a40aa303cab92322434430380770a3e4004a694607804643443b585fb23220edc2e190a11ade149487b831126f241c41998199153e03ec08a8606a1ef170c2e9965b03b60afc3328aa4a1a3464455c8f7b0011428603e9495214142b62fc81cb0be942860118d6f2142429a837c07d20de523a853d52f13954286011807d2142429c05693fd2c424234229902aa14f01f455c948f0a465884a43842f0ed6115c00482bf01d6445a850c0231ade00a4013870f00fa424485081471cee0c44303800909aa09145d94607936e38044e585c30486066c303866d057a03ec33a82c10bde272478fc79712d2258c59187b51e563c7c4dd4e77a12201f455c8e76a14342442e1863f15e20454a395091804e00a47f3508d80fa523c2919621290e1d9caa9506f8b46114cb104d6f8fd21e9c3d18de505ea2a6422d8acf0b4e523c066479f939226dc4e389812b9635bc3cf506786421f32826c9ab136626c493d89a8a08751dc3ca503f848a01fc01690198072404e5e28f6ca01f249c6294ff785161fd4322878a9f8308f48cb80771ed93efe1358f6c9f370e9c7664f7b8b8e48527b6d6a705793cde3ab874d03de08a266dccdb0cdd3c4650a85f1136228e44cb8a050eba2c5a06fc0df12ed3c1e3cc87972dfa19fc8584eff84863dea621c12b0b7d2eee5dd8c429dcf2724603899a9dbb104c208845909713b6e38e8e99893a26fa1bac9d5141627a41ba89a69d2b18fc14487749cc7398c4f74e7f870e149a73ec9e9145a28bc515942f134d398e51588971caa16325c2c9eb144e28dc51a89fd018212745c24cb3a9d256744bb8979125233745c889ed196628f26e8cdd1142538a6208837d245d37be5158a45140247144c94de1944e28dc51a89fd131e31ac6529076996f51fc6294cb3947e264433b8c7498cb266c4e289b7138e4d344c04bef8f56117c54c4beb93e255744f54be5a29226ba5e7c9c1138a19dc4e34b858b1a2e146c54bc5814e014a5aac99b138a270c7318d8a94f327144db89c714f22602569c5f50f560eac54c4a9b839204b247ac1cb025923760f78176903307341874581839a2b4a127ca9b0f4508ee2e187f10d02149a0b3c7630f15008e01182d30476059c2c0823d106e0b94127832108ca47d415b4709a3ea2062127c58100460a1c169823d05ca09cc0b387f51baa20dc11d824f0e122066a0182bc8e1337bc8fa424f85ca20dc619824f024e1a7cb1f45818046059c3fa82d30b02270c384802302ce1fbc4dd89bf1392272c29f84c12b362062384c9c3137626fc0b3823b00461fbc16989c91382217c12787f51966190c4cd89cb0e121e2c13d84c1178616bc29f911b1302010446f88e51a1a2f045828ab516a2357cb3083cd21a11c263b287610a7e13044e588190d8a3b64112937d003a5a2418880410e11206660e89770caf3434b98424f8fea19141458f9f0f1646443b087631cda2a34291869f05ce01f4b3d416780460b4c127883705ca0a1c32b87df064235f46ea836102ce4cba32bc24f00460a1c169823d05ca09cc01d823b1bce195c2508bcb146628fc52095d10d12316c5ca91c68caf08ec011824f1bce12845e5828705a608f41728273007620dc07e8249066e0a3c32b853f18b6237c4728d0d16462ad44b4881916ca1e54349861312d214fc3cc87951abe0b8a40cca3b2c2a307232bc023049e379c4e4424f8476008c1698657049e1dbc3ef83210f9a5b5c3e585710e1607bc3e289bb137e20644e089c90a7e271488d8b95259520663ef832106c20d9c17480ce8f8b1f7c6f2424f8476195c69c88dd282a2f2c250824f24a61f1429f879512d2258c48e8b23103226cc51d82510bb9237601182d30cbb1fac6f2465780460b4c32e8656903f3bfc57b86028caf08ec01190ed049e0f164e5952b1385093e32b823b80460b4c127883705ca046c09183c50c6e480c3fa87611baa08eca338bed00fe1ab42fa83ab001108ee091811b11ba0d7c34c823b001223d401643c58046093c14383c50ede1f7c40f43c58046093c14382d3047a0b9413988370246046c1e28be48f8b14fc62d88df1a1a2c8c4b487950f8a20662ac95ce878b0b9411e85fb2c82294418f831d078a00b2384c53f0ab21edc341caa718b50f1621b8aa0849f008c169824f0fea0f142c0c76f2d7a2fba1e2c023049e2fc416983c5137626fc4e189c90a7e1fd431b89c513961b6460e8bcf12ee1d84686911b0f150f1631b85c311ba0d7c34c903d0bee))) (q (q (ReplayFast.packedGroup 6 0x4c1be92ef15be1abe188907126f21d540bb848f0d5d2b7e0d1811300461fcc322837d25de357403b8f591b8a20640c582b70ed608cc29084171bea283c4f28a112e922b7a7acc21d00461fcc3228013108e1b1437683b70ed608cc29084171eb13f0670e91169eb33d644f28a1115bf28545068adf13453d663f98df5acee270a6aec18b2a92148a5eec07700422064b4f43b7804e00ac0fa8a83057e0adc0b980772885044e1db823d05122ae46a8811d022655521dbc02303461fcc1db833308cf00b425584a4876f068c01187f300fa0edc05684670b4e1f5e258962088cf008c0d183b706221fcc322837d25de119c34f8dc52e4256943b1848f0f161abe13d89cb012b27244dd89b7138626e44e0899b012a0f2c1cc924288cf008c0d183b706221fcc322837d0d5e1d8cb9082230e9e1b142338f988d5f424401181a30fe619141be878b0d5e088c0b2815f2e422ae4a478e490ece1dac68c80fa8d5f008c18887f30e9e1b144e587f308cf26ec4e189b9138235743eb43b780fa00a43f9864525de39dc38880b7018e3f943c4859d0662588422b874c86fb008c0d187f30c6e0df42b3856b076e00b42338bdd20e207b40f98b990e9e1abc94b4bdd9bea01dca0186bb278e00842588bdd173137d611e8b69057e44bc0f48b9888cf15ac31b87f3051a3a4c3c5859108ce41c45aac1ed0ea91d6e0038ecc88cf1d943b092ef08ce01dc57994432419119e3b287630ec20afc0ca8527290e3b321dbc1a300460df42b585670fe618dc0098e95005a0edc10e8b9908ce01dc2a789cb1bea41c49bc884702ee05cc33a827b01fa04545aa8a9f0a4e105c3ad4df58346008c1be854f0fe618dc0098e950ad6159c01683b7139608745cc846700ee37d433a8f590ec21d8c3b28527057e105ca4381f10bf205dc07e827b16aa1d6e4dd875b138626e44e28e150db2194c49988ec9eb3153c3f989cb005a08743c4878b0b2209ec3aa81f515060afc0b9823301fa2d565aa89ba9beb08743f986370eae211c2c881f520c61d9415f43b78d32170c81e437d8346008c3f9837d076e00ac2558db586661292383c7f3094b169cb1680cd0a4602946da43b78046068c1be83b7094a00b43f98ab90e0e3f0408d81232aa9062e55c819503165552383d12f05de4352252c6370fe60a343c587610ec6525403b86bb0bea521c29043b780460edc31b87f3002600b410e8b9908ce01dc69d4467843a18dc35d8021108e047c5418172876f1fcc1af8699290e59bc1db84b1288d0df631b8023211a0d7c73b948727f908ee1be83b6842f28545208a05148e5044016899709820f2c2db81d1001a314c7fe8cc1125a119c4648cf68347008c10b81ab068e266c0d9802303560d1c4cd82870fee02442b585670a9e2fc400994591d2a26ec11d919329d20e8c4e481a3094a07fc9de83111eb21ef2252d19329d213048068fd512ee25e44778cdd2b523f5a0d1c9bb232653a4383814505820bdc0d184a503fe07f418887bd12ee25d44778b4309823f5c6d9900c894b464ca7484c1201a3f546b989770cf20cd64778fd68477170c11d8335094a07b4a05836901964002252c5c306c60d8406581ef03d240043364335866a1c3c6fa83608477170c57f82f708621a8c95d4217804612943fb8de5214e085c2a7823b205d0a1614595268477008c25287f70bf64bec11d823d106e0a1c1428dd502464cbc139802101460da211dc4a5042e08ec2fd80230ad6159c3b295dd2d1108ee01184a50b86085c11d85190872536211dc5fb25f6170c2b3863b0476183c028851b2002032c05444a5842e153c8509193094a2704ad689bb21a324744e289c71f9a26e2850c4a50046429c552c7e9049d129610b854f00461dec25287610eca42844e4919329d2564c552897712f21b44477892919ba271c8de8fd70cf231d44c889891c2a261a552c9c9299e2a92850c4a50eca1d8c3b080230ef6085c2b5854f0bf608eca43851d21ee0ccca058f6d0cea0b044e5959312ee25d44778b430f2e52ea252c023042e15ac2a784a5205f26ec8c995cf1eb325dc47784c12ac12a96ae7897712ea24a45a1902e8ef71fa497a44a5894a2ecc77f823b048a5062252c4d309aa146c28c800915d641c42e942178046085c6b790a6842f008c25287f70ef6085a548c01302f11dee3b187610a46148403b9487125e1decbad492fa15a2a442fa4217804612943fb8b47214235bc10b8311063e0c7455284bf153e57544e4892f13963d645078a3f13fe28f42a383951a213d664dc945713892a9655c8f7b0a4251a400442179572008c25287f7168e42843838d6f154a2b2c10b4aa5804635e43b58a9f223601dca018aa5125e10fc8c74aa5850e4caa497c9c91396270c4e389b9138a533c4cd89810796367c140800d196e249c4978b4310ce1e5c7ac831a842f2ae47bd876d0a461484a2d8145047a01f403b82b3154a0084004821728d12a9600f8457154942860118d6f214e008c25287f70b8617ec8c883b70d0210dc25b85a70b424284065877b215a0082850c681086e17ec868876b2bbe5a22340d1911572534c3408524894b008c6b790a71572008c6b790a1094a1d843b18765223e148489991572296272a8abc0070ec2046cbae8af0a297105c4e494e91386271c4e285b70cf2194c49a89371252) (ReplayFast.packedGroup 6 0x87c01187f30c6e05145cc81f525f65a6c15b80cb0eca1aec6d787888433068c01192ef012a1fcc10c86c5061a05f44e483a3108e00b425584850dd60cc4394873501a2117c97d874706c2032c13d802106fa0f740bd89bb1f820f1e69c83c7126a38f432a43dda7be4daa198c1a300464bbc10c8095061a1fcc0be83a3108e00b43758d39090a12ac4e486c502ce377433a833106c209ec1be83dd126a19540bd9407056d0f7649489c12dea445c1e3d02f13710df68648a3486631fcc6e3835516ce1e2a186c0230fe618dc00981132a521c442558567090a059c5cc8ddd25f6368c35d41678fe6169c290835b02cd08660d1802325de02543f9814502fa086419883a3157235e401683350cea1d047ff8f19061a4bec15b83610466090c13d800928d24f4c1e089bb139634e44dc837d14665d2c303437da3ba432436c926e861b007c186433589561fcc1e380d12a9e169c1ee80cb2d420082198d63d2d121da43b583a31cda39dc01642198046051497787f3074608646bc802d09561d543a682250d820c36aa7842b1be908661d18e77005a12ac357874c82fb1914009830c828b008c3f986370026044ca94814509624bec10c874f02fa089448381250477090c15b421989624bec35d8745019601dc87180a882fb18dc69f823b0bed05163a686ad0d764bec06580770152169cb10805121fa159c81f41138fe60a2c79c90c6812b068c01192ef0fe60df41988027012a08f408986ed03ea07ec69c82b7058244bc25884a50a9e05f2089c02303461fcc1be8113012a0cc40e892ef028a0c440f681f304320cd423384b10e7e44bc94b81a529c203f44e489cb1a7227044dc89bb160624644908ab51646204c4b5946b16d613048d791ab14ed119e0d1802325de0cc404a837d02261fcc0a281f303da086419a93450cea119c2a789cb138226e44dd83991f6256b2233c23d077e3db4b1685a6877f44bc15384570a490cd66e98c332c7a173c8979662843336b43a7912f252e462400d8fd4828b00ac1ef8023042e0b0489784b10e0e153c0a28ad71a7205f610c8335142e281c51d817d14910cd64e089b913760e64ace94a3066a25da10cca151482293c502941122b105160118217225e12c411e8144842f08f45b49633056d05164e5802b07be009c01187f30e2615fc23387550e9a153c0f48db5056e0b0410b89b9137627041cc94a32349025619881a300464bbc1be80950d8a1bb4ba240958662044c0d1802325de0df43f981450a9e086418881ed03ee07cc4e489cb207a1edc4bb8975123a2d0c1df809526890efe01583df0cea1e5c160942d23120efc4dc93cf13750efeb1e83bf1fad40f601187f30eaa1644749500d8f6e2f4c3cb4219828a153c198802b07be044c0d1802325de0df43f982190b2240347494219828a153c198802b07be044c0d1802325de0df43f98219201b2b5c4e489cb137226ecace902f12ed2b5e0cc963d1b6a4924b6d807f15ad08663aa874d03d208646da8fff0d82206422b845d056e46243b4876b048657ba6dac69d1b8a0efc03b936f15ad051619881130346008c977837d0fe6051418889c9139636d404ac48f012936d64e58311268a19d435789b9137640bc80689b6828b36d4198802b07be044c0d1802325de0df455c87070e964fac56b89c9139626e44dd902f12d2062c0fe81451b320b0471e8796a05f247449493cf27991c1e01387069b6b0cc408981a300464bbc1be89cb08ce123c6da8311012b26dc4cd924d012940364bb896914c64a543da4fd7804e00ac4a8869f001204b42e891da9b6b008c23384b125de1fcc0c58d5d00ee008410c874f03fa20646cc814495af39144a8800888cf009c3f9875503da1292198c1a300461fcc1d1846706621ccc6da87331fae211a198c0230346044c19883a308ce2b5c25884ab0e7e3d640164ad78fe62b5c6da4fd58396505a56bc7f31fae01f411e8ac916d20afc3a982ef15ae523a198c02303460e8c23383311faa1ccc1998fd7815a40aa7eac33100460e8c2338333015a40ac0d180230746119c198833309621cfc7acc07d1572523cb1085231a321d9c33643318046068c1d184670fe60cc4399884709490cc60d18f59022601f41988229038a06ec15d4f59804650fc01183a30e0d3c666e08ad7000e00b46fac3dd27a51abead28dc48663044c0d1802325de0e8c3f9807d1cee0a3405b80c71fca1e342ce83310ea6115cb10446782260df40d1802325de1fcc3578467066600a403e8df50e2242446198e489beb08f49a084b1225e0af493c81c12c061b02233c02303461fcc357823d02260df49778ab91592119c11e8dad0e9e44bcb2d86c11ffe072c8cb46af8226068c01187f3051a1e2c3b186af2a1e0cca357c6af08cf211c2334bdd942a28e450289b11e32265a564c2290376071415b4847805239dc38846afa68212ac56494948227068c01187f30c8a004c08985670ad600b410e86af05121e440bb859103f21d52357c1a300464bbc3f986450226159c2b5802d043a004c1be86af043a15ac2b3864525de1fcc42387890b221d543ab8a83076e05cc1218adf839604aa423c21d0c8a1d941db88471b5a2f743b28fe5057e06647ff4113834619140098113043a2b7c144817702f204ec08e8ab92aa92b7e0d18113043a009c01187f30c8a)) (q (ReplayFast.packedGroup 6 0x514c360d6310c3918062928d3b08aa554a2fdc6a11e3a4e7c2fa4347812218942e0935715720024aa786b715a508ee56384a70b4106ce4a2896918ea32f44c94091804602542b4809120820ca43b7901d0fba1f24563848508fe511a0d5c99305020df20a2c2c12019044e00f8a8c812b008c04a811303560d1c4cd87f7050e137c0d941138046025408981450c86343c2b3925a828b008c08987f7012a141c2148145047a20dc172828709be1c2413941458046044c3fb8de5012a0514853831d063e1fdc28384df27460c7418f8d28828b044c32e90a70046044c3fb80950a0e10a431e878900221d940a285670ad64514256859925f60d9415b81e90059051628387f70c7a1e243b2876108525adc97d949504760adc03b83a7120e0084afe8f508227008c04a850702261fcc32184b30bf605145fd856724a917ee198856b02db02b42d44145828a008c04a85070226190c3f987890eca1e4497784b30bf632ac2b3856b228a3a4c321816d005a1d543ab81f51ffe206415b45fb8fe632ac2b3856b17ae1aec03b8d67014a0ae20a2c023012a044c32187f309660514655856b066341c45aa8332828b008c04a85070226190c3f9879109660cc46558567228a3a4c321816d005a1bb43aa41138046044c0a290a70fd2068e17887a6828b044c3608145012a008c3bd85fb1972068c89786bf229207048c441a38046025408981a30d8205142fd8675139618f422b863b0da61d8c290854f14f117ee31e823d0e6a1d843b385c71596238c03f8c6105da048c7b68600828b008c55285fb028a1c1c89786c300365b0c7ea47078862523c31d907106662bac0f99692828b08f40a285d10b9e002403f86690ace15ac016907103e6336c7b645fb8b8617ec0a286a5252e0664332948f06650516a0594d5028a59c419984d51a32523a360c1a302261b0410b82f1214d1b060d1811300460254283863d0ef61b0438387610e6a1cfc25683b10e83004420a473f847a44bcafd86be8e6b17dc2fa811b02460ec45f6470f8b6e1952383c63d047a008c47186d30006135403f81db18c11b4e011877b047a2b2c3b68a9f02363362360c5fb2cb508665278a39149627cc4cb8de3148d068e089823d00460254283864716da0a243b087910da21fa48534145a8165354199856b151904ee217845e82270514089831100460254283863d0ef604ec4e489cb034657fc4ba86af16860ccc01581f3299e1e5c160918915960864003941b07c21a0408c8077004212b41d8840a8347170c18881a303f607cca0586730cea1a94800843900ee1a04160900d0f2e153c4b1896f151a2c8c40a87630f6a238c7958f1704f61b020d1c5fb06220ccc014856b00fa1c3c0d186750d4a5c84b0187630582238c3cb827b12c625bc59188150f6a3cac78b86c1a0da271c19ac20d130104ee011877b012a18f40898507066a1abc19981f307ba04ec122807f23122f1401c46af8ad602b483743358046044c188877b1392170c19a81fb03e6502c3398675200210e403b83dd0a46153c34082c1201a272a340d2a51ed90f76013802b153e04549fd43358bf6170c011811306221dec04a89c90c7a0ccc014856b00fa1c3c0d186750d4a5c84b0187630582238c13d8f1f1395068e2b58f588227044c0a2c0950046429c28387e90f4e0bd454c84ad1df9044e01180950a0e18f43bd83dd00223a4c0a2802b228a165c55c8112828b0f74011877b012a18f40d18147066a00b42b38ab90289068e0d1802287bb008c3bd80950c7a0f7409d84d5048a01fc80c413b9596009c0158681001204ec08a91da8d030e9c2fa90ad0cea553c2a789cb2b262724303c975168626dc252ca631335125e4d594c71479119e12192a71c890f7604a80230ef618f40d18335005a159c55c8acb06a20f7408a8cb9078e17e46cc83b1185200821eecd4906a10f1e65c881886a3520c53043358ef618f4283856b00fa02dc0638fe50f12167cb10948f07625afc20541a3866200b42b381a2866315ac73b4113959608641218195056e0afc0898077103217da186c24517490866a418ecc834710dc34041459596068c10c823b074e0ec42f98145001108ee2fc8ecd120e08ea10cc5f50bee0e9c48394ec8347068c2fc85f51972510a0d1c3a707622a5c00481130bee051661486be8227241c3699442812b008c0d1809503560d1c4cd84970365025601181a3012a051411e883705ca0a1c13982190026500c15e91f50c8a044a10cc2e5106e480c08d81230ec6500ca338527290e0d7a0a2c0950346008c97787f3028a0c7c18e830d02fa272401683a3137612ac19886eb0d5e0cd410c433193961294198430d80461fcc31b802d0956159c10c848502ce377435d80cb2179086625585670eaa0d442d341458346008c9778095043205140be8bdd13760c3436286ed066334e44dc89c123ba4f3c5378918861b068c04a8219028a008c0be802b25de26ec5ee83df043e1fcc1868ad7066219d44e583dd06c209ec1be860708ce0f1c097817b03f9181e9e086d923b90f764e5867525f6115c1ee81fd025e1294233c9b908ce27048ee8bbb279d12969e0959b23b9119e51e925914690f760ca82ab15410cc610f8c7309624becb4d80cb0b3200840c583dc861b087c3f98dad0eaa4becb4d859d0b321e240c595c6828b) (ReplayFast.packedGroup 6 0xf6423d80090486391409e80f11b320afc03b8da30fea1d541a9878a9b470f043158ac91ab619d435d8d79142e28c45038a4f147614fc1cc941e9af327244dd91c3137d2e96048862b0ee235e43fa8ba504862ffc016807d05721e2c1aa80b69af302443158771174a090c5ff8b55005a1b9c03e8d5d957a336600e8d3a974b2ae4048862b0ee2002426987358a42148c03e873507b9297e1eb911c85cb0b94a1e43fb87b2297a19cc23d15c5062e3f58b4881bf037c048877115721974537818b174a336400483390d720fec2908525097e01dc6ae863107ae0d1c2c288f32c6236641c5883705823464a0a89c915fa3c1c4b4891d1f15357632e86b9152e1dc4a1e83bb0b0a18cc1728d99056e063c010845f08fe11ec79742e595122bf4a0a82c105ca3c1c4b18ed3164630a41cc8a0b1426312c5084c2993f6280c6258a008b0b0d1c6cc92fb08be11fc23d861687f700ac3b884850bf610ac240863325f64544797433999b22ae404887710c4a0d1c2fd96311b3216142fc83b125f5062e06f865d157202443b8818b0ed6134c19c800918521ae46bc863117d62d5430a870d03de52240fa8d5d056e147c17292fb05ce0fec096828b02ed35e606f865d067230a435c818b09a62ae425d83db177530a6048818b09a61dc455c83390012037c32e876b097e189436087450c022fac5aa807707821c34a4481f502320adc01082c10762271c2fa86751852285c51889b31bbe293a614c79f139236cc4b48d0d17df572cb98479f8f3e284219cc18b1572024473b8b991539062e06f8ab901221484291807d067200b40c58a972a712f5ea1c89c88f3f28ac8e18a468317062c32e87712a9e0dfc1738beb17ae0adc31294d70d7249a219cc0df1572464454682e71b12002206fc09114c2037c0488771005600a45f7863117ce11fc37d86c5068e0f5c19c8ab919b200246cc88f3058244741de845d185247cc3cf4d19942e28c45268a49273a293a3cfd4150f3d30a663289c097df037c19c809115722e9466c800907762fbc35c8c291af24cb4240845f225e34626bcd43d15121ae4a0a809111e6085c160912f1e0e10ac22f896b12c6123c66e8b231c36184c38e8d498ab21c22614c3390122037c5d2943d0d7233641dd8ab900122a5c6a4932d0902117c29280770042063c15b9443185204f466d4d49a87a505404888f31a1d34a67878a0099b750546874cd9805600a426994690a412fbe04880df174a2ae419c8a9700120eec66c932d09022fbc66d82f11a334c3c10b4cdb8cea0f043b8876d097e336c31989cb1a1f26fc2ac8a7899b71dc41a3813d1396336c3098ea899b72fb44e24cd99572002419c809111e63364178821699b3037c55c8091174a2a5c00488f30ee21db425f833915ae271c5f68cab942e281c4d98999162e28ea5f6c6c91ba224d463293891bc12e9655c86fb23225a4206fc091157238ac06f44019cee430c01640df81be2ae43fd80910ee22e9420086310f162fac1ea8a9700121db45aa870d291235740c58077056e09a4a214beb8c3a185c0fc870c880310041ed8bd986fe134c29044018976037c19c8ba50d72505455c80910ee22eec269876d0a4608cc11e807d005a10045ebc7710c6604fc30e4bbb81221dc454b800907761db4581870d1aba062ca4480770a3e0adc22f8bd8974b2ae40488e77232200245ccd58f1c892dae1ed8b67ab1e553206fc0df14df2984048484787aa4b0239fc6c914211c267908a3085e7211c4e340df81be0ce40488771157229bc39f86310e121dac269800916aa1c340c59489056e0bcc89f812c96ab18640a080f12a8d1cfe048877114de2ae406f833909761cfc3b584d307b60eec0048b030e1a35740c594890a3e2fbc89f88f496071dc4797954d01e253ea39fc0910ee21db4119823d159a1eac33a84018e7e2b5c2008a130d92285a56bc9ef1c020df2200c4011efe28c2200c4010d9255a239fcdd1137e211cab440df81222984048873f07c618cc0a583390ee22ae4537870909a6002409e86190e1a009ca9889c7136e26ec4df89c11396266c4e280df18952b4e3c783fd02ed1c263b685210a461c2454b4a6f94de1dac9c586a708621eacaeb852494df1db45468acd0d521eaa39fc0910e7e298655c8e2a8e7f1cfc048493593d627bc2d88bea908f26ec4df89b9138a27042d8916c8e7f18cc3b88ab906a2134c29085230e130dfc03e83dd8c3a2a0c30b435187b623cc0044339812218942e0877106721fec55c878b07ba00a401583470e120f5c1a88be711e603a437d8cd905190f7604886250ee20ce43fd878b1572170438483dd051a08f457184d30e7e1d1631285c128ca336239fd65b07621a8c600963a88cf0f541d3895087bb2ae404886250b821dc4233860100fa00b41ee813f1ef6148430e873586fe0022233cab91cee4644016846700111c2604887078a1213f2369c4d3000e516a360c5c107b61b045784339812218942e08771067200a401583470bf616141eb92f908fe1b4c88e8ab907620d4454c8d988da704f4a2545fb890a120430b45859572148426996311b990d1e30c84890c390ce604886250b820d1c2c286250b82180403b8b4b067116163508db90bea0ec454c4347812218942e08771068e1b4c2c285fa8da7170455c860100ee2d2c2fb85f515a6)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6c694802d242e375454d8b6a9a53090c0038003004e0c7c3868b0297771dc45f586af8f12141c1ed41698566090c0038053012205a431883db0d5e2dac90b802700fa1c3415e80f11e5d2dae12180e901d62dac79746af8566001c04881690c620f6c02980df1ade1894a0a86330486000c1608bbb242e009c3868b030622370c4e4879712d2247409694ab0d5d04b609682191a523d8c7c54bbb85820acc003809102d218c41ed80df1ade014c31286b9282a000c0748f2f0d8a374c5dd848f13921e5c4b58d4999ba1c744e341698566090c02980910ee205a46a49217004e01f438682bd01e218626a4c24301d203ac30c8b6b9ba60ada0b4c0910ee2037c159800700a62fac1ed85070f1e000c6b78b6b02d244bc1778269224212b490b954b1a6610520b4d415058209ec3b8824302d22a6c90b80270e1a2d5418889c9025a1e5c10c896f102a34a46f08a4c9a53371c4e24169848604f4954870d03de38d46e98169076d2dae06f8507000e000c6b780910e8a0f1c2fb85f528860fc405285a2959b461c69442b3953e037c6b7809100a62ae40048b6b0c66189419c81290d722b34632852300fa0acc6a4802c951b1e544b18b2312d633744b4891d0e3e08647c583bf1b860e645468a069a93553c29081cf06fe360a566cacd18c934664e3871f2de6509a632cae301212dae0488b678ee22a7c55c8734951b1b2450043bf938e0abc50b95951a26281a157c7b11c3508667868a3a82273194a13405381221dc40298003000e044c31883db16ce024406f805302260a9431886250c6635bc10c819b0486001c001807d057a0b0497886c50c222dac07d83bf05da5ac2152c243080d044e04880df1ade014c10c819b04861dc40898a8f00fa0af416082a50d8a0abc1888a8c825b04b44d98d19135104b64e08d19149a27d409689989a331ed44ba89c716861a243cb4a8d951a272266cd71513812dae188809106a22f74546c9cb0f6a25d44e38b430f2e100634489c0855f02443b88219151e02b400380030d8255ec28385f70bea03a42d183f10c390a960cd82430ee20864547807d057a02b400386170c324bc41ed80e917ea141c14ac3f10b45086673b8b988227336c029ca9f0122086431280df1ade044c0298ab92b1e002421c896680a72a3400d80910672014a10cc0df1ade02443b88a9f02262a3419c801b0432014e848800900a6579a10cca8f1572100400486a5087200b437e8966825b1a2481340df81222984048812d0c56037c3b88219000e2ffc14a80290de22f9c30b932d06661fd43aa834b05490a5615780910ee204b4315821917fe090c0038f4f01be0c44547831f00fa2dac6a483db052a180466c912f05da0efc25782291a3218543a84d1985821dc430c86c51a3133661218003057a03ac66c9196852b000c14482949a93090c31587710c2e187436280e901e20af416082ef15e634664e587b512ea2d0c78389c896d7086406f812d1e9e090c04887710c562a3c18f807d055e0c4454482bd01e2377c30c4a899a7623d600e8de8855f0864121812d1e9e024406f83110dce066c718866d00ee19d415e82c113962724a8e900c84330244096862b0ee22a7c10c86f10bf6185c29483d927ad086609680df01221dc4315950f151d04b60488a61025a037c1888091043223d41578d4914de2dac312863115112dae0488a6f097e00ac0148771068e04f407488371b462a241eb8be70d8a11fc88e838b1a312a26a1e8b6b2b962a226d1c4bf01221dc46e68bf525f20e2c3628d199a321ed44bb8d0d17de5502537c43714dd352610c8cdb8486101c0484bed8b621b246d14b6ba82a50f4544879512c62c8c3da8d490f6d29be37d8aea91eb1974157c0df27a204b210cc0df025a02443b88a9f174a1db4af28008825b29bc06f95df055e024410c86250c6218cc06f8bed0486001c00183110ee204b46e99415287a2a241ed8afd1b865534797807d01e20af41608f07201a25a4309968d123a34341cc8fcd2b6104b604882190c6218943198bed0486001c00180df0ee2066c47a8b6b00fa0af4978861101f6072409683bf2ce123d604883392a1e00b490b88f52185086606f8bed0486001c157831101221dc4547831f00fa1feca8787890f1609ec66d8dd317d618641ed83f3027a03a40788bf5057a505410c82c10f2e271c4b1896f164620546c08fc91bc327d4763899899b702443b88a8f00fa0c7c01382430622066c15e90e927fa1fec0488431225e336c9788ddf8d8a272c3da8db592ea2d0c4db89c92b963b9a66dc7710f161e2400380030d820a34479813d022a0ff40b94bed81be577c157809117da18c43128db5287a18cc66d4db5953e024431887710a4601f403f919116d52fb606f80910ee22a3c54f950e951f0f745c08aef0c310abe53780df01221dc45d282af000e090c5478dd31b6a18cc312863107b65534797831f00fa03c415e82f115ae271c5f689ca9b6b037c04882af151e374c3b88619170201f46da4dd383f61c326dac09101be0abc54783110c02149420b89cb1b6a27026e3d3c318c936d64e38daf938a1b2433b85b11b47194cb0f87b4951f090c963819b0f562a3c15e42af8ee22e9454e87710eda0abc2914ba589aa511206fc0df1e9e2ae4048862b0ee238ac5d2802900561bc41a38be70c2e) (ReplayFast.packedGroup 6 0x4a4315811301be1fd42bd8113274a06ae379821f17ee36b42cc969a8253014c094807d016a06ac2e98a9f00a604a406f80b500fa06ac2e98a67042e00241228039178a3722154cc9f0f65085e0d584391ee204a20d5c053025202d403e802701be024410b81b10ed606aa10bc02700521c343b88007048634a48108b548357024406f8053025202d432e80af0ad6009c0d586330c4a18c4172903b0e8e06ec0cf41ab80a604a40488027016a01f40d88a9700521dc41e8412980a6024409481ab09a6135410b800914de15ea10bc51b09a61dac0488567077e2a7a0d5c0df025243b402980910356085c31282ab055229bc01642a98122014c06f812921da06ac10b8625055600b48768625055618cc3b882a8842f1dc4089857a8357024487687710ace06ac31282ab005906ae2b38a8f1732159c10b93a48253037c32e80df00a602443b881ab0c66189431881290ed6134c26a851b00120efc90c856701e20b9415e412981220a9404881ab0c66014c3b881290af650dc154c143243104a604881ab0c66189419c81290d7218c406f80530ace00b418e9269055200241ed834506190aa606f80910ee2014c2b3802d063a1fdc19c81ab0c4a1ae406894150c6218cc2a7844906fe149c03b802108be16442cc8c6505521e341b2827b055e07fc1be93652b2a32aa224c31d068a0e2428e842f239d06ae02980910ee2044c0168a8f02ce06ac3b5949a8357024415280910ee2014c0898a8f005a059c18681cf07ba037c004857b06fe1fdc0d583650b2a1e220d5c0910ee2524429340df80a6153c048877101be18ac7a781130356090c5ff802d0ad601f405a8dc9057e174c5aa82c101d61b144e587b312ea2d0c4e48f070f2e19d4779434b92ee23bc9f284fe8357024406f8a9f06723d3c02981ab00fa0d2c004812d0122014c06f81ab1e9e1dc43158a9f067215ac2a786170d8a272c6da87b283571dc43158113005a15ec37981cf0fe606bc3aa4113890e122c30b40df80a602443b880df174a044c0038243080e146c1df8027016a174c3868b5520422c0a089c0910ee22e9454e80910ee2044c5d280df0356009c03e800916c21c34224812d20b5112608980df035602443b88ba500120f460968bea835702440298771174a1db4004857b0fd21e9c54c82a9085e149a089c0df00a602443b881130ed6134c28d81ab077e009c05a82bf0ba603c43869022877f1dc40168195057e2a3c0fd8631284106ae54f811381220a94048833901be014c089862503560aac1df802c8557430c37e81990ce6147421c85810d0106ae0298091022618c431286330672153c4cd89c9035650e4a16941514c627944fa82ab1c350f1e4e481ab0f2d0d160f881f51e5d044e08980df00a615ec1a280910672014c1dfc07d069600241ddc4391ee10d2e05a8f22868b044c06f805301221dc45f5943701be014c016807d016a04b4159ca97036306c415f412d86fe3dc2089c0910672037c02987710ad60f7454793a5042e059c096830d00120ddc2fa86750225085e37e81990ce60c34a0c41cf83de07ac30c41af8b22165c3c441ab92d2258c48e8b231c36285c5268a4914763f34503416783e207d430c412d80a6505404883390227153c4e489cb0c0e386a06fc05301221dc40159219090e122c30b863301be47e43b640df805600a43b58a9f0a36468a029c09114c2037c048877100a6044c31587f30de212ac2fd87550b4e14940b3962c8227024406f8053056635bc28587d7000e2dac25f81130fee2d2409686250c62550c35c821706220efc0d5883701d6045c94b41ab8d7250545ee82af195606bc36481ab1e5106be97d857f2ae21ed44bb897512f224745a18cdd28721c7438f809b091e11240ff81af2056032c010818f039e03f44e08acd12010abe5b389ae842f0efc97d82ae825b1fdc121800701221dc41a3878b0f1203a407885071b9a0eec35c812d068a0d2c0e782bd00ee0efc010412d8bf61612089c7d7000e024406f8053056600ac0148d6f025a18cc31295430d72044c1df912f0666085a1dfc42b17710aaea0a897524462d0c1cc8a6313c5044e04880df00a600a401587d716d635bc159812d0c4a1ae400395430c6218cc12184610666044c1578a9b01f60aac2928481090a3cba157c243056e0ae40c780770a3e2ee401041138486142c0788d99057e01dc089412d8fae090c00380030122037c02982b3005600a46b787710a160d1c2fd813d01d203c419982bf1b3201dc0968745078e17da096c4610d722eec1dd8113177244ba089c2c1282a27243cb8963164625a448e830f034a04b44e38113077e086415792671f150efe3cb896b126e33744b4891d1ba234646b985490a8e509c1e88f8a82271e5c4b18b2302260efc10c4113938e044c5464bbb8a0e0f5c008922e96d7336c3eb4b6794264f8c51b8995162e280a39fc73f142504b60968dc28faf02440298a9f01be0acc6b787710fae189435c80d107f653623ebc09100a62a7c3b885fb0a411abe60b8a16856729bc21b944a80a7037c048877100a618ac3f982b30d5e001c1218bff005a01f43c485070fae0f6c30e80f1057e02b42d346af8122014c3158b6685671fcc31587710dce31240b4954f0d5d05a60c9869f0cd9014e06f809100a60acc00381690fee2d245dd86250c62)) (q (ReplayFast.packedGroup 6 0xb0451e8a2913fe19e424e8d7094df271c05582cf1372533c74c8d70819f13349da90e3019e149c1b293710879298626685ed14de2b4a142c7df0ede13344288a7d08662c0c5568a5911321f7c3b7802d06460a143e580110d8a07bc8c68a610012171c54485051dba517c5694a898c922d32530c4330fbe1dbc44c8a5914fa00b419187cb03de1b145568285160613342e28a6115122d3659f8a9c96071f7c3e28ee494fb29f42194aad8a0615a4820904f213d10ce44c87df0ede1334219802d10a315c4b8b87c888671dbc3ef889908662ab4266876d048634dc076823f0006296419190410f960a1436281ef16062b4c3c48505153a17dc2fc8cb910a25712581d0e300992ab6b76802d0ae248d2219c76f099a1db42198035201613343b787df113210cc3b68035155a091469b80311bf629640168523064615a43e582850d8a2b4c3c48505153a4da47664ad3899a13dc2f68acd8d720342556d6ed005a15c45a64433899a2ab42b8800908661482556c76f11321f7c6c68899155a0a2c84f802d050b0a2c3ef876f06460a1410d87cd06ce029471c4aad8ede13343b68a5911321f7c0168323001241043e586c503de29845448b3f048e1f1454e83ad1d992a764e489c71382505454e898d1322264c8b98986953b2a74055939519152a764ff8a3d145226ac546c49d199e3ef438e4a89899a19242f684f714df13c48718787269129861d293fe94b322643ef876f2bd25b2a44cc7df0ae60c9473847d784822b8a3cfc6fd113118b61ed83dc8c0f1fa43c444798fd211e22ccc5fb06fe0f721e3c9d127ba273c4eb89db07324dda198c6750bea5052153c6fd0ce5085e04887710252085c0148573065201f42c1901d1b1e41043e982a704860ae454482ef15790a9e03e85731926134c2914217825202443b882170fb64904b694217842e04a404887710fbe0c8480e93011559085e09480910ee2085c153854f0ae20f1c31986250c621a04316800509aa091403f802d1afe3db41938af726020b0418687d30f0651440bd8331282a09d42d6803b1bfe181ca0a8c4f0e8a16643a3cdef13dd1d164f98997140a47145174681800e00b41ed87051c6518b609482a701220f1c31886330c4a15c42a78217005a0c9c57b8a9f00124c042e587d30672271c5ee8ad70b22181e50589e5131227dc8e28a0c8b235054303942d0b222ad44b592cb1cf9181e6d98969123a27042c8cfcd159a261c08489a08a373ef468f43c782520a9c2b8821701221dc42c883c7000a1354122807f005a3db4382832715ee4c04160830d03b61f4c0bd81e903e2059c198861b0b5a17041ed859718c2181c5088a15141a146c8dd88a08c0f505403f824509aa00e401d8c4f138a27242cccc3512d624dcaba865a8b2f0a2456945918b9a090c0168ac70e0a2d522c2c32726010f1e10b8129054e16142b880910ee200b43828a9f0012172c30c8339027e0f1a2c2c129054e15c40488771005a0f46382800907aa381a153c217025202443b883bf15720a9c31986250c620f4400385cd048600b4aa18703171229bc68a87d10f06514435c8311097e112404881290e06090c2e68d5101d203ac08b8f2f252e11ec240845e889350545ee82af15ae270422489e5131251244d14449889257d429f8fcd14b239f21e8c0910c4a2ae47158ab9012204a41df802d01222a7c004923b07f50efe19392a2854f0efc01680910ee2173409487030fa20d1c07485fb04860f4415385248b03509c19d451b941655bc50944498f2a344c4b789fb13c650144c342a780ee0a9c8cb43d1877e00b404887710b9a04a43818347027a2f9c10b83c78a12340a1dfc12901221dc4715800906fa2a3c951802c86fb1c0c1ec8616842f04a482080910ad21f740d5cb89158d04a604880530252172c2e685c9035601f405a82b28357024410b862b02521734029877103560df43fa8ff70f1215eca1b8509028618b21bec1ab01220df4094433191ea57c20d5c091042e18ac02987f3066206ac1d1433181221dc402982170c5606bc3f9856706620efc016830d03d22fda1dfc0911c5604a210bc217012204a42e685cb00a650dc9fa4217842e024409485c10b9a1da43b380530ace1fdc5a48e2b00fe35fc0168039106e404a10bc0910252085c1bece2b00fe17242e6876900a650dc172421780a6159c04882170c6204a43b48e2b00fe00b47b68053012204a42e085c90a9e0b041be9415078d0df63f48a9905572b3c31d421780a6085c9368091025217242e685cb0ed2014c155802b001201fc172c3330361085e04881290b9217342e580530ace085c1ed82ab85562e046e9861a85570aac016861b001207c418642ab964e07d41868008842f02443b88053025206bc2b385c90b9a172c3b485070f121e3c3f48009005a01fc31d8f6d1dd210f420a912111e904a6029854f01221dc406f81290c563d3c3fa8113042e15ac03e80b505561dac54f8b7f0f16372415f85d316aa0d4c16092fb02f603c4362850913962724420861d095e0f043ab86750f3e0aa497690b08557014c10b856b012204a431580df1f3e02d403e80270ee20aac37385d320b90aae04880df0252085c01380530ad601f405a862b1f3e0aac3b892150567009c15942ab8fea18ac3b88007028618741ea850916fd085e048877100a6) (ReplayFast.packedGroup 6 0x1a244da9199137e25ac4dc8cdd093a347c4c0403d80ba1f4c01e8b4d015627223a4c9f113de19e452c40ab80ba1f743ed876f019e1f4c3a494cf162900f63b780cf00ba1f743e987db0ae21d24a818573099a5054055814b162a1414323878f04f62d544f689f1139a27bc4f489f313d6267c016949f0d8e39cc0e88d711ae65a1c01e849b15092d56a0a89c91a7226d440fd19912d22e9448e803b09ea0e2c9d74749903e1d2445f80131d291d263a48b4d899a3e1a40fd415015622fc4e4881f14b122fe2828b6c903f26d49cb9198815722fc4e4405d80ba1dbc40f80aa951332bc2c6405d8ede02ac06784cd00ba39c43e487010bb34a4419541a1a93254fc3448a8882df540c4b4888316aa266a02ec76f015615c42b985d90ad2033c3b78b610ae6034c69b81a1060e2ab400980ab099a1f1c195805d03e607b42e1876d0cda19cc5a690010a3a00c4054405d9a6e1dbc5b08aad1392033c4db80ab0f8e033c2b9832b0ede2d845f98b8103e607b40098b9900ba2ee466c80130342540c5b080ab0ede13345dd878b02de03f409581cb031a03442d684f7007627042ee89231112266c13f82569777004c0d08b610156133413d878702e604ac0e5801f14fe0ee427b803b174a2b4a5dcc4cd12b619bc42884f0974b540c4b488832306266a5ccc4cd0ba254643b68851264e03b487a84f094db16bc5364b618ede02ac40f80ab0ede55943b780cf03422d9c040805d01561f1c5b0850516d70a343c64b67851a1e2a5b0cd3713362724266828d0f1619242f684f72e1200ec33a89b71c0247fc4da41a181561dbcab284cd01561dbc7068d3700ba0684282878901021f1c27884f31bda51720d0c0cf17e61334055876f1c1a0f7c0d085c31607254ca5241a1815613340d094f52e150686266876f1c1a033c2b987c7065607cc0d084b58b7a214433741a192a258a4004405d81561dbcaf4931b0dd22f442b9856900ba1914b6f8d4c80bb1dbc0558bd10ae657a48bb80ab17a215a498d876f0dd21f2c18895e92d3a033c0d081f303da017433a89b7139212d4569d19913692a26b7190d7133921462de85e70ce502ae3b784cd10a202aa53ec2892d01114e69c845294b327c452c89ee88a726e45da8387124e289ca828a2a870f29b45229173138d02ae055876f0c0602ac266802d0ae639c49cc970a83431dbc56c87cb0ae60caa055c0cf034202acb4e931b0ede351437b96b503da3534322863713920c4401384cd070e1db44db84530cea3ffc67c8a890062013425a91430f2d12d6700896f102a26d402d89be88a73534266875301a212d427b84532a250e1eb4e863718f6099c53e84cd09e213dca898787070e002421e8bb11c0929f663d8a7c959725a44cd90d7187529f626684f72a2601341c397368e7b2f1c4ec42678bce03420d0c4cd1a9e15a4a2a40ab804e1dbc0d087c90f962e040f683270622033c3b784cd0e7a1db405585050f121e347a6864704c20a32055c0ab019e34dc1338749953a2c0a39ec311064e07b40558d370ede2b2c39e85050e921e2239ecacb282a16b4067854f0e7a270453e89c715aa27143638a59132247144ff40ab9a6e033c3b784cd15a616b463d8a61139226d40558a7d153b271c4e283b78d8e270a055c0130c7e328c74a817304f602aca4f80fd160e22145bb8883158222844b491bd1bd639f2186cff11dad06860fa81ef004e2a0c0fd86c50ede1334186874703421414530935d0f1106861db80270d8a07ec54181ef03ea0c341ef80130ede13343b682330e8e1f3406789c9153a099c11e8243015600240d086b913822d8406884f107121e1c28e816f25ba0aea5b0c747282a34e400984cd0f1605cc13d80fd0256006c02684f70716178448c8923160a22248de8b5585b2094a0d0c63f075a42b40d042678e8e004c3b78b4d282a1ae458a8289105a05bc068826720ad2d3631f8e95264e091a54ec4cd160608f41218a9d00123a8c1d6851d09ee43ec15d4b03939226d453e89c7138a19e452c85b7267e26421dbc0270d8a07ec54181ef03ea0c343a3876f0f9a033c5818aad004e1b140fd8a8303de07d4186874715961ae4067876f0f9a1da4581801309761cf415b82bf0a3a0edc41696a3225d0ede0f781fb076e43ec06890568e7b2b2c00994150ed2009c2668b15051205bc07780090e7a39fa58ac9b51392033c9cb96e296074634266801115961ae45818505256e3b72581c4bb0bd51d1e26696cf0f4e3fc487d84f68bd71da42d6854f14fa272456582b7057e1ae454e89c1058244bc28e845f0716528c3a3430d8ede133418685eb15a71db4018803515112ab628286470f112a26266957320ad17ae69b876f18f629840098a890c7e328c0b98e95136a272413d85eb20ae00ec05594cf23fd02ae05589aa95131dbc63d8a610b5a033c69b8a7d936a27244e389c50cf229641648e01084929664f68c8713d110964e2867914b2264451489ed041a03042124a59938a26fcb0e89451aa626e2067c7df019e2964537c571171129663ef80cf050a10ce44c802c850b0c8c98040cf8fbe1dbc1428003019e15c43e484852899033e14284330ed22c0c5568a5911321f7c3b7802d06465bb43e592e718f61b140f7830d019e298631e8b14819f001426689c9136a298459f89c7019e00e46bd836514de))) (q (q (ReplayFast.packedGroup 6 0x514c31d85828bd71e0c0688ff10d71160e3b792db07b9131601e81bf0b7a02ac3b787850f0e29bc2c1863b28a638ac1ee44978fb618ac37783be837f13340df84f085d704fc30d41bf837e02ac01e80cf0ede1e143c38a6f077e1c14016857305d50efe53787c90f9615cc19581f7092e2a3a0dfc4cd037e0efc27843df809238aa0c6cb4303190efe01e83bf01561dbc3c283de837f02ac76b85730ae200f43b787852b86350c016416f847a45d417681bd057902ae01e876f099a05bc05585c10c4a0eb43b69369006a0024079834728a61872055c16f007a19a484f80cf0ede13342de85eb09de3dc40df85210ae2514c055878b1a6e2b32055c669098a1dbc340854f0fa61e044e383dd0c061da44ae80ab136d06fe266816f0b7a00f433485eb054a516ca269453037d17ae3b7878d0f1e1f4c56641bf899a00f415285bd0ede18ec5578705064e00240df87811c0d05be01e86690ede13340b785eb0b82189485685f50f161f4c27b86bf08ae544a3a4c37f1c0d1d163b78b2c8bd700f433485eb02de427c067876f099a1484b8584170f9a1f443e986c5282a271c4e4874513d227ac4f189ef093a54147e547459382271489d8937288226d239ac7031e751c6e2e583da8cd31dbc3ed8e968bd71334278803d0ae215cc262876f0d0205bc84f85eb2c26257c70b8aaf001200f42e587050ede13343348781260207dc797837f0a4d19a62e584cd0b32149a301c745147117ae2a780cf099a180c69b85ea8c07033c26687d30bd713dc01d89b7138e505470089c10e8a37bc5d296e3285e26722c7c5cb0ed905be01e876f099a0a940b785c10c4a1db419c878b048a3b341e187bf26a651bc2b9813f005905be0b78ed7007a15c42b984c5099a0a942c7833912be4b6a2c7c5730ae200f4067876f099a163c122807f005a00e47b68705064e011c3e581db20e5163e266803d054a15cc3b78aaf064e4c0400487810b9616647b984f6898b1dbc319878b0f7e00b409f92a9092f186c2e5933885af1bbc56c416f80260b5c266803d02de0f0a1efca6f0c050b5e01e83bf019e1dbc26686330f161f6c99b813d157200242e5837d0e6905be19c808192be38aa02ecfeb1db900f602e87d3139213340408f87099a1dbc01e80811ef605bc57b83de82df05bc4e14081819e26dc040803d00ba1f6c3e9876f099a0b5c57b8eff07bf0f7c0168453899a114a16bc4cd0a0a0b5c278838b133627044e282d929450b5ea0a84cd047a22fc3b689c71386141416b4425923a2d9216bc9c11302271436382d7128631d216bc91b1fa1020601e805d0fb61f74067876f099a02043a48eff05ae1f0c3e08425158d114e2b886ff084b10dc7b085290b9e4f5a1efc0292051020601e876f099a020477f8af714d2346a040c081007a01743ed87d30fba033ca0a816f147e28a451e89ff146603040c68b43092e08f414491ba831b1274486894300be163c2628c4482df01743ed87dd137e06344dc408180ba1f6c3ee89c7010202ae4df89b9133627044c0849d0d123f7c9044081807a1dbc266823d0eda020457b8eff1c16324c01685710cd20022040c05d0fb600f43e987dd019e1dbc2669697138650544e384cd138a1b1c22989bf282a271c2a787c31c4e27046f786c70bd626e40bd8d532e7a1c3a01ec05d0fa6272401e808100ba1f6c067876f099a02ac282878f04f62d340b783df13d622fc4f689f1139a16bc344899f2dc62d548ff43df81562d3402e87db007a02043b780ab0a0a1e3c13d84cd19b205bc45f89b5138627042d7881e82df141401e808100ba1f6c3ee80cf0ede1334008923f243d02ae06789b700ba1f744df8013007a020402e87db019e1dbc26680ab07be05bc38d87d1084a442c2e1876d11fa2cea212c03d0ede033c02e8081002602ac0b7871b0fa2004c26697170102133421288dc8e3750a4266871b084b1e14a308b3a82df0f7c02e87dd0fb600f404080cf0ede13344cd816f0b861db421287010dfe00b429188fd8b8601c403d900123e2091a212c5c30ede1f4418888fd0cea2cec03288d713690f7e02e87dd0fb6004c067876f099a3a542bc816f0b86109484783df160510962e18dfb099a15e45f983df12a600220b7c9c7138638044e285b70d8e26d41648424815701743ee87db138e004c01e8081019e1dbc2668cd9015605bc3e886c514b22d8c01394f5173227644e78a6d13ad2e66a8182c92dc625a4441899b04fe39cc583803b01fa13d43c293370b7e03d49ec4b81800a001c1238e0a96c7133401e876f0fa25c5c3b787d1099a00b438095352dc129663b787d101020a2452c802722164cdc706814894b31f44040971711bb00b454188dc82df336404084cd14b24a440b74b6192de20544cd82d91bd505be5f9832b17021c6c0f6827b02e603f40b78ad294b3020414494290e372fcc1958b81245506364e394cf22e6271201ec0cf136e01743e989c900ba1f744df89b500ba1f743ed89c7099a1dbc06787d30a9e15c42b987bf007a1c6c2e18f870eda37f40698a590cea546433584310a3a15cc2b8802d2c2200240c683070062563238dc71b136d2d564b4803b123a475427a471b939213344e38cd916aa26d428289c3138216bc8cc8969123a1c6a5aac9bf14b226d258ac5bd0a4d296606089b9093a2d8a055c9c71382) (ReplayFast.packedGroup 6 0x85c3b781f30fa21d142cb831101621d9c25f876b09a6135430c9631138e17acb7e95991a7600745d89197037d17ae4dd86310bd600446a889c90f0a56e44b48d0d09c2138c1c5803b082a09dc5d884b88bd717ac45089b52646266a5b1cbab14290bce362941505e511261bf83da86a300f43ed87d5282a0d4436282f286a31f6c46e889900521f543b7803d012207cc3e883110e8a1d9c25f876b09a613541a883db1e5e185cb1887831aa2112246ec8dd007a024402d81f3171200b246ec8dd007a085c02d94b491bb1dbc01e809100b607cc5b187d08fab00f404881f30fa634547388b890df2318405887d50c4a235a3eacc61007a02440f98d150df21f4c73887d511b9318601e809103e61f4c5c48c6091bb1e8c3d388dd27f921be4db89c7179e21bc4cd8e65130231d46768ce8995731d44c146238b82188c30b4c9f938a270489d89c699273da4b0d9124991b03c40a14c65827a3922630c05b005930c64288bf50236512a5efc0e902912dfe8bc89c495af17344ae48d78b8218022abc3cf0aad229e38f871d208e42e240fcb8929811efe16182350626060c89a8e888d0319f4104871e8aaf155c7c645978ee618d43df876719ca2a7a2c8cb7f13dd160e2e6813d068d016e0f9803d01221c143b792a303ee229c015858300b62f1481090e08b0700f404887050ede009c0158767153e1864318868080b700ac01e80910e0a07cc95181f70ede009c10b88a70ae2345456c941503da0c8c188852300ca4ed42c18631151e186c3b485cd136a26dc4df863113925bbc46b896f1336205402d859704f625722c1c027276a00ac38292a303ee1dbc2b887c91a2a2b6419186810b06207c0048783006a25744e389bb1e22164456b4bd98b824a725bfc9e31f9a27aa592c9cf1f9a275a57bd23d269d2abe1628a86914f172c5ec86208ae3170498142858c4a17041ee41f3955e15c401e854f050a2bdc04881f321821f7c627857397be26d22b8c285007a02440f98c652181146e2e486330f3d07ce01e80910b921dbc38085730ae207dc0f98a8f21c219cc318925c87a32724ae58b52850b00f41e880910fbe0a121e8c571007a0f4437b80910ede5ad43ed862b03ee07b45bf861b1a9a0fe45fb44978a7e56fa1e8c49707a2271a24bc03d01221c143b785710c4a170474684970c3204fc0a08ecd28a60fcc14691f687a3271401e80910ae2085c6278c610a9e146c1e889b7138226fc4c080c1114e4c043e989c92dde14fc76748a78cee16c41888ce91146229c48e891318610f4601e80910c621c143b7821716da0a2441683d1027e0bac1fe81750fa6135412080fd282a2c944e085dd156a25ac643c9b5136e46644e4451b8b06146a63dcfbd1889146e4db89c10cee26e44df89811f9a127428d4c6198c226d20dfc9b71382266c0df898098c326dca8189bf133631848028c658fa62722630d301062221ba24bc03d01221c143b782170ae615c431285c118c23a34547849728a64c0426985990bea1f4c5718cb92b89160e3198582986330c42ee85db21fe5aba630c5c12532189c0a083dd153e0f549af4c4f807a26ea175c63505d530ee5158a27134e333c4c649538f4e254c3d14bdd942627dc6cf8a0e97af28a45058e1513f52f1e62d8a0a978b009c01587731b1e17245474bbb83d219b25dcc04709ed2e9651b8a27131e509c48a89ea973319049894b638e0600b256ec65315ba50e25b0c5c123f52d5622f912e889b59447fa92d8888f1134223858687a318d409f83d10b9a18625a6ca470b6228e2596c3d507112c962d691fb1a712c665a18bd6960726b44d78db313612b364df9607136d29b63548ce694d319d43374a598b7a0ee4337845903d21d4252ac5c7023217da4abcb4b00421eac0e485f6832b090c0168195158e0ada4a9cd65163123f664690e72e6a385a46ec1cd2be521462e085fb1a6617d465c892e903f1dcc3e88735103e172c547481f8ee61f44195873503ee0f6c30d47bf8ee62cb238dce2b14aa0022301d5b9139117ae5bb8b4329d6507451c45838ee61c1409f8619098b1c6c30d4453aa4a27521dfc04902dd0df62e583fb00590d162e083ad1ef653320a8c7730b960df2055c13f26a500f63b780ab0a0a00f431884cd02a2172437c8aab0c2e18641ea80f32a1906864df8b610341054605581510a0a13346ec8b7909e506fe4ab8b25199d05460558505007a133415281511572525c76b415182a2133401e82a50ede02ac28286310ae215cc01683d100fe033e9b484f0815700f406784cd0156172437c8151077e15c42b981bf005a514c1a28e8d10a219b21dfc6f90b921dbc6c7873523220f6c870861727da07dc82d41bf8156054401e84cd15561dbc2b885730d0213dca8980312831054601e84cd15561dbc77f8af7048a114c0048aaf1fcd02ae01e80cf0ede133405581bf0b8218943b68151077e0eb424b87350a46514c31680350c3a009c1a891f8892f15c42b9862c877f13342fc825f01da13dc018824682a31dbc266803d0b821db431282a502a20ce41228009075a17e42fa8ecd02b613dc3178cb9009906fe01e80cf0ede131424b81bf099a53d405581bf0bd613142de803d019e1dbc2b88573276e1e140168705077d131601e84c5210206fc26694f5015606fc2f584cd007a0a942de85710ae6)) (q (ReplayFast.packedGroup 6 0x81e4cb89f3040e277a655c7f30fce18ac2e08771001237ec120876d09aa1f6c01b8033097e2c3c65580d301520bbc5558e4b0b8226ec4e589c9233e3882655c5c10ee200246fd82410eda135401b86d10052009c1ed8143195532be4e891c313bd32ae3f987710fce2aac3ed85c10c56307c58786190dce1cac77985f507e63ecc13d826928ce327e4df89b71396272422589b4856b0bbc15a4c65848201b4a3c4c619a961cac7f04c4f8fe626fa618c6190ea2073c0a14c2f85124c3ca2e827297df293ca1987b2976347fcab38e729757076c91b82b8972b1ee45c4c97d102a2d8a3dcc9c5138e26dc4da86c90f712d8e5b189be96e33db41994b63933626dc74e89b4964b19dc38e4b1b87065142580cf731e992bb64608bbf216d2b76281860695a7048c0104acb82121a247a946af8a6a1aba38fc7f516e102f629880bc829b2c0438f91d9035a05340864aab92e2288c517852b142929be3b886330f15273663a8ca51ad123761bf833d8bf610f2100c33b067a0804b04422182ee05d4110812a91af0f541d3840e913300845a58d6c912b1da43b583888aef15dc01e857a8c3f130430f84e2843704fc10d81768c3f25c42958a228997246c8c381030c3e2d0c2d88c09186a591412682e1115e2094265890090df170431385f480b728ecaca8a1700b630323eac7a308b616aa2d4c47f091616a23dfc4cf09a200223b9c2871c7d1d1628292ce8e6b1fa43d146858ee230ba32dc23d04e644c402592b28ae31dc42e08625068e15c2314ce2117a656fa2ecc9b50ad347f44cd443381e61d943b58769068e186437e865f2bc103de3b2803d0ce603dc58d92b50056009c983425b830e196a0dfc03d1395016e50b8f63147500f60df805b0ad21f7401e809114de096c21941bf807a024402d87dd14de15a412d82172c6a4104804868511ae1a1402d9041007a085c2b487dd0122096c8048629037e1dbc3e486c514de58d423c82d7282a313c2ec84d309aa1e24283871b136e1c8c4e345d980b600f410b8569012241043ee825b0bb11a1602d803d0ad2024416b89c7007a016c0489635042e15a423c82d70ede1f743e486c52082096c8048629037e18cc3128685282a18c44db8723a3324cfc4b48993131e261c48e8fcc8d0b2d8c50941bf8ede016c2b487dd0f921b1401e809114de0b5c10b963513a2276c4ee86790d0a235c01e8091042e016c2b482d70ede1f743e486c513a258d44ed89dd0cf21a1453781bf09a613543c48507164a1c6c48d89432e7506fe01e82170ede016c2b487dd0f92275c741809105ae1b144e8963513b6277433c8685139a54142948943082e32ac56e882d05b206fa342c9dd0c661894318973b1f7a2c92314c05b0ad200f404882172c6a11e44e446038d3e37cc3a745f1a80602da2f5c1230bed165e3b98d0a86a318a47f0432b8d0a1a1c41242fd9eb6347a179c11b0a810b2e5a18ad3136d096e3b987050f9107ce087825a837f527c4ce41a18b824d7a02dc03d012206fc2e4876f0df20684312861903e61f243ef87d5042e016c165814301e203a43368bf50cea0e2c17989e513d227cc4e6909b172a2252179c1a10ede00f40488625037e1be410b85c90c32016c165814301d22fd41c580f10cda19d48fc8aab097e1f544dd89c9273626ec2708d0d12d22b4a165c03d012206fc37c81a1042e07cc6c7919100b61dbc3e487df065617243128c650c31068601e821700b607cc04881bf1b1e1dbc37c87c90fbe1f5416b832b2012464418885c9059618c430c93fd0a465b54218876b09aa03c4074866d0d86006c0e69197042e26dc4e495cb03422722165c7d5007a1dbc0f98091037e1be43e487df042e363c8c883110b920b5c02d82cb07b6438430b86330f06416c8fc800301d226ec6a895030be226dc4df853f034106fe01e87d52b9a00f404887d503e60b5cb0c81f3007a024402d81bf05fa0b2c1a88899136e00f404887d503e60b5c0df862505fa016c165835105e61dac3b78a9f0bd6165c36284bf1132085c4dd89c90f2a25a44b5896f1106337440a89b50592180c61889c71c0236041c58d108c07540c4e382c9137e27144c0899b04fa083476287bf1e36390c39145eb8b8204f408a8b990bee03ec22e81c10d7d165e0f9803d01220b5c02d81bf05fa0d443b787d50c4a21449fe87d086a31704312876f17ce2bb414242fd83e600f404882d7059600f404881bf0c4a1dbc17984d309aa1b02179c03d01221dbc3ea81bf0c4a21440f9852085971dbc01e8217012229bc3ef8734837f237444c87d50ede00f410b809103e606fc73887c906220bcc3b786ef282a26dc4df89c70d8a26ec16589c92dde25ac66e886f19550b2e318876f0f1609ec4db882d2a060b2c4da42f3807a02443b781f3037e1f2437787d505e50846319882c837f1f5401e95cd007a085c3ea88dd11321f6c4db85970ed612fc0df87c101220d4431881f3137617ac4df860304221e1489089c92b7225a44b68d0d122613841c582fc8bd700f410b87d50fb6237444c85ea8c0700a46ae45978faa00f4ae687db03e600f43ea923b037e0d4446e8899042e02442cb852300f638ac0048ae3047e17aea0a89c9159634349f28bee8b2f1b143ed83d50b960e2420b860312d624dc64f41bf807a02441a886310fb6237444c80290faa) (ReplayFast.packedGroup 6 0x361c12e89c908b226fa275cad926820ca423e857688b300f47ab425d9b0e27242dc825d0f5214bc3158771137a133427984f108b2012400485cb189d11662668263847e101a12ec62b0ee22c3c01c85b91b0e097413189c9137e272c4db852f291626044de8e2b0ab213347dc83391369098e2dc85050c561dc41038263000e172c267903706ee482a131c2630ece1734093801f0772517427b42639d5646e407481c30396356c81b425d8b721414103862b0ee209743c2845904de098c0e4895d15ae46e40038eaa88b316e4103825d0f0a257c715862b0ee216e412e8785040e257c22c826509d61db222cc27526b61dac11f84f7206e0ddc004425d8b72141401c82070c561dc4587878b04d609745ff845921e2179c0038c4f86ee40da22cc459003e31749d84bff8b7200e46c39057137e3d5c4e444599e6e11649d8915d039e08a22dcc03907a200f43ed85b915552d7e1cc89b893bf1dc42e48e0d0fae00221e8c3d1042e081c7a78039155618ac3b88b0f19b2392c3d489b70fdb03042c4890b164624345a1890f1a1a27044dd89cb13922d7c72d900326862e2a1e8cd870c561dc4587803907a21ea601c89be87a3567c4e58b8b12ea2d0c4da83d1136d0c062ac8b8b16223e3201cc7ed0071037e2af8f8c80731dc431587f3105a00e400385cb206e0dfc06f86e70c32050c0b3867284bf565401e8cd881bf081c31587710fe61e242818507161e097c10b80de84bf081c35582070fe618ac3b887890a0e140c66c89c904be2c3c4dd89c1137231841808399181a0b048a195a684bf00e43b8862b0fe620b400385cb206e0f641bf878b0f12140c2838207161e03f4134825f04da049c62e81cb0e9e1d5c37986e7035e1ea406f94350d56272466c89bb138226e48aa89bc8d5727041fcc5b11389037e180805b936e45044e440398c561dc43f987890a0e20b4587805b0072037c2e6920e81bf1dc431582070fe620b458787890a0e016c01c80df0dde1e2c136825f04d247d407e8c490a06049c81b801f18ba072c2d687672e721d5c3f681af0a4233642b083f91376327c4eb89cf13be0e64695853513a5158615e82b7016241c21a5c311056e567a06fc6170c3617340a191b903d6072c3a7405b87b64cb4015834a807318ac3b887f30f12140c283882d040e2c3c62480df206e16b43b387690fda319410b8cd9195632bc36286f10de615840d88311001200e401d89bb0d562fdc46f8b231862313c02d46ab97fe1aaa2b0d4032c5a158485e80b30af932be30d814303d607dc0f88dad282532ae31586ef2482050c30d4c658fda1dc431587f3105a037c81b87690b5a31243c485030a0e081c58783f9058209dc01d8c65193f26dc16489c898cb275c4e789d113be276c9ee867f18ad0fe610387710c561fcc3c485070a063124180c9bb138227144dc89c918c20e64ab140df8c561dc462487f30f161e24281882d040e2c3c11f85cd0c2e187436286ef0de22a0c06f830107f215ac0298c61136e272c4e492751369318671e89c887f318ac3b887f30f12140c001823f07f1313e70e8a4e9863157c3de4bff9436288c33f8a1e97ef41ec27286ad940a0e6451c46ab99b2286c5048a1f061627e22b0c27722ea0bb431143018ac209dc1808ff50c4712c479b456184d61ea206fc6ef047e18ac3b887f30f12140c2838207161e19d406f86b11fea09dc01d89bb098227044e289b9061716c462b40df8b9a08fc0018fff232e073418580df07f3135c20342b5883e1eca103c62b0ee217041fc800702363bcc15a86230e561e2410385070a062bc2103c771056a188c377862b07f2170408d8ef30e561e2435586c50d5a19d411f85f90da22c3c4df8207139627242ac87b312ea2d0c8e389ba840f13bc4e5827722ea56dc160897512fa2d0c40a8797040d0ad61e085610fe60ad22b0c5c10c560fe408d85f9047e1b443b88bff000e2c3c3c483f3265a0f6c1a5c6f126810ad61fc811b1de61ab435586750c5644b413d85c115e608fc3b88bff000e2c3c3ed87850e562f6407885c10da20ad402589cb09e609dc8ba84cd12560b04710897512fa2d0c40a89bf040e3d5c3cd42b58b821dc457892f9139626fc2b080df00de392c15a831106961eda2b0ccaf136e42144e443f987f231841bb8b2f0ee230c42e0862b0bea1cac5ec8143004e1aec5fa87e70fb60f042b087f3161e31947d9827b04d209b4a1b80d317ee014c6278c9f1391313e6278c30993f26ec29f8c9e97ef272c054806517ed31862e0862b0ee2188c6308caa98cb30c43f987710c560fe463285610a1133662608d7498cb0e9c1ea8b2f195515861fc85c10c56307c2b083ad099e583c0104c3187f217043158771105a1e2c655837707022fd412f8ae297ef26f42af84c709fe23b44568515137614d44e44be393e614d44f243f98b8218ac3b8800904821b44618878919562f8c282850707e63a941fc4be3a65a0f6c5fb8143068d0fe63b8862b0b82002412086d1186232ac3c5827b0f12307c5878509108200841f983d707f20d7c5fa826917ee00b40a1806d17c6319426a94671556327a5fbc1cf17ed32ae2e08cd8986317043158771001209043688c1f19561aec01085f50762116461886f10de60f6c90d4cab8c5617043b8800904821b446558cd9a06a188a65cc0c113c9)))) (q (q (q (ReplayFast.packedGroup 6 0x47ca2f4c97709af23bcab0444d847a0bc415e9467038247ca1c3c0ef000608f417890df003e11320d0c1a30fd60e1c0d089b6870f03bc0d1823d05e2135a0d0c2f1047a068c3f487d30cc6392c4e581a104e6500c5b48311070d06860d187e90fa603bc3318e4b0bd2272c002877913860e1c18881a1006e2d622f4c1a30fd21f4c33180ef05e2354c32d83110bd2272a331c0ef000a000c0d187d30252133455c863b2c521a2c774465b81de000c11e82f116b200bc9e390de8bd3392c2f48387937e0e1c4de45e9847a135e268804904e61e142794387a13a25ec48989bb0a5631da077c1a30fa61fa411e82f1070e03bc139803b28062da41888217054326fc4e589bb137a14ac341909c81df068c1508387042e47cc33a87e70fa61fac3f4823d05e2092414491210f061e143bc80ef04ee465ca01801d010e006c6b282bd1eda2da433186610336050c188876d0c32002425f837b1ff2272c4e18e4b2b2625dc4bc891d1a1a23bc66e89c1138e2f5caad91cb1cb61b3c0a640ef847a0bc40e591f5024e44fc15e85611ada001c07780b1003a35941998673005610ea150c1a3047a0bc426b82730f0a0a8226bd1f30d6e1a84178823d070e085c0d1940328ce001ca2c877909ae2b12150c2f1047a0a8400891f30d420e1c10b867503461f9c3e987eb0fd209cc83f87830ef2046c2f985e900121db425f83811c9631942088d0f1da10e1e8f981a305e20e1c5a586b50096196c83f878512bf17cc27c438794fa47cc0d187e7047a0bc46b88d7b1b060e1c4af80210d7a012c0cd90de92bf068c22e845b1dae3574008895f0f0610521c3c1a323e619d43f387d30fd2363435e845d1dae13c46ae8e4b0ece12fc3b184cf12be1e0c7558ed11a72270ca7489b9070e26fa6c6ca6b0d4e012c8e94d83847a0bc40f880f11b82437c6bfc04b14d535ee0d187e70fd6227411e82f10f0a1e0428282710cb6004c07591f50d4e067c0f881769ae3068c53e91f30fce1f4c3f587e9047a0bc489f82bd016235c4139865b220a115c2668521286e0cca6baca31149a29245219173140d35ce51f8a29175e27fa6b8c23d057a02c489087830f0a1de42b0833326f200ac79f8d6f0ece133c2668619228a441487884f89adf13c4279845d14a129f68f981a30fce1f4c3f587e9047a0bc400f801b03821adc53e865b227e0af46b680110f061e143bc807d099a3b5c199876d22ba00ac715805c9adb08f41788d6c92bf08f4178827104e6257c8fa804b1adb4bfc89f4d5d847a0bc4144930f2a6609cc32d804900961a9c7f18083004e02c40cf913e9aa71fac4db4d51899e00226a1c9c51f9a270269dc6891b2134ae2aa8f909a5327f433b8a009a370e3c3fe4d19801a33da688c4c70abe444427f8371084d2cce29584c31665339e3b58ce6969f08d45a74d0b898e157c6664d038a6a467a195c38d100a0caa67cc5050e3d33b62838cec929f1d144a74ced8c863fb2673c321057133963fb8f6b050e1e4266dc28904c532be1e592b117252f7e5ef81789957285c29f8a4e993f19f47ca4827904e1eca5bac399093a2dd47e647b1893a471477a88cb118a20544a28ce90f6241da632c7710b823a34620d2bf0c39198e3b4912f22ea294415e8f6d0cc64d1a3a0c1210be61d025fdc7650ec6012c62044dfa28a391c2d044898ee2141c31e84b30fe62fec26f802b050e44849a08489082531763fb8507085131362678c2f875a13da604c5590aa22ed64e5803d13792bb64e189cb0d9e15543d9482b95da20aa557c6cf10be15643ac8ccc8bdb17b46a7485fa2fa2ed23d4cf5323d913ae2818f4c85af26dc4cd89bb063201044da907b042e26f212ec039137e1ea412e854f05ae272a12ec62b0ee22c3c4db87a904c60a2412e80390c561dc458780c10b1224345a18b53139626d43ed86ef248213ac3e547a9840e1ea42ac89c10f521ebc1e8825d0c561dc458789b701821624486890b16862c8c60487ed8f6e1ecc71089c506221b1411e85c91c8a1a1670594a48b730b0415442c7858e2aba131c0390cd2098c42f89be84c700e44df862b0ee22c3c4db820704ba19a4342826327ca1fb2131c039137e19a442f86850cd227244e5862b0ee22c3c12e82632b760974103862b0ee22c3c486890b16862c8c71089c1047a30243cc89c50582382c61742638c561dc4334825d0072081c587895f04c6272c4df89bd1c96131c4db85b911de13fc1e08cd50f661b1471586168b73243c63b42638c561dc4342866904ba00e41038b0f0b72313436286e704c6172c5ff823d2b3e272c3da93b912e9313e2ac926a84c713344af8262989b13344af8c4d04c7098c0044c4d899a1dc400385cb1c0e18641bb83d92c2631342bb8bff047a52ba626c027028516e6103895f12b218ac3b885b915c31d246d885fb24fd16e610389590b7a105c31587710d0a19a401c8b0f0d8a1b9c2dc91d715c116e64ac85b895c32b844e54bff899a2b8a570d51512ee25d44be883d12662054ad98bff15c2289c4f5898f1f5e275a5ffc997145e27cc6268a0493bf38ec52744598ece134c26a8009027a3aaa12ec25d08ca1dc414486850072081c3158b0f137e26dc4e589c90ab2572c29788bf137a13342dc89b524c619d422c8c608b73133411e8ae31c5658a42de863a88b308bc4ef425d8072) (ReplayFast.packedGroup 6 0x33ac6954e5b847e396a3d2c3030f490cbe1978559007a26ca768c0f31bf923ae1e08ed086a3154447541c78b820a24090835102f2071c09090309dcb001c2e394a09da744642894ed18d8a3a32767d3f70bf643aa762ccc90af13aa6754855114413aa601e86129d4f18fc4164ea5850e4c52092c5c702493a768c583031696436274cc241008a09da74bc04500113a561f893849c6715b47194e8999923dea741c7d31d0339c43e5910b1cff122c2bb4e7d8ec21d943684e778ede1f743c4481185060834164831510222ef2736c04500e609cc5b480a9050e4a1a72dc23d04820d2495d4e498b861a647534e438c7e1dd46f885f9080a004a71fc0a31c770d8c1b481ed0455329683b8ca519a538e665287b2913318f444c4e338ade00b2497c625125d38c62788d330a49385e00385cd1d55300e28187f31fd12e4e64c8c6e954743ac242866c8eb70d1c30e8eab28a61d6a398c7330e6216ac05785a08c23001c00196310c2217da42cd2ab1ee11cbe55187948e531dc474b439190020e4454341498d36272437489cb0dd21b9c34d8dc50d32197c37686eb005a2164058872f0e561ca43308b9318060cb46f282bd02921d9411e824515be00243c587650f120a340b9801307fa101444a4c03815a1cbc39586c506220c7c1b48e172a0626d460186751c6247f44d44e3184f60a2c33a8e310cea47f44bf4e31933638761678d349c2f1b1433a83112ae202b405a80b101524ff485e804b15552e4e05680b10e5e1cac362867506222e4c18f836918060a1c4ec86752b55300ea8f896297270c4419689ed057a08f43da89ab2bee25d2468c7b517a65b8a42cc6c50cea0b0418896e912c62c8c3da89ca8bbf19b43398457087509ae74084fe84971dac1a7828706ae3dac15c41e18ece09ac279414d8b5e0e4c1cd892909862e343678b93109a1ecc0708975115a24cc289846b100a21b446884270cee4d945748c0315f1043607085af0a6614dc0a688251e6221642ef810d049a07820a6d64b0d1a05320f0c0e1021a092c0f081369c13280c5598a369bff0af415b80b10665234e36790ee89b7440c4bb897512f6343447788ad122631c444984db0a264404231c58700d2118c4694dfd9992101a3d2cd650f4937d647790b6928f251c2c34df382e61cbc30c4bef8a064ccc2798f432a112f5e5f78a408c3f23bc6868cd917ae187caad4deda3364a6a6f4c4c320f613848d5803f210537960cd96aa9bc314bc5518d909bbf1f843b1928a9bb3134426780090ece0ecc5cc440b87aa0e942054dd7805a05040cb86fd03f937562e681411c6a18625abc5f70bea048c5ab4dd3809613ca6e8c5a1221a1e8c22d86bc9b8f072c0934dc382260f726dcc5c90df2329c8704d838b92115c9568d82965b2cb42844db5863e0ada0aec61702ba18826d6d4d12569368e30b972917d5366e30c83470e1936664de852b137d363e3f58b3e9b1b2c8c84e89bc9b07197c30b4d7b80e2149a6b8c53518e135b634e84b10e9935766ce817297bf19140098bdf02ed354e37986f1005922062e4888097131ebc7258249171238826a4ca21135e28b45258551018214bc7678c069a3b06ec1154cfbaa264e0c293409383ca024a659c0e90285329e6b186728c9b14bc3ac8b43115a1e54326851299131d943c641e58f6607943db4b598c5618cc09c4b1b8c7e35f2562c49d0a5e4b0a53ec76f0fca1f74b768887805a15b491a47ed937202444de89cb1a16270a35bd0ef13951ad65a888c718f2375c1f5468b939626dc02d959f227256da341c2870fee1e4232dc55f217e1fb21dfc63d129e0ecc7c384f90ece3472178cfd9077e0bc44db43bf9fb21fa43d382c1049e34f422688871026221455a804113721fa41df444d89ce26da1dfc39909ca1e8c3ac8c8885e31fa43d382c1049e34f4273887f164613642838e87012226d48db87e90a0e3a1c7ec83bf0c8e1e243c88fe905e20c542d7909d14390efe124828d0f1a1dbc1c3c13913950e0e4f38fbb13150bc63f4824f05e21dc40ef809107063e6469e824919b23f643bf87a70f46073418280a50b4a153c42689772b250e0e7ec87e9049e1dbcacf8771012244347cc950322a62692178c7e9236d012667d804883472fcc3e5848b0f9901262ff80490ec622fc178828703460a1c3b188bf0022133426880ef0f4e1eac3c18a6b1ff2012c02e8029010b0214a8342f18ec609cc59b804b1eca068a150c287166d068e4e589c1138e271433b8d0e809303bc279804900524ed415040498bfe13cc02582f1003e012425c83870012068c1389533039600443d29145163638220d1c5ff09e6012402582f1003e12e41c380092242068c8a283830efa1db21c3c007261e045c1f0801104e2104c3c187a6854313cc02582f1009203bc1508009261e004408b8271050e17fc3d387ab20161e0c33a86a91c9627044e58cb31b3617fc71094e91a9225e2178c0210f56117427842a1874a13c20d1c3a501de0a1c89084111c121e0c24787a51dd619d44e38fd31396068665395b681df0bc411e81a30fd21fac3e987e701de000c00281a10bfe113432d82a109a2012413990df22421e0c3c2801f09ea0efc1dc807900ba00ac19942a1889a196c18881a30cc61f4c3f4838700760a82226c0ef00060bc43418db908991a0e07780731696)) (q (ReplayFast.packedGroup 6 0x272c4e18da51382271c65789b88cc71334a898f6b054a35542f3d00b2dfd0c1605381c904de0c12122c07f009a34dc3f48095007a2de49b48f4d00ca1e043c285050eee179c1da82450e8e3fd43314747807a4da4122806516f21eac2f982790cc74fe44e589b529d23b822f3c04d1a6e2de47a687770a0a4da426680950b7a3dc429088fd099a01345bc8f4d0a0a16f42908d370fd23dc42bb87eb0a9e1ddc3c287810716025408985ad0bce45743d58d5526b603f44e2803d13961ee44e089c712ee247433b85e080ff013469b87e90fd6025401e89f113de27d44f48f0900fe2de49b48f4d0f0214143bb89e3189612744bb8979125233748de8245164a27aa122c4cd075a0ed42e08eab12ae1db4079955680ff013469b87eb012a00f44fa8f090fd227a44f789f1099a3b5c82b87810a0a1ddca898c4b082e25dc4ba8929126646f489d89eb17ea1704431876d006203b4123404d899a025401e8663055619743f4807f13e227bc4fa89e9048a312c4bb89290e8e3b5c82b87810a0a1ddc7b5804d054a46f4293801d1ef6170446e8da28e8f197403f89ef05561fa44f4809513e200f44fa855907164da403b8747184a27aa03fc9c500fe1b4e04a89c680ff0aac3f48663099a025401e8d2f0eee01fc82b83c31ed650dc805857b2526091402690fb054a006c15d8f7b033d09160018244854b013487d973480ff0aac69787770a0a1e0436987e90cba133404a803d07164da403b807f00fa1d1c2de85210a9e50dc2bb8b27090e0a94ae7897b12262e12152c2a51c0e00225c2cd73184a2e12697c6631a5d1b4e33184cd2d9200f415587e91462133404a87810a0a1ddc50380c11a82290c15286d29a8300f415587e91462127433191731b3e19d433b892d0f5628ec4898a990b1a0ed42a783c2808729145248a3d14023954a7485591fb6010a697c4cd2d911d1e1da8b4b25ed1b4e12280090b961db41bf837706921b4c7b88dc286ff00242e584cd007a415c6d1837f19f50916266803d00fe091455c900b286e15ec94981b08557085c3d38a9905561d1a0d5c1ab1ce131ee106867718f6333a565c1f7028d09f613e8a6505b22b2c4b44cf38c7e1f9a621c9712336301a616ca21135e3bb44ee4ba988fe16825c4cb89155302b42d2483b9e4e14dc554883a972f2e5c1408f04972f267c141897e9713169442080cc96e71e24832878c8d671acc5154b3193ca267c59889e6846307f407d81c304612d3e03782be95b304f4954486b935e3bac4d446b38d6628423f7c5c30d4217d478e9227290e03bc7c147e78b8e4d523afcba918bd1ace50f8eb91359125e4f989e5092e27a234dc42125e5077e04a850303be1e32226c3cb19e6302a04acd871e9e025431589c30d36113404a8645130226d44cd8b4f0fde26da358c4d906e91aae7288512889b1134750469b9d1e2702226c0950c561f9cb4e809086eb27044cd898113762c5c4dc42ff8052009c388409586ea1f9c98680950f1630b45b987a705fe0a3204ac375185a2dcc3f387a7014a34bc17f82c1261a443c34d86751d1e1d8c3b7959f2a060254b4e84f30a06272c4db8e131c0225dc441886a812b540c3b88d390ede567c04a8cd9109a1d7c419897711122ad439e89cb1c26359c4dc89c10bba2e5ca9b4375985a1a6c3f3910f06ea1dbc98695031d1e1acc3d38d2f0d561dc469c809519b21d7c4448b7305fe0b0422646ab8ee21d8c279850509ee1dfc00990f1000e310a1bac7e7185a1e9c697930d221e1ac474786ab097e0dd45568d4086eb2b6435584bf185a2dcc3f387a705fe443c1ba869b261a0284358843d17112f867ba8e2a887b008c2938523090610f42e58cf095b31aac3f38789221e30b434d850319b211e42b580910ace06bc6a98be100591aae6168b730fce1e9c17f910f0d361e24986950305823a3c56c8503089a21fc3558834889b540c22689ba95b330b45b987e70f4e0bfc88783752b3e1e2c13d8789261a2b642828a8a95b31f9c3c48ad90a113c665b189ca95b330b45b987e70f4e0bfc8878375065a1a6c9869503014a028469786b11d1e5a746a085750ece133c2688009016e2b6469c8f1895b3160c31643758fce4c348879503185a2dcc3d380a51a5e0bfc358869b1d1e068c56c8f0b06ea3c3498d86ef1a72350425f8f19938626fc4dc83cb181223826a0c4f721e245746784ad99a8242f456c4d419c6606bc6a043758f5e097c01e87e703463a3c7858f0d0dde34e41ba89ba889b11344cd4375aa061d7c444837518763c5e29589bc9e233cb44d44b8993362e244e54f0d8f9602d43e44f0b805a15dc37b8ad89dff266c4e08981137e26e478589ba9def21d4ab04e138ede392c3de89c50db23e5a61dd50310e6204cb984ae9851209ca4aac55f143921ae4cd89c112aa26020f5c1f903d61d3a407c76f0fbe479a0c3c67718ea25144a08b23123a4d342ea899d030e269461d838b1c25061e6f183170cee31d44a1893315d244ec2108a5b10d6203c0838101030d30ee32587af029604a46a78c4b18753bae4d08fcd134511b62368ef7030d203e2d8867718ea203c4a24995932a261c4c789891316265c4c9839926b1210600e927c8c7318e44204ee7968622b43cc85150582019415d45bb8b7622bc07086089b4b275418a8da49883310430b4d2b862a) (ReplayFast.packedGroup 6 0x271411c8e5d17d90c064dd8301137d0cf6acf8dae860b3f24a804265808602441528245060603d43f48508848b010c04a8091009a01fc07a87e9006a0a9401e8005264a13543eb8003025209143c0878512ba544c28480112b3e099457b4245802200f402181292b3e025404882450c6238a4132c3c1137626dc4e583011b4909164e3824504ca567c4dc89bb060a27ac5138219194a263a182c305132655444c6430587320c144f787b114550c163648de31269099650b8a4904ca2932181c771224d0a9603f80f50fd20254021803d0252272c4df8559172900d607a87e9009a135402180910ee200f409485c10fae1db401a85270a4610f4774801d125d03d603f804d000a010c04887710f460a9431285c108122ff45a5878b067a03d414642a5812a010c0488771007a013403f812912a6084426a87a31ac2153c33a8a79139509965188a0714762dd44cc407f809a13540218091007a2fc490987eb0f4e2e846b08b39159e117422d8f7100fd09164ed89d113aa27744eb898316ea273a03fcb49048a2d2403f424594be432c2bd407fa7ca0dd2026c095008602443b8803d02520134715807f17e2484c3f58b490cea35943d38ba12b8a2a6c3b684d30012091431882652a0600041e342658eda134c2b283a30ace38d4a104245812a010c04887711c56013401e812900fe2fc49098d652b8a1db426980090fd61e9c59c845b16922e8454d8dd5048a00b4ac49408848b00a4089971280ff010c0488e2b009a1dc401e812900fe18941228b4b2b8a255c3d585f70eda51d46aa42458086024403f86251c5601343b8803d025203d4122800704ca044c1a384790a4a03ccb18809f014209dca044265807a010c026807f0122091400382650c4a1dc471580f502520a9429086010ed601c40168dd50236567c5cb8a8a854b013404a8043012238ac03f8245000e099431282a5060600f4094854f0aee50dc7b880af00e22c9c25f80a90ae2567c4e589bb007658c43db8bf51dbe25da181c007012a010c0488625007a02843d085250bee50dc0748b270ae10a960218091009a01fc71580f50c4a1dc42048b6684cb024431287710fd2432c36042458c4a38ac3b8824481eb025402180910c4a1dc401e80f5048b2a7c2938f710a42028408987a70fd215da07ac6250ee2001c3f381150b0604f44798b9925520fdc38681cf02e501fe04a8043012238ac026803d025201fc4a987e901ea35943d580a10a4a149c269943700122c9c56c897281eb00f40218129012a01fc4a987e9012238ac0268973012a010c0488633007a04a4ae287710eda091454f8583027a1c34954407f809a025402180910ee200f40948265009e571403f823101e9099600e8d652ca101fe026804301221dc401e81292b8a01fc07ac00909a6163a03fc04d007a010c09495c5009e00440488771080e4c14010807f0f4e1eac139827708ba116c3c1878501d2105470b407f8086013c048804d007a04a4ae28407260a00843b8800700fe18c407a8735245219d42a785670ad60f6c016954d2b3e272ca4486c5138203f43de83f918a903d602180950122001c01e81292b8a101c982802100fe550c31889cb01ea117c33a8d0e81eb12ec71380292b5d01fe04a8043012200f409487710b9a03d422e87352b3e26ec4df89cb00fe00a408995ae848b00f401394372b5d03d60218091007a04a43b885cd000e03d422d87a10f12099401e80430252567c00889bb137e09144e542658ee2432c91495890ace18b2122c57f184e0c0207ac0950086024401e81290b9a1cd422f959f137626fc4e5807f005211f4ad7407f8ee22fac1e08300809b025402180910ee200f4094807f0f56484c0268047003a10bc6aa804f00124c942e6823108aa24bc07a42318512294a07ac095007a010c0488771009a011c215842f0012173403f87350f5604a49098d55264a101c28f8519003a0b0420b832d157a00b40b381410462272c36295b7138225d44be8933102a271c89d89ef1c023602026c07f007a025439a92130086024409486330c4a25cc026807f0f461e0c04a80430122189431986310f560b0401e873524261dc40949651060610bc215804f00124c9456b827501d20f6c31086c5137624d470089cb2b6e25f440a89c7174a19dc6c0404d80fe1e8c3c180950086024431286330c621eac160803d0e6a484c20b877102520134b288303085e10ac0278009264a2b5c13a80e907b61884acf86c5139656dc4bc897d19ba20544e3962317da2e9203fc095008602443b8803d08ae011c31986250d7a35940e687a70fd21e0c49287eb009b0254021803d025225ca023c0470e9236c419e4047890a1c34b9c80271c561662021c095007a13340268d370fd61fa403f82451dae415c3c085050eee544c20b80f50f5619d40218b4b0096011c1e1854f286e2c9c5708d7529d2573c4ba897b1266244c731928d1ae5010e266804d048a415ca8980f50f56115c04a80431ed6179c1524043812a091476b8505009a34dc3c080f50f56133482b951308ae1af40e587850cea105c3bb807f0fd21fac01e9629225638141bf959f1382272c4df89c717da010a07ac2451dae141400984cd009a415ca898d370eee1e143c0807f0fd21fac04a803d0f420c142fe86632c525944132842f0eda002407a840702ea))) (q (q (ReplayFast.packedGroup 6 0x16942d5856d096d04b601e87dd144214bc516412b8ee2469a08ec0b5151d033e2958399127d013602686488137013432280430a061fcc3c88043051204a203fc6450516431c3fa82270a0a2f7c0158d4c809b00d401e90a7008f010c01a803d0ee218cc02385050a06004c0268cdb105a0a2493894150d721fec10d80cf02f203f403f82c104de415c1c5809b139205d408e8a37144e08646d5411d8836178a04dca491476293c0b18c3480ff01fc1208cfc80ff026c08e84cd007a002403f812b20ae0ddc2908b2702b904ae266804b09de00841fd84bb0275033e266803d06b2026c6cd815904e2522c13c932500fe33ea04dc76919fa38aa026c7710c66010c02385050026013414580cf027a3fdc19b814b007a04b40bc80fd025606944e5803d006a505428181650a0614140ba809b138d05d64fe8a01173e30a204dc503138a1b2404d8dab144d026e364918712322ad448d8b23126225ac4a187b520be50e43ca95a91efa077404d8a8482cb50545238a39169a292c9df8bac825b010c023803d0ee2013401a8ff7282a140c0ff89cb025a291c52593bf26c904b601e8035282a272c2818505025a26bc79489a11b56269a096c03d006a505428184d9025a1c245168a2b144e132cae9412d806a505428289c513724e844e340cf9c2e0882026c043008e141400985030c661dc401a803d019e385c0ba8785009a0594026801302e6087470b8223033e004c0b98223099a069c01081c50c323aac30e812d1aa50716715915d1771069e0098173043a069c6f9845725a63daca5c41a791ea07fc01e81a70ed2172c6ff81c50d8a186c996874c838b057c34541a78c323aac39d83a9027505960b28adf0256007c9d8404d807a272470b8013282a069c0b980fd1b3a4b74095801f003607f43b481c51bfe540c4e3804d1396013c4f189e91e1236aa0feceab0c3a00141bb90f2838b00f4a1b915d0785069e0d3822d005607bc26281ce834f2274a0a803d1392057c00f8215038a366c3b4915d1bfe540c02691d7176105d6319877114de04fc3fd40cf808e010c09785030a0a00d401e80cf01cf057c4e489cb18c227144df899b138226e44db807b0b621b7c36e80c114c60b644b4896d12de23bc48988151f4a216c2c4834320b220c42a28821100a042c0d3823701cd057e4cd827f136d04fe0bb81751c2e088c09540cf806a00f428189c918c2266c4db807b0462298a03dcc09137d011e02186330ee200d401e830320d21e24145807b008e033c09487fa819f1bcc37881fc808f01ec02186330ee21e24834828b0606133401a803d027e1fec3788d5302be011c122861c808f133402380b3019d08c64b18b232afd011e09e8047099a5c9c294834909e1011e03e804682bf01ec31987710f1200d401e9069051604fc3fd873702be058430a841282bf18cc021807b0ee21e2401a803d20d20a2c09f87fb0e6e102c39c8d530c3a057c266876d2e4e002427883f7264d057e319804300f61dc43c48035007a41a414587fb1aa602cc26680ce827f01ec0218303099a13ac6a78f6b2a46149a03dc04320d20a2c01a83030c661dc43c484cd007a08c409f8265005a07f430c8617027a057c1ea800900f60a7c2b58e30853f002401e8789006a27243fd829f07e21d4433a8fff103237048c485d912de205478c429f801213348e884f484cb0f5c30d81610826129c25487fa83fb0994016413f8462010c31987710f1241a41458303099a00d401e802b027e0bac9548e2b053e1feca1b821d15720cb427881fd07ee357214fc4cd09d6353c7b59366846318cc118802b027e13149544231808618cc3b8878920d20a2c01a8303099a00f409489c90ff608c471584f10b7a18ec9db42659c5617343b484cd00f65c9c05a8be103622de4278423184f6133430c8617027a057c1188029048b514c2784231899a00b408983d90012356c55c867521e2540c27a803b1762266a094c4eb2d8e353a023c45900525c9c7158cf10e35010e048877100863fdc023803d025200d44cd89c91376540c4db827f008238f45d840f58c32057c3aa4043808e00f409480350086272ca0a89c90462540c02680f500823c2413f8bb08463279450b89d10e7e0c54468404d933e3ca44d992751339010e11887f7008e00f409480351396010c4e4804d2cfd08c65a4809081eb567c46889b4809f298c16c827f19510136a818043282a2bf42d894a7009a0b3c92989a6809b2674acc93dd1cbd011e04886330ee200f466d83030512013471580f5008e044c5f5850907fa0f549388008808f013402382450a49011e0488cdb0c661dc401e804700fe00740278230848b01340488cdb0c661dc4a01823100fe024402694030462134c07a8e2b060648ec5964231a64a08c400440f58512024418187710c6620b466d85930a0e004c22c92710012148403fc03d085e011a026c28901220c0c3b88633105a00f4094803509aa090402685930fee1532026c03d1396024466d8035139257344e389c5137e27043648c4e8087272ca8e8e1b163225d201ac095008602442ff803d02520134002807f01ea1fa401a82a5264a567c122826507c6272c4e3830100ca00bc14f82c115d10c0601e8043025201fc04a804d006a272c26a89c70a4e105c19e89c0853f0c144ba888d060226d414f8bcf1382) (ReplayFast.packedGroup 6 0xb4a057c045015e141c73b40af80a20a1c2e186d1002201143b7876d0046400435186a10d3219d411080af17e62fe42828ec513762aac17585f323ca103a122caab1a1a25a4afc40af8d321a8c022876f00a20a1c11085c30da2004401190010d4219d416580af0f0a391c12240af8ede29843e589bb155639fc76280b3015e0bac134826d01510bae2fc838b074e31c40048d0d1d3225a4b7542cb8b861b4400880450ede1f3499a82458f0a4512028c5c30da20044022876f0eda1a8c34c912b0f1e35f4896878b0be61f7434285090442103c1c083e11c4a0142110c4b908fa01465f99334808b01142e18051047a1b44351802320021a8434c8675044209144e589bd0abe0b2a169c5a30f0a169a165c9c713861b3cac9897512f22d0c66e89b7057b31d414f42a5938e272c4e186cf0f6a25d44bc8b4319ba0a7c63a87bb13ce4a6c4f2429f932e262494d898a813b02740638b70848b012c281895f22e908862e180510d4644bc02281a10046400435086990cea09143b1829f062208846fd8d50844308844e4429f8ec627247258575047a19d45b482b700e601bc0cc86650cc200240168e0b07022aac2468795091e25b469389be848b011435180510d42170c89781a11392008c11e86a5200219d45d9824516d20adc52880730cca2fec8ba8009155633642f98795071225a44df83c111de09aa122c051047a2ecc18886a300a21a8489789c90d32008c800867517f608860f689ca834308f42e1819b02363624a0d8dfe808b170c028823d0da21a8c89786a100461a9480086990cea1dcc14388372d72516413985f302ba00ec0228a510fee002415e82b91556199433083111b5a06843b183891c960f4c30f896912ee1e545eb41a1a7260e042ba848d091e272c7258aab03da50345208a15145e25dca198d23170d014680086a30342012c0288773050e2bfc3b582790be613da028c1a100a2008c80086a10d32170c4e586752b3e08843fd8ea714c20914a0689c712f21b3c137ccdd1db626e2122ca3f13b228744c889ed145208346954221ab3e272c02586750a0609bc27c8dd3139217cc97e82c10f2e40344b189551646427412241a180a21a8401186990cea170c11081a0852b14d44dd41a1834209be14481211c85088635089c900a21a8401186990b86088431e82658fda271a110c2870f161fdc11042579496293c5208a231a162812123c2870343567c4e589c9034208c44dd8535048b28844c589d313ce1b3c4e64231a6ea283a0d0cfa12ae101463b287630046400435186a10d3219d42e180511dc644ac2f9960f0eca5ae473e81a115fe05743fb8223939208864e582159556392c66c9593233e26ea0aec36902ba0d8a0f6d40d15562f520d0c9cb139207b42a78e4b042a123c0d089c6842b169c3bb85a283db564c165897480a31d8c350802320021a6433a85c3050e44843bf877d0ef2272c0288dd3138e27240d0848f09be16842d58ee51c5a031c2be41a1834227644aa926313d9068636781a080a31a8434c89cb2b3e19d44e489c7281a25d45a189bf13862abc8e389b91f0e26ea011d00100a600c403881ed00461334b09804b00a217cc27987650efe09d20f6c0710062014c2e187710c4a014466b81ed050e47dc896800908ce14220f6c05300e21dc402885c319ae189401e86a10d3200c433a87fb0f122724284959f1396119c004811b17ea0fcc74686c52b9655c203ac31106c501462e184cd00a237ec0f640718b86085411184cd0d4a014c0288031007a40043b886251f0e1db41108433048e01d459d80710af5088e350803d0062014c33a89bf1392088c4f08cab142e3ccc4d94223a79615643ca896d122625a47a089ba844310dc37d8ca7068d01c680080711af6148c32f93391d1908763cf81a6842b00f435086990062014c33a8215149629344ee89af23fa258c59186132b25085610a803100a60b4a10ac6a10d3200c40298675138600f44e584cd1f0e00f41108215043908863678a2f277e281475a93a8843b27844e78aaf13a9085636784cd1f0e56144ba8979168633748fe8453188e26820f6c579001107167e782031b2501462668439075a5b32018c6a500a6400435085c300a2000c00284d500ea148cabc8bef0ad602443b886250fae18b43b690cb00621fdc2cd83070151014635285c300a20024269919108720e8c5f780910ee218940b382a680a3014c01e90010d460714028823f023644ac143832d03da024402584ea83db046c11f85c30ee22b8c3128dd5099a07f46e681a7018e02da0e2c6a500a6400435185c314a201c427580910ee21894219876d0a3e07b437d931f068d014680085c300a21d8c26680910c4a07f429284370cbe2b846708e8d038a141c074802d17ea031c14a41fd8ad6159c28c81ed805a065c15340518d4a149c29195792556197c2a7802d038a024402884ea838b001c0a0857080a34004051803b2af2014c01e86a30d421a6433a80511f0e140c25b85ab0fee272c0e289b124ca267a0e2cd3d02be2ec44e44053807a272c029900100ee0714350854f028a27220e2caa10ba62b6c57541458cea10e43328a97057e0af4188814480a7400403b803d1676014a0d3c02d0df62f9a0bac57f1d5105962e4893d1b71058e12b84e511263d120aec1ed265d05662978c068277)) (q (ReplayFast.packedGroup 6 0xcba122ca230aa228ba120c173155609043ca89b1276628ba120c9691a1a2aac66c84e31a4a2b0a0b9c28b1636392c55582410f2a258c59181731426285c6568a0e84835c445538bd682e7392c4b48d2304c90216042805104de18fc02280230d4a400435186a10d3219d40b982eb0a062fbc2798d6f1cee00ec0538de502be095c4e58241098e0cf20b9c05104de011401186a10d3205cc13589bf137a131c2a8956111de243c4dc822d8aa21274637858d0a5e0ab20b9c05104de008c34c828b163605cc5168a19145227ec6858a3082e71a64350802300a209bc1458b1b04ae392c33a80f71b22258c59189cb0d32564a07bca21144a287455789f8810b0144137863f008a008c35290010d461a8434c86750b861d8c26884cf001204542fc84e909da37c414583491cee27244cd826b002612fc07b83072b7a02143cb8029004e25a4903822d11de24a40b9931f0d8a270c4dc807b1f6d03de07b86ff15d6105c1228a6312da244c4df89bd137214bc62f424593ce27a429782448693014425f826f00461a644e5833d883e0ac62f4959284df37647c342238f6656d4a424215928207b659190ee80a301441118197139619d434c80230d4209bc10a8223139207b431e87f70a0e1e243a289c7137a26ec4e185350d9e55c2132c96d122616244df4215842a088e15880510d32099210ac04504de0c4431e8223067a0ac402880230d421a642e183490a0e085219ec6a30b864bec6c4835d067a1db21a4c2230c7a0c441378051008a1a641a4835d291a3e6210ac21528d90d763b290010d46170c97d8d8905723b340399482869318f42e189490f120d5c3fb94091b122ecc19ecf9b152d088e158826f00a2011401190010d421a642e1876321fa18f46648ecd074e002401b83010a0e088a10ac21513910c0631e89490f120d741ab80a88563065c34c86a3200209bc175805100461a8433a82b085d71fdc28180cb1fb90ac61588a4b149e29045119433140a0bac51742b18562272a175c5551c72311a158c9c7137e26e4158852f155e2872158c49d2c024b0a137c69900a21a840228675138e27244cd89cb138626dc3679089130109164f985510e5d03de00180072ab200b4563826e80a31ebc07b825f0d42008c02880450cea2aac1229730855b28bc06089f284df01bc2e9426b9a9227c2120c9a523fe274a0cbc63d0a0a0ecc00881759ff23e1a07bc04501ee1f7c0ba828d129d05d607b87df00a2008c35086990cea272403d89c71d4226e4ab088f119ba26dc4df833d203503de028876f00461a8434c867514c203dc73887cb0a9e1b144e489c7137205d450e8ac5145105d61e58fb512823b6a07bc76f00a2011401186a50d421a642e1831102ea0c84b768325005a1bfc3e4854f0906271c07b86730eda05ec25f89c90ede2984ab088ed11de223448781970482269c4d2852f19090906b0689b4832f2684b0689ce82eb1dbc5308051008a008c3508675139205d4ade87971d420baa0bac76f0b862b1c37f87c90906121c57586731d4600241568df880a3011453e8051051a427a028c045015e29f43ee876f2002021c35086990cea090483140458d4a400435086990cea0114028876b047a08fc0ba8a7d17de1dbc3ee81a30f5e021c12f82411cee18f4420854f1372321c0cb896884831ebc12f876f0fba141c4db8c8712d225ac68688ef19ba270c4e389b91376302c2a791950f921b14453419791de557a0bac051047e0904004876b200205d40258c2e82eb1a84028823d008a1dbc0ba87df298631f459f4175937601ec4df89b51392034e5ed89b680a301143b7802320021a8c35086990cea170c368876d097e0044028912f015e065c40780d30c7a09bc342826b15561f24736800906f60e047fc840f0f0a123c139803b137e0ac40ba8551131628244f38d1f16fa316a158c9bf0b0e243c1588d0d09c6284a158c90f1222343466e84e3136e347c4c4426f8b86046c40d8e452836051a135c6a3225e372431e90010aee121c23e8e6d2906103a069c051008a1a8c8978197015e170c3b7876d097e008c350867501a636243e886850a9e2aac4e489b91386337c60540d381a61a8c34c804500a202bc25e912f032e170c3b7876d0da240045658329064e1f0c40d802d1cda00241c083850919034e0228051015e1a84351912f032e203c2e1876f0da2008c8008675105e1f245658329064e153c40d80d3005a1a142418aab0ce6272415880a9044300ec30f8bcc832f1c0437f8661005a0ca415b40af8ede1f741658329064e221a028c5c30da201143b790010d461a64028863d0bde3b8c3c38783050e02bc09d80a5014609da057c6a30046170c3b681a3240e1a8433a826f06021f2c3e48673016a065a028c5c3008a1dbc3b684bf0da2008c80086a10d3219d40288287015e0884180811b1dca4bf416089c7139209ac4a289690f3626dc4dc89bf067b14bc24e8d1f13150c063b684bf0d0a2aac4e4879505d725a4135c8ef137e26e44e183cb04d509be2e180230d421a6433a86c50e0219840a382eb0d0a2aac4e389c90f2a09bc4b542eb823603ea110c0af00a20a1c2e180450ede1db401186a520021a8c34c87dd1cee068c28184b71dca481c11082cb8fba1dbc73887cb0e0238ca110c76f050e1f740d192b50ce61c043e3802d018e) (ReplayFast.packedGroup 6 0x65628185070fba15fc2db87af04be065422a838088db27244de89bb13023bb4416899a88ab540c2328980870317fc3b7887310ea0c6e80b9560832b02543b7803d063602544e489b9137a26ec29a8195165631c41cc84770f150c6e2db89b50f5e097c01e827b06360a1ca81883511be26ec4e4899b0657422c4de431b939226dc16489b9137a26ec00681950a6a0bac5958b431f8e31c43ce82390655096e3ee924104b5098e980825b9c6639c20d5c7dd0356161471941dd8a0e191c73b41d7923a0e020b8c139133d040610a8c7481cf38f44e089c501ce040426985031386431c00881d713961b640b889b9096633b47fd83c1071634c20ebc503218e260426989c3262e166c0ee909e82e3040428190c70022134c4e186d903ae45a4496838b10ea353c8d989bc82031fd44df81010ee218ac5a4872908ea2cfc4c0827b1372266c03d800d021258bc48c892112462c8c48988671112054c0ab896103aa26d42b689cb0f522e2c42d831a8203270c4df85b10202260432290c7051601fc2828d7d0d8a26e442f89ca8203270c4df8101137205c4476825b0c02272a12dc03d216e26f20eec9b52a06266c13d8e1c82e326fc4e1810103ba26e2080d31b0a0a41844e582871336180448d962e81cf27044e285b11c7a26dc073817100220a344c08101137e030412e89c304b626e4321931b0a0a272c300891b0bb60e2c7fc84f084b726fc0ee8601139600f420d89bc83bb26fc2d8891b1686176c2488795071e151447c4101930200440804195801a096a080c4d30a0626dc08086430efa26e400689c30afe26dc2d8871303ba272c01e89bd032a096e4938454832b1e4c48d8b430bb61e5c1c582c100b613c42c787bf1bbe1cc40ca41dd879632dc18b85a28203134c4e185030b6234844e586d92cbe49d40eb89271582246c4998979230e194c3878d8b215204040ee846c83af1b646298bb7078233b44dc417181ce09ec4db89c513821c4c26c8e3d02961914144899b02e226fc269809b0a06300c4e189bd1a421b6426589750d6d05c616c85b101825a1c531896912d625bc48e88831ea624dc40a85db020637ac8f5834310ee21e40eb88690ffa0dcc1b68c2304b5039e4db89c1138a16c471e81710c8a039c4e1813f137e098c28285f284c71e3c6908765139640b44ba8b432376129209fc7f30a061e42073ce3d138205c432289b70f261dc4269866904c6256402389bf1396266c00989bd1c9604fc16c852f025e039c1544171936e26048f7817104c6266a0b8c9c502e226dc8f7899b138626e44e285b1079617cc4df87f30a06427c64489cb2376403a2f9c9b9138626dc4e280c1083626f42f981be82e326dc321931b0a0a25644e5878f0f22270c8f787650fe61b644cd89bf02e23072300c975205917ce36c885e8bdf190c25985070eae1e4494284de83c718240f186048bcf00742f1c4b11df9172e0688d4e8b470f2c62984fb925a2b04464897909f634622cdc76f0fea490471990668b3331740be45939f8616322c7c7e11a8a38cc3e4458380fa299a240c487090214822bdc74f1bba1c422bccb11183915c601e8a4e86c31fe457f836306c2032c11280208adb1f8c37783211b79159e4dd929b137915963b188228ac714e43ca454d9102180c6b1452985b241f2292c7e9219513b6403890c89ab1fa488644d38a0641e2268cc5f08be2442262cdd91e9112f631285050766104420a83d7024912ee2818b40897317dc091811b05391236540896c88f3555ca4e44758a0a3a1a1c2ce2d0709119e10680c11296253448988150b1a245467482d585aa5b0222fc283001a17045a886b51d7a2ef222dc7f7219511662b18b5c8447155465f822288af305c55388d288ab1b6c1fb44538082310a1a8c52b06a110f631b8b08824b0ecc79f84b9173617f400f812488671d14530442b8b8a517220dc52f07f5104e297840b9a76102664c8c5e880f1f743b781de87f7154465a90b687ef0f2c46188ed161633da1f8c9291d0a2e3a1f0c9692c8e15647c443d98ab22e9a1e9c7e917410f1e2aa852b0986234c4bb8d0d029a13821e1c5510a6a349469d43a9a7ee15021d1c7e903bd088e2aa8222871312746238727232a07643ff43859ee215da1c0d0330bb5041e34681071e1d0dfe71b811b0f7d0df636b83170f690dce0d485dd0bb6040c1c8435da0022d5a1a4d09f0aed0cf65658373028d0cbe3df876c860f16bc226420185060802175c03f1075025e238809685af025474142b38dda2962156c03d0fe10a763df8bee82cb1be40b24265800e33ca12bc4cd1601091603c82b28483134c1be42058df231fa041c475006901ce8768034801301cc004406d80da002203cc079001100de01b8008806700cc004402f805e0022002c0050105000e00180828313262c29a898882e72f8c4f3404580461a8434c8675008a0144042817301ca27240c48c5d1336272c4db8a6312d2343416b41899396336419e40e58cea1a643509001010e008c0228051010a192c0b98cd90c7e39dc53e82cb015e141c0af83112a062cc44e495bd0f2e25a44b1896f1a1a220c426888b102a26d44dd829d067630b407282050416062443888292356139c4d0417382e62aac1208a151412279450587950aa22592120caab048209143ca89691a1a33642718ac3182a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c5b543758fba1dbc02b878d03ba0dd453a8f0d209200b4191828c86eb077402b87dd0ede1e341ba8a7d05190dd63ee876f06c606ac18582f783ba015c73b86430fba1dbc3c6827b136a270401e899b05ee505469c84c7106a2464a7f85dc85ef0bdc4c543638ede1f74a81830b8f961f241938e3283571f743b780570f1a09ec865907913820c2c0a581ab136a58d401e899b137a27144e39319098e272420383748617015c73b863313010bde5118a212632287a12fc323064a00b471987dd05ed028607787dd00ae1dbc81c81a30e6a025471987c91712374429286a90e15015e1c089c10fba140c02b96350ede0c2c1088381014226ec39a867500721ebc12f8507032b00f44dc89bd138a271c4c083991a8600342d88c0d1242248c01f88131192219c6388c3f0a66434c8f18bbd136d02863ee8057014206541918e33103d065601e876f0fba140c28387af04be0284188819500ae58d4185803904220e04ac889b7282a26d44dd89c9059212941b1899511423b1a1c6c23f1bf90e0602b830b0072065405085070fba1dbc09586250b820a1c1c0430b80ae0c2c334827b0c5602541c68195136a1ebc281825f0a0e1f743b7803d137626e44cd846d162e2702185c38d00ae58d428185070f5e097c4dd89b9179e27144cd89c100820c2a1c6c0572c6a065405085030a0e1f7409585c1071a0fac5f9828d08aa27242c789c688ab170431286ef0c5e3a340ad945317e90fae2e086250ede0c8c5a48584871b015c2e086250fba04ac0ca80a10a0e1dbc04a88f707032fcc547811d015a0b4c60084b686c72d0c48d91990b22279217bc76f2511015e0ca89b50f5e140c12f85070fba015c17b88c311da249cab0854f06c655842a7876f007a26ec4dc89bd13860f2c2ae8381130200341f5838d1d0a318c305438182963a9c31f8b4702be11b21b1c19501421f743b780950f9223dc0d18eb124610bde02b8195136a1ebc281825f0a0e1f7401e8b43137626e44de89c305ee271453e89b7251e3ac44e442f7807a26f47e383812a0606ce74e89c880af27042818507007a015c04a81b3165626e44dd89bd13920e646b841b3812a1ebc12f803d11da55842a78bd1138a26e44de89bb05ee272202bc9c30a0e140c3d7825f032a271c3ee85af137626e41cc83cb0366230c49383e707d6334402b871518ad06ce2d7891b115e304c6a19503221a27220cac0af035606cc0ca80a106520c9c01687dd0ede38cc3e486f50d8a11fc19085030a0e27041b187351aca401c2d343678732303a1b1ca1514822814a0a86ad22d106ce0ca877b139106560508329064e00b43ee876f1c661f2437a86c5015e0c840d587af0a06097c283803d032a06cc4938b43138e0d8c49989c50cf238644e389bd0a1a32f21b1c793147a08c465e41b381420ca4193802d0fba1dbc71987c90dea06cc4e3425b97ba28420d9c1ab015e15b44e28d9f138506564dd81951402280c4fc86792ac214d466f419586c646f40ca82d927de271c4dd825b1a2655844e088ef1d4e533c0d94195832a0d8e77b892c832b26ec0ca825b8f2608c429a8bb7143d06563cc84d712d102863d7850304be141c3ee876f007a0b2c0ca81ab0f96096c73886c52216153c71981f52ac226ec4768b43065603bc11e89c9057e0adc050800500060b0401b876d0b5a0d8c8ac8a3f1b6628f21b1ca011b66280a195c7af04be39c42a7956111e22b044768b2b13760b449f794b325ea308418dcb5f13810b463d7825f2ac223b459589bb007a0b4419584ca85a31e4c01e89ab141e08c460b93c911bd065616585030a0e1f740ca845505a2098c4da87af04be00f4a81831b06ce0d8c2dd89ab1dda283a2ddd23913890d8e50e9239143d0c6ea8189b50f5e097c3b7803d04f6168c1b18ca325d223b418d436393220d8c91c89868b470a044cd458f8f2626d43b7803d04f61e1c236876f007a052c1b1858f0b371d6c2c2802b004e0504316828506ee3b322c7c367137a163c50693191345163e29a84771dda26a22c2ce530eb50d9e4fc89a11dda27da1b1ca1f142226b44c982811dd90b4616589c50ada1f7428182d108aa1e4c0ca876f007a19e44e1821106c62cfc4dd8367137a260402d89b70a6a117c4b5879c86cf270423b853513790d8e2818455007a18944de89bb13820bde29a8476845703241b1836705ee08aa2b6c50713710b4622a8195136a0b2c3d7850304be141c3ee803d0bfe0b44ab0854f0f9e1b144e2856d124e444a2b6c933165616dc33c8fc70caa08e40bf89bd137226ec29a8de885a323c4560911311e22b044768b431656287c5008a110a6a0f2c2dd8de905a21a443ce44559392115413182cb0f5e140c12f85070fba29d473886c50a9e1e8c33a9561137623b42b68c59138249644dc456daa0652a445744cb935a16dc87c44559386098e3ee8262832b26d43ee819508aa098c51f44a5944214d45018a45146e11de1cc867f18e2247c70844558a0e280c01e8a210a06284c1658a450fba17fc2db845508ee292ca0a85351ea911de53a8e710d8a456a22ac2cb148a16dc2838a03007a28842818a130f5e097c3ee84551f8e0e0411a8a4b18b226ba22aca0311da249c605854f2cfa1f3a1c0c53516562d0c7e382391bd20b44343879c832b0b2c4e28381032a270a1c0c7dd1689) (ReplayFast.packedGroup 6 0xc8c488890b19ba2c8c6228b8b03fe5952191c58d1f5202e40d28e3a861725ac4b68cdd122631141048fa885ef00f4524848d0f290b2e16589c485d314bc3ca855522be25b2165c2cb13910b9e2a88f810a590b2e13189b90596271c17389bc85a3289c16889a685cf0a5400289be85a30a0498c42cba786272a12fc503207106b64f3852f13e50136a7489c7035a00f402641ad9fa6290a026c04d04c6271c165825f29d206b45218a3d143a001456a82958a5e2e4c65e41ad8c7e1b1c50f8fd3000a2b54363899310560b2a026c263138e0b2c12f94e9282a34e4324804d02960a5419b82d10d8e3f4c51a8a1f000a2b5471181ac85a30cdc69c82cb148628cc50e800515aa14bc0d6cd3b22c631441cb81ac852b5054165825f29d20a545218a1d13da001456a8d910a5e102214ac6c71fa6001414a8ad4859727fc3638a00852b28d47118a1f081627ba131c9c7138a18c41db425f9482292c3638a468477150c2a2849d1236250c64f8a76832b0654619831117922d6a107c9c7138a325c4e141fb8c4a3a7a0fccaf5084d07d6373866c83df07bc7b68523156e149a0f7c07d15750776364913a83b33dac5d5416b82d609d20d6c49d12d625b466e89130e3a1c9c0d681d9150a083c7c0838910ed06e64698c83171904961d9863d0a0a1054208847b024906ce5ff821683571ebc84e855f2b3e3e1470d4195899a596c61984310d3a149c11793d682db2a5c5b0416b989a4c9209dc5c7085503364c089b920ee26da057ca211d7226ba050c1b900af26dc4c089c3138a533c8b7951a800b02bc3ee876f00ae1e3401e87e5027638cc0668327101e07d405080cb06aa0adc00282ba81431f7402b80af027638cc066880f03de5a6c9b6832706ca0ba417380a111ee29f427e8e770c7a1dbc21e854f139240e416880570ede02bc81c80a1053a481427c413b94fa1f743b7805701421e3427e843d0f9239c4918834d0b51033602b80a1015e1dbc81c8a7d0fba39dc31e84fd1c660c8c3e586c51386540c01e89c50b6e3a841f489b8815f028402b8e770c7a1f7427e876f087a033405782cb01ca170c5f9940b1c662e22066c7dd00ae028427e89c3136e028402b8e770c7e260405080571cee18f44dc89c50142015c3b7843d019a06cc3ee805701421dbc83140cd938e3acc6cf40a180ae1f743b781950142033481c813b00721c143818e3317121f3209dc0cd0fba1dbc02b878d051239dc05081950c921bdc3998e330b4103360ca80570fba0334382870304c638cc554802c819b065402b87dd1cee033473881fb02761bd4399816d005904ee3ee876f00ae1e3473b80a1032a19241458ba9171103363ee876f00ae1e3473b80a1032a15bc71987c70e021bdc0fc81f50c920a2c09d87dd014227040b580cd065626d20b5c7dd0ede015c3c68e77014219240b58d39032a1b144e08407282a06ac1c584f10ece1dac1ba41ab8bb6246458281aa827700f425f8cd909e613c4950936d027506ae9ea89c2800b001454b40cd937634e41479503138e20cc55a89b91f9a2712050c295133608ec3ee876f00ae1e3413d81dd035606540508e330e021c1437b856f1382097c4e487a5019a1e9c3ea8ff484771f7402b81ab032a028471981f50f8e15bc11d823d056e44bc99e84ad0b550a56124823b8fba1dbc02b878d03ba06ac14641b9852a26f20d5c7dd00ae1dbc81c8195014238cc38087051a7227043c6827b03561e4c3e28407070226d4a818835137621fc4cd8e4f037219d486c41b990662ad4b548efa835706540508e330e0a015c3ee876f0f1a10a481c870103ea07bc37b87c70ade00f435c81ab2a060bda0d5c1ab152e535c0dc801d01965a6a0dcc00521260aec256952083570adc15f82e9000a000c01b88a88143065402b87dd0ede0284b2e878d219a3a1c3e694ad094e48c2050c195037207ec02b87dd0ede1e340ee81ab01420a320d5c0570fba06e411d87dd0ede015c3c6827b03ba3a1c86681ab138106e63ee8e708357097c4e4419586c606ac3ee876f00ae1e34144827b1cee40e418589b5138226e44c089b7001a06544e48455137611a44e280e70b6219241f589c70bfe38cc106833503a225a44b5896f123a21840dc881509223b047af885488d327043ee8057035606544e4803d06c626e43b7878d051226040068ea11cee0c2c4da857f2c6a19244e187c90e2616bc1e5854f11c213fc660823911da23c448d88c7092230fc1f6880108d2236c2514455937200f44de83990a6a31c423b88e5138a231cb1a90b31385065601e87dd00ae06ac1b18ea10ede1e3414489c1012a1cd4203910d0cea06544dd4381807a336420384c714450d8e3ee876f0616015c0d590391cee1e3414490cd0c62270413d825f06c638cc0e8854f224226d401e89c3138e26044db89c91d4216bc1068735221a19d44e286c719820f04b9f884d1df625141c58d770e410dd607d87be86c734544e4425f936a097c18889c3138e0b2c7b3425f936e097c4e383358d12466212fc2c912de20544e38335067506ae0d589c306ea1f743b780570f1a39dc1b181ab138200f41c0828b0c92025412f82cb137226f44e489c518c2039c57d89ba870327041ba87dd0ede015c73b8363061600f41c0864507d6153c75085af25d626e21f5c7cf17e62e221c0c7dd0ede)) (q (ReplayFast.packedGroup 6 0x843a0859f0151027631e80110a0e05bc0b185c3067244bc0d08c6507aa00cc01b809c82df12b41d88414813b1024897816f0572008404e80a882c7170c028863d0bee17d4091811b03120ec401083a727a2058c897800916d1058e041816283130244875860e82c726d404889cb2b2227244db89c702c626440c486cf2b81058e10696010d1503ce3b885c318ca1874746828501e61844abd8dfc81b3241c1d883a70619020e4e5863d060a020c23d8219085610cc2ea83e319b2392c5cb846901b228644c68a0b134e2b0c87785330a6e25dc686888311de058c1b58c2081b33c5c5cb8a1313ca28444c489a3141231ac10680c10a6225ec4be8467122620542c68ebf05aa036223dc5c31e3a1a8448385f5154619c2236cc710716161c24c8f8c86df25ec489897711de3434638910106dd11a67258cd9002211a450c8a0b134e306487744698f662a9c22ac7b312ee25ec47789130b12161c27f848f0782103c1c584e1197110ce32e8305136a0004215c63d0fd223dc1234083860a020c10b9408860b18f407783052c4a00d2182cde718b218f4077842913960864ac8959f138e0c144df897912f625f466e8913102a26ec4db842b0a560364106898a8857392c63b44298b863c7435093f70bea43ac1d883a700564394186442581222a7c5714213842634ea205c76d07aa2a5a204c8472649084e212896883ab07543498695104a20a443d821305b2421c40244078d120424490896d129616cc2ee8eef04c636fc2da96e487ef18943f743eb8d46400457f83e99d2e539a1ded1f7040e341414643b7879622145bb8ac103c60fda058cd47163d000e058800283c308f42e881e1191d0e2611e868503362a4c6f243818fee0002186c66d0ce2121421d4247848e1cd48658365000a0c341c48090861b00144e58365138e432cb0089bd0702123c18689f3132e083410a430d8a0e1e24865830d13360edc66c8365000a1d8487790a71a0626ea1dbc365000a141c1df90a6861b00141b290cb061a0e2621990a6861b43bc4db897516860b6483e89ba842b085439242a5861a0242123c675070212b4283879106ca001486587891d261d94b3490a70866014404886bf048e0a940e081cd18210e0628380112196137a1bac02b004e15f21b2c4b30fe6190c283801119da10541bb85e706ca0ef426984de86cb1fcc3218507087a12247494363812202821aac7f7168d0d363f485650f4e1cd422e8ff486570a246f841ff8866253c3fd82870516004409241518506252a026c219009a00144e5404d8432272c4df804d02a22a744e3803d221226dc4de852f0655054e32b8968809b05440a98a9d009a1b140ff834d0e1227a44c6803d101e1f7c17b8a19136a11d44d385a31dda282a1a6c219037e05440ff8153153a086402686c5069a14bc4e589b7101e1f7c17b89b508ea266c79989ba869b28944f3880f0fbe0bdc4da8475134a25c47998a0883ff07fc01e8151137e3d5c1a6422d8ee208b494c434d938e05444df832b938a01ec4b28cbc82a31b140268a9d02a61dc44e4832b03fe34541918a750fa6141405a878b0aee00ac243811325be054423e85cd028605842078ff307790cae0a98a9d0432013436285c11d1a0f5c16889ca864f3e3490888ec85a31dc468a811d14e908b62828f4907661efc0748bf482a7271c0a981ff0d8a2a7416889c903fe00f44de86c5138e2a740a981ff05a226e411689bf0a5e5312116c03d12da244c4de822d137d0b463b88d1514ea1f4c2a78311016a15dc0d180ef137e266c1688917136e2ebc4dc42d1902a26dc7308dea85070a0c00680c1093a20fc46480631dea00ec61c423b8c2e18641e0812f064d054e10c804d153a054c4e587710fbe3aba0a9ca9d02a644240ffc2191395054e0268a9d138e08640ff823b139626fc143827b13721b1440789b50ee2054c7464295890e34520a9c981093a1b142e08619025e0f0400683ed1186232c5a1886702a6055407e871717ea514c243904b0ad2272211dc04d153a1dc436281ff1d1a0f044e38219213235f44288a4f1492281c38489990d9a1b2c24e800d07da231c4628911128a327c1738fa9144a153c495852083ff26e44c08219009a07fc4e582f7133507fe4e382190d8a092411d8a3b144e28d401e880f03fe286c4da8295147108ee1248219137e08ec4e581ff83fe271a11dc109138e086411d89c90a5e27142d88c50847708ec2b88a228477042414086c515ce26d44078a490d9a1b2c2d88ccf0476314214ac29505a10c9e1f6886518f10c8e3e9878885ef0a1c6be42198432271a165c55921b6162438a8d2312d2471a131c2090d22311210cc6c9138901364e293c3009a2a720ebc52b1c11013631889b9138e01344e586c514ea1dbc3e98f0d1a2a18cc31280050aee075c4df81ff938a27044c086c503fe203c4cd8c7b136d07fe2d187d32a06266c0848ccf12462224730825283af00ac3e98cef0f4d013616581bf2786013431282cb007a0864a0a86b904c618cc5228a4714921b5c36a81ff1456172c39f8217136a28044c9810787324a042a3854905ee25a448e81d7020e208217bc7ff192507fe52282cb007a292436a86d7009a189410c8a470c66264c1318a010d720344a0a857f1caa0bdca7184cd09e215643c387811bde3c2418587970582) (ReplayFast.packedGroup 6 0xbf62ea8b77046a092414783830e7a143c72b42f3804a191417987f316390bce3d78e4b1f2225f440a833704920a3c5b1427f96ee0b3ca3841f58b9207d2118c0250e262d0c603888d062a4fcc0478a6308a219d411a8ef916ee0b3c3c9827f160e095441480fd12721a5c3258e3d1de60bcc26c84dd0122399c11842f39686298c0128713046a223418a8ef9180e11449f9808f16ee09fc41489390d2e2c1cb06864f10a6036c087814b0032240c5a18c07111a0c549f9808f14c6114411a8441115e15fc287854a804b2d0c5318c0708a2223418a93f3011e08d477c8b772c1a20a4429882104fe2c1c06d802501865bc2177c03b04fe095216ad0c70c8a0a2c113850515210b4e28788ae859300ec12c80fd0a8217f42e18b78857b2d0c65840c38bae030a153ca9f28c63ba4293429f892a154c2c341638b86058c2a042859ee215dc290426d93be1e64527424b88621a9caec4247953e029c6bd8439293906ae03e856b167506866698ad11779062600385d1061905be0e48cfe81db13343b680ed2a163d320b1c115023e0084aab8b3a826b027409a8631214d04d604e90a7138e04d40b18e4b1556028404e89cb139205040b7817384322bf493589c482df27243b88e4b1556272c2e49393071a05bc36287b3138233d44ba416f8b92102430b861907aa00dc0a18f6d03320bbc5494141a4962f4c71041358142058c04e89cb0122085c3b886310812271c19681350d8a08642e484250c322b8c0788141263e19b40d384310a3e146436180b7003603520b1c9c7017e027400880a10c62432c20487710a0e272c0b186c50432172430c816f042e10941968ae302824c7c0d383090a3e146420a859f016d05be4e581630daa086436280bf013a028431887710afe0f8c4db89c9137633640b7897512f22d0c66e89c10d120bf414f416f8b9218644de84010b92157c29a81ab1c421cbc0a1841703320a9a0b1c09d0142272c4e48135056a26dc4ba8979168633744e08689057904d64e589c92b22085c4da959f2b6e25d44be8b43102a26dc19a82c90b01046e09a86e3062e45aa079c69322c24142050c09d01421fdc22d8ba1214d02866f380a0818f1a243ca896316461ecc0f286d514b6233c06384430726109a063c1a922c502860508631017f027485340a1813a379c05080af8ee2429a050c09d1bce429c050809d1bce1024057897711de02fc362807b12ee23bc2e48287018e109457191e1097e29c430e40c79556272c4e380c70076539c16082a91391031e5558cd912ea2d0c4bb8d0d09c62f1c50a8a091a76283205fc4090b920a1c30b8619078247842128cd91c9613fa057c4090b920a1c6f380af0d8a185c30c83c123c250ec212803b1c962aac5e089ba815f01ecabf40a1939602746f380a1081201ec4e59415043255fc4ba897912f6337448980af132e292c50a8a47145e02fc3408f02815f2d0ca0a828715fa1e548dd96fc81430244725941509422f2c55590431472292c51183c7148102764e5863d0106015c04e80a1015e031c06c8e4b15562724ae7972b12e903662838682818f015c0508287015e336431e912d013a272c10c845b1c96342463240af8c7a028402b8287225a020c04e89cb0122170422d91f718ca0f041f983311af1028602b80c70106027400880570c7a272c06c80a108b6392c55580af1426369c50840af8432392c3d9897712ea34345a186b3197a02bc51640d98106027400889cb0c7a02844cd89c7137626f44e1853508ad027602b80d9013a031e0488217018e26d204ec057013a03662e1863d050e44b406c80510bee17d409183b1074e396c57f83e90041036631e8287225a10248fb8c6507aa0fcc1f5886e813b02b402b87710b8618f406389b5013a3a248008ecd18ca0e9c1f995e300121e248fb824b0601031e0008381219502b631e8051013902865118a4b148e42fc4bb8d0d11de5c44aa08db715560e2c1e0909480db157c930405780da020c31e89cb13360a3409c89b5042e015c04e80450ee204ac47187fa813b170c2fb80d90be9015e041806d051a00444e5809d0a0e47dc0508057018d01b604189cb2b2201b410c80ad042e26d4acf8d6912ea25f45a18815138e26dc4e482c91b660cec1068992818f27241b18a20814327240508a1280af272429a8057138d02b604189c9138e272c20f806d1396386c4ba8b432e3a029433c8566814b287c29a8a10813b086431e8aab139233647258e1b12ee25d46868b4308aa271c65e8a2a80db18f404189cb0b86058c3b8840900da1fec3c4878b014a02744da83391d1231941ea83f3034200dc2fa85f9200209a47b682b9015202b40d3409d939202744dd40a58b86008c1798424813b2aac7258cd9233e387a036c63d0106058c20487710b86272c04e806d023617dc6ea9001034e00a406380f30c7a170c08d85f7006219d42fc8007136a1dc44718e9505a6153c70f89751686159c4e4406d8c7a020c04e959f136a0044283816f02c61dc447182470812170c4e5842518ca0f541eb92ad014a068413b818902460084036802d0dfa059c3368675139209b40b9841f24c509b6acf87951b1a258a0d0c5c304da3a5c80085f6831300440b78409031102962e189cb058209a42fc85f71d2a19d480080a505a6153c80689c88313170c13b812327ee))) (q (q (ReplayFast.packedGroup 6 0x23b4299891b16562ddc82242cd8f6625dc6868aab19b25cc2164cd3b13810af629a81788567172430b97190892259a151c9b52b0a25d403589c8852b2354213417984b227220bbc35902ee05e409e92dc84ff0ad410b95b684db17e41bb8af084b348944e042058c66172437c8231139200f44de8005221200f4750807b136e26fc29780c10b1224345a188ad0a26105c6c88675040908c63b88617052a0b42116c641024209c43b4942483eb0ae40048020829f189c23a822d0e56053a0dac2fb1b9d03b675886a11e3a17243b880950fa607d423d8907036a29fc076805707ed07d63b885c90d4217d478e80ef2c4a3b3a0dac6a11e3a1724483866d0dfa32cc3b885c90d4217d430e83f30eb506b6a9e856b0a4505ee54f847882e3170c2f5412d80ee07ba08ec5f7022a047c14e4113849e34da087c439152d030e1e58ffc814b170c2a0406b814a01845a191fd1c7a02bc002888d0cea030c0358689144e3e7450d40c38ede00143ed80c2804b02bc0128b43059e043c512907d142d043e0578b430f2600140fa40c397a21ba43e58311016a58342bb817b090619ba030c061015f00f4052c0251395018603089bc8133044c08e4061859e00940308099000a0af429789be81332d0c5958793144a09b428186af142d01ae5168f9d144101860128b7716860b3c3c9823500c201ac7f4878f04f647f43cc8b0704aa19d407e803b0bee1d9c2e085c309e602440528aab0cf200143f98a4c80d702bc012888d16ee2d0c1678793046a18dc31f89cb037e47f43cc800508a2030c0968db31e9601ac12a924d035a27a2035c7990f262aac01d809909e620a440487bf10e2212406b956b137e2c8403540c3815e01841249062815f2ddc1678235004a018404789cb1a0e09ec12a803b160e03f43ef8fe909fa001401e888d16861e4c8fe8799036a114455582cd1052202427c84f310a621242f284bf0ed61efc457833d018603ec0bd82a300d62c847a38a28811f0a2c6f840619f3200965bb82cf046a023c030850302e2095401d810f00c200943fb80af046209245a3958a815f05c403080250fee023c2818b77049202bc3c6828b1bed02be11887af0f2602ba0b8c061004a1fdc04782310a061ebc3c9827b0f1a1dc485385030fee09ec3c8863f01b50096118802516ee2d0c167824913e247f46d986890cea27bc4f585c302be092458380fd0bee18fc0b84231811e0184281802516ee0b3c11a87f304b209fc4f586370f2209ec12a803b046109fe030808f09a6009412c89ed16ee0b3c11a85af115e140c124815f04aa131c01d8f4d13cd0966030808f0a062ddc16782350492431c06d8255007637dc118c503087a043e3b184f281b709242d1898080c326fc030808f004a22345a182cf0f2608d46df91fd0f3219d422882310baa096407e81b51a7e392441488530882052c16a810f035a036c7d3936884b301841188b43059e47f433a8b21011e2ddc11a8d2d04b200ec4de827b129e092482b83b502be18dc3fa93b1044e1102118c9c116860b3c59089bd168647f471e82cf0cea01840478b77046a0a3c266822f0462096401d84f709e6034428283b90b7a0acca7a801d003e0a14a5c8f71091646c40ce84b484632d0c8fe82cf0f32236432584511b7e2c844468235020620a4404887110925a0a07bc9b705aa2602030cb4300c254ec4e3406196860b3c3c987af0f3247f42288675011e13645bb823500c203dc5148a27145a07fc6d98f4b088227ec515863f0b8617dc07e82590132342c48040f780c22d0c16787930f5e47f433a808f16ee08d41478b21138207fc220863f01ee133416484f7076a0eb411885c302c617dc70794371e2508c65a194cf23f901864df89c1138e023c1678b770b822d0c3c987af23fa19d431285f701fa34b411a825903fe2c841408061299e07ec1d683b5137a260403d89b902c6127499c858d1d1a31a4485408f96ee2d0c16782350492023c0488231137609fc83a8a270b8247f433a854101fa2b0c12c427f846209fc5a1953b05de1fd45a182312a760bbc2ea808f01220b3c3c982d30b923c1a177c7932a2232c2169c235059e2ddc047809113762d0ca9d82fd0baa08c43b882cf0f260a3c8fe8f070cea1b9c2a6866c846309fc04780910ee209243fb82d30462283422d8b490c4a17042cd423185a609fc5bb8b4304921754a9d8a130b3208c4140898885a709fc047809116860bbca9d8b7705a61fdc11a82cf05fa1dc43c542fd8c5618cc47342ef84fe023c0488b7705a61fdc09589c085a70b3c11a8c1a84ff023c048802516ee2d0c59582cf0f2608d4124828f092e279413f953b13e218ac3f982d318361e42169c5071e2a278a13fc9e501221dc42ff8b7716860b3c11a828f13d63b542e0827f13e247f46d9867513de07ec2fb80fd27ee34b4a43827b11c509fe3f98c1b0e5108c6167823504aa2c1c12480412a6d023e04789bc83eb2aac658408f93762cac8454025911a2d0c11a8a63062a301c33a960d27e605ec01282310baa38f413f81f5011e283c04885af05a62822047c315111a2d0c53182ef046a4fcc603850b011e114448242f38f1e13cc13d8da085df08d45a18c0714c619d444683152c1a05ec01282310baa38f40fa93f3066e2ddc16782fd05e61d843b1866d0ce21bac87582ef09ed) (ReplayFast.packedGroup 6 0x1fc3b98000808b01d401789c70062039c3b187610dd6011484b97032e3e10dc34e85270a42294403b8d6f20ae38b4282800721e1011603a802f138e00c407386eb08c23e5c4e085af0ede272c03089bf00f61d844de8ea10a5e0114717866b010e19d43ca925112c62c8c4558b8b03ca145414c8e6e808b01844df89bd0a5e3a8403a802f138e00c407386eb08c227043b789cb00f61d943b08417086a10b4289872f115a21f4349897512da2e2c3cc83112c9a0b044da8169060207d2018c06100f626fc01789c700ea1dbc4e58f970ee21d843a289b9013e27140228031212e1bac4de8ea10cd646cc297841723be23b2018c771013e2714022802f138e0d7c03a8745137218dc03089bf1f2e1dbc4e587650ec61d8476480b1014a1b44018817100961dcc79b877709e502c64de88ff23661b142bc40a580ea00bc4e3809f138a0d7c1d683b50ee20114724876f00c21d943b18761050a02940008907136a19b489492e125f650ac08c40a58eca1d8c0b1811f022a147401095092939027e03089bf00ea1d144dc8f970ede0fd44e54061805e271c03a876f13963e5c3b887650ec6140c3f980a500c2027c3a286bb008a26e44e28129079613cc2db89bd1d42029c051855f0e8616ac47083750956576ca81409f80c2029401789c70fe601d4281876f0eca1d8c0738dc50d3e13c427980a701461d0c2d58d6709561cb48788f3d0afa12d400383751b920672030c02f138e1fcc3b885ef016202944cd802f138e1fcc03a8f970ede272c3b089b90796027c2fa85f7023a0e2c1da83ad120e03cc4e286d9176e249c4968061119226d4091874d091e0f9a091c7610bea0ed41d680f30bee1fcc281876f0ee21d943b182ff02464ccc279937f01460cf2091c76f0ee21d940e481c30ac20adc18e857a81e71d8c3b0830d0cda4b840d68a5510b1027e4dc80b1005e271c3f980750ec2039c04f80f31ada180c01040f39f2e270403a802f138e039c1e580a513361dbc4e586c525c22e444938ac100d625e40d589b4813f140c3b787650ec61d8400e801b09e213cc1dc85bd014e027c0518007045e295c95d82b9067a02d42d240b1814a266c01789c70afe01d47cb876f1396191431b86430b9627044dc80af937a3a842af83cb0b5e260408480db001a0edc0588307224642ac1cb838f1232217447c81d502ad029601789c700ea140c3b789cb1f2e1d8c3b08dd30062270407385af1b8a029432185cb137226f4750855f19861b149b08564814b00bc4e380750a061d8c6e987610062039c6e289c10fe615fc3b789cb1f2e1dc409f8683051226dc2f785e3130226e4010811b0796180c36284fb172100c631b86bb16ad00be03a87931f2e1dbc4e587630ec21c4ca96874513722abc4df8503005e266c6e993330246342c4de84eb1a9e17b42a0914d06ba1a0c0e681c128ba2de43b787650ec237fca0d913c805f01d43b789cb1f2e1e4c389952d0e8a26e455789bf0a061b3c3b28763049203cc4de84eb1a9e17b48a683b500621ed43d9854f0a4633940178a51013e567c0c78a5510320d2a018c7931f2e1dbc4e587132a5a01d43a289b9155e26fc07989bd1a9e0ed4275877107961d943b1876112ee25d449480af041e26d401880a502de44a2079c0750ede272c7cb87930e2654b43a28d0b137101d63b789cb0f263e5c3b887650ec202444dd89bd0a6a157c17e89b900ea54b44e3809d0c7a234c36786d112ea0aa44cd880705b226fc62e89b680eb1dbc4e5877101220bf44dc89bd0abe26ec66c8f9700ea266c07989c10b5e2f0c19389bf012e40443db81e5017a226a193c9bb012226f43f980411bda19d42f740f385fa26e43218771012226ec4de853519b21d848cf876f139626f42af8f970ee21d848778d8b0d8a27141af8045071619ac63884170d5501d617e89b90c861dbc4e58771012226f42af89bb0a6a1d943b08075136e03cc4e086d106ca26fc2768c7681e73e5c2d78075136e1dbc4e5877101220bf44dc89bb137a14d466c80bd12ea025c55f89bf05120d9205ecbc30abe14d43db8d8b03ca202c46a80bd17823e3419388ed01b30e4c41340bd8b5e157c29a83cd01e6109c39785130d2a21f44b6934280eb0bf44dc86430ede272c3b88091137a157c4dd853519b23e5c19b80d9050e26fc5e18075138216bc04b8abf0f6e079448680bd0b12226c6918969083101d63fa8643050e1dbc4e587650ec218e460f919f15fe00843db94e7014601d217ec76f13961dc404889bd0abe26ec29a8cd91f2e0f2c5588e1506b20c9c47688ef072a2d0c45689770a2a022c2af8d0b0f321e546c582fc86b30f2c5e041ab856a30740d589be82333e5c3c986c50ede272c3b88745137204644df807b183a217c4bb875909ad04663b287630ec2140c2b284f3229a0ed45d5802f14a2063c08c8e3527550cf62d4857d0b490ce63a9934504510cb60488d4f0a06179c1dc4309905e0afc182c0b31cfd033e4de89c1137e033c4dc421d8c6a172410e41e983d23472063c53509861a24397879512c62c8c63580c686031bac72242fd836e24ea17dc5f90bfa1da42e385c50d763a5c13b42ef858208b216ac7f30b8601141af874d095643ac33542d38a5e36443cc85130a2a06dc222808d12750a9604885030fd20a92168c51505261eda167c4ff1782)) (q (ReplayFast.packedGroup 6 0x1db48fc8346825326fc091c9c1136e271c4c0807b238a26e208fc7eb051904660178577005a52c473841178ec604343df4115805e140c21e410d827a385a07cc12106060a2459784ef02d503ce85c83428163060c0c28a5c814f110c1d040a5839607340118d4f075a4c945bc827680fb009c03e80f3000e03e4053823d014a06c2053c0b1099a3dc407c80f30052133469980a681f701f459d80f9063e160c079800700fa133415380a789ee029c00d91cc81f303cc26683ba81ef38f43ca40f380fa2cec07b8a97099a02d40798f7081ef2a5c03e84cd2a1e02d415f824501f200bc3b640f380fa0ae40ed84310ba6091c01040a7800e009c266819f1ee213dc81d842f1532029c97d830e81d713341d695e326d102c603e8b3a814b02d459d409f953e4bd43d08a99049617d415383ab27ad021e26681ee80ff244c2364049915a2d0c5558cbd0f2a1e6428a85130d221a3c046837108d6006414a404583fe0272018d6511afe3d32017c76f13961dc43b287630ec23e5c01789c9012a271c3678031136a01140488073006a0a940898d6928a21ddc4be93b7102a01fcb12804912b501fe0398f1880c3266ca818f92808b1dbc4e589bd0abe3e5c01789c9012a271c36787712b2625dc4948045137e1fa403089b9079633441078eb11381018602289bf0ede272c4de855f1d4200c401789c91f2e018462c863d2a0610a445d4061805e272404a876f139626f42af8771006226d4ac989751d423e5c4e085af00c239d44cd4061805e272404a89c71f2e1dbc4e589bd138206e43b88045137e157c01889b52b2625f440a897919ba25dc494891d1d421b3c26a834d07a627144dd89b728461eb46128de3021a0532022c02f139202543b789cb137a157c3b88031136a564c4ba88ad12ee23bc75089c71f2e15fc85b8f79137201144e08075133601241e389ba809300bc4e480951f2e1d943b180490a0a2dbc7fa40498a0a0122022c9bd005e272404a876f1396157c3b8959312ee23bc7cb90b7137215fc6868ea10eca1d843a2809d13761b4404f4031805e272404a89c71f2e1dbc4e58031003a006c02289bf00fe26f4469897711de01843b789cb1f2e00bc4e48095138e00c403f89bd11a625dc68680ef1336021c00e801b008a26fc75080750e8a26ec04fcd992e6101d64e38075138101fe17a87650ec604b203ac6cf11a625dc4bc891d1252332c66e964b24423bc453d4045812a1cd4552877b0d7900c601789c9012a271c7cb876f13961d8c3b08031008a2a947b2824f137e2a643bb824b137a366446989bb12ee13c447783af00c342dc4dc4045805e272432e89b701de266c1478f970ede272c04a89c70d9e00d44e289bd1d420ad42db8977109a24a411b8d9f1372011404f9221100501163b088990c7a007c4ab4031805e2724077899b051e02544e38f970ede272c0228061137a3a84018855f11a625dc4ba8929126601d44e28d9f0f5a108c4dc8237100a2004436885700fe361439a89b7137e027c2ea874506de26ea04fc9c5138e234c4bc86cf13822f3c0dc81872da204da03fc9c70d9e19d43878af926c901d601789c9008a0184750876f139626f42af8f97012a271c4698975115a1454032897b122603bc4cd828f0ee21d843258aa514d6537c4df866b1b0a183c0108c85136e11fc4dc84db2cae26ea030c0950ee21d8c3b0803514d60ab2022c02f139202544e38f970ede272c20b8031006a10c45368020806326f4750855f1da6234a017cf970ec601d403089bf00f6011404f89bd1d4214bc017841721d6144c47d88ef216e4ffc4dc402f80c226fc04f89bd0a5e3a8401889c100ea00bc4e380e70ede272c03d876100fe26d40528193016238bc01086c5087e30741548975168622b46c885150d2a02349a540b1808a01d401789c70062039c03f89b5014a0664016819b032601844df809f137a14bc3b2806f01621e6416082b91b5a26dc16c899b0096437a058c061137e027c4de852f1d421dbc4e580751f2e1d943b1896912c623bc59188ab216e41544dc80a70a0a13ca052c7650ec219c43398dc502922d3c970407f80c226fc04f89bd0a5e00c403a802f138e039c3b789cb00f61dc43b2876124c226dc03f8001014a1dcc6e2867080ff01fc863828b044e1bb42828bde814b1dbc4e587650ec200048fa8773050e38bc13886c50b71027e02280610ec60a1403a8031013e00bc4e380e725c21d94333942b014a53ec4da40a580ea00c408a802f138e039c04f8667087227043628f9700c226fc3b789cb183a25dc4948cd1137259644bd891312ea2d0c37685af00f61dc43b2876100d636ec7d5899b28ba012c010811701f604bc0a3860d02960f3c07b80c11ede164a04fc0a5006201d401789c701ce1dbc03087710ec219b433584310872027c0108191032604544da89cb28ba266c000806b00fe22845b1409f80ea00bc4e3803101ce1d84052866b087219b47cb89c10b5e1dbc4e58061010e02c44da809f0d261a5441080f301ae03ac61e81150096266ca818001109a052c44780f6822b1d8c82b84f30a0a16f2079c01b033a555ca1b8b3a81631d940cd950902f50296022803100ea00bc4e380e70ede272c030807b0ec619d46e282850cbe027c4da80770289027e3b789cb00c201ec01789c700ea1dc43b29263136e) (ReplayFast.packedGroup 6 0x8cc8538239937e272c26c81ad042e26f42aa81ab0492191c3c9853f044e1fd476c86c5059908ce0d081aa835b26d44df8f35035705ac26c89bf0356024403d81ad07a2266a0d6c53f138e06b44e041ab805e05ac4df89bd03563fdc4e3822d878627020fec9751686077e16489c6835700bc3238793133620b43fd89bf139626f40b584d907a226dc4e184c31382025c05e416b937e272c26c853f005e05ac7fb81a10356077c4de85551336030414482ef1935077e0488207133506ae0178ff7136d06860d089be82d700bc3c989bf02d61fec732899b034342944db416b8c8e0f8c4df89cb09b214fc145807b0342024466c816b0356467cac941ab8a7e16b42e190432b9e2c4c94f416b8baa272c29f89c702d6170c1b795ce83430f8c2e081a1138e05ac4cd41a1845a2cbc1d88afe82d7175429f836f100e06ac60e40ad807a02b209fc5af0d12237c4728d0d106a2ad44b48b65049a1e72088c02f040a0a52011c023027e521c0fd40e1805e1fd473540d5a26e006c71f40a381460352058c9c9005e1fa407080b102d608cc11c81df022226e2098ca9f0b9207f2088c99b000a1fa48868035137a025402689cb066e044466c827f12ee247447789bb1a86157c0959560822300143f4910d006a26f404a804d139626d418a833704f60a244e289bb1302130c1068de3001a0bac66989cd12f219f433d8cdd10522a1c392885303422d4424981110262296a11cc6d3139108ce0b580b1139203841198005139626d41618235012a08e412d9227009a334c4bb888309ce26ea12dc891139508e600289cb012a00bc4488adc846702c40b589c90fd200bc0ef89c1136a08cc0028035137a272c11a831507f2454a119c2f1137507d668589bc82d72724070816a8163272407080b102d71fa415589bd0e6a19d4552877b005e0e8c07789c5133627044dc89bb0b6205aa058c9c901c226dc05888f7138106d64e289b91d5a270a0bfc02f06aa189425d859a816301cc4de8fd9012a00bc2ea817f04be0a1c66c80b1046606d45f489bb13722f3c07e803b03e902c604a804d136a27144e385b10cee02c20bfc7e9005e077c03989b502fe268c11a8cd91fb228442d8809514261fa47c988af1312249c5a4825a82ff01cc4de85d5012a3f64026817f140626845008d29046a16c426180b1906624dc058417f80e626f426185d5012a3f6402687e9073208e45a48d39113e05fa11cc073137a02547ec804d0baa130c157817f046a2c5c4c9867715f505fe26185d5135a3c445f2886b18ae246401f817e8163194c32a8421084602c20bfc931106a194c32a8239084610740bf8a7a82d7130c1b340e193921fa401785070f1a09ec30386470c7a149404a80e105423f6402689c302d619744da9503138e27145e7899b1382260464582911a6905ae04a89c701c23f644e28507005e181c32380e11302141c01786070c7a270404a85250a0e0a94002802f05423f6402689bd1396266c66782ad1231038600287e9005e141c3c686070c8e18f44e58095051a03bc88689b5009a271c4e289c10cee05aa06cc8ed11de2cac4bb8c7101b2138a03fc97700fe25ea02cc975115a25dc686853709c6022c28a40559042343485c8a5b20661b5c18b884d01c23cc4272805900aa0d0210ac1e514b508265bd8a7282df26f487784c7042a03744bd820902dd0ad6017850520290ab65918c30854f243c48588ef164636dc47590ee853706cc07d8a97068a090214cc02f0bda12ea022c63d053200bc38f808f00890a6601787f7217505262828148852b00f42e486f90c32185c1eb83d50bbe099e0f88c8c84cb059401787d0849717141bc85f4848f1fd40178b47000108fe14d8658841f00bc7fb41f9936a1ebc00041f587322cd478741efa3224c920f3c5c3005e189437c8bc51d1a33846e592ad0cd64c440a1419d876614140ce41c7824218cc0178b29038e2fd407c84050321078601781e0803b007421895af263e3dc20f0c7cd0f920ca437a811883b708f431286310c66085c0d984cd04ce0f7c040878709e9043e3e687c90dea48b2043c49d188e56841f74077899a3d9403b8fef021e021a071c07d0439012eb2e87df05ee0a1ca6181cd0a0a1924860832501c60d22001c23d1c16136416082db05ba209445a8d6b01fa09c413b81e1009651741c480031b1107560c990de839b1f7c002802f167a419c182880e838b037408386d703890726225855b0a86151453b41c3a75a58ba0e0c5c91b1231043df840a80ff3434477807e837300bc64841ad8d1234943ca41ab921a0b2a0ced0ad0bea10540ce8c010d7d06762fa841508221a8c7c7419184ca004c0c841698c7a14140b44191824218fc14481c70b7d017e16c80c1193615142a1896912c625b444188ef1646244c7d281e500be3b0a04cc5c3005e18942cb80992181063e33b8a8c830f12740c2ca891815060e535802f155a2e043df9509266105ee44a8a9682cb00ac013857681c7120c243816481c3038407181e682eb0a2c58d40a786da110c0fc80a682df244c10182e682d726044e689b682d30ecc0ba4163847a2bac89790de829b00bc740414987663e1c31e8ff91bb200420a3c02f000a0b5c3e98095023248c478641458b8604fe01183a88227044c01a413d847e17343b64137893a251c623412d8056)))) (q (q (q (ReplayFast.packedGroup 6 0x543ef87070c4a0314008807b007a26f426189bf0a7e266c04488df16563434455890d12d214542c3907d1962019424782c1136a235c673816c81131364261853f2e6101fe2ea80c500f6005401e89bd137e14fc4cd828d136e301c16c866912d225b44e38d0d11de244c03f8088818b136400a803d137a03140ba80f1136e114c4cd40f1840e071a062c015040a18cc03d89bf0a7e031417b80e181ee03664b289b6818b00541028e3d017f00f44de84c3137e14fc26c81531f8902de01e82650c32050c8fc9200812f130c29f8258811b3b449a8408b87824472044c4c30a7e41f44b4896312da3434455891309c613842898515053e111c642836d073e39ec4588843119a1ffc04484270d9a060465d407f9f1a22e4636406998ee27c201bc9f113d6084c4f64019964622ac3db87b303ca144c237889a802b13644df8019137a085c4da8091139614fc017801507a200047fb807b0c51005603d84d9002a00dc4df8019137a008c04886250b8201a44e540238122170410b802280d314fc90e8e1a803300dc4df853f098601fc00c86250b82467a00cc9bf0a7e272c03f897516861e542aa84c3115a144c2228799036e1454046897b122625dc49480370baa01a4045836d003222dc1cf8c8507ca28fc62982d2811701fc4bb8d0d137e130c9c6406980fe25dc4ba8037137e1c4c29f89cb16861e542aa84c3115a144c2228799036e145404685d510420b4c421864d109a0a5c034407f937e272c2aa84c3006e14fc03f808b09c20e2cac0835f2b39022e4df803700fe272c2aa84c30a7e1ecc3628e8d0782022c33a81fb07161382045d1c313950226045806880ff272c2aa84c30a7e237c68688ab12d21e543cc8051836e14540468513088a1ecc0f2846f14ed00de00a89bf139614fc02889bd0aaa00dc4dc89c11386024c2d7916511be34346af83c90d261a545918a87042900de4df8051137a00dc00a853f00fe02244b48d0d012726e455989c081131fd4315802f0f2a03dc33a820f0dce22043a681eb2506050c078866e80ff077c4e585550a7e25a44b68d0d1226075c64289b880b3013464e80f680a31364048805107a2270400a89bf0a7e26e494089c680a300dc26c89c1002a26fc29f805113722c344e34051842e540c1078efe806f00544df89cb09b200dc02889bd042e567c5c54051806e272c29f8555138226e45598b2b1a1a24344b487950f3206dc04940378a7e25d45a18051006e26f2028c4d90f32024410b95bd07a2492a01bc53f139625d45a180f70c961e643ca81b712f6244c45684c30aaa144c28a8445011a00dc4fe8c85127500de29f89cb0aaa25ec48989771a1a2acc63b89e2802b26fc4e5853f09b2036404889bd0aaa00dc02880151c3e49844f6809713d500564df816b01b202fc38989cb09b202444de855509860f8c29f89b500b2258c4b68b231156244c3d981e50a2614542378a5b108a01a400a80890412162a02cc4d901b202444de89bf139641f416080370a7e03dc0288555034201fc4cd87b71f0a08f4188834b0572064ca0190de80a300dc26c80d9012215d44df816b017e190c4e589bd0aaa14fc0178337161e1fd400089b500a21ecc3db86c506223b64112821f016e1e5483e867505821d3402c84af09520d6c062802c816f1364261815280b31e5433a874d095e12a4010802d00de02da028c555098614fc4bb897500b234345a184e313821e5483e9637028100de4df816b01b202fc32189cb09b202444de855509861e4c29f802f006e0cdc0228b0f0fea091c07089b500a225dc4ba80591a1a2d0c63884e30f2a41f4227814180820b8a028c555098614fc3d987b70d8a0c4476c8225043e0d6c1a98d970c72008402886751b2237b44b1803b11563254054405187fe1d3201bc9bf02d6036405f86431396136404889bd0aaa14fc0d0899b006e01fc71087b30f6e567411e86c506220d7c02885c302e22e8c7208199045101fe29f897b122656ea01bc4d90c86272c04889bd0aaa00bc4a4807f005e38843db959d1f0a08f4188835f1c922ecc1d38269006e0ae206fd5eb133502fe26c8793017d036606f80d90c6205ac4df89cb0f26136429f802f00f605040b981350b9207e410b817707ae0f540d587b31f0a1b1430c85df0332050a0d5c4d9137e272c06f816b02821e4c09a81f9042e07f44de41778b92310430b861d048603c436286fb150616e46da414181be18c40b589bf1396136429f802f07a200044da821719b20504624815301ed05061e083d707aa470c33a8e3d2186220437381430b9203c42ef40df81b218c40b589bf13961e4c26c853f005e02742e0804507a201ec12389b5042e33648cf87b30d8a185c30c83f31d950366318816b137e272c26c853f005e036404e85c107a201ec31484c1100e085c8cf88ed137a1ecc6ca80de81b318c42ff816b07c626fc4e5879309b214fc03d80d9028204d410b89c104d626f466c8d3b0d1225a46f0899b02ee470a06cc5ff1396136429f802f07a2270431484c1042e26f406c80df0782312471e80f71bc2266c4b48177999639720b5c1ab034208cc4df89cb09b206b410b89bd0aaa06ac124816b0c8e00bc145823902e6172410e878b0f1e0c7c0fe87b31f0a1b1430b83d507fa2a5c03c8177057105ce4df853f09b205ca119c16b0f26) (ReplayFast.packedGroup 6 0x497c5724021802a1364003802f008601443f98021137a02442e4862b0e521b9c624828d01ea06bc8c8932c80a3266c01184d9138e057c02882172a06270434480411761014601089bc8087008c26c8007000a272c0178021137a024410b8043136a266c146813916b21fcc3c54045805e1fcc5b940338a6a130c0038005139623ec4b4897700a1008e01189bd0a6a130c00a84d9000e00144e580450066157cab088ed11de2d0c456897720fa01460288794808b001c01783550041006600c88de8047005426c8091004600ce2e08625005e166a012c5c102fd008e003802f06aa136410b89b50122005400289cb00461fcc39480250d8a01fa012c5c10c4a00bc9a98e8d02b609b2011c4d9042e001c01783552b7a26d400a8023000a272c026802512ea56da012c4d90f262d0c0128b02802b1e4c26c8007000a272c0178507002a252421e809d008a00cc03489bd0122085c4da807100ff09fc4ba8025133501c62e0802f0d8a08649a9807102b61502034c793000e141c0028015008a00bc21e84d9006600864cd8535136e345c2944015800e00bc00a879309b2001c00285070066266c3c984d9000e00142838033004201a4ade89b500fe08d400380051396010418c89eb0d12057c739407f800e00144e5831913e101a63c984d9000e0014283803300421fdc62e806900930e1c4da4021800e136414782170042012419b806480d30014865904c80cb001c00289bd1396271c4e0855f0a6a1a243ca896309860062024c007000a272c3c984d90042141c0198217137a14d402489af214627c2024c9c1006f157c0634033805e2db409a4021805e00563f990cc800f001c4df807b0042025a003c065002a530c17b89bf007a26f400389c709b2142431e822c8043001c4e3807f1386005401e89bd137e0d444dc800700ca00540e6823d00f600f44de84c3137e14fc01080330c7a022427184e100760e2c01b804911da23bc5a1890f0f2a2a54034404989b2130c29f8793138e02dc4868049216900de0089121258900ce003804d00f626fc29f80f712da244c03497471381008601b800700ca00540e6823d00f600f44de84c3137e14fc26c802f0c964ae401080990066138c270803b071609cc86f82772242007c0c981cb0cde48f4956927315ed00ce003807b002a00f44de89bf0a7e2cac686890d12d2270469d8068804300bc26c8015007a019495c864b006e073411e807f00f626f44df863d01ca170c5d98dcb013205c433580210496481c01980090052541a01bc065002a073411e807f00f600f44de89bf09b200bc01b864b25721c0437f802d0652023431e80e50b862ecc04c85f516d20dec03c408d802a00dc38086ff005a0ca401784d9007a019495c864b039a08f403d89bd137e02646e482b7011a075204cc28f098614fc160912f0f3210fc4b4896312da3434455891309c613844db85130a2a3e8c1b68462811b028c2f84037800e019400a81cd047a01ec03f803d137a130c4df853f0112138c01d808d05122ba413a82c101fa048464d80c1006d023600a803d137a130c26c89bf0a7e01940e6808909c600ec270838b0d8a001c3c9807f00f600bc008808d0f824f1c05680991d12356477388ed121a02de2c3848f18ce3e3204cc089000e01ec00a803d137a26fc29f80f71c7a25ac4b68cdd12260262056c089000e01fc03d8065002a00f44de84c3137e14fc31e87831a7238f455f890d128602664db8069053e43fc453408da21608f40a6811915de11fc242840f081a18f43c386b916aa09ca044c00700f626fc29f8b2b1a1a24344b489b700d216248bc8896800f019403f8015005e1f6c23280890c86004417b8099047a07846a2808d1b9202d489782ed0f960c242578f370dd2067c22e8007230902660328015011201ec32182f70ae5025e06989b4811b00bc3ed8d4503c2190c7858e7f09524d02044c01509b214f403f8015007a022469c8e3d019d022603d801500ca11943ed807f007a26fc29f84d9005e1e4c5e886e90f9602d47858483011219d434f8dc50d3a023495c8e2d0442058a046c7690ba2173c6e38e9720a6058c5f9408997a211f4241802f0fb61ba43e584650cd619bc20185d103764ad40e6833880cb266c03f807b002a00f44de84c3137e14fc01780411d72237c6868b05177e22ac4b489c30a261454603841700ca26dc3ef808901b63bb44da880f0642419c36281651cfe2f042ab8981079a3a148df803d09b200bc744803d137a130c5e09561078202b40d88245074e05ea044c015007a26f44df8eb90a7e34344b48c07136e05d44e08015007a26f44df8eb90a7e34344b48c07136e0a2c3ef84c300fe270c01785af027e397c4e38d3d044e043c40783211b5239fa03fc09700fe023400a81111c7a022405f4097811a01fc00a803d137a26fc26c85091a42025c4e3408d80fe005401e89bd098626fc29f87930c5618c40bc89c68113005426c808905ee530c3188508811301fc06289bf011218ac3188122811301fc06284d900f600544df853f01c200f401786f90b9202dc046861880ff031400a803d09b200bc31285c100fe1be404c81e70f8602da03fc0150c4a01fc17b820700f600f44de84c3137e14fc044838b09c22cac686890d12d22dfc03440898f26170429f833101b21e5203fc07f09b2)) (q (ReplayFast.packedGroup 6 0x45400289cb027226d400e801b13850076281802f1a9e1334075914d1ef64f5a00dc005002a045428189cb027226d4124802f0f26453454b89c713021b3ca649089138a19d42e1832f0336062433688f50ac1005600389ba801317ec2244007803e270400380150036008c01089bd09b2085c4da85c9003e026c00289cb0012086471e85ad003a00cc48e85db0732280c39189e2806725a44bb919913c627c44c28fcf09820142010c007000a272c004801b0046172410c801f1c7a025c94d401f89b2006c2e08091137a130c0038005139600242e18219002a157c2f490ee8037008400a8007000a272c26c801b050e1fdc00f812b012226f466c803312d223bc2af956080671364010801b050e001c3fb801f025602444de907d09b20084003801b050e1fdc00f812b012233644de8005002a272c2af84d70065007e4e080070042006c00a82870012136400289cb003e26f466c853500720134325803f12d234346388399006e280a01fc53520fa4a6c160868914060e645ce855f09c216bc37288de807314d426c8cd9012e4a6c3448a0307323204877401f80360024010800709b200743fb80911692085c0179039050e00e400f815d019616540f794e72d32109201ccaff05f210c4ae2876d026256bc01393fd04550076004801521a2007200fc27904e20354992401d89b2008400a8287001225a4a1c82c1138a26e49f285b11739006e00f801b002a1e4c26c801d137a336415e401d800e001400d800909b2272c10b89b5003a38f410c9275136d0076003800509b2085cacf89b50122005400f801b00121e4c4e589c1137226dc9f2805b0d120cd494080dd201a49d44b785490a8e153c362881521720074ac8833a803b00bc31992a9003a0aca00fc009138d006e00489c7000e001400a80210046189426c800903223b94632826d01fa272c00d89bd042e007c4da401b8982001c0028021004618944e585350036157c8cf823d1c41008e26c8091137a00540048007000a272c261855f0561007e4dc8981102226da00dc007000a136401080151dca00240c889cb005e130c29a919f04fe1b140268ce1028607dc0f88ba32b3e4272004c02109b2001c00289cb005e00e404889bd098614d400d92030c6e00248cf827f0d8a0b542af959c8013008400387f3003618dc017878b09b200547729203087a352c01c80050ece1da42e185c5003e008c01f80091f7e5272004d40300121aec0518ad322e900fe016833305ca2b2400486bb1bb9008e01382ff268212c49c3912f1bfe01e417d81bd28cd007e0038005004200e4017801b2406136404889bd0a6a01b44e5401b802a00bc00380210fe6007c26c8039012226f46a5803f0cea008c3c480650112123c04c87530452006c77e4023800e005401080390fe600bc6a584d9012226f401f86750046130c29a801f0086173c038807f00561bb4051874f0876592200fc02309b200840038039012226f401787f31a96005400f85d11c7a00fa00fc0230b5a00840178d0109b2001c01c8091137a14d4143800509862afc4ba87f30ed2352c4e5895d007637b433a8069003e25a40938c2b20f9008e26c8021000e00e404889bd0a6a130c01787f31a96005400289cb00462cfc1438d01007e19d471e806911f625a44bb907d0582007c70180ad024e20dc4da855f05a1007e00f822506c202341888ce318e502b6a0182c10fe600144e58de52d3226d406582d106d2153c3a5902a80e3001c00280210072136404889bd0a6a130c01787f31a9600544e58793008600fc33a807f014601c4036c9b500da26da051c01f0c4501c611e84c3005e352c26c89cb225e37fc8fa819322ea08a401d874f17ee1b1446f8b2304fd008e011848f00cb00840038039000a136404889bd005e1fcc6a58015139600fc034807112ee079413f86e312a9008e03280990042001c01c87f3005e136404889bd0a6a130c6a58015008600fc33a8022813300840038039000a136404889cb0d8a09fc034897680cb0084003803909b202444de8535000a272c01380650d8a4b8407b809783da258a032c4d90042001c01c8091137a00bc3f98d4b002a01941438d01043e02343a98675007d02362ce84b1121101960328089802a00bc00380210fe6136401c8091000a0dd40e889bd1a9600fc038807f20d501c60038005004200e400a84d9012226f429a89cb00d225a44bb907d04fe06dc4e0869300e20e6463888e5118e26dc1f391af08e629da03fc007000a008401c801509b202444de89cb0f0e01a44b4897720fa0b044e084c300e22e742d789c280e3130c4ff80bd13c501a64de853509860054686831b09c1019626c8021000e00e404889bd0a6a130c01787f31a960054021803f0cea2eec3a7403f8a6a130c94d8ded12d2247468684e113820e4c1cd8399007e261c47c89fe808738f44dc89c1180a11dc51e40238cda49dc3a94021800e00843fb8023000a1e4c02180651692429a032c043000e008419b802309b200144e58069027226d410b806480d3130400a89a1135e26a4344897f09b2001c00289cb1a2614d44de8217038a26d2028c0dd020d010e0118021002a001c0be8043137a130c3584043802a008c26c8007004205f43fb802f0122085c3158729136a09ec02194bd1c7a1762021c5c90dce220462486031ac6) (ReplayFast.packedGroup 6 0x27240c589b7018216344858b23121e23bc486802f0fa6272c8a78c4b0ca23e944e289b50b9203bca6c899b003626f4750909d093e0c5c52e401b80ee1e8411740138e26003c4df800b0c6600bc00389bb00262704344801b1372045c01b910913960ba46d589bd0d8a013488a803b0c2d006e00389bb0f26003c01782b5155a0a2c01987fa8027001c4dd801304de26e2009c0071376002c07c899b0e26003c4df807b0c660f8c24e8013022e006c4e5801f0516086c0218c85054e00b44de40438b821e4c017852f137a010c14d82a28087170401786c51d1a00ee0048481050900b6486890b00d62c8c4da8c1d01f6013401680531bb5007e24e899b136e057c06082d90b1a326c48589170a8615148a7881501e5006e00789bf001600f41029109137a533c4db852f203d005e10b8d98801f002c319802f0162001c4dd84bb0a060c0c4cd8005139626dc26989c700362704532896316460df422c8a5b0162002c00389bb09a6271c2818303133618cc01784bb136e006c4e08a6512c62c8c00289cb08b202c40058633005e001c4dd84bb136e140c181899b09a6271c00d89c114ca25a444181a9119e22cc00289cb12c62c8c1be906904f6007c1f188ab12d624dc477891d0d12052c418881d001e00ec02790ab0bc22c1c11b838b07220e74280801703ba34444de403b8162002c319802f000e26ec25d89b70a060c0c4cd84d3138e006c4e08a6512d206a441e891d0d1241a413d810b02062004264884d04a2018c05d8372803f02c44e389c114ca25a44b18b23123a1a2400289cb1372331c1be8103229e296c40081a9071e176a00dc00b0c6600bc0588007137612ec2818303133600144e589b720d209ec2e0811d0cea298c4b18b2312d2220c26282d909a6271c0a5810d022e0df48a78a5b109e1754281802f05e60a742798237034a00ec0f9400b805e014400589bf01620014281801f0f26429c047832b002a266a005c051138600bc2bf806500160a2c7fb82b5138e01ec4dc801b139201cc7508068803714bc5578bb480170194028802f00860ad45568647117e14140a4827b1336002c4e480330035002e4cd81490afe270c04a87d31396002c4de8ea10a6201d2005c0950a0a01ec266803504ae3d3476b843700763dac02e8523001615dc566807d10722c8c71040438afe01ec4db80c1138626e40368095138e1274021858d007a560c485406d938626e4009857f00f626dc0328051005e272429785430a8a26f401e84cd13962abc4e3864500da0a243ba89c101ce16bc70683c910be16fc37180fd07c22474b2785dc80db26e44e189c9007a272c55789c7136e03044cd815f05b23a2cacf806d138201c4451896907b247045314071899a00bc7bd888311de55843ae825304aa03f401d8e49289e415a036c2d91d160c5c2d783c914b60f84543810b198d019603889b7018201b403289c90afe0144017807b0b12243c48688ef1686558445f80de80e301b42bf8051005e0a2c7fb82b5138e01ec4dc8ebb2ac101b62bf8051138600bc036828b1fee0ad44e389b900f63a8440b81be80db15fc03d89b7018201944e4805113863a8464d8589007a016c16c890b1396266c5919577032a564a032c57f012a01ec0328ea1007a01cc4e589b719aa564a032c0510afe01ec04a89c7138600bc03489b700ca030445f8187137101a60288095138e0a2c3f58e69056a06d2032c99b00a215fc03d8095138e270c01789b702be03042c4890f1216220c4778b232ac213fc5568505079e0f343e989cb15da46044de826f14ba3d344e0803b219d01464dd8091000e26f405884c3137e366402889b700ca266c03d880c80cb26ec04889bd000e02c46cc8051136e01944df80c113920254017882d01de1f4c11189ca80cb001c4e48095138e02c44df863f0c8e26e43af809280a326ec00380b1139200bc1458b3721ba4262021c9bf00f63a840c240399376001c4e48095138e02c44df849d1cf226f401a8039221a266a01fc9cb1376001c4e48095138e02c44df89c3012236647268816807300f410b89cb088226d201bc5d513721e4c38980371386429c01e89bd1a7637d44b4403793721a24389857f136e001c4dd802f0f2600dc4de803d099a1fec0608039130208444cd818d14c500e624e82831296347a01bc413136d00ce4db8005137e030401e89bd0a5e001c4dd89c12636271c69d896d122601ec2c44003807a26f400289bf000e26ec98d89c71a7625bc40a896b19ba25a448e86890a0a0f8c4db802f0f2609f463a8ebf1a3e266c362804d00b6126c00140238872172426683852321008620e85330a25006e4e58015136e001c01780210ece1dac4dd832f099a24ac4de801b136a008c4ba8b4302b226fa011cf852b39008600a80071376008403d8015003626d400389b705b226ec124802f137e030464d852f09e613c44de8f6b01d62c52010c015139626dc03d801b136a0b64124879309e613c41d28a9703b20c4474589be8037272c147806b12ea388200ac9b70036005428182490089006e002801b0789007e01790c48037005400d8021003e270a010c63f010a170c08e401f802a04544e380051396005408a89c50b6e086433c942f24ea25ac4b189b5126e2c8c00e8e192b3a0df44de8423084214442868a5b24a208dc400401b802a))) (q (q (ReplayFast.packedGroup 6 0x2724015802f001e266c75285090541003e01189bb000e02c403d89bf005627240398d99137a1fac00789c7001626041408c1711ca23a45958ab5111224346428c6d1372123c31880331382170404181190e0608c2019c041098604248a382cf0716022a011c02b001e271c0058011130200bc011845b0c62256423a89bf050e0d5c1a787eb0fbe266c09289c9139601244e081c103862712011c4d90056003c4e3800b130226e4011899b0b4600dc01d89c10d12042401989bf0f520b7c170804307160e5c41188210f7e035c68d4043801626040848689137e00143d482e105be003477789191242248c55a8b231192219c4b58ef502ae1e549c087190d6d00ce007802b1372008c01b800b1302168c4cd89c70076270457389b5001a00bc2bf849d080e23244898ef507da0e2c1e0807b190a00cc29785c9137a13344a894d88077003c4e389b9004600ac01289bf093a17043128037001626042d1899b001a00bc03d875b025e3b2c1c583ad07de18b446188cb118e11845a1886712223d2c0aa82031f5100de4cd89c7001626044dc800d005e272405887eb1cd226fc4e2804d031e270431285c10eb63b2c1c583b5010e2ce442540238056003c4e3802f04be26fc01189c91b1e1fac7348625138a2f3c8f193a11395008e00789c7005600bc12f807b137e1274143800b1302003401186250b8244b417b8c4113960f041f688c1118e2314591914f122225140f282631f51008e00789c7005600bc12f89bf050e002c4e080810d1200cc02589cb05d226f4266939315c604f401193248067271c4e08689138a0134a6e8ac5176900ae007802b005b00b44dc80b1000e26ec00289cb136e271c0058981006618944e0868904fa266c01b84cd1a9e13ac0ed8ca0806f002c4c0800d136e0834ac885ff005e26f4750865b020203744bb86d710c251ea019c0050162001c4dd85031396002c4c089b7041a5644017878f051a00cc4de865b0abe25dc4ba897912fa21844778b4308be20545de8fa513823d7c86986890ac500ce005802f0162001c4dd85030f1e0a344c0800d0f2600144db820d2b22353c275838b07be09840d986b500b6567c452833a805b02c400389bb0a0600144e5857f136e271c0058981005e0f8c3188959051a0efc20489c11eba196c4de84cd09d60f7c3b6402b801e271c0058981136e083401789bf0036272401589bb005a18c44ac850506460a344e580ef136a567c6758650805b003c005802d025100ae016800f003627244db800b0252003c0178631006617240d3802b0dfa073c0b38a8f07ba375c96486730cda0f540b2960b1b0500ce4e3800b130226fc01a804d179e366463a894b122601ec63b402d801e006c4e489bf136e271c0058981005e18942e080ed006a007c4dd8d9909a226e402b82310fa61c0c08c401f8016006c4e489c70022007c25e80298a0a0dfc7a4401f8c4a26dc4df80c10016260401789b9093a117c488807b0b19006e4df800b2b2226dc4e38011130200bc3c980071376006c31285c1033a26e4006849d09a208ec29786c5137a033426681508037001c4dd8793137e271c4e0803700661fec23a400f801600bc04a862b1aa6272400389bb09a6004c07385c911023124133825d002e0a344ac807b13720024534800e802f00bc315888104ce31242e48cf900122b92009c0951392001c4dd862b001600bc10383bd0b82053c7468bd91d9613a40969452801f025400589811336272400389bb09a626fc4db828d14c619a402f89ca801700bc005800f137e01ec00989c7012a336c7fb89c9133626dc00382d9018226ec64d852f137a00f4266801f00fa354c00b8047029e3a341a280ab090209041ed40178c6600bc28d85c9189253641bb82408027003c4df807b001618cc0178713002627240c580171372006c15a8aad117e14143e9899b1396007c01689bd0076172410e802900860f041ea8db7152e23bc19789771f09010e76e81610c3900ee00989c9002e26e4017801b155a1f4c4e5800b001e26fc0c588bf1336007c01689bd1d42141426289c10e2601ec2ff89c5009a386c4bb897511de332c4998db71cba44ea016c02f01c600d200fc9cb136e26d4acf8e908037003c4df800b002627240c589b7018201ec319802f13764f9400d899b042203bc3e989b52b3e272c328897712f225ec4be88ef1226205463b8f6f21fe355c6cc90b9006a0cfcb1282c5058e01544e0401b9376002c00989c9031626dc007807b137e40946cc8217198a26d200bc00f137e002c00989c9031626dc060807b0c6600bc1f1849d0b1a243c48b8d0d102a006c4dd93e50a120c0c1919731002e3c6200dc00f00f626fc24e800b002627240c589b70182163448b881512162c8c319802f07c6043400d80f90b82007c3e989cb1e320a9c62589bd138a027c03b401f8016004c4e4818b003603e40af899b0b8218cc1f18117001e01ec4df849d136e03042c68917102a243449988ad0e2600bc3c581131d6226f475089c5009a1db497a89b523520b0c74d83131ef23aac1a1815b041617dc34d8675047e145a00dc00b0c6600bc1f1810d002627244e0801b0422007c12781830f45007e007807b137e127400580131392062c4db80c10b1a244466e8713009a2f3c623401b801618cc1f18117001e01ec4df849d0026) (ReplayFast.packedGroup 6 0x1f6415087c500c2271200ac7d3005e0a34077910d0346051a009c095138e00444e58005137e00f44de80011386002c4c0882b137100460048007002227240588095138e004c28280268027004405889c90f5e002c017801305421974a044013800200444e48095138e02c44df87af002626f4576897d102a25e466e89c30d9e002c4c089b718ea30dc75f40138002270c00889c9012a271c36780091382001c0058981005e01cc01a89b70026141476b83af0062266c14681d30f1e19d406840138022272404a89c70162002401340118012001c00089c3005e1e4ca9680e70022140c3f9878d219a0054022801309d60cb41308f24802700044e18009002a004c0058981138226dc08d965f137a3a8429c853b178629da00ac02f002200044e180090f2654b43f990cd1372001c281857f01ce2704238800b04be266c79e80ae802700bc0088001138600243c9952d0fe643344dc80070a06039c4e087af001626042d789b7008a597c00984cf0b9e4e4c4da959f2b82016c5a986e112d225bc48e881509220802009c0110002270c00487932a5a00bc3f990cd065a26f42af800b130200044e18009138226dc08d80110f2654b401787f3219a26e42bf84710b5e0f241e5912311823462008c009000e00044e187932a5a039c4e0800b130200bc4df8011137214143218cf90f1e26dcac8828d2cbe046c0608013136a08f403d8e0b002a16bc2c48c9b121e243416e892916865994b1c4015805e14bc4de84cd215d004e0e48fb8802326fc0048001138627040058981001a16bc1e58c0910be448c1e486e31232230445e8c3f07e23e22004c0070002270c00589810022272c0cb89b9079600244df807b155e271c89188c11eee0e2c1af83f513890026009899b0016000400380090022065c4dc89cb1392270c08a8015053207d44e340138016000400380090022065c4dc89c30796260400689cb139200bc00989c70c6e045458789bf00f626dcac880c12246106c41c88c1137a2b34b838f768027002c00080070022065c4dc89cb1386342c55789bd137e133428184eb0bda00746e9813b097202949994011800e00040058011002605a44dc40138012272400289bf007a26f429785d5000e136400089c3001626040068ea100f60f2c85b88ed11e222b4463851317063ddc053800d079642dc47888c717062b042db844d03c604cc2118a5c801f002c4c08001138600144df803d137a20ac4e34009800e00044e1800b002226043c980950162271c4df800f1372002401e882b1379003e3c980b1012a00a40924009812a271c00089c313961b3c00589810f2602c44df89b9001a12740048759018500263c980b1137202544e389cb0002270c03d8ccc800f000400589bb000e272404a8009001e027401f89b8801f00044e180091376001c4e4800f136e1fac75889c50b6e02c40488d99137a130c8f187c51336540c72f400f9376001c05889c9012a271c0008091137a130c03d8016801326ec00380b1139202544e38001012226f4261807b0012005c4db40098002270c4e089bb000e272404a89c7016226fc04889bd078e272c2d78d990986379c3e28c3a8003003c0058981005e00040588005000e26ec2698503138e00b406490390fee116c2d2899b0b46009405980b50092270434481090f520b0478081e905750006005807b00261c4c000803d1d4200244db801b13921f4c00b89bb08ea007c0944017937a26fc00589811b32203463b899b121a245c07788ad102a26d428a8ce905263afa004c001007a3a844de8013137e01ec007800b13020c943ef90c1138a00244dd80071b3227243e289b5002e3a944cd85a32e62540c46f8b331156041407f85130a2a00842118066802f26fc03d8013000200243ef800b13721c1c01c89c080131c4c3ef800f064a06e4860803d137a11d44dc8009139214bca67813680131f7c23a879323c600da000c0130e26002c0178009139200040118625003e363c00b803680031c4c03d800b005e26ec9f2802b066e01cc4de8d9900020a8405085088003272c005800100325cc2015c9bb137e26dc01580ef042e266c6cc9024805726dc4e5800b00562602011c0091392272c009807b137e002c4c0802301de009c75289b70057567c75b8e20804f1c4c4df800b137204a43f58e69138a2f3c9d040239392004c389800b002e00dc094401792b2047c23a40099396004c389807b137e003c005802f000e006c4dd800913821a2400b89b90c62256423a828706ae0d3c0fc81c100fa3d5c02c4017800e26ec00589811b560ba436a86d7137a0c2c3ff807d1f5a26d2004c0071376004c389801b0f26272c4df800f004e002c4c0802f0c4a17040ff89b9093a53744e28017050e0d74896877318ca050c11e800919c20514362816e802f002c00989bf13961c4c3c98007137607fc4dc94dd138a1704312801b001e009c01780010eb626d47658143063e0ed497d8d88802726fc03d800f004e002c01789c7012a18ac4e4825d000e26ec01189cb000226d403e89bd1d4214bc00b83bd0b82053c00982a70eb61b142c48ecb028603a415480b909de2bcc160806f0151005e4e38095139214bc005825d0046272c00389bb0bfe039c32580170dca258c06f4023801e002c01787db0cd21bbc883828c801f008c4dd80070162)) (q (ReplayFast.packedGroup 2 0xf44de8001138627042d780070016260401780032986266c0848213138e4c6c07389b923d201ec750950325d5000e00889cb007a26f400289bf0026272429780090002270c0058981138226dc00180c107f626e2009c01113961f4c0178007002614143c68095138e00f400489c10002002c4c08ea1002a) (q (ReplayFast.packedGroup 1 0x272429780030a0a01ec75089b9216e0c1c006800f11da23c409980e7123622b4463864b0922144c61f8b831cb1000e00989c9001200444e58005137e) (ReplayFast.packedGroup 0 0x589810002270c0038009138216bc00889cb007a00144de89bf0026))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1672697 : (runProg 6 (evenMask 217) (s1672697,get4 s1672697 0) p1672697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h43 h44 h52 h58 h59 h61 h64 h91 h110 h122 h125 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u124 := (R (R (R Z4074 u27 27) u60 60) u91 91)
  have good : Claims4 f s1672697 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3319,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,⟨Z1168,Z4108,Z1168,Z1168⟩,Z1837,Z2606⟩,⟨⟨(R Z627 u69 69),Z3564,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u12 Z1389 12),(R u71 Z1997 71),Z2759⟩,⟨⟨Z849,Z3746,Z849,Z849⟩,Z1525,Z2260,Z2847⟩,⟨⟨Z1015,(R (R Z4033 u27 27) u91 91),Z1015,Z1015⟩,(R u65 Z1681 65),Z2437,(R u124 Z3095 124)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3372,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1200,Z4136,Z1200,Z1200⟩,Z1866,Z2646⟩,⟨⟨(R u70 Z667 70),Z3615,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1452 u61 61),(R Z2034 u8 8),Z2784⟩,⟨⟨Z886,Z3782,Z886,Z886⟩,Z1564,(R (R Z2323 u110 110) u125 125),(R Z2882 u52 52)⟩,⟨⟨(R Z1054 u69 69),Z4051,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1718 u2 2),(R Z2482 u110 110),Z3199⟩⟩,⟨⟨⟨(R u12 Z437 12),Z3439,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨(R u121 Z1252 121),Z4156,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1909 6),Z2689⟩,⟨⟨(R u12 Z758 12),Z3652,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1481,(R u57 (R u43 Z2067 43) 57),Z2804⟩,⟨⟨Z937,Z3826,Z937,Z937⟩,(R Z1612 u64 64),Z2342,Z2898⟩,⟨⟨(R u70 Z1093 70),(R (R Z4070 u27 27) u91 91),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,(R u121 Z2516 121),Z3246⟩⟩,⟨⟨⟨(R u12 Z539 12),Z3510,(R u12 Z539 12),(R u12 Z539 12)⟩,Z1298,Z1958,Z2730⟩,⟨⟨(R u1 Z806 1),Z3708,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1500,(R (R Z2138 u44 44) u58 58),Z2823⟩,⟨⟨Z985,Z3868,Z985,Z985⟩,Z1635,Z2396,(R u121 Z2936 121)⟩,⟨⟨(R u7 Z1127 7),Z4089,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1798 u67 67) u107 107),(R Z2566 u58 58),Z3298⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3327,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1176,Z4114,Z1176,Z1176⟩,Z1842,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z635 6),Z3570,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u124 Z1416 124),(R u71 Z2003 71),Z2764⟩,⟨⟨Z860,Z3757,Z860,Z860⟩,Z1530,(R (R Z2271 u76 76) u107 107),Z2854⟩,⟨⟨(R Z1027 u5 5),Z4037,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1687,(R (R Z2458 u44 44) u64 64),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3378,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1210 u72 72),Z4141,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R Z1876 u5 5),Z2677⟩,⟨⟨(R Z682 u110 110),Z3619,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1460,Z2043,Z2788⟩,⟨⟨(R Z895 u66 66),Z3787,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1576,(R Z2328 u125 125),Z2886⟩,⟨⟨(R u6 Z1063 6),Z4056,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1724,Z2486,(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨Z457,Z3446,Z457,Z457⟩,⟨Z1269,Z4161,Z1269,Z1269⟩,(R u6 Z1920 6),Z2696⟩,⟨⟨Z775,Z3658,Z775,Z775⟩,Z1485,(R u57 (R u43 Z2078 43) 57),Z2808⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3830,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1617,Z2348,Z2903⟩,⟨⟨(R u70 Z1100 70),(R (R Z4075 u27 27) u91 91),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1752,(R u121 Z2525 121),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3517,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1306,(R u7 Z1968 7),Z2745⟩,⟨⟨(R u65 Z821 65),Z3715,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,Z2145,Z2834⟩,⟨⟨Z991,Z3876,Z991,Z991⟩,Z1639,Z2411,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z1139 71),Z4094,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1821 u44 44),Z2574,(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3335,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R Z1186 u8 8),Z4118,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1849,Z2627⟩,⟨⟨(R u6 Z644 6),Z3594,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1430,Z2016,Z2768⟩,⟨⟨(R Z870 u2 2),Z3761,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1534,Z2287,Z2858⟩,⟨⟨Z1037,Z4042,Z1037,Z1037⟩,Z1699,Z2466,(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3385,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1215 u72 72),Z4146,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1886,(R u124 Z2681 124)⟩,⟨⟨(R u71 Z726 71),Z3632,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,Z2051,Z2793⟩,⟨⟨Z899,Z3801,Z899,Z899⟩,Z1584,Z2333,Z2890⟩,⟨⟨(R u6 Z1073 6),Z4061,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1731,(R u57 Z2493 57),Z3231⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z3491,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,Z1277,(R u6 Z1925 6),Z2710⟩,⟨⟨(R Z789 u72 72),Z3665,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1490,(R u121 Z2100 121),Z2812⟩,⟨⟨(R Z973 u52 52),Z3835,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1621,(R u43 Z2383 43),Z2908⟩,⟨⟨Z1110,Z4079,Z1110,Z1110⟩,(R Z1769 u3 3),(R u121 Z2532 121),(R Z3263 u125 125)⟩⟩,⟨⟨⟨Z610,Z3524,Z610,Z610⟩,(R Z1317 u122 122),(R u7 Z1976 7),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3721,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,(R (R Z2164 u110 110) u122 122),Z2838⟩,⟨⟨Z999,Z3880,Z999,Z999⟩,(R u1 Z1653 1),Z2422,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u71 Z1148 71),Z4098,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1826,Z2583,Z3306⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3351,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1193,Z4132,Z1193,Z1193⟩,Z1857,Z2642⟩,⟨⟨(R u6 Z651 6),Z3606,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1440,Z2023,Z2780⟩,⟨⟨Z878,Z3775,Z878,Z878⟩,Z1549,Z2313,Z2869⟩,⟨⟨Z1045,Z4047,Z1045,Z1045⟩,Z1707,Z2470,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z417 u75 75),Z3432,(R Z417 u75 75),(R Z417 u75 75)⟩,⟨(R u57 Z1234 57),Z4151,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1895,Z2685⟩,⟨⟨Z739,Z3642,Z739,Z739⟩,(R Z1477 u125 125),(R Z2061 u72 72),Z2800⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3816,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1595,Z2337,Z2894⟩,⟨⟨Z1079,(R (R Z4065 u27 27) u91 91),Z1079,Z1079⟩,(R Z1742 u66 66),(R u57 Z2502 57),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u12 (R u11 Z530 11) 12),Z3501,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,(R Z1294 u58 58),(R u70 Z1944 70),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3689,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1494,Z2117,Z2817⟩,⟨⟨Z978,Z3841,Z978,Z978⟩,Z1628,(R u43 Z2388 43),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z1120 7),Z4084,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1784,Z2560,Z3294⟩⟩,⟨⟨⟨Z618,Z3546,Z618,Z618⟩,(R Z1321 u122 122),(R u71 Z1988 71),Z2755⟩,⟨⟨(R u65 Z837 65),Z3735,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1519,(R (R Z2169 u110 110) u122 122),Z2843⟩,⟨⟨Z1003,Z3884,Z1003,Z1003⟩,(R u65 Z1673 65),(R Z2431 u107 107),(R u124 Z3085 124)⟩,⟨⟨(R u71 Z1155 71),Z4104,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1830,(R Z2591 u122 122),Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3320,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1170,Z4109,Z1170,Z1170⟩,Z1839,Z2613⟩,⟨⟨(R Z628 u69 69),Z3566,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u12 Z1392 12),(R u71 Z1999 71),Z2760⟩,⟨⟨Z854,Z3749,Z854,Z854⟩,Z1526,(R u124 Z2261 124),Z2849⟩,⟨⟨Z1019,Z4034,Z1019,Z1019⟩,(R u65 Z1682 65),Z2444,(R u124 Z3096 124)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3373,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1202,Z4138,Z1202,Z1202⟩,Z1869,Z2674⟩,⟨⟨(R u70 Z670 70),Z3616,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1453 u61 61),(R Z2035 u8 8),Z2785⟩,⟨⟨Z889,Z3783,Z889,Z889⟩,Z1569,(R (R Z2325 u110 110) u125 125),(R Z2883 u64 64)⟩,⟨⟨(R Z1055 u69 69),Z4052,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1720,(R Z2483 u110 110),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z440,Z3441,Z440,Z440⟩,⟨(R u121 Z1260 121),Z4157,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1912 6),(R u124 Z2690 124)⟩,⟨⟨(R (R Z763 u8 8) u15 15),Z3653,(R (R Z763 u8 8) u15 15),(R (R Z763 u8 8) u15 15)⟩,Z1482,(R u57 Z2070 57),Z2805⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3827,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1613 u64 64),Z2343,Z2899⟩,⟨⟨(R u70 Z1095 70),(R (R Z4071 u27 27) u91 91),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u43 Z1748 43),(R u121 Z2519 121),Z3247⟩⟩,⟨⟨⟨(R (R u12 Z553 12) u44 44),Z3512,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,Z1300,(R u7 Z1962 7),Z2733⟩,⟨⟨(R u1 Z809 1),Z3710,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1502,(R (R Z2140 u44 44) u58 58),Z2824⟩,⟨⟨Z986,Z3873,Z986,Z986⟩,Z1636,(R u43 Z2399 43),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z1129 7),Z4090,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1799,(R (R Z2567 u52 52) u58 58),Z3299⟩⟩⟩,⟨⟨⟨⟨Z141,Z3328,Z141,Z141⟩,⟨Z1178,Z4115,Z1178,Z1178⟩,Z1846,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z638 6),Z3589,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u124 Z1419 124),(R u71 Z2004 71),Z2765⟩,⟨⟨Z863,Z3758,Z863,Z863⟩,Z1531,Z2276,Z2855⟩,⟨⟨Z1032,Z4039,Z1032,Z1032⟩,Z1693,(R Z2459 u64 64),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3380,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1212 u72 72),Z4142,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1880,(R u124 Z2678 124)⟩,⟨⟨(R u71 Z714 71),Z3620,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,Z2045,Z2790⟩,⟨⟨(R Z896 u66 66),Z3789,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1581 u91 91),Z2330,Z2887⟩,⟨⟨(R u6 Z1067 6),Z4057,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1725,(R Z2487 u110 110),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z466,Z3470,Z466,Z466⟩,⟨Z1271,Z4163,Z1271,Z1271⟩,(R u6 Z1921 6),Z2700⟩,⟨⟨Z781,Z3660,Z781,Z781⟩,Z1486,(R u57 Z2081 57),Z2809⟩,⟨⟨Z951,Z3831,Z951,Z951⟩,Z1618,Z2351,Z2904⟩,⟨⟨(R u70 Z1102 70),(R (R Z4076 u27 27) u91 91),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u43 Z1754 43),(R u121 Z2528 121),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3519,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1307,(R u7 Z1971 7),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z824 65),Z3716,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1511,Z2147,Z2835⟩,⟨⟨Z992,Z3877,Z992,Z992⟩,(R u1 Z1644 1),Z2412,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z1142 71),Z4095,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1823 u44 44) u52 52),Z2577,(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3337,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R Z1187 u8 8),Z4119,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1850,Z2630⟩,⟨⟨(R u6 Z647 6),Z3595,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1431,Z2017,Z2770⟩,⟨⟨Z873,Z3762,Z873,Z873⟩,Z1536,(R Z2297 u61 61),Z2859⟩,⟨⟨Z1039,Z4043,Z1039,Z1039⟩,Z1701,Z2467,Z3158⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3386,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1216,Z4147,Z1216,Z1216⟩,Z1889,(R u124 Z2682 124)⟩,⟨⟨(R u71 Z727 71),Z3633,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1471,Z2054,Z2794⟩,⟨⟨Z902,Z3803,Z902,Z902⟩,(R Z1585 u91 91),Z2334,Z2891⟩,⟨⟨(R u6 Z1074 6),Z4062,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1733,(R u57 Z2496 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3495,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,(R Z1291 u58 58),(R u70 Z1935 70),(R Z2721 u61 61)⟩,⟨⟨(R (R Z790 u72 72) u76 76),Z3666,(R (R Z790 u72 72) u76 76),(R (R Z790 u72 72) u76 76)⟩,Z1491,(R u121 Z2107 121),Z2813⟩,⟨⟨(R Z975 u52 52),Z3837,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1624,Z2384,Z2909⟩,⟨⟨(R u7 Z1113 7),Z4081,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1773,Z2537,(R u124 Z3291 124)⟩⟩,⟨⟨⟨Z612,Z3531,Z612,Z612⟩,(R Z1318 u122 122),(R u7 Z1977 7),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3722,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,(R (R Z2166 u110 110) u122 122),Z2839⟩,⟨⟨Z1000,Z3881,Z1000,Z1000⟩,(R u1 Z1656 1),Z2424,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z1150 71),Z4100,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1827,Z2586,(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3352,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1194,Z4133,Z1194,Z1194⟩,Z1858,Z2643⟩,⟨⟨(R u6 Z653 6),Z3610,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1442,Z2025,Z2781⟩,⟨⟨Z880,Z3776,Z880,Z880⟩,(R (R Z1555 u15 15) u27 27),Z2315,Z2875⟩,⟨⟨Z1048,(R (R Z4048 u27 27) u91 91),Z1048,Z1048⟩,Z1710,Z2471,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z421,Z3433,Z421,Z421⟩,⟨(R (R Z1237 u9 9) u27 27),Z4152,(R (R Z1237 u9 9) u27 27),(R (R Z1237 u9 9) u27 27)⟩,(R Z1900 u69 69),Z2686⟩,⟨⟨(R u12 Z751 12),Z3644,(R u12 Z751 12),(R u12 Z751 12)⟩,(R Z1478 u125 125),(R Z2062 u72 72),Z2801⟩,⟨⟨Z925,Z3817,Z925,Z925⟩,(R Z1609 u64 64),Z2339,Z2895⟩,⟨⟨(R u70 Z1086 70),(R (R Z4066 u27 27) u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1743 u66 66),(R u57 Z2503 57),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u12 (R u11 Z532 11) 12),Z3505,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,(R Z1295 u58 58),(R u70 Z1947 70),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3690,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1496,Z2122,Z2819⟩,⟨⟨Z979,Z3854,Z979,Z979⟩,Z1630,Z2390,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z1122 7),Z4085,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1794 u67 67) u107 107),(R (R Z2562 u52 52) u58 58),(R u124 Z3295 124)⟩⟩,⟨⟨⟨Z619,Z3550,Z619,Z619⟩,Z1375,(R u71 Z1991 71),Z2756⟩,⟨⟨Z840,Z3737,Z840,Z840⟩,Z1520,(R u43 (R u11 Z2183 11) 43),Z2844⟩,⟨⟨Z1004,Z3885,Z1004,Z1004⟩,(R u65 Z1675 65),(R Z2433 u107 107),(R u124 Z3086 124)⟩,⟨⟨(R u71 Z1156 71),Z4105,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1832,(R Z2592 u122 122),Z3314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3321,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1172,Z4111,Z1172,Z1172⟩,Z1840,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z632 u69 69),Z3568,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1412,(R u71 Z2000 71),Z2761⟩,⟨⟨Z856,Z3752,Z856,Z856⟩,Z1528,(R u124 Z2263 124),Z2850⟩,⟨⟨Z1022,Z4035,Z1022,Z1022⟩,(R u65 Z1684 65),Z2450,(R u124 Z3097 124)⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z3375,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,⟨Z1204,Z4139,Z1204,Z1204⟩,(R Z1874 u5 5),(R u124 Z2675 124)⟩,⟨⟨(R u70 Z673 70),Z3617,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1456,Z2039,Z2786⟩,⟨⟨(R Z892 u66 66),Z3784,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1570,(R (R Z2326 u110 110) u125 125),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z1057,Z4054,Z1057,Z1057⟩,Z1721,(R Z2484 u110 110),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z453,Z3443,Z453,Z453⟩,⟨(R u121 Z1261 121),Z4158,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1915 6),(R u124 Z2691 124)⟩,⟨⟨Z768,Z3654,Z768,Z768⟩,Z1483,(R u57 Z2072 57),Z2806⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3828,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1614,Z2345,Z2901⟩,⟨⟨(R u70 Z1097 70),(R (R Z4072 u27 27) u91 91),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1749,(R u121 Z2522 121),Z3256⟩⟩,⟨⟨⟨Z580,Z3514,Z580,Z580⟩,Z1301,(R u7 Z1965 7),Z2736⟩,⟨⟨(R u1 Z811 1),Z3712,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1508,(R (R Z2141 u44 44) u58 58),Z2829⟩,⟨⟨Z988,Z3874,Z988,Z988⟩,Z1637,(R Z2406 u15 15),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z1130 7),Z4091,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1800,Z2570,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z3331,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1181,Z4116,Z1181,Z1181⟩,Z1847,(R Z2620 u59 59)⟩,⟨⟨(R u6 Z641 6),Z3591,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1422 u76 76) u91 91),Z2005,Z2766⟩,⟨⟨(R Z866 u2 2),Z3759,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1532,Z2278,Z2856⟩,⟨⟨Z1034,Z4040,Z1034,Z1034⟩,Z1695,(R (R Z2460 u44 44) u64 64),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3382,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1213 u72 72),Z4143,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1881,Z2679⟩,⟨⟨(R u71 Z720 71),Z3623,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1465,Z2048,Z2791⟩,⟨⟨(R Z897 u66 66),Z3791,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1582 u91 91),Z2331,Z2888⟩,⟨⟨(R u6 Z1069 6),Z4058,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1727,Z2488,(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3481,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,⟨Z1274,Z4164,Z1274,Z1274⟩,(R u6 Z1923 6),Z2706⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z3661,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1487,(R u121 Z2096 121),Z2810⟩,⟨⟨Z952,Z3832,Z952,Z952⟩,Z1619,Z2353,Z2906⟩,⟨⟨(R u70 Z1103 70),Z4077,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u43 Z1760 43),(R u121 Z2529 121),(R Z3260 u125 125)⟩⟩,⟨⟨⟨Z607,Z3521,Z607,Z607⟩,Z1309,(R u7 Z1973 7),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3718,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1512,Z2152,Z2836⟩,⟨⟨Z994,Z3878,Z994,Z994⟩,(R u1 Z1647 1),Z2416,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z1144 71),Z4096,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1824 u44 44) u52 52),Z2579,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3339,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1190,Z4121,Z1190,Z1190⟩,Z1851,Z2639⟩,⟨⟨(R u6 Z648 6),Z3596,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1433,Z2019,Z2771⟩,⟨⟨Z875,Z3763,Z875,Z875⟩,Z1538,(R Z2299 u61 61),Z2862⟩,⟨⟨Z1041,Z4044,Z1041,Z1041⟩,Z1704,Z2468,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3388,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u57 Z1223 57),Z4148,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1890,Z2683⟩,⟨⟨(R u71 Z732 71),Z3635,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1475,(R Z2059 u72 72),Z2796⟩,⟨⟨Z905,Z3805,Z905,Z905⟩,(R Z1586 u91 91),Z2335,Z2892⟩,⟨⟨(R u6 Z1076 6),(R (R Z4063 u27 27) u91 91),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,(R u57 Z2497 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u12 (R u11 Z528 11) 12),Z3498,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,(R Z1292 u58 58),(R u70 Z1938 70),(R Z2722 u61 61)⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z3670,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1492,(R u121 Z2109 121),Z2814⟩,⟨⟨(R Z976 u52 52),Z3839,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1625,Z2385,Z2910⟩,⟨⟨(R u7 Z1116 7),Z4082,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1775,Z2541,Z3292⟩⟩,⟨⟨⟨Z613,Z3540,Z613,Z613⟩,(R Z1319 u122 122),(R u7 Z1978 7),Z2753⟩,⟨⟨(R u65 Z834 65),Z3724,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1517,(R Z2167 u122 122),Z2840⟩,⟨⟨Z1001,Z3882,Z1001,Z1001⟩,Z1661,(R Z2429 u107 107),(R u124 Z3083 124)⟩,⟨⟨(R u71 Z1152 71),Z4101,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1828,(R Z2588 u122 122),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3353,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1196,Z4134,Z1196,Z1196⟩,Z1860,Z2644⟩,⟨⟨(R u70 Z661 70),Z3613,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1450 u61 61),Z2028,Z2782⟩,⟨⟨Z882,Z3778,Z882,Z882⟩,Z1562,Z2317,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z1051 u69 69),Z4049,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1715 u2 2),Z2479,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u12 Z433 12),Z3434,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨(R u121 Z1249 121),Z4153,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1901 u69 69),(R u124 Z2687 124)⟩,⟨⟨(R u12 Z752 12),Z3645,(R u12 Z752 12),(R u12 Z752 12)⟩,(R Z1479 u125 125),(R Z2063 u72 72),Z2802⟩,⟨⟨Z928,Z3823,Z928,Z928⟩,(R Z1610 u64 64),Z2340,Z2896⟩,⟨⟨(R u70 Z1089 70),(R (R Z4068 u27 27) u91 91),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1744 u66 66),(R u57 Z2505 57),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u12 (R u11 Z533 11) 12),Z3508,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,Z1296,(R u70 Z1950 70),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3696,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1497,Z2124,Z2820⟩,⟨⟨Z981,Z3861,Z981,Z981⟩,Z1632,(R u43 Z2393 43),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z1124 7),Z4086,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1796 u67 67) u107 107),(R (R Z2563 u52 52) u58 58),(R u124 Z3296 124)⟩⟩,⟨⟨⟨Z622,Z3557,Z622,Z622⟩,Z1386,(R u71 Z1993 71),Z2757⟩,⟨⟨Z845,Z3739,Z845,Z845⟩,Z1522,(R u43 (R u11 Z2188 11) 43),Z2845⟩,⟨⟨Z1006,Z3886,Z1006,Z1006⟩,(R u65 Z1676 65),(R Z2434 u107 107),(R u124 Z3087 124)⟩,⟨⟨Z1158,Z4106,Z1158,Z1158⟩,Z1834,(R Z2593 u122 122),Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3323,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1174,Z4112,Z1174,Z1174⟩,Z1841,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z633,Z3569,Z633,Z633⟩,(R u124 Z1414 124),(R u71 Z2002 71),Z2762⟩,⟨⟨Z858,Z3756,Z858,Z858⟩,Z1529,(R u124 Z2266 124),Z2853⟩,⟨⟨(R Z1025 u5 5),Z4036,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1685 65),(R (R Z2456 u44 44) u64 64),(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3376,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1207,Z4140,Z1207,Z1207⟩,(R Z1875 u5 5),Z2676⟩,⟨⟨(R u70 Z676 70),Z3618,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1457,Z2042,Z2787⟩,⟨⟨(R Z894 u66 66),Z3786,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1575,(R (R Z2327 u110 110) u125 125),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z1060 6),Z4055,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1722,(R Z2485 u110 110),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z454,Z3445,Z454,Z454⟩,⟨(R Z1263 u91 91),Z4160,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u6 Z1918 6),(R u124 Z2693 124)⟩,⟨⟨Z769,Z3656,Z769,Z769⟩,Z1484,(R u57 (R u43 Z2076 43) 57),Z2807⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3829,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1616,Z2346,Z2902⟩,⟨⟨(R u70 Z1099 70),(R (R Z4073 u27 27) u91 91),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u43 Z1751 43),(R u121 Z2523 121),Z3257⟩⟩,⟨⟨⟨Z590,Z3515,Z590,Z590⟩,Z1303,(R u7 Z1967 7),Z2742⟩,⟨⟨Z814,Z3713,Z814,Z814⟩,Z1509,(R (R Z2143 u44 44) u58 58),Z2833⟩,⟨⟨Z990,Z3875,Z990,Z990⟩,Z1638,Z2410,(R u121 Z2942 121)⟩,⟨⟨Z1132,Z4093,Z1132,Z1132⟩,(R (R Z1820 u44 44) u52 52),Z2573,(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3333,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z1184 u8 8),Z4117,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1848,Z2621⟩,⟨⟨(R u6 Z642 6),Z3593,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1428,Z2011,Z2767⟩,⟨⟨(R Z868 u2 2),Z3760,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1533,Z2283,Z2857⟩,⟨⟨Z1035,Z4041,Z1035,Z1035⟩,Z1696,(R (R Z2461 u44 44) u64 64),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3384,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1214 u72 72),Z4145,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1883,Z2680⟩,⟨⟨(R u71 Z721 71),Z3629,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1466,Z2049,Z2792⟩,⟨⟨Z898,Z3792,Z898,Z898⟩,(R Z1583 u91 91),Z2332,Z2889⟩,⟨⟨(R u6 Z1071 6),Z4059,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1730,(R u57 Z2490 57),Z3211⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3489,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,⟨Z1275,Z4167,Z1275,Z1275⟩,(R u6 Z1924 6),Z2707⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z3663,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1488,(R u121 Z2098 121),Z2811⟩,⟨⟨Z972,Z3833,Z972,Z972⟩,Z1620,Z2382,Z2907⟩,⟨⟨Z1105,Z4078,Z1105,Z1105⟩,(R u43 Z1763 43),(R u121 Z2531 121),(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z609,Z3522,Z609,Z609⟩,Z1312,(R u7 Z1974 7),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z828 65),Z3719,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,Z2158,Z2837⟩,⟨⟨Z998,Z3879,Z998,Z998⟩,(R u1 Z1650 1),Z2418,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u71 Z1146 71),Z4097,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1825 u44 44) u52 52),Z2580,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3341,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1191,Z4122,Z1191,Z1191⟩,Z1852,Z2641⟩,⟨⟨(R u6 Z650 6),Z3602,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1434,Z2022,Z2776⟩,⟨⟨Z876,Z3764,Z876,Z876⟩,Z1543,(R Z2302 u61 61),Z2863⟩,⟨⟨Z1043,Z4046,Z1043,Z1043⟩,Z1705,Z2469,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3390,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u57 Z1225 57),Z4149,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1892,(R u124 Z2684 124)⟩,⟨⟨(R Z735 u75 75),Z3641,(R Z735 u75 75),(R Z735 u75 75)⟩,(R Z1476 u125 125),(R Z2060 u72 72),Z2797⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3806,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1587,Z2336,Z2893⟩,⟨⟨(R u6 Z1077 6),(R (R Z4064 u27 27) u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1741 u66 66),(R u57 Z2499 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u12 (R u11 Z529 11) 12),Z3500,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R Z1293 u58 58),(R u70 Z1941 70),Z2723⟩,⟨⟨Z792,Z3684,Z792,Z792⟩,Z1493,(R Z2112 u107 107),Z2815⟩,⟨⟨(R Z977 u52 52),Z3840,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1626,(R u43 Z2387 43),Z2911⟩,⟨⟨(R u7 Z1118 7),Z4083,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1778,Z2548,Z3293⟩⟩,⟨⟨⟨Z616,Z3545,Z616,Z616⟩,(R Z1320 u122 122),Z1979,Z2754⟩,⟨⟨(R u65 Z835 65),Z3733,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1518,(R (R Z2168 u110 110) u122 122),Z2841⟩,⟨⟨Z1002,Z3883,Z1002,Z1002⟩,(R u65 Z1670 65),(R Z2430 u107 107),(R u124 Z3084 124)⟩,⟨⟨(R u71 Z1153 71),Z4102,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1829,(R Z2589 u122 122),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3359,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1198,Z4135,Z1198,Z1198⟩,Z1863,Z2645⟩,⟨⟨(R u70 Z664 70),Z3614,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1451 u61 61),(R Z2033 u8 8),Z2783⟩,⟨⟨Z884,Z3780,Z884,Z884⟩,Z1563,Z2320,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z1053 u69 69),Z4050,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1716 u2 2),Z2481,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u12 Z434 12),Z3437,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨(R u121 Z1251 121),Z4154,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1905,(R u124 Z2688 124)⟩,⟨⟨Z755,Z3651,Z755,Z755⟩,(R Z1480 u125 125),Z2064,Z2803⟩,⟨⟨Z931,Z3824,Z931,Z931⟩,(R Z1611 u64 64),Z2341,Z2897⟩,⟨⟨(R u70 Z1091 70),(R (R Z4069 u27 27) u91 91),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1745 u66 66),(R u57 Z2506 57),Z3245⟩⟩,⟨⟨⟨(R u12 Z538 12),Z3509,(R u12 Z538 12),(R u12 Z538 12)⟩,Z1297,(R Z1952 u110 110),Z2729⟩,⟨⟨(R u1 Z804 1),Z3707,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1499,Z2135,Z2821⟩,⟨⟨Z982,Z3866,Z982,Z982⟩,Z1634,(R u43 Z2394 43),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z1126 7),Z4088,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1797 u67 67) u107 107),(R (R Z2565 u52 52) u58 58),(R u124 Z3297 124)⟩⟩,⟨⟨⟨Z625,Z3563,Z625,Z625⟩,(R u12 Z1387 12),(R u71 Z1994 71),Z2758⟩,⟨⟨Z847,Z3743,Z847,Z847⟩,Z1523,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2846⟩,⟨⟨Z1013,Z4032,Z1013,Z1013⟩,(R u65 Z1679 65),Z2435,(R u124 Z3088 124)⟩,⟨⟨Z1163,Z4107,Z1163,Z1163⟩,Z1836,Z2594,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1672697 ok1672697)
