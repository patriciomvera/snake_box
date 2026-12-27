import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2476229 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 13577312605488510795824) (lf 548869) (lf 548869)) (node (lf 125905692598437) (lf 3441009) (lf 125905692598437) (lf 125905692598437)) (lf 1564831) (lf 122610379350171)) (node (node (lf 1302673) (lf 139105067049149) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 12080701492) (lf 1417261) (lf 1417261)) (lf 8412670172895966150788) (lf 15101321375)) (node (node (lf 1237139) (lf 3195149) (lf 1237139) (lf 1237139)) (node (lf 3557187603) (lf 125355600674856) (lf 3557187603) (lf 3557187603)) (lf 15906480325) (lf 1603340847750348836)) (node (node (lf 2214846491) (lf 3391803) (lf 2214846491) (lf 2214846491)) (lf 101716973658265) (lf 12544200349672429731908) (lf 1630363544824922154))) (node (node (node (lf 1597603) (lf 9445818464107210014896) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 3391869) (lf 127004935774371) (lf 127004935774371)) (lf 17248542897) (lf 68725718605909)) (node (node (lf 1450129) (lf 141304358887647) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 16644104312) (lf 11879686309) (lf 11879686309)) (lf 15638077639) (lf 53332689952801)) (node (node (lf 119307817394327) (lf 3424537) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538661834789) (lf 116560715481146) (lf 33538661834789) (lf 33538661834789)) (lf 14966989007) (lf 1612349146651181094)) (node (node (lf 14966841503) (lf 3342663) (lf 14966841503) (lf 14966841503)) (lf 11584834534455804051498) (lf 14564352151) (lf 68726792429645))) (node (node (node (lf 1237127) (lf 2039929) (lf 1237127) (lf 1237127)) (node (lf 31338833158153) (lf 10200743941) (lf 31338833158153) (lf 31338833158153)) (lf 5033730115) (lf 121510733455565)) (node (node (lf 29138736029715) (lf 141304358904033) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 14630920282) (lf 7449468967) (lf 7449468967)) (lf 1663051) (lf 123709890961569)) (node (node (lf 87421711769747) (lf 3522851) (lf 87421711769747) (lf 87421711769747)) (node (lf 846776247694688404) (lf 139652204838996) (lf 846776247694688404) (lf 846776247694688404)) (lf 16174948559) (lf 132506789404901)) (node (node (lf 2885984291) (lf 3490133) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 15101272277) (lf 8523751535))) (node (node (node (lf 1679505) (lf 16980599003) (lf 1679505) (lf 1679505)) (node (lf 8560118005452542083208) (lf 15435874309) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 9298154428528259072156)) (node (node (lf 99516339658901) (lf 3195139) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695672361) (lf 98966247473176) (lf 62125695672361) (lf 62125695672361)) (lf 6241755211) (lf 811075)) (node (node (lf 4093878293) (lf 3457325) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119897) (lf 136354743648356) (lf 66524279119897) (lf 66524279119897)) (lf 14295916739) (lf 16712081641)) (node (node (lf 8338730055520019054755) (lf 3424613) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685058205) (lf 16711950553) (lf 132507192058063)))) (node (node (node (node (lf 286739) (lf 132507192107217) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 3539313) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819325103) (lf 138003676356763)) (node (node (lf 1433735) (lf 1153060609606910172) (lf 1433735) (lf 1433735)) (node (lf 7315234859) (lf 14228185172) (lf 7315234859) (lf 7315234859)) (lf 1630403) (lf 17114587355)) (node (node (lf 18143619751945) (lf 3326221) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550840499) (lf 138549740404776) (lf 12550840499) (lf 12550840499)) (lf 5436465227) (lf 130307497681093)) (node (node (lf 6375596059) (lf 3277117) (lf 6375596059) (lf 6375596059)) (lf 16711622825) (lf 12544200349672429617172) (lf 7584194637))) (node (node (node (lf 172037) (lf 9445818463007429755056) (lf 172037) (lf 172037)) (node (lf 11745419427) (lf 3506557) (lf 11745419427) (lf 11745419427)) (lf 17248526521) (lf 68725987057749)) (node (node (lf 3422724115) (lf 1153061709118554334) (lf 3422724115) (lf 3422724115)) (node (lf 15906218149) (lf 17046757502) (lf 15906218149) (lf 15906218149)) (lf 14564335813) (lf 12986944728738600517664)) (node (node (lf 7969822190145161576596) (lf 3244315) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339638464533) (lf 126456320278586) (lf 31339638464533) (lf 31339638464533)) (lf 16040714443) (lf 13208364209366475784230)) (node (node (lf 53328528777241) (lf 3342667) (lf 53328528777241) (lf 53328528777241)) (lf 103916399648923) (lf 14967005335) (lf 132507057823917))) (node (node (node (lf 9740061023700435124228) (lf 8120893496) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10920724719606218145800) (lf 12080021509) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5570617411) (lf 139103053766813)) (node (node (lf 29139004497941) (lf 141304224751841) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 15302008932) (lf 12819243183) (lf 12819243183)) (lf 6107521091) (lf 9445746397716005191840)) (node (node (lf 102815008776339) (lf 3227943) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416508055) (lf 131956025983066) (lf 12416508055) (lf 12416508055)) (lf 132506252353741) (lf 136905372803303)) (node (node (lf 3422871587) (lf 3440987) (lf 3422871587) (lf 3422871587)) (lf 68723570810909) (lf 1843417) (lf 62129856897103))) (node (node (node (lf 1417373) (lf 16846119099) (lf 1417373) (lf 1417373)) (node (lf 32438613270563) (lf 16643981317) (lf 32438613270563) (lf 32438613270563)) (lf 11953868503918561476612) (lf 69825498701915)) (node (node (lf 6641530511650192507012) (lf 3326211) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 123155503644696) (lf 11879702701) (lf 11879702701)) (lf 7315529805) (lf 15369789603)) (node (node (lf 10805813403) (lf 3309873) (lf 10805813403) (lf 10805813403)) (node (lf 12416622761) (lf 136354877866086) (lf 12416622761) (lf 12416622761)) (lf 1728659) (lf 9150666052579048063144)) (node (node (lf 55528894275619) (lf 3359079) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 1794139) (lf 140203773452495)))) (node (node (node (node (lf 1204357) (lf 132507192074417) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 3473779) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 9224371956933029609626)) (node (node (lf 1695919) (lf 1153060608667254972) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 15033491552) (lf 4094009381) (lf 4094009381)) (lf 1892551) (lf 17114587343)) (node (node (lf 84628054144109948558278664) (lf 3260687) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1466531) (lf 119858847760436) (lf 1466531) (lf 1466531)) (lf 5302214727) (lf 130307497435301)) (node (node (lf 10805829783) (lf 3547567) (lf 10805829783) (lf 10805829783)) (lf 34638710399019) (lf 119311307415701) (lf 7315693613))) (node (node (node (lf 1220741) (lf 203416228479026) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 3408255) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 855787295642878112) (lf 68725718556749)) (node (node (lf 5570256915) (lf 1148555359906676926) (lf 5570256915) (lf 5570256915)) (node (lf 3288719403) (lf 11275477032) (lf 3288719403) (lf 3288719403)) (lf 15638143185) (lf 123710025212121)) (node (node (lf 1269787) (lf 3522845) (lf 1269787) (lf 1269787)) (node (lf 11363464594523139899412) (lf 139650460008506) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8781650092566125297862) (lf 131407143526567)) (node (node (lf 123705863954585) (lf 3342673) (lf 123705863954585) (lf 123705863954585)) (lf 9224227824150620029098) (lf 118761350283414) (lf 139104127590573))) (node (node (node (lf 368657) (lf 136904835801273) (lf 368657) (lf 368657)) (node (lf 128104984289447) (lf 14227767301) (lf 128104984289447) (lf 128104984289447)) (lf 13624713411) (lf 139103322218701)) (node (node (lf 83417800140907063963435012) (lf 17249050849) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452267) (lf 16107315312) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 1859683)) (node (node (lf 837756402579759250) (lf 3424553) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104465954128038) (lf 125359358771296) (lf 104465954128038) (lf 104465954128038)) (lf 6107603027) (lf 136904835915945)) (node (node (lf 11476967587) (lf 3318163) (lf 11476967587) (lf 11476967587)) (lf 12685107357) (lf 1777817) (lf 8523735143))) (node (node (node (lf 253969) (lf 208915598770236) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 17046683653) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15369543875) (lf 69825364451407)) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 11879686313) (lf 136349643374616) (lf 11879686313) (lf 11879686313)) (lf 14027432139) (lf 1876069)) (node (node (lf 10805813397) (lf 3424565) (lf 10805813397) (lf 10805813397)) (node (lf 1515673) (lf 138554572243056) (lf 1515673) (lf 1515673)) (lf 48933972369477) (lf 7315677259)) (node (node (lf 55528894341157) (lf 3539303) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705583) (lf 52232909905995) (lf 1080995317645164718)))) (node (node (node (node (lf 1335431) (lf 132507057660081) (lf 1335431) (lf 1335431)) (node (lf 10846892702916925472774) (lf 3449251) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12819341473) (lf 53332555817045)) (node (node (lf 401425) (lf 210015244632126) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 15436144742) (lf 11879686315) (lf 11879686315)) (lf 15503843527) (lf 53332690051161)) (node (node (lf 84628054252200188107194376) (lf 3277077) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1482805) (lf 131953475846196) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 1062975421309026468)) (node (node (lf 12819095707) (lf 3342661) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 990910679573217428) (lf 62129722662989))) (node (node (node (lf 188423) (lf 1859795) (lf 188423) (lf 188423)) (node (lf 31339370061863) (lf 3539327) (lf 31339370061863) (lf 31339370061863)) (lf 1153025970560958624) (lf 123709890978005)) (node (node (lf 12013756563) (lf 17249067261) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 12483436602) (lf 3154468903) (lf 3154468903)) (lf 1044949476048404616) (lf 123710025179345)) (node (node (lf 50031738740763) (lf 3277089) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996881045) (lf 126458065109076) (lf 103915996881045) (lf 103915996881045)) (lf 12396644407632502292496) (lf 1071984270166999206)) (node (node (lf 15100813465) (lf 3375445) (lf 15100813465) (lf 15100813465)) (lf 9224227823600260169882) (lf 66526963769429) (lf 1135039063399170220))) (node (node (node (lf 630829) (lf 136904768684216) (lf 630829) (lf 630829)) (node (lf 128105521225897) (lf 15033171973) (lf 128105521225897) (lf 128105521225897)) (lf 15235342531) (lf 9298167940976811344076)) (node (node (lf 117108257235091) (lf 17248952545) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 16912621692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119860459299010) (lf 6778806307)) (node (node (lf 1946378261) (lf 3162411) (lf 1946378261) (lf 1946378261)) (node (lf 104465551376534) (lf 138553498501216) (lf 104465551376534) (lf 104465551376534)) (lf 6107586579) (lf 132506789388457)) (node (node (lf 12013854883) (lf 3490145) (lf 12013854883) (lf 12013854883)) (lf 139100906021045) (lf 123709622493337) (lf 8523735087))) (node (node (node (lf 385055) (lf 1711436585126035516) (lf 385055) (lf 385055)) (node (lf 95669055742114) (lf 10201653272) (lf 95669055742114) (lf 95669055742114)) (lf 14295867589) (lf 140202833862875)) (node (node (lf 10671562903) (lf 3178761) (lf 10671562903) (lf 10671562903)) (node (lf 8855234388183685070992) (lf 102265856147496) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027432133) (lf 1603340847750594628)) (node (node (lf 14832345237) (lf 3178809) (lf 14832345237) (lf 14832345237)) (node (lf 16711622809) (lf 139654889193596) (lf 16711622809) (lf 16711622809)) (lf 46734814781461) (lf 7449894955)) (node (node (lf 99517413499043) (lf 3457387) (lf 99517413499043) (lf 99517413499043)) (lf 12819325103) (lf 12765561280206010400794) (lf 62129856716849))))) (node (node (node (node (node (lf 155655) (lf 1657386792661942320) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 3457393) (lf 125906229469349) (lf 125906229469349)) (lf 2089151) (lf 121510733439131)) (node (node (lf 1433745) (lf 141304224653533) (lf 1433745) (lf 1433745)) (node (lf 3288703019) (lf 12482723847) (lf 3288703019) (lf 3288703019)) (lf 1630279) (lf 140202833862863)) (node (node (lf 1302679) (lf 3244301) (lf 1302679) (lf 1302679)) (node (lf 3959840803) (lf 126455112319016) (lf 3959840803) (lf 3959840803)) (lf 15906611405) (lf 130307766132963)) (node (node (lf 4228128799) (lf 3440955) (lf 4228128799) (lf 4228128799)) (lf 136901614280873) (lf 12544200349672429731860) (lf 1941613))) (node (node (node (lf 873787397950718084) (lf 8892402629997261095088) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745435815) (lf 3416479) (lf 11745435815) (lf 11745435815)) (lf 17248542881) (lf 51133398294557)) (node (node (lf 1712273) (lf 141304358887615) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 16912449543) (lf 12685025453) (lf 12685025453)) (lf 14027382921) (lf 53332555800657)) (node (node (lf 101715094462601) (lf 3490073) (lf 101715094462601) (lf 101715094462601)) (node (lf 33538661834773) (lf 119859250413626) (lf 33538661834773) (lf 33538661834773)) (lf 16040730831) (lf 13208364209366475784230)) (node (node (lf 8191210140627843104918) (lf 3162443) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455804051482) (lf 14967054535) (lf 68726792429613))) (node (node (node (lf 1368199) (lf 991320) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218145828) (lf 10201636888) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5570601027) (lf 139103053766869)) (node (node (lf 46730922074131) (lf 17249067249) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 15033171985) (lf 7449600047) (lf 7449600047)) (lf 5167996995) (lf 123709890896033)) (node (node (lf 102815008792731) (lf 3178789) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163456660) (lf 123159932829786) (lf 846777897163456660) (lf 846777897163456660)) (lf 132506252353743) (lf 136904835916005)) (node (node (lf 3422855203) (lf 3539285) (lf 3422855203) (lf 3422855203)) (lf 68723570860077) (lf 1777877) (lf 7584211023))) (node (node (node (lf 1286277) (lf 16980598971) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123400) (lf 15436128358) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734412128323) (lf 9298167940976408625308)) (node (node (lf 117108525703317) (lf 3219847) (lf 117108525703317) (lf 117108525703317)) (node (lf 11215841098488869093392) (lf 102264782405656) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7315497035) (lf 811043)) (node (node (lf 6241361941) (lf 3522861) (lf 6241361941) (lf 6241361941)) (node (lf 66524279021593) (lf 138553766936676) (lf 66524279021593) (lf 66524279021593)) (lf 14295916691) (lf 136905372803241)) (node (node (lf 1351717) (lf 3457381) (lf 1351717) (lf 1351717)) (lf 16980091061) (lf 15101272217) (lf 132507192058031)))) (node (node (node (node (lf 548883) (lf 132507192107185) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 3359091) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12819325087) (lf 9224371956933029675210)) (node (node (lf 1695879) (lf 1153060609606910140) (lf 1695879) (lf 1695879)) (node (lf 3288703013) (lf 14630469639) (lf 3288703013) (lf 3288703013)) (lf 15503777987) (lf 14967070879)) (node (node (lf 31338296188949) (lf 3162383) (lf 31338296188949) (lf 31338296188949)) (node (lf 12148170915) (lf 139649252048936) (lf 12148170915) (lf 12148170915)) (lf 5436465223) (lf 130307766132933)) (node (node (lf 6375596055) (lf 3277119) (lf 6375596055) (lf 6375596055)) (lf 16711622809) (lf 121510330785989) (lf 7584194605))) (node (node (node (lf 303109) (lf 811091) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 3539325) (lf 127005338427555) (lf 127005338427555)) (lf 12685025441) (lf 53332555767837)) (node (node (lf 5570207763) (lf 1153061709118554302) (lf 5570207763) (lf 5570207763)) (node (lf 15906349229) (lf 10200743953) (lf 15906349229) (lf 15906349229)) (lf 15638077637) (lf 12986944728738600452128)) (node (node (lf 7969822186296669536392) (lf 3277083) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464596172608782372) (lf 131953878499386) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966972615) (lf 128108608643271)) (node (node (lf 10625473221738958618640) (lf 3178833) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399583387) (lf 14966907031) (lf 139104396091597))) (node (node (node (lf 11342651529) (lf 8120893496) (lf 11342651529) (lf 11342651529)) (node (lf 10920724719606218129416) (lf 12080685108) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5570650179) (lf 123709890928845)) (node (node (lf 46731190542357) (lf 17249050873) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040468655) (lf 15435874321) (lf 16040468655) (lf 16040468655)) (lf 12175256455500821782594) (lf 9445746397716005126304)) (node (node (lf 120407194820755) (lf 3309863) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819259543) (lf 136354072559706) (lf 12819259543) (lf 12819259543)) (lf 16175079633) (lf 16175145191)) (node (node (lf 6644129827) (lf 3490139) (lf 6644129827) (lf 6644129827)) (lf 11658617006051033448476) (lf 16711950553) (lf 62129856897071))) (node (node (node (lf 1679517) (lf 1144052860663316666) (lf 1679517) (lf 1679517)) (node (lf 3959791659) (lf 16644087928) (lf 3959791659) (lf 3959791659)) (lf 11953940561512599404548) (lf 53332690034719)) (node (node (lf 7822122132367603810436) (lf 3350935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702697) (lf 125354526933016) (lf 11879702697) (lf 11879702697)) (lf 6241755205) (lf 15504007363)) (node (node (lf 10537361557) (lf 3326257) (lf 10537361557) (lf 10537361557)) (node (lf 12416622745) (lf 138553901154406) (lf 12416622745) (lf 12416622745)) (lf 14698569923) (lf 7449976931)) (node (node (lf 29140078370853) (lf 3408231) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 52233044189259) (lf 140203773452463)))) (node (node (node (node (lf 1335429) (lf 132507191877809) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 3506547) (lf 56627600613411) (lf 56627600613411)) (lf 17114325167) (lf 9224362949183415074970)) (node (node (lf 927837191354318982) (lf 2089087) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 15301640199) (lf 7315234853) (lf 7315234853)) (lf 13893165251) (lf 17114587295)) (node (node (lf 84628054252200188107210772) (lf 3293455) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1466515) (lf 123157382692916) (lf 1466515) (lf 1466515)) (lf 6375989323) (lf 1062977070778040516)) (node (node (lf 12819112095) (lf 3178821) (lf 12819112095) (lf 12819112095)) (lf 34638710399003) (lf 121510330671253) (lf 8389501005))) (node (node (node (lf 1351813) (lf 2056419) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 3441023) (lf 1384489) (lf 1384489)) (lf 1153025970829459632) (lf 68725718556701)) (node (node (lf 10134659219) (lf 141304359002361) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 12080021521) (lf 3288719399) (lf 3288719399)) (lf 15638077577) (lf 123710025212113)) (node (node (lf 50029859676187) (lf 3178785) (lf 50029859676187) (lf 50029859676187)) (node (lf 11363464596172608667668) (lf 119860995244116) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1712209) (lf 127008828350631)) (node (node (lf 15100813471) (lf 3162451) (lf 15100813471) (lf 15100813471)) (lf 9224227824150620029082) (lf 122060287819926) (lf 1135039063399366860))) (node (node (node (lf 630801) (lf 140754200363224) (lf 630801) (lf 630801)) (node (lf 128105521160359) (lf 14228168788) (lf 128105521160359) (lf 128105521160359)) (lf 14161584323) (lf 139103322218653)) (node (node (lf 83418980732527781374738436) (lf 141303956250849) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226791) (lf 16643981329) (lf 12819226791) (lf 12819226791)) (lf 120410416439491) (lf 6913040483)) (node (node (lf 981871590655615122) (lf 3457321) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954128022) (lf 126458870415456) (lf 104465954128022) (lf 104465954128022)) (lf 5704933443) (lf 15638257833)) (node (node (lf 12013838499) (lf 3375457) (lf 12013838499) (lf 12013838499)) (lf 16980091067) (lf 16711884953) (lf 7449927759))) (node (node (node (lf 385041) (lf 208915598639164) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 17046741118) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 69825364451359)) (node (node (lf 1252017190627065862) (lf 3514795) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 132503030833321) (lf 138548666662936) (lf 132503030833321) (lf 132503030833321)) (lf 13758980293) (lf 59930162520133)) (node (node (lf 12684894365) (lf 3473717) (lf 12684894365) (lf 12684894365)) (node (lf 2039993) (lf 139654083887216) (lf 2039993) (lf 2039993)) (lf 48933972369429) (lf 7315677227)) (node (node (lf 88255274378863047984037892) (lf 3359083) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705567) (lf 52232909840411) (lf 1144046262788145326)))) (node (node (node (node (lf 1597575) (lf 141303419314353) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 3187075) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 17248542909) (lf 68725987057755)) (node (node (lf 663569) (lf 210015244501054) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 16107044871) (lf 11611234469) (lf 11611234469)) (lf 14027382981) (lf 53332690051153)) (node (node (lf 88520954929301) (lf 3227927) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286643) (lf 136351522422836) (lf 33538930286643) (lf 33538930286643)) (lf 7449862223) (lf 1062977070777794724)) (node (node (lf 14966579355) (lf 3162439) (lf 14966579355) (lf 14966579355)) (lf 34638576115739) (lf 972894631594852500) (lf 62129722662957))) (node (node (node (lf 319495) (lf 1859763) (lf 319495) (lf 319495)) (node (lf 31338833174537) (lf 1105925) (lf 31338833174537) (lf 31338833174537)) (lf 1153024871049330848) (lf 123709890977997)) (node (node (lf 14161240211) (lf 141304358969585) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 14227767313) (lf 4228243499) (lf 4228243499)) (lf 1044953874094915720) (lf 123710025179297)) (node (node (lf 50031738707987) (lf 3359011) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163571364) (lf 131955623329876) (lf 846777897163571364) (lf 846777897163571364)) (lf 12396716465226540220432) (lf 1044962122311188646)) (node (node (lf 8264866511433774596240) (lf 3391829) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1548349) (lf 53332287332377) (lf 1135037413527748780))) (node (node (node (lf 9887797121271134814212) (lf 1153058409375531192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6789194545579406164104) (lf 15033475168) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161633475) (lf 8265136760400524181660)) (node (node (lf 99516339626131) (lf 9482770506747171700960) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 17046683665) (lf 1450033) (lf 1450033)) (lf 1679437) (lf 843875)) (node (node (lf 6241361947) (lf 3195179) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 139653010145376) (lf 1515577) (lf 1515577)) (lf 12470404363979179180050) (lf 16712016101)) (node (node (lf 15235080355) (lf 3514795) (lf 15235080355) (lf 15235080355)) (lf 139100906021037) (lf 16711885013) (lf 69826438291535))) (node (node (node (lf 647199) (lf 141304224768237) (lf 647199) (lf 647199)) (node (lf 102266259734699) (lf 11274616839) (lf 102266259734699) (lf 102266259734699)) (lf 15369609413) (lf 123710025195679)) (node (node (lf 1253527) (lf 3211529) (lf 1253527) (lf 1253527)) (node (lf 1466419) (lf 116559507521576) (lf 1466419) (lf 1466419)) (lf 14832771277) (lf 1603340847750594596)) (node (node (lf 14832607389) (lf 3211577) (lf 14832607389) (lf 14832607389)) (lf 12416622761) (lf 51133264076869) (lf 1630363545496207434)) (node (node (lf 125905692565667) (lf 3285391) (lf 125905692565667) (lf 125905692565667)) (lf 12819325087) (lf 12765570287405265141786) (lf 1657386792662171728))))) (node (node (node (node (node (lf 286727) (lf 1657386792527724592) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 3482023) (lf 125906229502117) (lf 125906229502117)) (lf 17114325167) (lf 121510733373595)) (node (node (lf 1695889) (lf 141304224522429) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 12483354682) (lf 3020251173) (lf 3020251173)) (lf 1468216364241534982) (lf 140202833862815)) (node (node (lf 1253401) (lf 3260685) (lf 1253401) (lf 1253401)) (node (lf 3959840787) (lf 131952670539816) (lf 3959840787) (lf 3959840787)) (lf 8707854109071898132676) (lf 128108474425541)) (node (node (lf 6375612447) (lf 3506491) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 12544182333624451366932) (lf 7584194661))) (node (node (node (lf 1089541) (lf 9445818464107209818288) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 3441021) (lf 127005338443943) (lf 127005338443943)) (lf 12685090993) (lf 68725718605853)) (node (node (lf 1204243) (lf 141304358756543) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 16912539772) (lf 15906250925) (lf 15906250925)) (lf 15638143175) (lf 12986944728738600517712)) (node (node (lf 101715094446217) (lf 3162395) (lf 101715094446217) (lf 101715094446217)) (node (lf 29140480991253) (lf 123157785346106) (lf 29140480991253) (lf 29140480991253)) (lf 13893198023) (lf 1612345298024710182)) (node (node (lf 1318945) (lf 3195211) (lf 1318945) (lf 1318945)) (lf 11584825526706189451290) (lf 14967054487) (lf 139104396091621))) (node (node (node (lf 1630343) (lf 991288) (lf 1630343) (lf 1630343)) (node (lf 10920688686960707141640) (lf 11274616837) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 6644342851) (lf 121510733455517)) (node (node (lf 46731190509587) (lf 17249067233) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702699) (lf 15033573472) (lf 11879702699) (lf 11879702699)) (lf 6107537483) (lf 9445746397716005191888)) (node (node (lf 102814874558611) (lf 3227941) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416606359) (lf 125358956118106) (lf 12416606359) (lf 12416606359)) (lf 15101206733) (lf 15638257893)) (node (node (lf 6644080675) (lf 3359067) (lf 6644080675) (lf 6644080675)) (lf 68723570860061) (lf 16711885013) (lf 7584210991))) (node (node (node (lf 1417349) (lf 17114816731) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034107016) (lf 16107044869) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042021443) (lf 1826911)) (node (node (lf 117110136316053) (lf 3227907) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124826914795126800) (lf 116558433779736) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 5436448837) (lf 15504023779)) (node (node (lf 6241624093) (lf 3178801) (lf 6241624093) (lf 6241624093)) (node (lf 1405189058262794264) (lf 139653278580836) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1794259) (lf 16175145129)) (node (node (lf 29139809902627) (lf 3506533) (lf 29139809902627) (lf 29139809902627)) (lf 16980091053) (lf 136904298930329) (lf 140203907735759)))) (node (node (node (node (lf 548899) (lf 141303419363561) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 3391859) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114325179) (lf 8191345281055680184474)) (node (node (lf 1433759) (lf 1153060609606779068) (lf 1433759) (lf 1433759)) (node (lf 4094042157) (lf 14630838362) (lf 4094042157) (lf 4094042157)) (lf 1695943) (lf 140202699612367)) (node (node (lf 48930482233365) (lf 3211535) (lf 48930482233365) (lf 48930482233365)) (node (lf 12148170899) (lf 102266661453876) (lf 12148170899) (lf 12148170899)) (lf 6376005711) (lf 130307766132901)) (node (node (lf 6375858207) (lf 3309887) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 121510330785941) (lf 8389501029))) (node (node (node (lf 565253) (lf 811059) (lf 565253) (lf 565253)) (node (lf 15503515811) (lf 3359103) (lf 15503515811) (lf 15503515811)) (lf 17248526497) (lf 68725987057741)) (node (node (lf 1812127763) (lf 1153061709118423230) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 10201735192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15638143173) (lf 12986944728738332016672)) (node (node (lf 7969822190145161576584) (lf 3440925) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608782356) (lf 136351925076026) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040714439) (lf 128108608643239)) (node (node (lf 10805829789) (lf 3211601) (lf 10805829789) (lf 10805829789)) (lf 105015911211163) (lf 122060287918278) (lf 139104396091565))) (node (node (node (lf 6198790635083801870468) (lf 141303956185305) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 12482723845) (lf 97318121824421) (lf 97318121824421)) (lf 6644392003) (lf 139103322218709)) (node (node (lf 46732801155093) (lf 141304224686305) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 15436226662) (lf 11745452199) (lf 11745452199)) (lf 113813212455107) (lf 9445746397715736690848)) (node (node (lf 120409073901723) (lf 3375401) (lf 120409073901723) (lf 120409073901723)) (node (lf 12013854871) (lf 138553095848026) (lf 12013854871) (lf 12013854871)) (lf 8855446076609906966672) (lf 132506789404841)) (node (node (lf 87650737709102135901454371) (lf 3277149) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12685107381) (lf 15101272217) (lf 69826572574799))) (node (node (node (lf 1679533) (lf 2072701) (lf 1679533) (lf 1679533)) (node (lf 3959808043) (lf 16912449541) (lf 3959808043) (lf 3959808043)) (lf 13758931139) (lf 69825498701903)) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030849705) (lf 126454038577176) (lf 132503030849705) (lf 132503030849705)) (lf 7315497029) (lf 15504007331)) (node (node (lf 12684861595) (lf 3375413) (lf 12684861595) (lf 12684861595)) (node (lf 16711622837) (lf 139653412798566) (lf 16711622837) (lf 16711622837)) (lf 14698569875) (lf 7449976907)) (node (node (lf 55528357437477) (lf 3424615) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 52233044189211) (lf 1144046262788341966)))) (node (node (node (node (lf 1597573) (lf 141303419347177) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 3539315) (lf 56628003282983) (lf 56628003282983)) (lf 17114325151) (lf 9224371956382669815962)) (node (node (lf 139273) (lf 69826438225983) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 15301927012) (lf 7315365933) (lf 7315365933)) (lf 127007486173379) (lf 9371954918371161129118)) (node (node (lf 84628054252196339615170568) (lf 3326223) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12550824099) (lf 125356405981236) (lf 12550824099) (lf 12550824099)) (lf 7449731147) (lf 1062977070778040484)) (node (node (lf 14966595743) (lf 3195205) (lf 14966595743) (lf 14966595743)) (lf 33539064487979) (lf 990910679573217476) (lf 8389500973))) (node (node (node (lf 1613957) (lf 2056403) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 3473791) (lf 26940786663461) (lf 26940786663461)) (lf 1153025970829459616) (lf 105180088500219139439820828)) (node (node (lf 10403094675) (lf 141304359002353) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 12080783412) (lf 4228259887) (lf 4228259887)) (lf 1044953874766020804) (lf 141302345490653)) (node (node (lf 50029725442067) (lf 3211553) (lf 50029725442067) (lf 50029725442067)) (node (lf 103916265447589) (lf 123159530176596) (lf 103916265447589) (lf 103916265447589)) (lf 62128917192783) (lf 131407143297191)) (node (node (lf 10805813401) (lf 3227987) (lf 10805813401) (lf 10805813401)) (lf 9224227824150619963546) (lf 122059885166742) (lf 1135039063399366828))) (node (node (node (lf 368669) (lf 140754200363192) (lf 368669) (lf 368669)) (node (lf 97318121808009) (lf 14630469637) (lf 97318121808009) (lf 97318121808009)) (lf 15235326147) (lf 139103053717709)) (node (node (lf 86321931657363) (lf 17249018097) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 16644186232) (lf 16040452263) (lf 16040452263)) (lf 113263389532354) (lf 827491)) (node (node (lf 981886983818403986) (lf 3506473) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101167016493206) (lf 131956428636256) (lf 101167016493206) (lf 101167016493206)) (lf 5704933395) (lf 136905372803301)) (node (node (lf 15235063971) (lf 3408225) (lf 15235063971) (lf 15235063971)) (lf 103916399665325) (lf 15101272277) (lf 7449927727))) (node (node (node (lf 647185) (lf 1711436585126035516) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 1187975) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 15101321435)) (node (node (lf 10268893331) (lf 3547567) (lf 10268893331) (lf 10268893331)) (node (lf 16174686381) (lf 139648178307096) (lf 16174686381) (lf 16174686381)) (lf 14832738507) (lf 59930162520101)) (node (node (lf 14832378013) (lf 3506485) (lf 14832378013) (lf 14832378013)) (node (lf 12416524441) (lf 138555109113976) (lf 12416524441) (lf 12416524441)) (lf 51132995625029) (lf 7315480619)) (node (node (lf 99517145063587) (lf 3391851) (lf 99517145063587) (lf 99517145063587)) (lf 1432179320012783646) (lf 12765570287955625001034) (lf 1144045712428351662)))) (node (node (node (node (lf 1335443) (lf 132506789224625) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 3219847) (lf 96218610196643) (lf 96218610196643)) (lf 12819308705) (lf 53332555816989)) (node (node (lf 1187977) (lf 1720444884026638398) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 16107233392) (lf 12684992683) (lf 12684992683)) (lf 14564253893) (lf 53332690051105)) (node (node (lf 84122774184073) (lf 3277079) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638579237) (lf 138550545711156) (lf 31339638579237) (lf 31339638579237)) (lf 14027448523) (lf 1892455)) (node (node (lf 12819095703) (lf 3211591) (lf 12819095703) (lf 12819095703)) (lf 34638576050203) (lf 990909030104334484) (lf 68727060930637))) (node (node (node (lf 581639) (lf 1728691) (lf 581639) (lf 581639)) (node (lf 31339370061861) (lf 1187845) (lf 31339370061861) (lf 31339370061861)) (lf 1597507) (lf 139103322218715)) (node (node (lf 7748434236364146507923) (lf 141304358969569) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 14228267092) (lf 7449468971) (lf 7449468971)) (lf 1044953874766020744) (lf 141302345490641)) (node (node (lf 10404224882845128286226) (lf 3424547) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163571348) (lf 136353669906516) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027448525) (lf 1071984270166769830)) (node (node (lf 1335331) (lf 3424597) (lf 1335331) (lf 1335331)) (lf 33539064504365) (lf 66526426865689) (lf 1957999))) (node (node (node (lf 1286289) (lf 1153058409375531192) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123428) (lf 15301640197) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235375299) (lf 9298167940976811344028)) (node (node (lf 117108525670547) (lf 3162371) (lf 117108525670547) (lf 117108525670547)) (node (lf 26941189365801) (lf 17046839422) (lf 26941189365801) (lf 26941189365801)) (lf 5436448843) (lf 6913024067)) (node (node (lf 2214830101) (lf 3244331) (lf 2214830101) (lf 2214830101)) (node (lf 31339638497305) (lf 126459138850916) (lf 31339638497305) (lf 31339638497305)) (lf 1745107) (lf 136904835899561)) (node (node (lf 12013887651) (lf 3375461) (lf 12013887651) (lf 12013887651)) (lf 139100906021021) (lf 14564368537) (lf 69826438291503))) (node (node (node (lf 647215) (lf 141304224768221) (lf 647215) (lf 647215)) (node (lf 102266125508770) (lf 11275395112) (lf 102266125508770) (lf 102266125508770)) (lf 15369674949) (lf 15101321423)) (node (node (lf 10671546515) (lf 3227913) (lf 10671546515) (lf 10671546515)) (node (lf 3959857203) (lf 119858042454056) (lf 3959857203) (lf 3959857203)) (lf 15906513101) (lf 1603336999258325028)) (node (node (lf 8117414157133615939732) (lf 3277113) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416622745) (lf 51133264076821) (lf 1630363545496207402)) (node (node (lf 125906229436579) (lf 3375473) (lf 125906229436579) (lf 125906229436579)) (lf 17114325179) (lf 122610379350227) (lf 1657386792662171696))))) (node (node (node (node (node (lf 548871) (lf 141303419363565) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 3506545) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325151) (lf 122610245066907)) (node (node (lf 1302663) (lf 139104127525053) (lf 1302663) (lf 1302663)) (node (lf 4094009387) (lf 14227767303) (lf 4094009387) (lf 4094009387)) (lf 13893165251) (lf 14967070927)) (node (node (lf 48932092846103) (lf 3293453) (lf 48932092846103) (lf 48932092846103)) (node (lf 1482931) (lf 136350717116456) (lf 1482931) (lf 1482931)) (lf 1695823) (lf 128108474425509)) (node (node (lf 4228112411) (lf 3522875) (lf 4228112411) (lf 4228112411)) (lf 12416524441) (lf 12544200348022960848916) (lf 8389533805))) (node (node (node (lf 73733) (lf 9445818464106941382832) (lf 73733) (lf 73733)) (node (lf 15503532199) (lf 3473789) (lf 15503532199) (lf 15503532199)) (lf 12685090977) (lf 53332555767885)) (node (node (lf 1812111379) (lf 140203773386943) (lf 1812111379) (lf 1812111379)) (node (lf 12684992677) (lf 17046683655) (lf 12684992677) (lf 12684992677)) (lf 15637995657) (lf 106389051217826615441096736)) (node (node (lf 6789122479188201341064) (lf 3195163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538930286629) (lf 125356808634426) (lf 33538930286629) (lf 33538930286629)) (lf 14966972619) (lf 1612349146650951718)) (node (node (lf 53328528793625) (lf 3293515) (lf 53328528793625) (lf 53328528793625)) (lf 11584834533905444192282) (lf 14564253847) (lf 132507057823949))) (node (node (node (lf 9739988966106397196292) (lf 8120893496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10920724715757726105608) (lf 11275378728) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5033746499) (lf 139103053766861)) (node (node (lf 46732801122323) (lf 141304224751857) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 15301640209) (lf 11879702695) (lf 11879702695)) (lf 6107553867) (lf 8302034753247350751392)) (node (node (lf 120409073885339) (lf 3211559) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819308711) (lf 126458467762266) (lf 12819308711) (lf 12819308711)) (lf 16174948557) (lf 128108608659625)) (node (node (lf 2886000675) (lf 3391835) (lf 2886000675) (lf 2886000675)) (lf 68723570810925) (lf 14564368537) (lf 69826572574823))) (node (node (node (lf 1679493) (lf 17114816699) (lf 1679493) (lf 1679493)) (node (lf 1400875) (lf 16107217008) (lf 1400875) (lf 1400875)) (lf 55531042086981) (lf 53332690034767)) (node (node (lf 117110136348821) (lf 3260675) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124826914660876304) (lf 119856968712216) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 6241787981) (lf 15369789635)) (node (node (lf 85837127663781805736280084) (lf 3211569) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515701) (lf 131956831289446) (lf 1515701) (lf 1515701)) (lf 1728707) (lf 16712016041)) (node (node (lf 55528088969251) (lf 3539301) (lf 55528088969251) (lf 55528088969251)) (lf 16980091037) (lf 16711884953) (lf 140203907735727)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192074449) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855876) (lf 3424627) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866543) (lf 9224371956933029675162)) (node (node (lf 1695903) (lf 1139548160517701820) (lf 1695903) (lf 1695903)) (node (lf 7315267629) (lf 15033171975) (lf 7315267629) (lf 7315267629)) (lf 15503843527) (lf 140202699612319)) (node (node (lf 48929945329673) (lf 3244303) (lf 48929945329673) (lf 48929945329673)) (node (lf 1532083) (lf 116560312827956) (lf 1532083) (lf 1532083)) (lf 7449747535) (lf 128108474179749)) (node (node (lf 10805829787) (lf 3350935) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 121510599237829) (lf 7315693645))) (node (node (node (lf 1122437) (lf 679987) (lf 1122437) (lf 1122437)) (node (lf 15503581351) (lf 3383707) (lf 15503581351) (lf 15503581351)) (lf 17248493729) (lf 68725987057693)) (node (node (lf 3422773267) (lf 1153061708313116862) (lf 3422773267) (lf 3422773267)) (node (lf 1433647) (lf 11274616849) (lf 1433647) (lf 1433647)) (lf 15637979273) (lf 12986944727638820388896)) (node (node (lf 7969822190145161560200) (lf 3490077) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363446580124630417428) (lf 138550948364346) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040845519) (lf 131407277777063)) (node (node (lf 10805829785) (lf 3244369) (lf 10805829785) (lf 10805829785)) (lf 7010609527555859234970) (lf 122060287918230) (lf 139104127590605))) (node (node (node (lf 237585) (lf 141303956185273) (lf 237585) (lf 237585)) (node (lf 92919941079177) (lf 12483338298) (lf 92919941079177) (lf 92919941079177)) (lf 13356277955) (lf 123709890928797)) (node (node (lf 46732801187861) (lf 17249050865) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226795) (lf 16107044881) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 9445746396616225063072)) (node (node (lf 120409073868947) (lf 3408169) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819161239) (lf 139652607492186) (lf 12819161239) (lf 12819161239)) (lf 1728595) (lf 16712016103)) (node (node (lf 11208532131) (lf 3342685) (lf 11208532131) (lf 11208532131)) (lf 12685107373) (lf 2040025) (lf 69826572574767))) (node (node (node (lf 918828892453732484) (lf 208915598770268) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3959775267) (lf 16912523388) (lf 3959775267) (lf 3959775267)) (lf 14295802051) (lf 69825498701855)) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686383) (lf 131951596797976) (lf 16174686383) (lf 16174686383)) (lf 7315628109) (lf 1035953273856082082)) (node (node (lf 14832345243) (lf 3391797) (lf 14832345243) (lf 14832345243)) (node (lf 1515689) (lf 136355548954736) (lf 1515689) (lf 1515689)) (lf 1744981) (lf 7449976875)) (node (node (lf 55528894308389) (lf 3457383) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 51133398278171) (lf 1144046262788341934)))) (node (node (node (node (lf 1204359) (lf 132507057856689) (lf 1204359) (lf 1204359)) (node (lf 56628003266595) (lf 3252619) (lf 56628003266595) (lf 56628003266595)) (lf 12819341489) (lf 1810525)) (node (node (lf 270353) (lf 210015244632158) (lf 270353) (lf 270353)) (node (lf 90673421238059478307651620) (lf 15435874311) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15503777987) (lf 1843297)) (node (node (lf 84628054252200188107210760) (lf 3227925) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12550824083) (lf 126455917625396) (lf 12550824083) (lf 12550824083)) (lf 6375989319) (lf 1044961022799544484)) (node (node (lf 10671579287) (lf 3227973) (lf 10671579287) (lf 10671579287)) (lf 33539064487963) (lf 8117540287063797563540) (lf 68727060930661))) (node (node (node (lf 73735) (lf 2056371) (lf 73735) (lf 73735)) (node (lf 31338833174565) (lf 3506559) (lf 31338833174565) (lf 31338833174565)) (lf 1153025970829394080) (lf 105181121517887267174711324)) (node (node (lf 10403111059) (lf 141304359002337) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 12482723857) (lf 7449485359) (lf 7449485359)) (lf 972891882010476680) (lf 123710025212065)) (node (node (lf 50031738724379) (lf 3244321) (lf 50031738724379) (lf 50031738724379)) (node (lf 101716973625493) (lf 125358553464916) (lf 101716973625493) (lf 101716973625493)) (lf 62128917192781) (lf 1071984270166999238)) (node (node (lf 15100813469) (lf 3277139) (lf 15100813469) (lf 15100813469)) (lf 9224218816401005428890) (lf 1777753) (lf 1080994217999302828))) (node (node (node (lf 630813) (lf 140754200232120) (lf 630813) (lf 630813)) (node (lf 128104447385737) (lf 14630821978) (lf 128104447385737) (lf 128104447385737)) (lf 13624729795) (lf 139103053717661)) (node (node (lf 99516071190675) (lf 17249018081) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040583343) (lf 16912449553) (lf 16040583343) (lf 16040583343)) (lf 119860593524939) (lf 6778806339)) (node (node (lf 1286173) (lf 3522857) (lf 1286173) (lf 1286173)) (node (lf 104465954029718) (lf 136354475212896) (lf 104465954029718) (lf 104465954029718)) (lf 6107586627) (lf 16175145189)) (node (node (lf 11476983971) (lf 3440993) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 136904298930389) (lf 8523735119))) (node (node (node (lf 253959) (lf 1711436585126035516) (lf 253959) (lf 253959)) (node (lf 102816082649251) (lf 10200743943) (lf 102816082649251) (lf 102816082649251)) (lf 125908377182403) (lf 123710025195727)) (node (node (lf 10671562903) (lf 3383707) (lf 10671562903) (lf 10671562903)) (node (lf 16174686377) (lf 98967321215016) (lf 16174686377) (lf 16174686377)) (lf 15906480331) (lf 59930162274341)) (node (node (lf 12684861589) (lf 3522869) (lf 12684861589) (lf 12684861589)) (node (lf 16711622825) (lf 139654620758136) (lf 16711622825) (lf 16711622825)) (lf 51132995624981) (lf 7449894987)) (node (node (lf 125905424130211) (lf 3441003) (lf 125905424130211) (lf 125905424130211)) (lf 1564859) (lf 12765570287955625000986) (lf 1974385)))) (node (node (node (node (lf 1597587) (lf 9445818464107210014928) (lf 1597587) (lf 1597587)) (node (lf 11342766243) (lf 3375485) (lf 11342766243) (lf 11342766243)) (lf 12819243169) (lf 51133398294605)) (node (node (lf 1319057) (lf 1720444884026638398) (lf 1319057) (lf 1319057)) (node (lf 15906218155) (lf 16643981319) (lf 15906218155) (lf 15906218155)) (lf 15637995717) (lf 53332690018385)) (node (node (lf 101715094462613) (lf 3408153) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638579221) (lf 139650057355316) (lf 31339638579221) (lf 31339638579221)) (lf 14027448519) (lf 1612349146651181126)) (node (node (lf 14966579351) (lf 3227975) (lf 14966579351) (lf 14966579351)) (lf 32439015923739) (lf 990910679573102740) (lf 68727060930605))) (node (node (node (lf 1122439) (lf 137454121795762) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 1187973) (lf 26940786647049) (lf 26940786647049)) (lf 4765294659) (lf 123709890977949)) (node (node (lf 1220629) (lf 17249067257) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 14630469649) (lf 4228243495) (lf 4228243495)) (lf 1044953874766004360) (lf 123710025113761)) (node (node (lf 10404368998033204142098) (lf 3457315) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 828761849185206420) (lf 138552693194836) (lf 828761849185206420) (lf 828761849185206420)) (lf 15101206735) (lf 1071983720075411622)) (node (node (lf 2617548835) (lf 3473749) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 66526963769369) (lf 7584211047))) (node (node (node (lf 1417361) (lf 17114833147) (lf 1417361) (lf 1417361)) (node (lf 8560081976655523119240) (lf 15301910628) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8338874188302428700867) (lf 9298167940976811278492)) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695688745) (lf 92369177608216) (lf 62125695688745) (lf 62125695688745)) (lf 5167996997) (lf 6913024035)) (node (node (lf 4093911069) (lf 3309867) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119913) (lf 131956697071716) (lf 66524279119913) (lf 66524279119913)) (lf 14698586323) (lf 15638241449)) (node (node (lf 15235113123) (lf 3391845) (lf 15235113123) (lf 15235113123)) (lf 12685058221) (lf 136903762026649) (lf 140203907735783))) (node (node (node (lf 9961593105864873607174) (lf 139105067180253) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102266259726498) (lf 12080021511) (lf 102266259726498) (lf 102266259726498)) (lf 125908377247941) (lf 17114603743)) (node (node (lf 10671546515) (lf 3178765) (lf 10671546515) (lf 10671546515)) (node (lf 3557187619) (lf 123156577386536) (lf 3557187619) (lf 3557187619)) (lf 14832738501) (lf 13134568224772871192612)) (node (node (lf 1302559) (lf 3359035) (lf 1302559) (lf 1302559)) (lf 16711622837) (lf 48933972254741) (lf 1630363545496010794)) (node (node (lf 99517413531813) (lf 3408241) (lf 99517413531813) (lf 99517413531813)) (lf 1564847) (lf 138003676373211) (lf 13577312605488510795824))))))
set_option maxRecDepth 524288 in
private def p2476229 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3442697c5e30d9934b61f1833c9a57123c39b4d299072166a622c5c71889349e33e86c49a4b1d2c39c4c9982ea140c64c4d2385ee10ca690c4710e2d347e41482cb103d34760e7833a9a37087c1aa4d19907a0d4a68bc307067d345633e8d13891a16ca688c1b90259343e3f087369a1b012c0964d0b893e166a684c47d0b3d341e153806e9a0b084439c4d03870a215a680c8f7145a227a67fc40306a533f64378cfb9836287a67cc75b10b133de60e833299eb179c42e4cf38bce215a678c5e710b133be5f089dc99db29846688a5c931701fc1fa891113f6262a675c2030eb21c52674c78710e1339e1b08848820f124c23a8c80804b009453481071085327e2868c9e99cb21944564ce3892212f2619c37b1865338624885b499bf0bac2184c5d805a00a462e491586120f3419d48eb80fe23ac48a4c9b87820e8a51eccd7112d26ee3e0889691db159464d402581e223b42e7835b10b204143a78767148a0d740128a4891db173c476494d92e20e8c477898291db30242e7894d07de041c078802d005600a401388d71196235452c8a6d14ca28f452886290b1226ec4de88ed11de247c4a78a25023221cc43781a507761e5c52e837310b210c43ae82db0496291251ec8d514ca22fc5388bdb0aba16c42958665092228f4530494d820e03c446b88cb117e235452c8a6d14e229942e7802d0052253452886290b1226f44778a2510de1e5c52e8cdd8eb6336e1b98858929b2f6c5f686650a56253444d4c9786da2162603c14f0771041e603810714d131ce3d3806e820f041c422495787c6223247ac8f512ad301e08385b701e230242db88d7117e235464b8a5914e229945288c0717da12345ed8a610cca28f63e38897129b28b447b894d06e628f442c821118e533663ed889692a328644a84cd79836277266ac37719a71d9c42c4cd1805a00ac60a4ccf88fa1c4a666c7ab1051332e3d3882899931eac64c4cc7880630f2662cb8912e1330e5c489bc99831f1c65fc6d30e3d32f6369872499771b6c3904cb98da61f1c3904cb78f1a1bfa63ac3f718e932d648687d900fd32ce113873899170c3c2068c8a9963235c6044caf93be253a656c7e9115132ae24887369953225c60d89d2994f00ac014802702320ccc652c96f123d328e169809297532ea45164ca18d5a327e287889698e700ac013876718e532761bf885692df288c4b74c9b8cea16ba4efca2313bd32663d6806e9247276c4914c978b7a16ec52c88d714d132563b08852980f16ec6034c938fa21ca2648c64b191f11e42ca492594362492646c4910b61322e43383b299131f5c44c4c8780fe04fc4868927943a249a642c30f07a60eca641c79717bd31ee63d896c9903133422f4c7f88520eca63ec7d1112d31ee47b8a2d113531e61f18367086931de17b843898eb0c3c1a9433986721c62639c247148931c64648c6f86da31b62f0885698d717843664c698b2a20d44444c6788fe01ba4a9c30706da0d4a478c8f112a531963ad885298c711cc2ca4c618f6201ba62fc38910a93176314858898b725b462cc8f7145a225a62bc1d104f13156332889698a719544444c518a4a1352627ca23144131362e58c4b91ae214a51dc5c510b100961b98a3b004a0c1c5f48c3d05a608c400e81cf06760cfc1f0841b01d631262e28856988f0dfc42a4c458aba16c2621c767183d3106430860e987f19a444d4c3d860e0d9c1a94c3b8aba170433f85ae987317242d74c378d1616d261ac203067530ce17b843a9863122c5ca4c2f8ece21524bbc8f512ed30b61f2806e93830c1c1b4835491e723cc4e04c2b9196215a614c6fd184f16144f1c9e3140a26fa612c32f184727044ed89749843288c4dd4c1f8b9e216260ecbad12e5306e5178a2c98331a242da4c178c3621ca60ac6d30df9252650b89489827232c608c37310a9303e1d0897f91ee25fa51eca3d14760dcc1ab840107fe024a606c8b91111302e0158029065d30261b98856980f2944602c49117d9300e2418bec98031d5c23e84be97ff1d0c4294bfd8bb6214a5fdca1914652fe61bf8bf791aa21525fac4910e75267e50b899e97e71f4444c4bf186ce2faa5f7c4830e3d2fb62ae85c30b612fae1f1843a97d30c1c1b6835497cf217c45c8be587c6222a5f1c2fd07820caa5f0ca2f13d12f7e36986fa97bb0f7c0374bbd89ea2ef25edc55d0b8a16ba5ecc2b104e12f5e22084df099611ac5eac9a31436264a5e9c7170e2a14043d4806e978f14b45e34bd18fd614b40494bcf8daa1e143be4bcd8daa1e343bd4bcb943e2f2651789f2978f0b5c0494bc58dda008a5e1c6d50f012f0627b829f00dd2efe3df8b52977b13dc4444bbb907a0ea43074bb98dd220fa4f7ca0513dd2e3e5c7800e976f02fc2c14bb583c61c625d9c4110d2622c25d8c0bf065d2ebe0a7860e975b23c44f14bab8b6e16b25d4c8f713712e6600781f117312e9e323806e974b17442d84ba3921a2e8602d88e391c624025cfc7bf0e412e7646f80c711bb23740074b9b801e2e6602d88dd143623fa5cbc07f0a72242c50d89aa972b20ec5c04b93892216b25c8c48709a6117a5c7c07f11c228744864b8d921a01fa5c5c86f171323bc5124b878ace15a40114b8584421cea5c1c0fb0b612e06113873a96ff03942cd4b7d88fa16525bdc031016a05ac0a8808100dd) (q (ReplayFast.packedGroup 6 0x338e6718e1d15a21d5c7054e1d9c9623447308add1c9e2b0402e8061158a196c72d87451c3a2b32730c8b91c97338c7278ac10d62028c04f805d00c21b3432d8e4b15a2398472d4e4b814602847254e619cc21d145664e618146027c3668ac51cc22b7470ec7c7014602743348897146628644f6847d096e120c70e4e6190be22a272fca351006280e5028a029cb711f4051809d097d338e72780a3013a396c566874519c539763a287129cb7021472d80830e3a1fc272dc7a50146028402e80611cb61b943a087131052233423e865a9cb71e9405180a1010602143fa88b51ca539662ae85ac9c9f17247274e578dca080c3a387169cab1e146df4beb8142027c1bf8bea9ca71d5c414490f921e01fa728c7410e25393e02e80610b86196a726c6b11a61392e3d288249b930d8c6e48ab09a6322e469849d993b62762724c30f107d391e5e5877c9c8b122c22f4e43803e053c6de4e4184f20ec271fc7870ff938f62db8c649c7722fc050809f080638e61b984389c6f17740974dd5955a03946ea4e35878221ca719c40d115538c63b088269c371f1c44b4e1797c2287a6c1ca2f13f91ad618a82788d63360c56e8e1715b2199430b86b115aa386c1ad8e310d6a210a718c0a1013e10e421d83ef0776226c717ccfb10e5386e3588e1a9c5b21bc715ccfb112d1ad62db86b115aa1ad45628df30b7e2ab2714c9bb11ef28b447b8a1f1c4f1e1c43746b19b062b7470b8ad90d6215743328617010a02042e2837310b2215c35a86950bfe1d845688e27060e20fc71483bb0f0e26ec67d88749c530cec0f18707147a2b22713cad90142027c55a89bb145a23dc50f887307760f0421883f71571389647a824a9c47313c4ea4e21813e027407d83790259385e35880850102190c32686949b070174030867f0d12197c6c1835b1c2d387e3df8e1d8db61c7a70bc67f0d62017403086890cbe385c70dc84515a938663df871e9c2f17144598c089c2b0c3c1d84e09817e3822709c0df0681384607d8c449c1f03945564e0988c2166a6f3cddb107d23be0f78bde8d63018402e86b10cfe1a2432d46b19bce2af43588ac511de38245684e0d861e0eca705c0a30142209c44188229c13374456a8e07918e38163b08c1091df1ac45628abd11de380e6e88ad491df2b7433285cf1bae2b343e386db112e28b451988f711de27f44f68e030eb61d9c3908ac915621e146d88a3c9c07028c04e8bef097938063c186f89bff2b346ebc0a3013a12443a785cf097937462dc884297e3033419746b195ba2af433286170d621ad433a8ac10aa22fc456a885710a637d464e8ab50eb637445668ac90da61f1c051809d06f22ab40668897145a28cc47b88ef137227b42c38dd70e3d37f63ad8ac89bf728cc6fcca1913d937d63a7885297e32af43588bf11bea2ad26fbc32f0afe1bf26facdeb1be637bc5564df3813e02746f8c0fb06e204b26f7c5bd109137ae04f809d06b60d846f54ded8eee225a5f8c6b517e2379a6f5caad1bd303ec0964bf18142027c5f84de780c2017433186750cc1379618383b29bc70d6c6c14de180be28fc0e982069bbf0c1c55a4ddd8eb621526c1c8b91b05282e47b8a0b1061376e00e801f0ddd2f1653a8a3f0dd62f126ecc1ef1829375e2308483096d37561b5812e9ba70de442b4dd18ec22b426abc0a1013a0ddc6ab4dcf8ada054251ec6d50f0a1f0451e86fa9b9b335c37d4dcb86ee0d526e4c0a1013a0d6c6ab4dc790663716116873e9b8708b439d4dc190c218f44464dbf8daa1bea6dec4d50c2936ee377883e9b731f4438f4db7998621da6dac867115536ce5c48d9e9aff35cc6bf4db1846a1ff25c4cb8913c1368e1b68da29b1f028404e8d8e9b5f1f443904dad86ce10ea6d5c78d10ed36a65628da78c5221ba6d2c5530aaa2e6a6d1c3070675368636a878f08ce1be26cfc78d10e136761b6833e9b370eec19d4d9990c60ec26cbc0a301421e0c3c68829119e2b626cac6d51b271e1437c48e1943a23826c8c1a902252e8e5d1807e9b1f0ddc1324d8d90862b526c5c7810efa138c2654d89870609926c3c7831b0b1d944144d838142027c6b54d8181920cb26bfc5cf15a935f63a987369af7199430748ff91fe016a6bcc4031155309e3328669184d35de4118ad09aeb03342c14d738b6e210a6b8c75306c62ac2613c60b1581237e61386f891bb237c46e4d6f8f1a21ba6b6ca2911e6160a6b5c403087135a6066832c9acf09ac13785f70bea04dc09d84c9098a2e6a6b2c835174b03ec5d24d63983a1bea4d1ca1b1345358622884f30901357e0e78349067d35762af860e98a7233c6ae8c2d0f56314a6aec88d1116195c6644d5b865e0cc41ad83bb0875332e2a48cca9ab30dbc6abc22704c530b61f38c2c9aab13f427c87129aa708ac39d4d518fc608ac39c4d4f86de0d426a4cd491a9b19443d788889a9331846a44d4b836e194c3644d499112222c3298c2c9a1f12646874d478a0601bc32987ba9a8b159c24b87370b6a1f8c3f081030125350e27f848098d7027c0518c6b158934f669c87af0f6234f26a0c6e50e2d34fe69c87ad0f5634f65d3806f1a770f9c4464d399112222c1f28ba69a6f217c4308b771a6b19a45a54d338322067421b4ba78c922e9a4f9c877143e23dc4f98a0b0ef617c44184d318806217c4564d11870e) (ReplayFast.packedGroup 6 0xa5e4b182969263258414b41cd927e0732497c93d039924b64a081cc922724ec0e641679262059a488c92f02cd2426496816680ff244c03f4905922201fa02dc90900b5240e481805a91d3241402d400f91d2003a473c8e7001d2396472800e99df1b4c6774d45803635126f3c85f107d326604f8c98817302e46f34d598ada35626f7c3611bdd390e2b68e429a7f233c69f4d5f8622357a649c6db19253cd6431888c9e671d7462f4ec586223b12758c3711d6135463768d509aa71bb46a94d4b91a2352a642c86319092f460228bd085cb026417242e781320b9a0d5c0970355034e01480d285c7026417141f3805607ca079c03901e5086601d8218843700ec10d4485807a1212235c02d08d52f5e0168bd688d300b42344539813614e2023c027008d14ee04d853a8093009c02440d1805203425ddc83717753cc63ad8c1e9e5f232c7914ed786fe24525f5c8cb17d538862e98e209aaf1d446ab4d43806a350a5d9c86717651536051854c81d300c407440ed806203b2075c03101d503be01880ee85f3028417c404d807e01325ecc28317b106ee04f81ba978f01145e3420f8066083a118c0430461120601a8480841b00cc106420980660822105c0330415081e01982069d5f027c76b4e9589e63a52756ceaf1d59358601a8d609e5b07d40ff82789e570c3c7634f2989321cfa793c52f0a42209a792c8210a4620a2791c8631df92e1e1fb8b869e4314b43f949f9940a27e278fc24f09713c2e025812e92e328644b849f5944627d2486c1690869240678787d700fe243450e89011e161e543c9805a9e3b11c422f4f1b88f61c6a78cc19b07653c5e06081129933222c64c888c9217242c03f4f15853e09e2789c683115d3c4633f88ac9e1f18bc786c3c910e53c2e438886f07920f1c316805a9e1319bc44d4f0781920f241964f0582c60cb2483c05b13a2241a781c61b16653b3676687fa91c323840074f018c36389a471c2e300b6238c4b3499780b611a44818a17132d3bfe05f832c932b28744ca4efd87a6222a77dc29b04f13be60ec81d707613906419883b0dd2390277bc61b10dd3bd60f1821104b93bce3c389bb1de333ec4384a218776288c51088709ddf0a6c1d84eed859a0ee2775c9bb16753ba641a85ac9dcf20d42d74ee58cd231f2771c5bf022d3b8623887129dbf19942d64edd891216b276dc68911613b663fd86a310dd3b5e0c7816903753b563ae88549b0720ac3904b8786de2e1c6218b3c93d3360c4f44ed38ece216a5c3c36f061e0d4410f822318ea210c2db8a89157a294c5c380fb020604045728093004616fc2498b350cfa16b2768c8d90a96209a61ac36f061e0f3461a4ecf8ffa3b364388ecb989e27fa639c47b0e251ed63d48c728f671ecc03687b49bcf02ec6f3499b9436266a764c6fb0e021b5c2344ec7844e0d424f6ca1913da1c82762c22d06b13b0e03580690f6d3b062af8643111a357475fc60b055605b45de806e9d7b123c39d415f944a275c317887302be1aa26e1c6ed1b853aee16882789d73195c32a806e9d6f1944329806e9d6b10a420d83509d670cfc19d817701d53ac620080f706a53abe432886916613ab65a7886716453aae01a8716941b28344184ea983ee1c52651c04319453a9e2068e8c9d4b1f9c20788aa9d470bb43f388269d4300c401a859a9d3f10544564ca5994a0cb274ec55d1d3717142cc4e9783de3a5c4774e999542024a485ca1b12153a5e60e832a9d2b114426a4e938bb62d2a677c71f19de1be2748c031006a1672747c2fd0655278e2c089e30df92e2e37c89e197162782746c30f06b1382e2ed8e0a9d1721bc6618580937b28644de4e8990d23922739ca1913c131ae7398ad50b9e39cc56a8c091ce62b544658c6a924328644904e87917e215a635ce7315aa1ac4743869711ae31aa743cad91ce62b5467185650d62017403086170cc617142d685c506e6215c46a8e3b15ba375c5688483159a3a147058ac89d0b1e5c6608e1710dd39862e18e609d0723645684e8181be0cf273fcdd1158939ee2e486cc9ce739cc2e18ce31cf618f47278ac49cfb0c4c0a84e7b9ce6017403085c90cc539e63728e77860e20fa739cce30aca1ac42d780fb155a39cc55e8e758b7a210a739cce30c722b14738c5bf108539be1c384309c9f374455e4e4d87de22626acc01f016e36f2671c6b10146027c02e80611c9e338c32d866111a21b32671ce4f0d6239845668ce315921b4c6ac864d158a393c56086b11cde393456e4e6f8cd21f4444b8a33143227b438f84831cb139367268d589c73028404f83ef1c7139b636987c717f720c444b8bfb141d39ae6608dfb113539a633489ba9ccf37ec44b4e658e9e21626acce4f0d62028c04f805d00c2197c3668d591be7235c56a4d5995b21ac40518e4f013e0174030865f0d9a338c56486171cca2364568879710de289450c89ed014202742ae88c51be62b742d68aad09060d8c6608ab1159a1d4c6ac4e658aba1ac40518e4f013e0174030865f0d9a2b646718ac90c2e211456a88d3117a2b4456e85ad0f2e120c4378a25143227b46608dfe99c7393c671805d00c219847058ad51cca2ad46f588449ccb2b542ae847d1cb6166c3af80e515622ab4731c363108939862ae8b929c970fbc1a84a2d943e28bc5168e1d8f822262705c75b1cb5))) (q (ReplayFast.packedGroup 6 0x37e456f871f1fc7120c5c14fcb9f9a04747e58fc31f222dd27e5c2fd0aba3f0c7e586650cd22d145a586d503de17142d6885709060d6c70489eb1b7239845a34fcb9f863f8c0f78a3d1fca28c444b87d10b863f2c6fa8e0516cd3f2e2ae85c31d422b545b78fcb16d13f9e5658a9717453f967e18fe303de28f436a82fd13be25bc4da86fd08863f9c19780ab1fc93f9e1ad835d189215745358ad516de2bc462985c701f63f8441b85b10a563ac434a4fe583de1b544ef86fd005a1bec3c8878f0f0625bc17e855d071e382474785c50b8e0eec1df8a6b15aa2a7c5698b6f1122240c32b8eb911ca0bd40de820b055a09fc04683ff037610da7f1cf9116c13f460f78e089f97314c3a588331f953f3658f8fd11f222dda704c9df12de1bf4704832e823b3ebc08e8fcc9fc315742e38fdf81f616ba08ec11d1f5e3f7c3348afd16223f0c5a54fdf9f5e3f527eec6e11fb7155c4da4fd983561aba7ebc21504262e3a08ecfaf023a3f5658f8fd396ee3f467e18b0a9f9f171c2ca411d9f5e04747e6caff16ae3f0c589411d9f5e047458e8fc9961235567e18b74823b355458d811d162e1f4436d8897108628cc2df8df915c23f1638f84831c2104762ae8745108616dc2df8ae108fa3014248859b023a12ea6aacd5518fa28cc6fc855d0fa21b6c38f848308fa170c5f68c850b36040407d80e89aab3f142ae8fc91f9a16dc75082fd16d22c0c5668d5506be28cc4b8847d0b2a166c75c80bf0f620cbc0f1871a9f933f147e48fcd8dca3f2e7308c05195614bc0cf86949f932da45818fc786be211a7e0c7170e260aa41034d55912e1ef45318acd1f6a1e9440f882118a60bd44198eb91aaa3f027e2c74516d22c0c7e1c35f10893f0661688909f7f0dc47dec0fb06a53eee1de81eb06553ee601d82fd1816084c11a88e51d1e0efc4814fb7934623fa7dac89713763ece3e88b669f6326ec5aa4faf8eb62ff27d6c75b18213eae3a18c1097f71b6c3e88bfa9f53158423b845e9f4f1b946674fa587e60fc45d14fa390760d4a7d0c89713761f445a48373168e1d2442a4f9f8b6e30227cec13b17353e6e4dd8b049f33177c6e94f9786e629d27cac1a508713e4e04d80970d593e461b98c48958330b444549b79582006c00b8019136d3e3e36d8b5c9f1b11ac00789989f170bf44da4f8993222f246b3877c9f0f0c441184f85977a117c28084ff11113e0e0d588e912713e0600789a09eff0bf4610896f136a0cbc74786d70db2033c06383bd11ba23fc3138f7d88ce16027bdc6db13693dc636b8f709ef324cc0d54f77937a27227bac96d1ee71b545054f718db22e3a69bcd3716ad3dbe2cd844f0b613db65ab861b16953dae348869300353da6290852b09793d9e5348b57153e2b4c5b78af10d521a940d481a71ecb14dc29a8ba2895312a425688229ec7039c1f0833c9ec32d6c30d8b4e9ebf06540dd4f5d8f6a01bc7adc47f0e313d6616882d503c13d5e115873e996f2d8436a8cb69eab367c5b04f538e961cda7a8c52b0a4e117a7a7c045008216c27a6c769180a1bac37680409b5f1b6c6d74f479e8e1e345b24f4b8f7e1dea7a4c19b02a13d1e7a18b649e8b1b543c686f89e871b5437c4f418f0e1e345af4eab80663aaa79fc03300620cfa79ec30b107d3cee23c84b69e7311bc25b4f37867a0d0c18582089c8705443094d4994d62b540374d45960e2cb458d8a9916c134fe5a885bf15d52a9654e8aa50f2e2a865a8861b168928be5178aa110dd32162cd81790b2931b61868563107d2aa60808352954b2a74550c87107822c4c30d8b1094fb00741868a7c953b38d4437879716292a661e0879715022a566628870952301040218356951b01ac0a84a89808a010c39f4a85941a075c1a84a3f83a228fa540c1ef17c529f606f8a79867e0cf41538208945f28bc4374a758bb6399252bc5db19f128fe14d8206945f2c9430d8b22944707b45ef4a1d8dd6351250dc8d11a91286645e8c6c942f21a47214a1590c234fa011ca670045284e5298a12942329bc5084a0f94b6283a506ca6b141928165398a0493f7292c4fd49db9486276a4e8ca6313a1272e52f89ca938f291c4e349c5949e27124dbca57136d263e1fb8c84812728fc4c7403f805e00fa026c02f0099011e04a8046809302540244047806e011a024c0370091006e00d8092803300640494017802e024a011ca9d0045284e544802294232a940114a0f9522008a506caa100452816554802293f72a0401149db94f2008a4e8ca990045272e54a8022938f29f401149c5950a008a4dbca8d0045263e53a8022811302240114087810e008a022c0450045010e0218022807f00fc011408b8116008a020c0410045016e4c7805a801f263c007496b931e25aa03fc9d100fd269e4e889a6920b27ec48248e993f623a2473c9fb11cd24ee50b893a91cb285c4724945942e251248dca171235245e50b891691fb285c47e49a5943a26924adca1d12b524f650d893c92b3286c4ac494194322502497ca19125d26d65118a0c9367288c4e3498194462602489ca2f1225264651789c4852f264414b492d932224b20b3c99102cd261e4c889869223276c488496393b6272a498ca051261073650281cc906328544184961942620c24a0ca0f106124fe50888308ab726dc2ad493d9366156a49dc9b50ab5) (q (ReplayFast.packedGroup 6 0x19bc2b28ad514d6218417e8cb520c225b44bf81cd05020ef45d383a30262183a0e6d05f20c225cc5d6897511e6248c4b6897f0aca2b4c54f8a6905fa17a4473878311de2da4248905b0b5a16d42c185d101e220ac2a9855515e236440e648e795aa29ac69c41cda0ae0af416081cd11cd41862b282fd065e416e066904ba0962bc215bc2b70582090a65acad3153e29a443082fd0c2e18ac313860f026232d44b6897f07460e9c1de82bd174532d65698a9f14d23eec65a4f7fa0be2b4c54f8ad514d629a417e8a33146239cc4b88f7f20b60cba82cc1ef201e417a65ad0151969239e47388e51256243c09f9058a0bf21845358ad51a7a2d8282ed00f160d416e41585790dfe1e0c69c5059857a0e9a82bc90b171a23fc80a84670b11118e2a984630b0141562db85b920a71594828cfdf15e1413e3ab8820a09b1594825c0fb209317442d75047993e1a9269cc8611a7141164438ba7054a10ca821ce21155941063a78c10a07f40fc443843508660a9440b82f9011a174c0dd503f90c2192469d503d819a40e281dc5651d7d40e67fb8a4299eb0e2c67a50378b9e12fa81ac7fd0ff60b7c7b250338aa61b844a050318a4a115c26a4b7b85fa0efc067832c85bb047416e8b7b1f9140be0ca8436a05b006c00b8042a0570cb40ac83a289c71df42718780a0533f0c584502788fa1672812c7b5177b1b943a0871496f73f4c5bd8bbd16793b063cc85370ff531ee0d586aa977b3f0c57d4b7b90c2157c3218e91177a2dec1af8ad51d7e34f450a866516c22dbc0f78a3c96f72ef44308643111a2224155855f1d220e3c63d90230cca3b046ae860b00c202145bd8e950b39408e422855f0c863a4456a8a15203f26ec5b7470183de1c0263dc8610c8622341dd855f1d220bf45198971139e3a3c56a8d3d03de2d825dec8610c862234444855f1d220e3c5588ac19d7e0f9c6168bbd0a02184c63d859c939f25c41968847017e16dc2cc42dd823a0b747c88b3e8c6f016c4e7863685bb0e3c16e8add1c722d0216ec86105ba2af45298afb1af62b0480f4c87857a321a6bdc35b06ba215c2e98ae495832af45298d7b0cca159475f8ba70c92191c430902314662b041558cc9054a2cec3e0889907de0dcc2194ac194a62af45604ebf90c222344448ebf0c1d408e0f788611ce625c474783bb111640863c18dbe9af7294c55e88611af6407e69e8b369af7294c55e81ef142a28f459d42dd90c20bf41c7855f0c86223444482ab1c72018474e82dd16f635ea805c5271d2938e64308643111a2224155855f1d223b042f6817700de2ef43098c7b816a3d222f6c55f0c863a6a16ec2ab07763a442e28e9d0b2a215c05f81770a020d6c037832d1c7231ea08ec11d05ba2c3c5898ff51ba22c6a16ec2dd0bda3f367e68b569f571b8c4708faa9f9b3f0c57f4faba0162e3271ec89707e60fc430fc7d7171917b608e82dd166a2d0c2a88aff16b60bf480b8fcd203e2d447fb8ae9019a38f42f6861f12d917b62a882fd0bda160c4dc861f94161b6c7d58b528bdb0bf419683bf0ce619c430f85ed1586296454782fd065e07ac5d08b8d07e209b43ec83a71132261c51c501f95fe0bf47ba901d83de405c17e832f2037033480ccff715d1405e1ad835d10ae174c5744fcd96b20bf47e68b511fee2ba40669019146626f44b88e3d0b06185c80b50199822225c3a1875516a61f1c5aa5017865e078c19683bb111a224441987a517f62d545a989bb0e8628cc38b89bd08c216127e6c2fd0daa2fec4a08b53146630444dd874916a90b7608e82dd16162d045a78fcd20222dda7bfc1ef1efd3f365a086190aa22c2c7e68fad16c93f3617e81ef184a3e867fb8af485bb04747e68fa105b9405631586271741404e1af8fbb85fa3eea808c35f201f16e44235003865e3fee41585790df93e867e18fcc85bb0b747d0866916662d2c8018ffaa01b1114235500b87e21f6444c500983ca07ac6d25003a00619a480381ef05fa0d74066832f12da282c36985cf1bea2d1a801c6690cca0bf42a79003200f3fdc573500383de0d74066832f12e627bc2e78df51c0a16b45a38b49090633027d0d0031f422d2a802cc230b11400e44d83ef1fea2cf45358fff15e203ec1b8835306ae20f4188831300861744800c5b10b5e125c2498695011a08c27ffc6190aa20bf41ae80cd1aea26e44e1899112ee17dc1c9832c984b0d740668c251ae93ff62e7885685bb28c44d98a3305fa3fd459e8a69153e2b4c5a585510c3219a44a085f70bea04dc14bc13b0272113451889b31472359c37184c5098e1dc447088dd11fe2e341de81eb05ba0a5a7fdcfad16893fe62a9855511b93fde2e98dd29feb173c6044fcd95f63f347f9cdd1160d3fc607d81289f9b2bf43348afb0c3215447e64d758b7635d27f7c0cd15bd3f3653d8a45155e0bf45fd8b031f9a28cc5188941130226cc7ee86e31ace17dc2fa8137027604e426284c711ca240c48783bd07e20e827e6c9bb160a1d24608411d823a2bfc5898f911f973f0c5ab411d823a3f347e58b15162219a457b855d0daa3e4458d884510860d8c2db8ae101f616c46028483162e1f447338db89fcb15644724fcb9f9a04747e58b0115fa3f947f6cf91160d3f9636a855d1fca2c0c7f5c8430b7e2b7c7f4c0fb18093f9633487d1112e210c51985b70b7e) (ReplayFast.packedGroup 6 0x3eec71a83a30c6241ec49288fea0fb0bf41e08905121624ac83e8e3510e218c431988ff181f3eec1448c0f12d941f617e8a25143e25c44bf907b074541de1af8f95908a2d5a62ec2fd078218a471a8a1f12fe306c1d183a11132226c15e90591f3e18a471a8a1f1836226c336866f11320f0417e897f07420af41d18a2913b228944b889bd0bd231748388f95155e29ec4828b8d125604fc06783310b0607048364f95937a41c444d866d0cde199444c82bd12e217a417e8f9506ba419c5558a7720ed41e60678330a0ef24145c6892b20ed3e564de9071113619bc3328899057a25c417e8e8f16f63eec19681e5019a419c7ca50598cda19bc3329053160e416480750538bd241e42db85b90b76414a83dc2fd16f60cb4063813ea0f318a471a8a2512e226f417e83c118ba3f2c1af8a9f15a62e34493907120ef04fc06783310b0641d60f2906ca0e3155406385829f9718a471a8a25137a317451489d9143e306c4b882fd0782403c7478b7b1f760cb454f8ad303ca031c2314d91823a36447e58aff202e41c2839c9ef127d41c657f8373207e2d4454c8b55208f173c42dc76110b540fe1b98f309f970fc41f983c10c5238d45128a1f145226f44b88c1b13b23f2c81f8f9f20830dcc53d8a45155e210417e823512162e344bc8365019a35d4198906d03d23cc4580503f85fa0cb40668ff715bd3f2e7cf8fcb06ba18a471a8a2913b2287c60d8a2512e226f473983f107e60bf41e08c5d046a3fdc5558a77171a3eb457581ef0662031c6798ffb12813f2e3148e351452276450f8c1b144a25c44de83f107e60bf41e08c0b1d1e2dec7dd832d03ca031c0668f9f1fee3e565558a7708c536461f883f307de21b41c78d9115fe2abc53d8b070c5216e471a8a1f1452306c4ec884719ce0d6c7ca8ade9b233f2c1f883f307de21b41c786291c6a287c5148c1b13b228f41ad835f06ba2a7c5698af11b223e5682e8ac18d52225c35281a50a1e10d421c890b054624cc1f68157035528f63148e351452276450f8c1b144a25c44de83f107e60fbc17e83c11d1e2dec7dd8c0b065a079406380cd201e2a7c5698af108c6273e1b88d9088c7073411ac66d208d07364858463171904761c7811d039a2c7c5258ab5163a08d458788610c862224446855f158108d658e8b1315ee408c58d8a3d1f2a2c5411a8ab5149634e450a878316321f0444c8a33146a39cc50189cf047a1ff211ad03f113628cc51a8e731bf2280c55a8a4b1a7228544e7878316321f043fe82351972410458b506b96321f1c58b503f956a292c33285651d7e2e9c140866f156629fc5248d39142a3fdc3c18b1915c21f042dd8899146628d473989211406273c3fd90350ffa08fc35080cb02313e564308ab5149634f251ec861156629fc55a8a4914962c4c57b83ef07e60dcc6088d3d1a72285442b8b150f062c642db87c1207e225c51e8a35146e07b450189d9206a1ff431582db1f2a1aa281fca4b156a34e4332903f2075408e6e88b12a0431d2c655501d8fae225a71cc0cb0186118e47f846311c133ce36c86d711c1273e55a8a4b10c234f458a90211a71073608e838f05fa07345ad8b5914b62b1457f886119e62cd42af86431c72223475f8b57077619941af9023139e28ca679caff10c22b1452d8d3d16a207bc7e58d390f061b5437d89e712ee407216ec7c116a9073616e81cd19e641ac579506fa02a35d4836c5530aaa2382835cff31fea2dd2056c0ad01e53fce2dd8ce699e72c247f9835f16ea0d6c67950698cca419e2b285d31fbd3fce8078ff716e9073616e811d039a2c2c8088b771fe60d747d04c658bce31927f9cb0b20223fcc5bb4f7583de3dd419750659416277437d4ff385fa2b7453988611a7a3fdc69c8b6515ea1e0c0f780cd065e1b546b141cd9fea07347f9506181f6323282cc3611ee7417456f41cd839a0d6c7fa835f06ba3dcc578905d113628cc82c9060a0c715947bf822d0b6a1a1c81650619bf2417c2b280fb0ba232342d88b69090632fa646c5d119194176332904ca0b71f445b44f7f845a12648164f7387de3dcc7bf889720b32b545358a15208b1f045b74d9194d616dc2b28d909eff28cc5788df920be2b5453580fb209a0d4c1ab868b0d0e0c44108902d142a08bc5b78cb916d13dce56a8a6b0cca159475f90451a7107367fa905d201e07323fcc0950132092a0e6ca6b039a0fbc1f983f10ff216dc2dd856515e20dc46c8c0fb06a616c4473c3110626122454847f9a0b23dfc6c888970fae41647bf8d91112e417c5698a9f0bd2242c473897312da25d447888f3124627644bf8ad3153e2e34493890b1266243c53482fd20b61fe402a83bd1ee6154c2aa813f11ca352613483a48ff3242c4d588f9171a405482b8d490d4a015c023853b0ff2092a82dc0cf019a06ac35485771ee5364682f8ad3153e2b545358a6910c20bf4332866d12161594473896d12ea25fc4798923209a2bc46a48281077a2e9c307813104d60e926a4c0cd121e246c5c6901520ae30940d4855501e6044a473cad315aa29ac53482fd16f63eec747832f11fe0eec06684db15e20dc421a8433036a35241528d38839b417c82c82fd039a16dc2dd856515e2239c44d8cb58cca3f7a473c5b7146628c44b8832f0ae626d43698b6909222e0a0e6d0591efe226c44c86650cda)))) (q (q (ReplayFast.packedGroup 6 0x60406987871d9216fc8504ec98a761ab26eece350782199434c869d1bba329e6538fe11481377671a86991fda211c54f4d7b9d9235ec6ee502b9e1e289450f897112fe40aa6eeca87157629442f482fd214a41ec80d889b146625c454083731bba2cda83dcf0f198a3c1a80dc66d0cde0bf41e08fed144a287c4b8897f18360cb41d183a1113203046434fed8cda19bc17e83c11c6a21c43168c0f17422e343ec8899146628c44b8898120fe0e8a607c2fd181d3b267e18b3c804b06240128afb1fda291c57d83ef1d920d6c1b0810915bd3e0e2e381149d930fbc84988e7948e2b7c1b8810981f631144738352804b062408e81091f2235ec0124cb7971221c230fcba1130a2e32124c7551821042608e8189004a0d741af83f107e60bf41e08b3d14d22a7c5698af1004e04241248a25144e287c5148e7312e2280c4bf8c1b13b2225c65b86170c3e015c80e88eb133226c478b81ef06620574355853b0f2e3b2278bcb3d16c2428423e80bf0662078c3e087d116de2da4650c7571a81187e30b835d06be2bc459e83f107e6328430f4cb78b6e157c5be8b6103de0cc405f859708c232da30fc02715a62a7c56a8a6b14d21904322806f0502187a650c4db00b20d7c59e835d15e2009c44b897115a62a7c56a8a6b07e20fcc1f782fd0c8a01bc80e8905212e24e419881ab03de1aac274835f06b62d8485080bf066208f465086ab100a06945b782f5087132865698a9f15aa29ac53485331eca2dbc3da8757130f0bd441442498b6e2cf42af83c11c6a185c8484109823a0e3c0c4802506be2cf41ae8af1004e2b4c54f835b07e20fcc1f782fd078221b40848971130e287c5148c1b13b22b0430b85dd06be2cf42af824903de0cc405f8598930f0fbc71a861706ba0d7c5788b3d0bba261a51cc1eb0661261e1af8b3d0abe0d745788a6b06b60452124c35f167a157c5be8b60822b03ec1a98c4506ae0c441898595089e010a084caf1004e2b4c54f8a6907e20fcc5128a332035009e3328fe0804b3e847cf80251f222aea012c3ef004a24844a88027021200e401b803b022e0dcc0d2843905b60922084c3c105fa25c419680c11e0e3a3c0f28fbb181625441f883f3022a289c50f8a2913f2306c4ec84c3112e042447f87d71215042644b83f107e618b411a86a90d4a01fc0848f65129625a484d44c387e20fcc3368895121e2e344728ba109861e4c370877a822b0f0417e8971065a02fc5408e350c2e3a7481f8b36804f25c41e082fd065a17a40138a2913b2429c08a862f02ba1aa43328f91212904560138a2913b2287c60d89711f760bf460583f107e604544c2c66d046a327c3168f830d5904561e089711d1e079417e832d1f76302c4a8890500fe243c5c689191272252c4b488fd1742034c0d5862d01561abc4a08f650db60b940239098804f0f044b882fd065a3eec60583f107e638d478788710c5a41fc47f8ba111d224d448c81ab01a6000c055890b128219b43b983a5130a261c4ec8a39194100964c18a25146638d430b908b12ea248c8468025007200dc5438115017e3a72012c0251c6a18b41e088711e1e17a448e8f16804b00a4013802502293c5e83d8896923b0fc41f982fd0cda1a744828b8d194e24ac48e8ba105120e9409f80ad1e2d423684690a7950e3e6453b508d944a38d431683c110e23c3c519908d112e429483d8f99148142967fb8ae4a11b0fc41f9866d171a42347fb8a40a12b419c572508b944a38d430b83c105fa302c196908b017e3a745434fa1a11e0f0417e8fa1144a25c419680bf150228a44ec8a1f1836289c4fc8951212a211485050a388fa1c6a850c5b7167a2d842af909f88fa166a84ec0fb0255187e5d0861f112d425e482891901a602ac05389410ef20e9284ac3c105fa0cb442390950c5e3c1c0ae8af120ba1aa284ac847167a0f0474781e505fa0cb47dd8c0b212e185c84a5097953e0fc41f98235120a01fc4878b8d1272252c4b48ba10f26425c3548897137606ac084909b8fa20b9484cc21b0491425e54f8665112a3f8457880c111ca1b84261877a9f430bf41e08e350c2e423c7d08971065a02fc84a85b7108a2cf42af8598a12b0bf41e0832d017e2a044238b3d16c2157c813508f908a2b4a7d0c2fd1f42423c014802714d2009460585bf12ea248c08a508f9f42423c54f90938b7e211a848cb7d1ea9423e51983c110e238d43168f0f07e20fcc80d83f107e619b45c6908d8f2a2e82845ca331c6a18b478783f107e63eec5d08b8d0cda406a7d0cfa1108a2bc2844c8470b6e2df283dc3f107e624027d0d07b1f42421e4228a9ea0f721145344fa1946638d41f883f320f63e82842c21b048541fe17e8fbb065a23a4053892b027d3e861f983f114663e8480d507b8d32406e4808896a02f0024006855a9f4319947f088471679062608e818916b62c2c6c8cd9106be0d747d08b769b2318a471a8a2512e20bf41e0900f065a2ddc0668fa098bb1b443ad8716831304746c88c5d15fe3f3483d901705fa0f040c4889b203628ca0c4c2fd078206241d18983203725c480d832ca0f73f3457f85e920fe405c5618a5905fa0f043ec907b113141fe7e68aff1586296454785e9202e41fa841c2fd144a287c4a0897f0ef20e82840c0c7066141fe17e83c120fa322483dca33146225c4627898116f6) (q (ReplayFast.packedGroup 6 0x41f631485bb0d5206a43528a7f156629247b28e051631415e53f83f107e62acc487891b0b7618a433288950aca401c71c9019878a032c0d48167015a044a803c3731f3e3f2e7988b149f3f07b43d185cf0b5a12445ef8b169c7329fc5598b8d0c5229245d08ca51b222c546088755206a2c626c8cb8d1742242c2dd905708ce030c71c8cf303ce1bfa653c37307e20fcc1f78629156629fc524887310de0eec1e183c5086a069463285bb194a2e845c6866d0d52274c60d901c994b1e843ce8b1504922c62632cff715c12b068078b12800f1f64003469d8f1a2c52003cb8d0f262e82001c11d000e000c585869d1682329c5858f611c6a28944b88a8116ca21147d68b768d3b36445ad4003800e0e3c08e886d00060d6c34e8aff155e29ec57e861b1fda38d41f783f307e2289450f8a29137a264460d89d915822bec6528aff15fa19a453d8a47155e0d6c1b08f9f15bd2b06334889706b615446ba85f5158214542dc890b12f20d9234ec003000e04741af835d0d3a3f2c6325001989e38d27e5cfed200e2d2a34ec00306ba0d7c34e8c65a0322d5a34ec00306ba0d7c1ad8007023a31947c8800306b60d7c1ae811d000e319434e83f107e60fbc1c7886d1eda29ac54f8ad315e238d450f8a29183627647cfcac10b6e3c0e2ae80fb06ae0d4c188831320022a42632c3f107e60fbc1c7886d11ce312471a8a25143e28a44c88c1b13b2401c33488971e062aec5438c649e0719a417e8ded8aa23f2a632cf9f158131263148f0291cf0bf459e8b4b1eda15443348e35144a287c4a08991183637b42fa4003800e0bf408e83c100062bfc5578a4514f62bf430d86691fda38d41f783f307e2289450f89711322306c747832d112e239c58383730312312457d41898aa2031c4a085f5038a0622473caff201e211c57d85bf11cd000e003811d000631927cac6171d3931965a18f9506e631946248b3498cb0bf41e086211c6a28944b8832d150203345a88c6515d1118e07d8d1920c1000e003811d20fa3fb44228b4b1fda2afc5458a551dc6118c17e83c1071e3e64573901b113628cc5188c4f130228bc00183a10a9e1dcc4a0507d88c63e4483e4f799f2608d4354890b02ba3de283ec3f107e60fbc23182fd078221b41c7902b0c3638d45128a1f145225c44c88c1b13b2302c7478fbb065a2a040f280bf108a2a7c5698b6120fa137683d80c109ba16dc846c47d211715742cd44dd8cd208d43528b8d1742238426e85570be941f65698a9f0cd2225c5788371158216dc84f854f1f9540ae4228b4a88c70bf41e084631fda29545458abf166618a471a8a1f12fe306c1d088991136322415e866f20f93fb630d86691c6a33ec44d4d358c5238d450f8c1b201e34d444d44639596118c599861b0cd238d45128a1f12e2306c5408897166e30443a1875516721f1c59d446385fa0f043148e35144a287c4b889911836302c7478b7b1f760cb40f284630cd2154444b8fcb8bea1ddc4a04463818e18a471a8a2913b2287c60d8a25137a0fc41f98a8b157e3e7c2314acb95963a6e4228b3c95970fc41f982fd078218a47e58e350b72289450f8b4b14d22a7c56989711322306c33485511d1e0cb444b85f51282079406381898a2a11345c740078312001c5858b411596329e1af835d16ee3e6457a4acb8312001c5a0855f16160bf408e83c1108a2ddc5658a2512e20cb45408b65017e2d042ed909e95972d04585855f108a2ddc1e08e35159625cc5d68b410bb6185c2ca846116fa37d45b28dd916d92b2e30b82fd065a02fc74d40078312001c57f8b3515960d7c1ae8b571f322ba2565cb35108a3e445ab40258c6a23a44e64007831217a408e8025000e2bec2af8acb06b6329c44d8a31189e38d430b8ca51d930d6c57d855f148e2ac41b08adf1fc23e0c345868707fe006c00b8d7b8032271a653c35b190e32966248b06990f0d840138ade9597291455782fd07823b8c565889b146628c44b88c4f13023a3c71a83a1050a07043168c0f920625145fecd9f03e52b2e7718a7b155e0bf41e0866f0cda2b2c5128a1f12e225fc60d832d07460e8444c80a7190d2b2e3328e350c2e1a644238b070b8a2ff42ca849f1cb1001e6bd800706b60d7c1ae869d113628c46278e350c2e3e4449dcaf112532b54535855f1fc23e0c48bc68b0d0e0ffc74c47798032283234ecf910073009c57840079af6157c2f482fd07823b8c0798003144a287c4b8897f1836302c1968a8107460e8444c889b014e19bc09f8929122e034c3e88779128224ec003901b158e2b2c3a18bfc80073b8c17e83c11c6a21c430b862d181e000c44d8a33146228dc4b8898113b2302c19683a3017e16642db8f93174241fc4d6807b03021e1c76440039c6a1a7434c86650c2e0bf41e08ca7000602547f08e9d17b62aac05f80f1194a045a001ce350d3a1a643378665078221c4607862d1dc60bf47f688e9000600e401b892b1fc204fc53b83a3022e24844c14ee385fa0f048154ddd8b7e339a079c5e905fa0f046ee8a25143e24844b8897f1836302c19683a30742226444d80a70cde04fc49489171236034c0798779128224ec003901b012e02547718ad29bbb17a417e83c11c6a21c43168c0f211e377444d8a33146228dc4b8898113b2302c1968a8107462e8447480bf014e41fc4d6891900f6) (ReplayFast.packedGroup 6 0x136c83f407996de04145698a6900f2069c7b386ad0a6e18da7e8cb6f15a62a7c534856f07e60fc47b3863709de1f0481a40ad815a2df43688fd116c1407e1c78ddd1f862b7c7cfc6430abe171c2cc80d901c61654430901f1fc1001e0038fcc9b231b844da4c25826e17da003c003184a001c6c840ad907e1654189831108de2832003cc25015a001c6ee8af306e22bcc537889b07de273c5798ad914de225c44d83ef194a3e7a48ec6e512393e7e3e88b6a800f309400180071f3d411e0cd8612800f30944dd800698f73d9463d49cf8b8e3c0a003c003015a30944e78ddd11360fbc00390470aba171c750905786e23c0a828c1ef0da63822825c1ab120a24e2823c38f0abe21843218fc70b6e16542cc80e301b2407e3438f4920333a543095011845e1cfa4e7cc25015a000c6ee89bb139d401e7ef8aec9fff08a41a84fd982d602d40744c25815a30947ec8b749ee3171c7b84fd98cca19a47ec8b4a984b37746124fd9871e3dce2e18f70984b19940568c251a3216dc3348665071e35247b8c55f10c2190c2ca85991aba182c782c16b016a05446c0c45109e63602612cc25015938e67f08aaa9b03023c26a494d85fa25326a4cfe115cd34667f08af2984b19947e38fe115bd2b067f08a76939f3f8400340ad815a3f3248ec7451955246e1f7837108c703ec68c8fde815b000c056811d1582118c48d889b1ffe3fcc5a54463923a2cfc4678b3b112e1f1c59c8ae511360dc41f78462823b19a457e8b3320222d2a056c003015a04744e78ac19f3e2c224e7ce391ee23fcc6c849838f8e329459c494d877e3c12491c1ab1eca1ab248ed0111b21047634c811d160e41746738ade823b1a6408e891d1f8e2cf248ec69915820d74336866f0cca185c2f482fd1fe62dd45348a9f10c215943078131123a22644678b6f0f9e2e3480a83bd129a3eea48ecff3153e29a4313862b06ba1a6434d866d112a0e5c80a88cf077a3eec5b7897312da25d41708a0312fe248c48e8800823b19944e786991f8d02b62f48003023a02b44c1891b06ba226c1f883f3112e0bf42dd80cd02263fcc5ba8a69153e233c5b787cd072e249c6a483bd03d63eec612896d0aaa41b44bf8269074a015409f4d49953e29a41ae85bb019a044c0828f6713ae26f44b8906f03ca0cba056c0ad13072c1c7f98afa815b02b448dcddd1679242617e83bf1b0102b61ae85bb019a044c05688991fe62dd446790448227026c04b80950d5e046449089d6815b03341ae866d05fa3fcc5ba8a69153e0e5c4678b6f015a26f44b88d7520ea0cba056c66d0cde0fc47f98a9f121e246c06685bb06ba260c1df81a916f624244ba80ad1246044a4c1c6650cde19b47f98a6914d62b5454f83970aca260c6a48a01112a3dca6a4c86105fa0a041de81eb174e3094307906d026235227b9ca6917422a7c534878920690476001811d16123dcc7cfc8cf1f350476001811d1c7338e47b8cb3f119e3baa71cc89b07de24c47e38d9196ea233c80f4ca58aca03ec1a983571d8a0c4c1178a9120c6125c61b411d8cca0474632d04d15c92b067e38ad2944715947ef49cfa09a2bc2498c5b9139e2bc208ec6650aca0474497c5650cca3f1c825439d9eca3f6208ec5b70b724142003caf3119e2bba001c11d00062c7c0038b0f1f222c4c0038b0f1636210c42285bf06b6042657081091fc203ec5f683ff080214ac848439787e60fc45c642418f46288a11dc7570e29059e44d83f107e621cc43786a5046a0f0c2748ba28213292c084400796260e3c3148007162219a42a88dd11636059c5198a31189e26cc51788730bee17d41cb87711281059e5888551162619a43148ab314fe29241c7889b112e0fbc1f983f11b222c5411d8a2f10e6059c14a8ca5078a0e4c5708ba10bee16ec5c6899113a608d211dca25143e26442fb85f502760e6c28a8f711281059e1b98ab314fe29241c78a2f10e62a9414a8ca507760f1458c843508662e8417781af171a141c8484007a0462c6c0038a31189e411a003d02316362bdc5608c65162616ec3148ab314fe292480c8a25144e28a45158e73137a276411a81671132226c6c886650cde15943ec8b151f3e2e3448580071356015c06581a90b061abc415906d03ce14ec3cb86fa82cf18a42dd8235140626f41ad8ab314fe29241f783f307e22e340b3907d1f5a1aa41e18b15034a042c0f687a30872160c16d906d04d224c20b3ca7f07e62acc1f8890f12362e3449089bd1ce616ec3148a490cca22542b290071c720f1406581a90b06059c415882f20da0e740568111048208ec4975019a046415a632d02318ca2c6a653c56520c12b065898ac11636329c8428a25143e28ac73989bd1242306c44c889b191219948338ae1162616ec2b2866f0cca18a45598a7f15ee1f64487891b1b222c547cf9019000d364660887550e8641aa003cb130cde18a457b8007156629fc52483730fb236447e55091956a005c00d801913f542165609057a08e2c6a003cb130cda19bc5598a7f1492001a823cb130c520dcc7988a9d208e2c62653c629156629fc57b83ef07e60fc41b98ca7144a289c50f8a29145639cc4de892112a2280c60d89d918ca16ec11a890f121625244d590570d52225c35281a5086a10e41dd82db20fa42147d68b14a10b01640f687a3126214ec13487c72109))) (q (ReplayFast.packedGroup 6 0x280c4ec810d06b60d744658af311aa2dc426e9069077a0d7457985df06b6157c17e80ad077e0cc405f859b08c229d452b8b6b182a2d8a1dec35b126102b61ad88e706ba2bcc2ef8a6d15ae2a8c05683bc91cf0b843fe879b125d0ef61ae8a6d15ae2a8c1ad8c7b126a2e84760892e815b157c2f4856f0c2e02b42cc80bf02bb0bf41de8a38821b000c00380f3146e276451a8a03146625c446588d506e62dc4086866502ba3462086cad715460fc41f985e90ade043426e88e712520efc747893183de24be52b8b6292533eec17e8c0b18f640d449a87891741239e7dd82fd18162534056c0ad2069043656b8aa31f760bf460583f107e60fbc2b789091eca1374401903505b602b435286ab034a043421883bb065913763e38a7516d511362ed8b7c81e7113407986651196419c579444d81e60a5e332815d820a157c1b9811d8b8a2f6c72c88590202047432280e91a1504762e2855f1d3a16547ec80e9089e18340358c5080f3235403c40f391aa232c03cc9bb16e100e6823860a800f001c08e8b0716ae01e41ae8039167a239c5ab86291c6a28a44ec8a1f183625fc5128971137a0f0417e80f3113622641d183a11912199433782bd20a503ce5788ad3153e29a45ab82fd07de0fcc1f8905d12623de411a83310b0641d41cb4039823a2c1c003807906ba2bc41ad8a6b16ae00e44978b4a80730474583800700f20d741ad80391462313c71a8617127500e608e8b07000e000c436807916ae0d7401c856f15a62a7c46d87f707820bf444d889707e60fc40798e35144a287c514897112fe276414b8f1703de0cc480e890b212e26ac02b815d0a761aaa14bc89b07e20fcc44b8ad3153e2b5453582fd1ef208d435483311216078c0f7893316c206ac0ab87d1204a2da2079c11d000e2c1c03c835d15e20d6c30b892880f32d5c58383c105fa01e40798b3d1a6a18a471a8a1f12fe306c1d183a11132273c44d407995a62a7c5348b57160e0f0417e807916963db43348fed1c6a0fcc1f88a25143e28a44b88991183627645f1832d1f762a0444b81e5017e2d8414b8f790b6e427c2a78a0b0bea17dc2268515027623841cb4297817e137208ec11d20ee2bfa08ec003000e21b446d87f7108a0d7c1b08aaf14f62b7c14b8afb0c5216e471a8a1f1452306c4ec811d0cd2417457e49cf857a416214bc84506c20d7c56f8a4706b6001c14b8afd125f3fb431bc3ef139d0a5e2b7835f052e28c46278e350c2e3b2214bc35f190e225c7f587d11605047644d83f107e608d435286a9121624cc4d581ab00ae14ea079cacb147a3e8203cc56f1f423b8c2b78fa101e5001e7e68007000601e431b8b0716ea24bc1ad835d15e2233c14b905d02390a5e5b78af1167a28cc6fc82fd052e2da43e38dd91696245e2a88bfa852f2cf45698a9f14d22c1c51889b305fa245c5a585510c3226d430e8296922f2bc456a8a6b1ece245c652492f80f2001c31b8b3d15a62a7c5348b07146226cc519897105fa2dec497811d1696154430c89b5052f17d414b85f6925f001c519897100f2000c31b8b3d16f62c1c7dd8b7505fa233c5b78d830cca19bc3368c2520aa000c00380790c6e0bf45838b75167a28cc4b88fbb16f6233c5b78d830cde19b4612892e9ecf03ec1b8856515aa29ac7b38ca50b6a3ac41aa83ff1efd3d9e07d8313062216d47a6c497141930965698a9f14d228d45018a331bf225c44de80cd0b7630941978b6903c607bc0f286270f8e2d848378461206a2e343c182150e321b443904d83960e2cf44678b6f146625c45bd8df905fa360c5b487c71e9a2bc46ecc37116d203ec36d856515aa1c7c3908483042216d41aa83570d161a1c189831107fe37627a6cad3153e29a451b89d9146625c44de80cd0b760cbc3138bfb1d2340242ba85370d49360e5838b3d146625c45bd82fd184a360a6ecc01b1419360e6538af0984b2b4c54f8a69146625c44de80cd0b760cbc0f181ef16c21b9431384610e8a1c5a313c5890b0a189c80446379f86374457d410f8ada0c4c41f4079871e01e43328669021e2dd47b98b4a821f40a46ee80790cd219941c78fc315be3dc457e4079800e000c03c863716ea043c6128b6916ea0bf44678af1146637e45b787c717f620ac7e24c458e821b943d28714984b043c7f48af08c3b187461246ad8daa2d82087cb4b15a62c1c51b89d9146637e44b889511ce60bf4001810506ba3eec4678b6f0d5a2da43e3855d188a16dc26d86170cae220c6c1832f0182043c086824704961aac5fd85370aae3ee26c1c55d03c607bc5b0847d0b361c6407486d10166300e601871e988b0bf4519897106ba3eec5b787c70aba041451b89d91bf239cc2e184db0c2e3d9c10a8d8317f51ab656a8105009a29ac60284911cc2170c0cf81010d2a14842978f691e721d145068f4d1b8918de03c8ddd0c6e1ab4523884510860d6c2db855d1fbe03ec4e78c45080214ac34a46ad9bba3f1c2db855d1d4218dc7ef80fb188a14ac34a81a120ad18de7e18ade80f33f2480f807915e20e3c7cf44db8b2a2df42308dd916c102b6277863680f3000c003901f146e276451a8a03146625c451888cf160e0d742af86431d2221842f4898105fa411403c85b7015901e65b7835d1f7624240828ad3153e2b54534856f05fa01e47e890350f06223c1dd8c2d0746) (q (ReplayFast.packedGroup 6 0x9a40e5839d9516419c53b4269957e419c55541cb8cca19a447382fd078238d45128971139e287c4bf8a2713f2280c4de88950cda0fc41f98397121e249c2878627018e033c09f83a503961e7c1708269100241b4472869f128211142c041cb85fa38d450f897f07820fcc067866d072e249c33480c7027e0e941f88905127228944b889cf1452276451389f909860e740e585731281239e57790671691189e4e78331047a07940f7906d0b0616dc34f88031265143e17e83c1139e2f8c1968fbb16f6079406384c2877b425459941eb8c524254624405987820bf41ae811300b22a1c31480cd1c6a0576662832c82272aec31480cd0b76044a02cc2fd06ba41ec1e080591c6a2894513897113f2273c5f1832d1f76189a02cc2fd06ba41ec44a866d0c5a18a434d8a51147a2cea02ac8e706e6248c02a861b143e306c44b82fd144a26446f68eea80ab248c50f8c1b112e28e44918a2913b224c450f8c1b112e25fc512897112a20fc41f983c105fa0ef402a805903d605742878929018e24d41cb88eb121e412c49389b111fa2524355813f008e14ec1d287c705c209a410d8244926b1f343ed8aef1692329c5b3492987de2af45298b3b15ca260c599450f87de18a46248abd14a62cec4c18ae4877b248c51489d91262287c60d889705fa0f045128971139e24a477583bd00ae033c19881e503de143c1cb82350b6e24ea287c9bd132a41b44a0900d0b0d0ef644b82fd078225c44e783f107e626142db83bd03de0cc40638573128233cc49a83970356143c3554985930a412c35443bd92760ef449949298c5e24a2498cabb0c5224c249dc7cd126733e45af49298c5a18a47d287cd1675248e1f883f3078238d478788710c5a18a45288abb150e2cec3cf87971f4a23a459b87cd1272225c51b89d9124616dc67c48e787820bf41ae88e7144a287c4b88c1b065a033477548e787821e7671a861f90e218a414bc787167502b600380790006235405686650cd20a5c5a48d490cd22afc5458a550cda19bc17e835d20f6406c44a88e7072e28945138971140624a47dd879d20690a5e46a855f052e24ec55283730c3e28b471a461f8b8a19945608e390cda19bc1e082fd0c2e18b431786990d36166405f861f113228cc51a897114060cb4198823d1005187e1e082fd0f9e1f1c5c68859126621c45128a1f145225c460d89d9139e057430f49338f3e1e5c4998ba0954b1994552493b8b8a157c3328373154a2b0449d86651fc2171472c8a751e62120c5768e8515d528be170879f0ff9273e014802b066124ee1f78ea10c2e24ec34d862f0c5a199471c88950cda0e5c7d28a2f139d2a967f08aee947b0e5c7d28929145f0b843cf897314062002313c0c103ca130a056c079000e189c0568373145e28c46278a57154928be4dd80ac9263026c04b86aa91cf0e3c71a8f0f145e18b430d879f14aa2afc7d240ad8006001c03c8627015a23545338aef1692177c1c58fed07de3c0a056c8d507820bf41ae80ad11ce26ea056c2fd06ba41ec5a4861b1fda38d450f8c1b06e602b444b4627800e000c46a80790782157c3138931146628c44b88df9189e38d430b8a3d14df0f046744a6d81363d9251ec2fd15de177c1c58599017e0cb4198823703de2d7c6d788590e862d9a51cca7715361f1c26e8a9692630dcc46a89bb1261273e75086170c5a166449d80bf02ba2e8249dcf83148124ce52e874314c124c644b889b07de2b445338aef194a3eca313c00700f20f0417e835d0c4e239e5198a3112e2313c1968e35017e3e52313c00700f2000c46a889711360bf41ae907b06e602b62ed8a7519f2189c54d80ac8c4f2a643e38b5c815b0f0417e8a65159e2d9c5af8cd91d2e0e5c3d087a3174101e6003800300f2232c5844079800e000c05688cb167e0bf446a8b7100f22d343348551126228cc313894115e60e2c36a8f3116c501e646a8b7100f228cc6fc88e70cca159446a8b710b9e16b4241849116d6330481f8b6291cf28c4519862715e60e2c17e85e711ce24bc5b58cf916c639ac3698483136a153c5c1492f87161372473cdf907de13745b58f3101f62d8c1ab8637842232e2313ca3713b228cc4b889bd14da2b5c55182fd06ba03342dd8909065e078c0f7862716c611847488c5d128101e603c85650c6e41a45794637819a0d7433288d516e20bf41b98f310b9e2d8c2d681ef090612441978b6b12e627bc66044dd8bce39921decb8d120a405449c8c7a81e7173c5c940ad89ba28d45018a331bf239cc5188007015a03cc0018b4d11ce2bcc1c585df11aa2dc433482fd0c6e29d45b58a5716c607bc36989410f8e24cc1de463794de18da26ec007015a03cc0018b4d11ce2bcc1c588d516e219a426e889691cf24c45198a3105fa176c1b98a7514ae24bc5b58b630a9e239a498c8d51cd22dc2494c35d12123eec5d048e78da625021dec54f1c11043628f854c815b001c00180ad01e604345198a31146a39cc6fc8a0311aa24c4579838b16e241a449488e7077a24ce2b78a7514ae2dac5b186d31cd63b0465c86fd087e08e42348803132614d44cd84849253177c2af82fd125124c62af82fd06e6176c497c35d125329d452b8b6b20a22d8a473c7c116e1043644c87c111aa2dc2079c0071196000a056c00700060fcc1f880f3146628d451b8e7312e2) (ReplayFast.packedGroup 6 0x423459e8059173a2bc202ac02700aa24ea612ca1f132217d25cec1b906e23fc25cbc8f312c1251e2af86390b312426329888c804f009c001870191ae092e2f08c08804f009c584800311a22c145838a7b148e2ac455782fd0d2e092c33285c90e022bf4338867312122c044a38afb0aa21f0436a8785136a282c4ff8a3113ba1fec5288da1172d251e468864d0d9206e44a349098b92352c5238ab11266286c57d88350aa216b4241849112122c0a125cb0505fa000c5ce8afb04962c044dd86d5146628c44da8e731b2a15c44214bdb8d0219f4816424b8b9223445828a4715620b7c57e89bb0aa228cc5fd894116061b4448e84910e8a1cec16a87f30cfa352c1254b9d8c9a24cc1ce8b0108c22e4e6ca8acb99ae26ea560cbad127d251e2e0855d1a96251c2d78247820203a201bc03700762a4c0f78246954b026c04c8802953b027c0518c6b0d9529461f887cf8f9e226251ec7af18c128e63fc81ef158d28b657286d783720dc421a46b18dae027c05186b10d9d251e32684458aba1662084c1b90b9a37c2013c10905fa000c013866512763f0c5358ad516ea251c5b081ef0e022d2c2228b3d0aa21b543c29064888b172432684450d8a1f043c289df0a6627fc3fd49478b92352c56a8a6b1266286c16f8b3d106a2d2c2d68551090612445b489098db624fc4f78db88e0318f481d46d7813e028c366439383de395216fc8611a79092e7748a1a8437092c12382b305c9009e084893b1aaa0bf400180271f862bc40dc85e3137628cc51a8e7312a225c45018445167a0b7c5a5855112821b4410d8bfb16d2247424887450e760b543f9867d0a7e1b3216fc63d0cea1b2210dcaf103722b4c54f8ad514d629a417e869716c207bc36b86d30db20e4c380835b0f3224245d088ff11f6251c4d688dd008e031c6ad833105b60eec122843504360fbc03e853905bd242614082e10f363adc40285330d9d1e6617e83bf20f11c0617e8fbb16f60cbc5ce88fe8727119c3cc8700804f0bf4001810506ba261456a804d004e226c5198a311ce625c42e48445167a033419781ef16c2417c5a58551136a2fec3688b69123a12443a2873b097a0b5429f87f2804f26145698a9f14d20d7417e87c1112e28cc5188e7312e226cc7dd8909088a2cf40668059065e0e4c1c881ef20be2d2c2a880270bee13842638fa4888b1934499839d088a2d824c2c35d1089260e41a859892773f0c5b741098212000a499c5c90c9a248e2ae8b7c8f3f17245c9410991a23552001c003021223540848113163e2c4c58c879f0cca19a4588856512650b7e3e782df124524e631783c510e524ce2e785ad0b5e120c248848d09122c5c3e38933113228cc6fc8cc1207e2c52499c3ef06e6040c080909113f624c61888ffe8f3f249c0898b1902122c7c589893115ed0f0e1e1879f10e124c6498889b14661f0451a8a031462313c6fc8e7306e624cc58b8fcb126b32e43cb8db117bd24ce53a8b0f0c523cc454e4931956629fc52483f307e20dcc3e08897146228d451b8c4f1406276451789310c5e18a481a8b0f0f2e295c58a493190e62a741e28cf91eca16dc3524929878621c2493c11300062c7446581089247397c44c410982262c6c58981091237374458748e78dbe084c390410982262c6c57b81091089130e3e88b1682130d6c1b18108823b1d147d3411380060bf40038a71154e2b6c58584c307823f0c5bb88e706b60d7446a8b7302262d940f7879710e228945138e7312a225c450188ef0e021bec1988b6d0da21b5c36c8a751682119c08e80cf018e23ec472874f008e240c51782e10f7a3414122411396163f0c5bb88e706ba2bd41ad811291cf2c2c7e18b7711ce2d9454c88d516e5239e5858fc316ee2d6c4738977145638d430b8f610c522d042af844c91cf2c2c7e18b7707820bf44738b4100b21e7457a48e787820bf419680bf17c6078c5858fc316ee176c3ad847d1a521c5a261c00700062de446584c28f3b0de479846278aa21602287c6e111c9130e0038fd2888b11846ca43bd88fa0e762ae85c30b290af67ec9026852f171c2cc402793ea26cc2fd882b0f01001e001800711aa009a03cc0bf213d009e0138003000e232c5ac8b55015a000c003802711962d545ac8aff06e601e4332829715d2174c48d429786ba2a647988b5080f3009c0038003119601e208ec1ef210233ca089c5e719f101e65ac805587823bca013c007000601e41e08055004e2bec3148e35144a287c51489bd12e2306c4ec811d11321f04089411d85fa0fcc1f888d5160a26ec332866915fa419c56f80cd0b764104196411391aa2c12056ce1d078202b2013c00700aa01e41e0800311aa047456f80270225047602a8007000623541b98079020a09a433286690aba047457e42698782044e5828f9b015b28c46278ce880ab01e40038003015a015446a8fed0782044c14b86650cde19b41de86291c6a287c60d8899073a09a417e8a1f12fe0e8415e83a3144a25c44e78905171a24ac841855520da04fc0f29078877b044c14b86651fda0ef214bc3c1113628c4627879c83971d6c38a411387820bf40e5889b022618a402c81eb998a38d2089c35d02260bf483d8fed14a22a1c80d41cb85fa0f045198a3112e2313c02c829710e101661ae8d6880ab235402a86650cd201641b981eb077a))))) (q (q (q (ReplayFast.packedGroup 6 0xd161a2835b183d0d1641d8eab14be3a445298035005e173c25f885310b20d140668f64868b3a4452982fb107a0054009801106ee271c0f7832f12e228941878345149e16bc71a86bd0c52296a54aca9506593e5618789c49ef31d3c5314c6f91ae31ba7bac5e50ce13dce49a89d09ee3235c7b3c76718213d961bc8a429e2f1d3c781c8cb10a93bce01a802f00ce043625d810d097d3bae1838a4a9dc7023c3f84ec987fa22fc4564b9b88ce11945cd4e9d9416287a74dc5270c253a4641e85c51d413a161b188469cd717042224dbf83e236fa734c0e50679397e3b084be9cab0fa41f5806e9a0f222c444871502f6341a71ec5511c7318646ba4e09944a21c26f6c3b3053a0ee26ecc2b9038e09c26d8cde5076e0b3c78a4d8384061c52685c6d11072342c37c4ac18daa2b041c94d699ce625c437d832b905a0caa6adc8671aab10341d8446989be11a26a5cac10df135265628019002e283a5ccc1e9173134d665c8c679132316e1088e4a93d30f1c3d18870932b1b6417f89b4926b1e5c36987c7126a225c4ca871f19de3a144f58df9005a13ac4ef8c4f14022f7c4388aa50ff60594148805b193e1a6c4d88538932b1f1c49a889913d2225c3698797007a145c6338a0113fe39cc6fc8c4f17be1be46688cb910de21c421f84eb02ca0a4462d8995133a12124cac4eb042206fc1f7899511c211a42aa857b1086250456982fb06422acc679c36d06a1316e01e8c5a98cf1f1c49a88970a2e00f444c89e9031a1b4c3cb8aa50ff6242c47589ab1342319c37c8bad144e21bc273869b0a71319e28b843f090924d63e386d30f2e28cc5188a351ce637e46278a0317be1be46688cb9126a21bc4388aa50ffa0a4427582b302ca238a62dcba1173d27a63e38797057e0ad465c89e90ff9308e1e08621065a308c2c14c5186fa2452600c6910fd222c25eec8c51e212e7e28b8a2d831a2e32515c22706ee09824e7c8d5049126162cc859b02f6319a36bcf6317b9145636d8b9e89b711e41ce40c18006172406041898032006c02040c1804e000c1c78c5b10da030446c83ef0dae062462d851509b506260138003071e316c43680c111b20fbc0c486d79f8633cc5784671837204ba0c4c0270006316c46c86b107820bf4082804d0ce201644bb8a2b031119c6013800311b21ac4082804d130a300459e42698ce233620c4c3c1004e352400140c1800617240608c5b07de009c00181890a2a3f0c134451587820bf46f7805912ee28ac7aa418981820fbc0138003145a0624134c8d90dad06261af8c5b07820fc41f983ef004e0bf40018515144a287c4b889911836273c5f1832d108e31442b989410da2078c46c86b10eae152c38a8eab04d21ed40ba863f086a1b34332889706e229dc555818915cd1456001802711b21ac42a583c11c6a21c430b87830d9e06e40268514945b030462d83c1004e0bf400181051bde016456a8977009a352a060c0030b92009c00188d907de030426d8d55108a1b5a26dc003004e316c1ae8e9b09b628b430b8a251c6928b61ae8971150221145b044db8a960d7446c83c10d8a1994516897312da25dc5d68c1b1456225c43887bd0f06207c3a5884516d2157426d4a2d86ba0f0417e832d017e1112060c027000623641f780c11a6a28b236bc6d715e135561ad835f086a06e45784d358eae152c46c86b1180200bc0268d35037220a436782f50c9e192c03740c18006009c46c86b1020a01340608c0114a50306001802711b21ac4082804d18b60f0406089771a9728ac6a4ce3510e2185c3c185149a4f150c693451591b21ac42a58757097a1b3c414881f1a9214b40d982ef05ea006410340c18006009c46c86b1020a01341ae8c5b07820bf45f189cf065a078c0f280c10a2934d646c86b10f6a193c134451591b21ac41f983ef0a961d5c60084bd15762a1c6a487830f6a09a469a88710c7e06dc30b8a25143e2ccc36689411322306c33286e10bea225c28a8faa9a932ef4414881f05de351629687f49a6b2a1c55d88d90d620fbc3c187b504d221c431f81b7143e2ccc3668c1b0aae19944708e3c98b7009c0018d0518b534a62eb8c089a1711842ca4d058bc2234c64a4ca5865e307460a4c5b8006172462d4c5d88fe394262dc3ef004e0bf40018c5d1f8629ac56a8b75119a32941dd8c2d0ca215243d586c50d9e199421581b9104a2bc43de8c5b00b1329646686d715e203341ae8ad514d628545a58551194a3dd45b04ca595aa3292679c1b906e210e415183ed02f6152c3674cd78a921b3a653c1b906e204ba134c8d90f6a06dc1344ca58eae23343d2888b106622447558eb705ea10dc3618828991315442fb4c5d87de009c0018fc314d62b545ba8b3d119a19346298835106e166462e8c2d07ce15243678427190f06e4123835298bb23344488c5d199131ee17a88249803152c6004c5d82e209a621b88190d9d02b632686391699009e001802700aa2c1413480ac98a30cb42be884684d31c04583826918ba3144630c5b7108d317633283ef108a0d6c1b0846315bd31461b085e315bd07160e281f280ab000c3808054973b1e1c767493b886a0b1c15182f880ab009c00180550b922e74056893a973b3f0c33283ef173a0d6c1ae846315e12e7649d8fc307820e3c6a28b9d12ee28ac6744b9d9f860f0417e832d017e) (q (ReplayFast.packedGroup 6 0x4475c47b580221ed269ac0111d6d0b7e00882de9a5300447594cc98022351a652c0111991314e0088c52985f004469e4a1b8022286a616c011185928560088a14974f00445d34bc180222f025e9c01117a501be008806e932f05ec0b783b48887313c4da886f1e1e110c3168629132d2e7e2ee80e8973305b40a84a738022010c0208367060e0d52535c3e3083a05d40b8888d14c720dc19e4a5f82e210da52dc175037528b62868a2c949f0d6c1ab4a4b88ce11945cc4a47857e2e7a15bc215056e1c82521c36f07ee3caa4fdc4030d7b0dbc1ab45d38bc237d2128c5e110b500be3b1885c802b100c5ee401391ae34a2008c015002600440178a4b141900be128802f0ba61af452d45d38b76290c1bc85d28d7b00bc2db8cb0868b19fc73042518022004c00a8a4683d707ac5f1411390121b2a017c02f02260054009801106e63aaa064c2fd1d2d00d6339889a8067040c1ac403187920324199402f822600540098011149e00bc53980351a6a00540098011138e0d1420183510062297c01988bf13f628ac3b0874f004608c454c82d51b6a271201ac02f14e6094453588bf185d00be5278113002a004c00880351d5600c452f8015002600440178ff50d79019649a8022806b293c0188a5f02260d140328015002600444e38ca5004624d4531825114d600cc80689fb153227141fb8c7506a208bc17c803511ae173c7794d3584a22832672c1b3087132961288a6b0b9e216a527c01500260044508825114d6232c7fe4a479dd6284a40dc10306a5018e21a84311036236a01ac06310ba10e40c880349433150c40f484b8e9e12e2338c85f116a22b2128c113109506162018ce48227329450f8c1b108629ac12881850ce20d6c0198403022509460098011002a0d6c6528a25108629ac01989fb143e306c6fc803114be0d144ed835d148e00bc7fa825113a2008c53987c71a69174e2e98f6482270fdc5278013002200544fd8fbb022506161ad818484a30d6c1a2840306a20d4c45f80130022005401989fb00c6276c1ae8a471e7e094421c8191143206ea652c013002200541ad884314d600cc4fd8ca514e63d9c4ed835d1e06291a7b3c8bf020a40e2781c8bf1ecd32966528013002200541ad884314d600cc4fd803114be0fdc5278f0314220f046cf4f039126004c008801506b600cc4fd88cb10aa1d9c4e3835d148619c40894ca58026004400a835b108629ac01989fb194a271c1ae8a431e06284446590389e0700c47bc8a5e994b210c535835b068a00c452f801500260044763876713a2329401189351e062842652c35b19493cfe1ad8a2b917e2152019c3451e7d00be01780330ea228aa7ddc345002a004c00883ef080629cc44c80fb06aa089c3e889d09dab100c7634185868a3ef20c1c183030a226a533c52909a92036458880d115928861b8824981f631d2033c0fb0b9a23b2018ca4b14d600c40338f0314960dcc535412185a608c2033ca4b1f8900d609085cb037500c60098011002a292c535803113f60d14032803500ce00cc508824914e6299c0118feb0f0e1d743a189c713a21f1c02a89c506e60fdc1a8821104620b347dd86d110661c841d88a2113d5299e52589cf14d509265258a6b1daa299c45d82489dab100c0098a4b14d61fdc7f587431daa0d1401a803320ae1c644198373117e0d44455905985aa08c2018c345006200cc6ce4feb80ca00d403380331fd53b561bb88bf1da9415e03280670f7141562018db49d43230c6bc4a4b802a004c0088ea1138e292c42250538da21c7a525c34506b60d7c5255051831a262a750c84306de005400980110b6e3d944ed85bd1d41411e3af871aa0831abc286853a9d433a84509503d8c4221ca81dc5510c42160a814c6291c6940962e3908aa03f145c38f501d90c6223a80dca2510e52e7e4708b9e9dd715747754d639ac60cba806c015002600443b090098e9e1af2338c5e50ce13de61c58015002600442f3867110b6008c77989351ef1216e46a885a9fff178442e4ff58ec632927f8c7c1179d3fae3dc871a9fd3190c7e9c55f0b39348e4678d229d4315747504671871600c401786709fa311042654fc98aa23f224c4c83511510f2e474898907953f363148e269f971a144564fc9819a308a771c08d1dc53f163ad8a6a94973cfc5254fbb8f721c627dcc3cd07613eae1ad825a9f4f1d7c38b4f9b85960be2784c3f31e113e5633c88ac868b3e6c7ca8a5b00260054008835b068a2834018802f060e27ec4218361148616dc3384fa191a222327cfc22307fe0d5a7cdc015002600441a2884514193e5600a801300220d145068843002a004c0088345141a20f401a80310b6e16e42cd8a129ee7313c4378c21136a1bcc2c04eeb8b863a82755c84914193a461af81ef0daa1bec4ee89e7141625dc197857310910d2e1a58126994b00bc01982f704c9249e46b8c9c868b3bac2e78011002600541a28a111fea23244638ef30022004c00a834514223fd445988c906321d9c4938f9494a707bc65243459d22294c17d8015002600441a28eab0eb61d9c3a7876114be271c4e8802303de24d43cb8bdf14e6279c4bb832f117e40f2755c5cf06b60d1442b8eab1eca290a755c35d1d56291c3ae8a5e9ecb00c4017909c9d570054009801106ba291c45f88d50ea229cc35ecf730045) (ReplayFast.packedGroup 6 0x2b64051809f010602040428c6b10f22b542e5908b0d8e22f446986650cea2b7456889b70c42375c56687c711ee225a43cce7515591c2646290848a3703ac1a0450d8a1a146c3fd46d791a20452358c1e317bd097e3a38b80822b1724358406190f21c2456480610dae425408a8ad918d62f1412f8ac50d6219fc4668add21262b42613c33f016634a212fc25f15aa1b5c7274bc584be2b5436b8abd18d6028c04f86c71cfd2a760d386a8916b0f8c447425386b2094c1a946d78b861c2436b84611592028c04e8a9d097a120c2488acd116a2b443df878519dd22d63848ac90dae170c051809d097a1244566848308c21b4445a89eb13be365c37c48b5822a2b6436880a3014236e438f8add0f7a22d44134a9d907231ac2e185990dae115412f8ad5093e2fb40598bc5012607540ed8a9d0eca2ac4422835f06c6383c55a4a9d8e12097c56a80a1013a1da47d588448daf31ac41c86d68e131c24519825f15aa1b9408a8ad91b1a38645688c6b153a2b146138add1bc62112613c061010a1b9c26a8c2713752a76635811515b22a7445b8add137617248464a9d953a42146bb4e198146028404180850f4a208c41488b50fe9363612f8ad50e1228cc42187050e06097c56a811515b220e441980a3013e16dc635859511122af43ab85b915a22b1436388b71aef19944dd8adc8e13097c56a86e5159a1b44051809d1bf21c2438288430b6e1d5c25b8ad109063862384cdf904be2b543728acd0da2028c050809d108616dc25f84bd0e12120c38f87bd0f7e35da08acc6b0229168e0a783b6822b097c56a80a3013e045443c86c7158a168c2dc85bf157a3f845564d0b8f1a1bea64ac75f04c921e62db85a2822b097c56a8d7302291d5641d836f06a5168e12f8d8c822b097c56a875515ba199464a8ac5022a2b443e089bb0f0e28c451a8c4f14063b6442141158eaa028c0508083010a045456486e50eae168c43c4115992a2b1412f8ad50f1a04546858e4e822b097c56a875515ba199441c89dd1836226c6e88843108a0fbc55e85bf06b604545564c958eaa2b7433288390106020404286750d6226dc64a859516fa11845648b931d0532563588abd0c4223647148ad08eab21b402f80610eaa32543dd85a3814602743ab87090972168c25f4c9580be01843dc47558eaa325272dc9ad0a7532561ce867f157a32545624d9b82161aa264ac25f1c051d560418081010a1184344867f136e2b1430d8c9515a2366c2db85c3157a15443aa4d9b8c36118412f8ad50da22e2c56487051cb6393a5c5c7971715325633f8ac50102020c0428689136e186c2308c950e0a2b243c689e11e8933de0ed8350992b028c0508823114220a2429c8cb11111d563c38e8a8e671884437444d9c762b7212fc5cf18d620e405180a1013a020c040805f010a1d5455e8599017e3254568844d1592214c3768bc50e9e29d406f84bd06b6424410687332106097c558839303de33da429cacd10a6366c45f8adc9b373254568844d1592214c49a88cb15b1113641c8c6b0eaa113455e4c9591aa214a43cc7f510451d56051809d00c215bc3aa909510f2397c56848799b3601842b78755212a2b244298c6b0146027425f84b7109e1d9c395848315622b348498add116622f456c8ac50c5221e44f587bf20a521e641d86d113be313c37d88ef10f2078c64a5093a11a424c4f78a351375425622a8480a127028c04e84bf096e1cac2418cc11599423641c80a3013e021403086650d8e2b142d68c2708b213526cdc7550f0a2b22613c8391066309a3aac6e510a6028c050809d010602146cd8ad111761d543fa88230e12397a6cdc8531b36235c5624df5829e184a6cdcd9b15b21d6c3728acd0f7e028c04e86291c4e289425e8df90906414a6cdc8cb10a532566cd8ab490a7214c3ad8c6b1066017c0308c951bea2b643db88889beb38ec56e8c9515a22b2449a8df51599422e2e586b0a10b19fc54e508380be1bb4372808304f231ac41983bb00c2420c56c888d111e233c3db5083907620cc1dd83c1157242061fb83b0a0ff03942cc507d91b22b4449a88d115b1315e1fb836700d241ec0b58171075e10c41628c57067541ee1b3833ca0f30bdc4104c5f8ec6317a83bc3d920eb0c241d8506b8f0a1dea834c35502420d4a833c01f01d5415e19f833b02ee415a832c3090676418e1ea83d700dd417e18586e9067e0cec38a871702ee140482bc2ab00dd1f3e15a87cea073013425c502d92c628da7fac55d1fe9403637487189feb17142ca4feb8a0605ec0374fe58aae3f927e2cf8310c6194c69a8ca51f770f6c4454f8390c6223444483dd19490cae739897106561bf27bfc26d0f013de62a585d50d893d9e3a682250e713d9645c885f1ebb1fac7a7c40511553cfe46782f710513cae2a588d90d9d3bce39c8ef30e6d3c0e24580449de7122c11680449d37157c74d8d5c9dd72ab400c801b002e276a6bfc17701d11b5e6bf85948023004436b4e55802239525edc01117b506260088188947b004451e4d078022341a4c2c01113093afe0088ebe822b004408a4eb980223e0a69cc0111a713ade0088f7e9d6700448164eab80223d72044c0110111021e0088086808300440204a9180222a42045c0110115010e00880429a8f00447a7404580220112544c011151132660088c989a7b))) (q (ReplayFast.packedGroup 6 0x5427e4c05d115a377c4544fa980ba005c0c44fa78da61be27cfcb190f7e2c5a624cc49166a18845a14f6f89ea13527b3c27707613d5e79a86150c1605bc27d86629e6b1474278854c9d73358430a860b02de3ace27f86629d4b41cc70f4e7f84460d4271dc3770772075c1184e37833e36fa710c2d70fe137f602e80190036005c5084de1897612f427c84809bbf06745e34dd5809609926dfc2d5014536e608185ae814701740514da980ba1a4c7b58019002e010c02083589b1f312443740c18632030202ac23300a9308e2a88c22804f224c01340078632001a554c7911b7d1fbe1898aa88fdb01740b5806e8cbb1fb404887ee8cb31964035865c818308cc060405591260152525c02b1495308e17e8c22804f0c6401340079126001a6c4c03b1fad356e17e8fc89aaf025c8254d2b8ac23dba651ca611fcd325636a906a98bb1e9c62e4c0d8aba3ae256ec6db1b712b663f18f66945b026c5164ad58dda3d5a568c8671d492b36431907695930dbc7cf4469888211a2562c30f1ab52af63738fa8957312ec28f84be93a3017400c80170036274255ac52b0e9e1cda558cd2b155b017400b801b00322a2254acb07044e2da23aec05d1945028e00c8eb280bf0f4c79a405d80be2b540518ac90eb6273c6088ad1119601721a5c30706ce100c1a8405d80ba2b62097c01d03fa34a208ac315107d01763c3805c8143157441f409f861e10341a8409d860e03ec1b58354812703ec1b88d96810b00740744083860e34a4613801d20d1020642f8c0c80bb01740518ac900be2b54030c37f1e61017e55a8abd022a39fa02ec05d156a2af408a8ac50c5221bc02f8ab5157a0d6c0428083010242440308ab106ba410a030ce3b15ba028c56489cf15a2287c60d8a2512e226f408a8ac50c52028404f875d1aae363c56681e30f8e22641f79043086203346ba83bb105e0cc202fc35b010a020c0409091156a2b541b08aad0ba204ba02ec061156a2af408a8ac500ba16ec02f4061937a289455a8abd022a36a202ec0931572021404180812122017455a8abd022a2b14314806100be03346ba903b0a9e26dc434883e80bf017c8218ad48127017c56a8085010602048488ab5157a0454562862907820bf443b8a2512e20cb4066904280bf2ad455e8115201e2b1202ecd8901262b541838a95155a2ad455e8115158a16e4436805f00ba0e3c1f688470142027c04e805d06b60c4c21880ef06952a566ef8ab5157a04547f98ac4824f0f0454a409386260c1c0938115158a2ad455e862901462b240308083010202148488de11c422ab42dd80cd192a1c5c230900500c2049c6f080a315922ac47108aad156a2af404280830102424464a871705f601641e08ab9062a11c40494c95814637f2093cab5157a0454562862900ba028c56480a1013e02740418081010a1d7464a909101de0e24132826303c621bc5128971024e0bec0668331078236261878ab8824f2ab41a68126956b028c5648ab51ba932560518ac90eba028404e8d88956b04545628083010202147d39091156a37745564c6b8cda336255acab506ea028c5648c6b156a32540fb809301b238da64acab501462b24050809d06ea325271bc09f013a38da7d3c0a3159211f40518ac9156a080c0308fa698d7028c564847718d60e726c4c2031b11422e1e08870a10b080c705c37b067537ae433883e9bab382c56a4ab5956237ac56a8fc31baa2ad2841c7450e7137ae0518e0b1591334e3a18858889b22fc7cc40a381462b746f588bf08990e361c68cd29a072eb45138d6e889b37ac2268aad1f3237ac8418d03089a2ab41c5812e9a0737ac2268aad0bce340a841c44d155a179c6f5507d83a2082283ac3d9111d2fbe5f784b69ffb0d6c4224deb810a020c0408ffd1bd642427fecad5089a3ff4556505381f6331a7fec843022a2b142db85b918d62af407284449833159460c4fab843e0d42226c115158a39c42268ad49f0f0db47fe4f73803a3dca4abc85f1172255a7b9c1cf1a513c5e01084808db31b640df86fa9db3100c6a7444d81461132692c7df1a493a2e1e9901c9c071f7444c82bf1c31028e04280830102380c84880a31bd72b5442188450b6e37aa701ce03157a028c56a8dd590860454562809f013a16dc2df8dd49c07045456280a31c053a0e1be83071cd137fe00f80e88147028c55e85db1bfe2b347028ad1126a2b6472fc8cb1811381646a8e049bff028c7cb8abc8147028c6ff4beb86e63c5a051c3731cbe224c04280830102028c56c8beb2122232c050809f08760f4c55c88550ece009a72fc0a31c0e2b62051c0a3022a2b1449a862915a223541b980a1013e10e421d83ef077638c671788988147028c05087bd0f8e2b4446a8e309c9f19947304e2986da307a70cc6d30e41383e1838cf29be7218c7244dc98aca39226b8c78d0daa367c37d83bb03c60cea671c1cf04111c2643490748daf099413181cf0419045608a8df319c61b5c55e85d5022a02743848add0aba2df4564884520fa04245668aad1ae237225dac7831769338e36b8abd0c72338a36bc6d7013a04226f1c63310e504be04f809d00ba04bc09680b301dd375e2f186c69b2f0d4c7c383569b1b1d0c42a4d779ee611aa5e2c40311592e061b78ec691ef15b40a788690c1d234e0fe834090f3118438946d78dae) (q (ReplayFast.packedGroup 6 0x431a39acd7903121a4434987eb114e3dac6d48f29212235ec41e835f18c2351a0c4c73503122f1239ac01d22b21cd42098415228d1cd68ac831311621cd48554189831222c4853916d1d8a3c0c2da9127107a1cae02183588313104c20a88a31e52451c0c4808b0dd642948b8418983121caa8c5c311010d443607d85cd1dce16cc78888a9082a2f1a803c5b70b7e44348035185a30a0ee28c4c081111a0f9c51e518781f60dc41ab476d93221db42fa5185859a0d628c1c46f0b2946062e1909aa2ff088c1ac517d8826105400d517b8b363214074517981f63f841ba8f6b22ef088c1ab4c318ea630c28bac75304b943fe3a990fea2e70bac12d516ba2b21a4c8b551718036124c89340fd882a03f41ac50d58fd243528b7c41501ee0d5a8b6c103225145ae8ac8691002d45a68af8359215644a489c91690081457e20a8032a2b7456c8af425f8dca097a8a9c49908020ffc8a95169892e1cfa8b3c3f70765459660281012271458e73085c30a423ce28b0c2c91049457e0d0852f05ae457600b801b1409456e29781a105ae00628acc1010ad216d28abc4010eba0c1c1b383ff22ab3ea41aa51538032451a8a8c7e10fc63ea28a7c945120545363498103082a02347628735224e16d42b48086a2971f7c46188ae8d431a841d85149860e0da47635147892e126400b80449e5308b437680190fd23ca28a2c30706d2446a395d0d3155a1cac41c85b49e2708bc05187e91e253ade1178eb70b69450e3f28dbea2830a6413c44cd899a14c427c845e9db7219476d513f809a12f276ecfa9082604046df82291162010441a8edca27b0c1c1b48e7ea27701bc23f8594a2731bb43758040a26f34a40758069041144d66278ef6a2671ce41178ab0a2630a8417c512f845e104c85388330e7d44b60fe833ea25708bc2098350a2531fa43f58fa8a0af081482b8718a24f3dac2b385b4a24b103443388b0995332a43555123858e0be235ac50310fe232c35a8437086605d41c5806f053e0ed41d88eaf031e0c5c31e81528d6b140c43f82a500de05bc4cb83b3058a1ad2890c37118e9447e56888ab0fca3ea288ec0e10679446e1138354a22f178c88b5119908a210c6e8835b0b6e2d4488bc307013a03ec7de8eb11a2a1d7288ac04b0211444e4228dd106c22d440338aeaa2230f841ef806ea21f038c037510d8b72157459c510b8b8a3962884c85f116e3c42883c7670bb60ddc42c5105843e010a881c88b1112195472a510190c620fa87fc227080627ec6a780f710762e545e88cb284f70a7413d50fd882608bc85390fb906e0d420d1c1b1082a03dc0d150f983ee1c5a733c7d11cce36ba87bc1f5067543d644688890f563952879c47f1f9707f438c4989918620d44c487e70fca00642038fcaa1e3013425b4989906a262445581a10d0643b620280189eb71fac455458d8b1a0fa41f58f5a8b1b20f441a834121da163451e888ea1df102400c50ed907a039c1a050eb87a20f3c03750e98e8a2ac2873c3dd07b601ba872c88d11120f7451e50e3898a2e8a7adc83900de28f47ad4fc5919a3f12870c3f706a1437e0a9806f03320f6c86ec2750761436e06c82969fd72d5c30c8b4a80bb01747f5505780ba415a832c05d20c940e602e90389f8b01747e24f8380ba3e0a82fc05d20bd395602e8e5497b701745ed418980ba062251ec05d1479341e02e8d06930b01744c24ebf80ba3afa69cc05d1a713ade02e8eb69d570174755401980ba006200bc05d002d006e02e801a9ed701747b54d3d80ba34f23dac05d0f6934d602e8d3485bf017416f4a1d80ba2872664c05d1991329602e8ca498a701746294c2f80ba30ba50dc05d143530b602e8c2c942b017450a4ba780ba2e9a5e8c05d17a12f0602e8bc097a701745e9404d80ba01325e3c05d178d01be02e806ea1b30a541e550d78e961f8486ac48f0e79434e02e80a3002e006c00c80450e7937a61ba8de8a1a30174322864100dd00461b580109a171b5468550cf82da054a866c3751f79432e37386e91419432615483408ef3017400d87789d330174346868f1d31431e4558dbf06b1431602e8d3d0f71360e02e82031b061c5c2809056a0c70174831401180ba004473450c385560aa41a150c181c20df479b50bf8c5235ba85ec05d0e9e12e425a85e70099044e40381129af7017400d8d7a9bbf01741aa873b1bbe1ce285dcecb0ff542e629490b78aca185460c860b216b05bc7eb4f1983423c62859c05d0c96193c03750b1913a37ec70c50af80ba1e946398d06a15b017423e8b7d0e261c5c6428503055201ba017c38911aa00ba5fac75317e942ae0808358a15307dc7ac50a78fd622c27ebc1971fad42961a7873ea1431e1c58c509d8e821ce284dc48d0b5942662db85bf0b7a2c4c587867d091a396284bc4831c3d42567138b18a12706e4366508d8fca22a283bc04b096d368617a843a81ff03fc0434a6d926a2c62488c2231a9d1a86133877c850b26d4518889e827738ac6b740c58c5235bc51389f9179e2f3450f8991140628947398a290f1a1b545c58da10df61fec3fe846503820a1429a82b114da2e344ad89a520da23845ec84cb0276031430e83c50d422442839c2a7076141ae1178738a0970b4c20a80a2a0873a744375005964e07bc57c4ff38c2a182c0b781509fcf01a43314fd7816e) (ReplayFast.packedGroup 6 0x74059926ca4eb20dc1b3925aa4bb20dc0358d6124ba1832937c8330ed2127c39f84ad24de49ce08085b0a4df20cc93752718cf619dc1179216a4df08b4544526d906e481a935c60b0c2600e47a480b71cfa1cb2934c1b31e55477607380df222201bc8ee8086a4cf000c596926595f23f0c586526387820e92930c5b10166351a92fc60b24ae184a92ecfd706b147262b291c8a4b70d4c1a8804104523ea292bc19b23a91cb641f872d06b147268e4867524ad49660dc8f2a9ffb3ff41a85257a39248e40e584ad093e1d9490592558d0e1a2c2d887ef1f5224c46a352539fae16c26d9cdb31e8949465ab8af10b762cf28f4c83704a5340e5b28b791a0647a2927c4ad09561b12926d1d701be0102904c60d0d8e063c904524b9fae094a924c1ef1639491e3218d42a48b0bbc4125243802e0542920c6391a8536063058d8123ed3ece3e08fb2a47f0dfc19e522396c21b5491152258342489291ec68923894876184921ca47706747d452398d12472291bcb2d1c6a2c6a906c33b06860c3407550958c7e01ba293d095241a21ba0e5d1c90a4e1c3c38281cb242b068490a83ff246b1a1c00c52338bfa19d4331922d24630c2c1868d46a12b38d484a522f8f7a1cfa916c17902f60d0268bc3691a2d48ae24f91c4a39f0c1c8e7522996422d040138b0e985f219445c8c2ea44f0dac68b5221860e481a293d2270342149c910858f0abe127c34385b107fe3ea28b0c2d722c1489e293849f2442163c8e2521fa3c2487a912c08f03323a5430a522396c22dd45c58b6ea3eb0bd48fa52218a4e350c91081a107fe1a1c00d52218a4e127c6a184ad0ad616b290fc9df189e21bc6c9521da0c60d02900c565240147de2af91f70c1d47b65b08b7716ea47b45b4521b88f601ba90ccdfb17e5483e434890923fe182a6fac8690ada37d28f3cb2d16ea2dbc5378b1a9c270c34709461f8c3e21ca304cb31241e2de2293c6090eb6479c29392152391485e3f98aaca3bf2cb45bb91df160d48561ff85650d0e480400b8d730ef1484e21186c4a4232cbc5bc8b0900aa2c72907cb7314de2c7a906c787165548163c38b72a3ff3a54228808a8c13182429391ff23ce4812802d005161948161ff855f240a4802905c35b06ce000c8ec52098abe18348ea8598a40f0d9c53c52058b6e0ffc34385c50b8e005c8ab90911dd6339c3bc520391aa3022900c6870036005c6a351ffa3ce157c1ff84ad23fb16bc72c8fa90202124c02251e7811e479a8fbd1d5238547664228b2ca013082c1564a8d9422281480489ca8c130fdc29383ff0c122a32696c3071a592a366b091d923ee2a348fc86870c1547de6b091f6a3f71a3430591f98ad615b404551f78aca184a304c49f23ee12b441a86090b592a3600d8017151a12028fbc3ff1ac2149c30681a1106a1a1c00d8017095a351a85fcb3d16c22dd485f8b56a3eb233c41251f39732223a8f8cb651b2a2dca8eac0b523a9364e5b18d9316e147be7a08870a3db24d45b751eb967e37445ac51e99e8e2de28eec1f90559149e29391dd23cf06840cc91e6a3c33d048f08b62a3cf3a5430651e584ee07828f1c40f082200628f0c78516e1477e02a8b1aa3bb0ffc00c51db91b2209250dca1b168147660d081990c1b183441a8610a1db105487645278a4e12b424f86871cb1474e8e9800316622c9c59489351655475e18891cf01ce07e403751d582d605428e9c003165d470e256859899370bf464d41d98e7e076441f4527a386149429384ad2389474646286c4a39704ac096817101dd47162b285aca387470c20191c50d0e472a8e7d111239b0d9c19d51cb8e8a197424f84ab0a6147262b291c7895a127c2d651c58eae470a8d3d1a7166d470e1fb808f1ac20074010848100d605448e186870c21470e41a86870c1947061be8e68a37f236436251bd90862da28ddc33b06820dac07551b996e6399c5b351b79cce2d727c7c6d51f1d46d65bc8e6716d546ce4348dc8a3632c145b78fc3163146be17882aca35b28d450187c10ff946ae376883ea3530f4c44751a78c522d428d2c33b06820e0407551a396e22de45c98b62a3432cdc5a08b931675467e1ad8354a33b18e47bcc8d91ef1019603289caa33706740cb83b8a33301ac03683eca12723648494baf8eae333a50dc5b90cea2d6a484c56d175d062e46889091435045e0d386a90316045a3eac2150faa1c828adc8d903720df48ad843b05de34bc340867d22b9456e1be85cd0372236488883df0a92335c366805d0d0219f48ae82ef0872456c412515d8032457266bc8d919ad465e27c84ff0d9d3a9636d8ea4a32b0bac8c9c3ff08714646219843706e206ea80cc3e90f5a222a74dc55f1d3640628c7c46d097213c422f511d80de444488e518d89fe4442697c54b1a5d45c62a586ca914b17544525147860a282a893c83b067d43a62ae90a58b8e41fa812c0e520493e7637287470e713dae09b8f9c98c31a4c6304da99cc2301434986911f5135ee39f91391831318634880a2914f1b9487448a58dca1d14856429d83360c3c1dc8f19053a09e239ac8af22da0d648a68eb68313062434986910e6a229445088a31b5220ec55648a38d261a44451822f114e20ec1888f030e7d229e117835922d216ac56a48a38626005c11790aa8e6b062434886930e6a040418980170826)))) (q (q (ReplayFast.packedGroup 6 0x28fc0ef8687237542fe434900b0c260eac7ea814700720c541e7806f08f2199400e883f03b64924343801905de0b643de88971462313c85f884506b6496a924c67719ae109c92d451b8236477418a856510d2072c28d84f2a48b076c93a420f823621a42b281cb023e083c39691dd2472491480580392352199418a886908c2468c92491ef077648d61d88277246949265128a1f1ce6306c7da8f46a48b0c54434860b0c1e35840a384ad003a20fc2cc81db24ea03a2527c7e711864912506ca4f14191cb608d856523ba072c39644f390d2182c30784f3028e01ba396c869062a11ec924900b0e5a184a924c869062a1cb430751dd82361594907900b1bea28340e58a4f908a01040218a4e95ab05341dc420f8e961d142b2811b10d2072c1078e9b029e2b548ee91e4a35b46b44dd52478a5614bc39f51dd8dda0c544348e9b028e11e4037827507620a9c11691dca3cb1184907866523c9083e3a28565023621a408f84610902358403687531bea00e4305820f0cca1a248f28687062a1bb48dd922d845600628f2c9cb00462e4c50251dd84ea07827cac31514f938ae7d98e2a9c8f1e1c7238ce89ddf49245844a7d8112022c0439216938f3e5459d485393ea1df2396c14700de146e1e790dc823f046c43481cb0612047c28d84ff0b2643448318eef2439146e256851b0e9e047c2af8599023621a40e580e70e5a0c2423c906300de0ec441f82750ddd1cb61848aac8a3712b428d470f86120f348e0451b8a36047c2af859901be039c83f811b10d2072c23c830920c601bc1d88275141a283c73889da8a37072c08d811f10d241d428d855f0b32037c073830910d211e4831806f076209d4020872c8a37157c2cc851b01be039c83f830910d211e43b2906300de0ec413a8a0d13b6398c4e3451b8a36037c073855f061221a423c906300de0ec413a928b0cf2483a28dc55f061221a4556411f82360c2443481cb0a3613fc2568d4320c61c3c24f8de506820cec916814f0c0203ac08f85b28a3729f4240806d00d6046c43481cb10a637d418483cd0762146c04482788a370c2443483cd076237d40e8851a8c0f181c1dc51bba3ca006228dc309079a314428d4a7d8236072c4298df50e1e0c24434847b20c637940a391ba90a70c2443484f31ac2418c38783b11bca48740a787ed04ea47fa08dc11b241229f4430924710a529f608d874f02361d8453e4c2f906e30ba53ed285241249fc08d876723a649dc23c811b0ece482493f837f222229f48ee859321a20d0c0fc928b8112022c0438064a3bb49dc23c911102360dfc25692850abe072c2cc907f01ce3c14037883706760a6c150843123ba06ea944c935164d4a1e1178350a50b046c0099276a5070cdc8345277a41249fc08d87610ece1d3c93b91d3023612b46585277823648243a787670902072c0368cf386fe0c1c6798ce324ed385e70b8e26a5031f1c3934f058abe497c7828e9aa4ff046c93ec4ad24670dcc74352098eb6046a7cacb710c522d526a7d20916d530be41e8613007239f245ec865117a3e5208dc11b0e1e353c919875f0eae30bc93f927d23bd49fe31e864324fa48a40018dd1164949f627f91ce985f046c617923382361d5c91c8d4f09fe046c919870f0ebe473c8ef5233a472353c08d84ad0e1e127c23e875f2466471433a927b80064992919c565095a13fc91991c6a4f30dc47af8bc49a9f046c3ab8d4ea4ef0c1c7de8082a4eb0d4408f8358a4e3028c7d48356a4ab159433a91c69a9f353c08d81cb0aca1c3c256849f0ebe11ec8e3925506b6473c42291dea4df2cac0138b18a4db02dc0204c378aca30da12cc06304b210da174c2e9055949ae02080430d79382e1838e0aa4bb0a8c1f6525390ca183c309868d1d29493e0c3813e851f200c14787fa921b05b44864d4f8aca353a52fc17714bd49067c98ac29a9f21940e58ad58d12353a556c705107d046e2b2811a95132ab456a8a88866f02cc020411b8236491c43083370236491c43084811ac2127c03584ad24a6184a904c62916a5019600b8dfd13a20064032915ca3170c4c8c551e98f2e422a08dc565023547265c4908a9b031fac112873e9a9f22c46e3860a823747240e58461023648e46a78617095a340c24f87531f1e3ecc90f8a31112e19948e24d4f9b02353c19bc4ad066d44160ff833a9a9f36042568599106e47a46a780b322093d668458b129b0312046b0806b0ea63604305861301723d226c0c4ad090201ac24f8d611b020dbc92a4d818c1a3f5c8f4411ba392072c23084ad093e48e492e811b066e185c9208d81000648445938b2b0daa2e2a6c0c769128e321e2d881011a8d251e18591aa866f360474d92570b31046e92e84ab093e12b43b48833106e0cdc08d9241128e321c39f8dc70cea4822643c76924e212ac256924f0d8e06dc2178c8682370cdc41b883324ba127c2568769238e16c434586870bfe3ea42cc80b324c22b547ac820f00d20a9c074811f0236018a6e3c5291d290cde41b883324ba127c2568769238e17fc2cc80df1b8e1cbc297835906a21fcc02083371eb1371e4198dc7151149763b48d4309023584035926b090201b4419883724de497410787690e5e127c25691c70b621a2c34392171eb242ac020525d8ed249bc39784811a86127c256925d0a5e1fcc04685b124ea) (q (ReplayFast.packedGroup 6 0xd9c1f1833b0e1a08145d3888e85bf1d7c268870705be234493d51a993f228d2383c75f0e0e13443ab8b7716162de45988b7316da481483987bf060e0d9c8d48c4f19d2389c1dd861723ba0cf28d4c7bf13d646a465d51dd8db627d43bd877d09820e5492f854f1ef546a64ff8e3f04722112839d073163d1c1e3af87572352134459680270e0e2c6a8e3c5dd16fd46a63af8707235146ce07a80408e0f0d9c3834b7f8abe2dfa286c50d0a2e28046fc8adc894b16d425285ae976b25bc627908b176a2f8a8d4c4d10eae1d7c8d1d265004e000c57b8067234343744225167a1262bd2893c5651ced24262af80e7121143be1e082fd074143761af836315c11c1e18385651cee1b9c37487072506449a385c70b007142fe87590948e073ecc44c44d189a21c0c8d9429f879e0a7c1d85095861e459a70ac68d211921463f288248e571f9445745fd87b62e9a268c72b0ebe134401c87190bfa28fc18791a9174e0a9c840472b89a246a45d383db07ee20ec428872a9437102c8774a05829a00622d1c3170b4517f683a8205174d134670a8b7720e62c7c18484d123661b9c3748707140a2114421835b1436037c19f44d19c2a2ddc8398b1f09a220e437386e90e0e28142fe884500da0d6c83244d19c2a2ddc8398b1f00721c6410281fd09a141ce422835f0ebe2c2a67eccfd11313f9e6fc81ca89a315942fe84d110852426868859c8bfb0c240a785fd121113462db8fe70c1e182c0a3806f09a213c4022803f096d3f9e2db83090bfa18140b4848908bd3ec62b5860f0c16051c268806e9ecf387c5b84f498c2e391e260860a9c2b1d5c7d983f723661b4441d86e90e56053c1dc8ded0766099c13c83bb059a3ff45b78e4716e9340e0a789091bda0ecc30a90d11a0605ec27a86628e571ba4373883b089e1caa706c267076137d61fb8e1497232e44045442d8d8a10b436346c98d9612c43644de586fa44723bcc0170ef1340e31d909499ef17348494b99a0e6081a565c3f919ed2ab631c85948e0b45643824a0d9bda4342489c1e505fe084c48948bd89a6006a428c14f076521360368fe68e0b113c2da45fd8c2a13d48318de5076e0b3c13c444f8dce1ba402041cb95ba2da2031c56b0036053430a4039807213fc0e5844f090215ac03191c6889f113c2389208895b3ac49384451918a2f12227c70523650ea636184368397018c01c858f245505a602280410b65046e17a90eb055903a687583b480c7018c12c811b0396018c45e80e9007217fc27f81690cc601a40ba817b1be905a608d803921a2072c30085ff02d211bc93f411b80c6046c12cc8cb1a71046e08d80e900c600e4332861708c21d3c6818f8f1f6a487c518411b8eb6018a074c76100c71a2401c806301d2096431e811b08c211c433291a1075221445bb43a98cca210c6e88a1b16a22e4c5aa4259942a018e08d80e90072199430b84610cea018c34484712342478491191a31a0621bc50f8c1b1ba23ec2031c03909fe046c33a866302f605d407486010bfe072c344868b1c1a018a0b4c30f1bd9046e23780e98072072c08d84ff0bfe17f40748481155a0c5c18a8a0c81d3180425685ff0bfa43440748ded062e351a074c31504ea0ee201cc0e9003e15ac2288455007205a48e3403990c2223c3098039107e0ea45cc4169959603a412c856b003e072c426844f10ca494c3478f49173201a40b48df58ece22fc21b8cf39f3622aa227c84d159603a412c844f0ad6008400f81cb08de19d423884ad0ece1d3c2d880fb23a60c1c1b98cf300d203ac53c4db38a5e1fca6c9c309107d35fe1d882c5086533de1778436977720dc1a94acb8ec20966074856b04b2471a546c2f71519096607484510ad6007c426825910c2184c01c91f284b3213407481cb04b220dc4328acb08e219d4343868b00362eec3a9920b250d2eee41b89110ed12b2e12c884d01d219d443284710eca499c236844f0042072c888868b00c620dc6b2920702e23d7a507c8371221096634480e908a215ac309884d0072072c2388a0f003e3d240b480691732115422782590ed2495446d84371f36448c39f42599596236c12c4acb8cee006c1758a8d86de10c2507c1cb01d22134228856b0c26007c7a4816900722e64031ca0f00c61d949054a0f91b219dc21b82ef0035272e58781ef15f521465b08b6f0f0a2d845b78acb1e850ba61e7827305d1213607484552365146e11182d8841f07bc583411f8a4214bc41240e98aca046c434811f039603a410789090c16483c5dd851b1ac212b42cc8e49248a35fa28dc7051c91083e074820f0aca046c43481cb201637d430983a90a362224426884f107e33dc6a3451b841e49f428d472d91762b4228dc20f01d20eec3a7866508c2146c3ad8f8f0e5a3ecc44b8a33146239cc62791ef1b25146e3b0820e81d3083c2b2811b10d2047c0e5888f01d2483c279831521b903a64348461201637d43098039028e146c45e868d01d20c547b3801881d32844507876100462a344e586d5171618a450988bf089a03a4757859910a210d2546c0890e861fc445f8db48a3721a480580390ec2146c18a92348a37402c6fa8a8d0e0a3a22107c20f023621a48d4420f841e1d9428d472d96ca36cc5bc451ba4721cb408f811b10d2159428d900b0072083c8ee8315039612b485f83b11df2) (ReplayFast.packedGroup 6 0x44669038b372232210c2de8aeaa2e708dc16f91ed22e6210c9038b390b7a019c5765173a40e08dc8e482df23da3f5442185bd00ce2bca10ec21d22e547268e49207a4aa29128e4c2371faa24d416f91ed108616f40338aeea38b2ce46e88b5289431b1425091c4a2cf3f5c2448dbca2b705c40b9833c9fab2cec49a8b3e846f1d9411b470f8156034a11bc23722b62ddc3878b310cea2d6c0018fd50abe47227ead20716b51c3e11b8b7722ce2d6c9048fd516b61c3c8f95209846e481e5bb919d9ba22d028b3c67522b71d9411b919d16b6459c2af915b16622ddc00191c9a39242948f9ce7115e9472611b800316ee43444218b5b16ee16fc57a902501ca0df48618038a33b46748b345198426239c65e85190909451e7fc914711b9468e1b08af4a2b7456c11b87651fa9456e11b8b7722b61c3c57a919d1ce22d6a8adc23716ee2d0442185bd15ea456c8d15167846e2d045bb91a30a96210c2db85bd22cd40be0d0902e859f0b3c1d94dcf85fa282a308c60b1b9e1842878c27307611aee35d81b921e1470e5e489dca2271eb41f288909a93006c6a4500393be25bc80189b4a0a3007407542378eca08da7d5c55f0b29378e1f78de29e930dbc725cda50fde49aa6f1cc2d06de348a6d2c3111f5523b64768de285e70bcc1bd83df11b210ca62dcaa9171227a250ac62d0f4221ba494c5890b02033c6d248ed8f4624a2271c08b09a9127e1c381b908750a460bc8342846f285411b82df16c22da42f48b75052219942718c5b093e23b262dc39d0c2e35bc6278e4a85232da43e88ad314d20a4444b8dfb0395138e16f8b6116ea1e345838b691e922cb42718b1b239223ba271c66516d21f441b3830709c627ac5188daf18b62fca7a4c66516d22c1c3e886d3071e21a48288f4906ce138a828cb6915a62a7c4f58a3103961f545f9851720a1340e18b8d02848309043d19112a37f1e841ca91139712369a83ed0d10abe242407391c2a09b28845864fb78a161c7a700ce55111d378e49c8fa48a7726ac29d4c658cca319268cd04d15d11f761b38307091a12248ab87ef24b5085610a87dd1c31334627786f8978700f401d8724955b0f246f14a458abe1754556498d88c2380401c457b853641f21cac4670f421be211bc39505be08dc5818b5d131a2f0c2bd8a44978728c4422889b06b60d8c1f78aed060e3ef22bdc9df189e3d146b78461108621142bd83631672471c5764a45942a2daa4c6c665108621142db836314462bb234cc5c90a9646fa2bac5131fa108de1ca82df0bd21f448898237148a2abc2ba8897146637e456e8291142a2c22148c897146227d46278a331ce604ec6858f451b3e2f34275829102ca14447db8fd08aeb285433287d11612210c42285b706b6138c4f58add09064712271cd71107a20dc3834237908a28541ad8f8f046e138c56b83071ae215d211bc3630fa2225c7338a33046e39cc68586fd15e611848e391f289c71f447c785e90d3227ac5188add17e634644ee8bad1792138a34cc35b0cca0d8c2f489df189e334442185b71a3227bc51a8bf307de1a642318af28d333d141208d6f1b3e13ac34c857b02ca0092271c51707ea0aec5e184e3088e121426589a513390fd628b803d031a01fc487898d133e0fd49028485127e111c1cc87809a3319941b18daf046e342c68c91f29ae3277c6278d70a40b145c8eec4490909444e16f8b01072a444c422836315d60c1c8e091c72222140401c5113966e21141b1911915d534be46c81b91a5d42061e98890a0e7233444850058a9638362e486c4872b28541ca4d4f9bb21e021cac39516123f0c58e439585be0e546a7856f0bd21f447068e4b13be313c4fa8f451a1633446b78d9f179a13ac148816508d2264c4cc89a300b601d47e84e4b8fa227ac5188add112e120c33288ec9c1b2c047e18b14872b0e546a7cb031f862c5a1cace0d106e21a41ca857593d628c46d7884517e608441ad8e4a872b1f447c789df189e27d46a7878d1e8a342c6b78d9f0efa272c80283950aea3dea706cf8f1c193d263c689df189e27d47a28d0b1ade367c4e583bb0efa15d413389b505f60c841ca9081161938363e885651c1a27ac5188add1086225c24185b71dbd38363e889df189e27d47a480031a9e342c6cf878d200a0eec3be830f07ee38327a4c5650fa219d43838d4f962a444c59b49db83de342a476c5c323891c1e4fa8c4f1ade3d245e642df85be276c5bb9073106e20cc38583670e0e353c5a088ed234737445ad49db85be2184434883710661c2c4ed8b69165a1d5c3af802716360d9c3838c671a9e2dd45b78787167a369c4768b5698cf1f4441b8a25143e37e460d8c67197523b61b385c9222e19d447691c5025e3b9e08084890089276e3af870b05be20cc41b88690eae468c1b3870713b6353e868839c93b70b7c43088690eae468c1b3884523ba47cc4ed86651f6a28c46278ee71c4e2ce433a8d4ea3e70d9c58491eb06c6445c5794ee78eae0b7c43491a3106e0d9c4ed86651cce084490a835093b7210c2db8845106e20d48f985b7106e20d457d91c51dce3f7c2de89daa3e70d8c8e28ee71fbe276e2448101025e276a8eecb0516760d8c6e88aef20af019c5aa470da2ae0d4a383c06d20ad134606f8fd285bf1d7c16f87070e1a1d5c26891de85bf1c1c16f870d860e))) (q (q (ReplayFast.packedGroup 6 0x219420a84131c2a1de20e5c0b91186072a4e8c8c303092426187890892370d7c5404909881a447c86341cb8d12072a300c6011419072e43285650396129470a880d0fce48ea257d243003636f2250c4151bf90fd6344819d09490b7e0db86ca852f0e1c21c423780d224220e5c8650d1222a205cc23703960b7c5bb89d110c212845ad83f51682190c05c8b1f123612bc2af85dd052e16542808f050f6e0c3c1fb829e9237072c05c8b1f13a212845ad83f51682190c5bb80391f561774257d1a3108902e64e881cb05be08dc3b484a116b60fd45a0864316ee21841f18d6101710fd66e88b7684b727bc50187cb1c320acc3fe4257818e292a0e5c9d105be08dc3b481cb16c2095c12d8d3f1085096e16f81cb16ba15942e8825b146637e47f18adc84b732d463e4257a1d22bac12b91c91629095e1f18dc08397274443082df046e1da4119825704b6246c5b48b6f16362bc43c283f5094212bc5ab878516d21f1c54f8a690466185c3218ba7167a0a0406685bb18aa19b452385530aaa2fbc5198e731bf22f7c0e581e91f0212125f7c88711320fbc1b786b0945b3f444d3896889432744468863d0b9212821fac23712362dbc3c2825b15e2095c58d8b6913a2218416f8769046600e45f78b5707ea12be51684af167928b65ab878515a62a7c5348a2d1cce31f48d68a33056639cc4de8aa90db20b8c8378966945b2d5c3c287c715a62a7c53486650aca182c2608c9513ee27e44fa8e73137a37e451a89ff17be2aa465c88990ff607a415f906f14590fd65b48a9f14d208cc30b86430c8e2e9c59e8c2d05020bc406685bb07ea31563c28e6718fa46b451982b305c639cc4de89650db23fe46ba43f58f0a2da43e386d315a619b45238c550df627745d68c1b17c22f2444c81cb19720afc1fa4c558aa62da43e38a9f14d2078c0f482ad20da099c4ce8bcf090a3f9c4fb4a478f0a2da43e386d315a62a7c53488df0b0611944dc8c1b17c2282c44c81cb19720bfc1808a4697df1e145b487c70da62a7c534863d148a2cf44688891185a0f4c2a28505165a130417e8c9513ee27e44fa8e73128240cc51a89ff17be1554528889711321fec0f488e1145912be2af87c710c2170c1ce8599095e3f645f78c551ab948363698bdf14961be248dc9d104ae096c48d8861246237ec2af88430b6e16649068faaa4733f642cc523193a2095c12d891b108616dc46884a18cea1282906cfd91d3547fe59a8ddd15c937ee4218d199a3237ec57250db98ca210a82ece7515c1246e321863d123641748e48ae4a0bb37bc6fdcdd115d134662df85bd1669246e48d8b1298cb2c4c2df8ae08c6f2c341b08ae284b70b7c11b876900960e1c31b8b6916de417412d46b1974e220c178843284b71e147da8e67235a28cc10882db1ce61ac412d498d9bf6330231bc2df046e1da44e886370ba243a45a9838710c215944c68dd1167216641ce82491e0926363218dd1167118de16f82370ed2274486d91ff0da643a41c3804b020a174468c920d1ba231941ce8479131a1edc4ee82f105522f8431b825aa3ff08dc16f876913a2436c01c90e9009604142e88d19241a0e748ff520d8c8647fe6e88c658f8e1e145f78c6518f934663e3878517de31f43328d18a3cb053c04550db8ba208dc16f876913a21b4c874886123fe2cec2af864321b616642ca80e308f211bc782898d23ca277418a8c1b17e600e403783ef053d47fe6e88b54a1d30e1c025863d11a206e42f18d110d9219dc33d91951f5130be6fc8dae97df28cc51a8e731bf2280c5f742978abe0a5a5f7c7fb0a661b4c3e3898d17dd095e12b823713a2218416f876907c648e44478ec31c161e0c5b486d303c607fc37d806f13ba13dc60d8fb50cca1594305425793a2218416f82370ed20f8c6b0920d0173223c761837b0172245419d8343061a30bc18580eb23fe0e7205cc2571ae602e26b0c3e31b82218491c888f1d86012c1bd85650ba243a405c8c51067630bc9188f351ac2115c25b40b98aca07fc0fa806f09fa140427b84b70c26122405c8d46a473191c5d3923583fe473a906c37b07c6190c5d3864903fe48326e0c8d11b81391e7238c94a43f07fc70552098a9a12da88cc565060e3f7c04e8fbd0d0e1a2c3ae49d185be08dc8f689d122322d6c9048b1f243e48ae6ee8af4a43f274416f823723da44645ad87691ba22d042af85dd1fbe03ec343868b15924572221cc4f10e20c84221520996b647b46e88b410abe45cc8f95207a186434288cc9d1046e0b7c8f6884522322c7c1b0806715e9446611b82df23da2744421911915ea16f49038b40a23308dc16f91ed108a0d6c88b49d1a2320b7c4e8823723da1da42b288430b6e48ac69f49d1846e446416f91ed0ed2482491a89d1243d401e5ac85bf15e5274616f82370ed247b488c9209246a17444e88a2301f61a1c3458ac91bf9274649a8b531086401c07d86870d162b244e8523596aa2c6491a8ddd15dd48d62b285d12457012c51180fb1be2065434385b11592005c2448019008948262b29209245645cc90f522ba412471449a91eaa4132d5490485651ba22cec8b9c30722e5487e90f8b531ce22bb290fc935242b2d647388af2a4172d54904ce7115dd463649a8b54a2e74094852918d2381446611b82df23da45cc88c8b1500ce2bac8e4c3611089) (ReplayFast.packedGroup 6 0xc3c1a84fd5882222b26edc62b03521aa26e5c30f1b95043e6ed810e8bfb21a444485fd11150e362f3838c9d33084428a4e3b861e0d4c71d83589c2b3f545a04d398ec2311a506c8c310ca283470a8e991a7247da506c865118628328bbc37522ed3b4e01383891da548263b990ee9a3f152c68f520191963fda8fec38b0bce216a8fdc405117647de3f388aaa3eb13f42a6512f85e208046ea4a0d941a22b2666c547199943d6067862b0b051e6e3cd81f117bd110e015844292031f644804edd82063b7212cc63d04b1055600e8154894b00742524f95862e3e5286fc68b2401221e2098886853b068414e46b58d6a3cba857c757215d43061f090c09f6321a47d850b790d22fba855c7eb225d406643290b681fb0c4c07e4f93862642aa535c3d714d5353646690191a6a43d20c5c8d10316353461641679f26059a81acaa52069096646582589fcf00fc7f34155a1be0552060c8930181129618984a48d771afc35d41cb86ce072a7cac83b1f2935fe1fc8d7e885f10bc93c48a38aba47f2032c01b00c9221e3f588a283b31bb40ec429d811a0a7235ac8870d69430603490c09b630c246d84055863201523e5c6df0f95242643389088c0317fc3004b91a3f22e4208dc06d0235018e43480629e0b164c78251bb862a46ea8b1c48d22c51f5636d87d4a22f0dac88b50b78d1242da093c2fd024d44661b59118a2e715748b9470b8d0a1c2a83ec06920f938564328e1492271b7c489470590721c128eac7ad23e9465617e926283471a140d14dc58dda37128c0c55d2301420e3729082a21b0dbc8ca50c58cfe4432854c5032189315e37490a894d70c1c62b4423884629aa889c8cf222531564618c5483f71ba40fd4fab8c863eaa507c3ff141d15d626f85748b4721a42d14d2d86ce34b2896c30b225941d643190749fa3137c7e84c5d8dca317202ec2ab00b93a7617e86291d3a38d26eac3871ba91f2e3e582170e41471627b87b6a34728cc4de8bb69dcf173c2d78ee70b592fde5fb88cb016e30428c6c32d1b9e25b25fbc3731e622fda8b3c26f1b15449e1018e0aa0bf07f482f4fff94622262504c8f51411217646b85e5071621725fbcbf711ae02dc723c3731ffd2fde7238bf69abb25b45f84bf797ee43a46ae511f96b22d445a9918d16b543a61bf838923a53f567ea8b369abb02dc60f4bf786e602dc5fb40eb816a05ac0754bb785f620bc5db833c974f140c27d88288d63007c2b68a670c291296080906884b32e9c324864706ee096461682f10d6210ec20081ba816f02dc2528d5c8497232412544a590c21292865cb970b0112962b284a50b9e1b242d684570a4a135403586471fae31026aec0b70eb6357285dc003161935766ae88651c4202da6aec0b70ece357285cca1f10ed357605b87011ab942d69378b729d972dc43e38b789abb3b2c6ae91d29e7b1ba479e5077810e022c04484aea0df0dfc7434fe7808a022c9044fe38abe18e42eb85949f032fa44a9821107de486428a412f861604ba7a5c33714f13b2e2b280b70b9e16b42528ebf82061f7273ed0bb10dd2cae5958b309c8f2194710c8bf17892cae9448b2a9abb1d8405b4a2d8bca374a1fac1cf0085072e183915724b5061615082a7086d02de0e5818516de38845ba878707ea2da405c88651aba37f42b284a5016e432c36484c11b8227e4513912723cd1b2630590b50c29139617e8ea487eb06145968b69039602e443285e90ed208cc6ae8ee31c422dd4516855f167a139430b862916ae231436488ad036e0fd2272cb7516de389c76584e49c4334c405c4a2d96ea2d845b787850f7e2cb411988650bd21c1c4ff87fd05b6139430b860f0c1613045e689f713f239cc5138c8323ce33a40f1837b07760d0c8ea8407031e10c2272cb6f0f7e2d843c287fd0ff62dd49118e2709ca28945138e7313f2320c6e08bcf051628b212bc0cf04ad34e620284070ef107ee3d881fb0e3133461018d168c23190c52341858aca06121face210a5218420c2c1850172334445c83f4945b14241368a2d05c533460c280b919a222e475f4cd1830a02e44328cd1110622a2668c185017222e469c4151811e007c26981510c2913ae2758cd09ab32c543698b16830b02e40c28cb590ca1142511c52d0a52117c045470b918a3a7a0c2c185108616dc5118d18816f02dc6ac861509ea183a0c2cd5d0396391c3f8808d030a1c2c05c8865196a291a723cd5d017237f6432852d2171370636d8f4a87eb21941fa88ac894322b416b84a08b2f100c45741858b2e061405c43f585ae21942b283f5094a2f1c85c8fa88b2f02e446285969ac3040c7d445978b2e47ac0e587b300723e3c2cb8769017221946ae91c50f7a15948f08f571ac227dc512886f0c2e271c72391a69ac337e438f88431bf6120c2db90769abb02e44328d02996b1904322855f0b8637022cbc1cb0f6600e42af8cb5017221946b087f1011a37f46ae91d51ae6165a6fec55f0c8a190442185b71b83219425291672479358605c88651ac2101c4584d61996a02e44328d610abe21943228641095e10144584dbd85e210c26b0d1f7148d32d60e587690172100c047886506de22c46d2852923f218548fd816f1969340e20188b0996b39f49254c558fce10144574bef8ada340a525c4f50c2900461838010948f35748ea8fd2941b)) (q (ReplayFast.packedGroup 6 0x1b946f550b78e8a42da8d5c9f51f912f562348bd51fa1469e25a84b700961da281cc6d1107d3f4e3b49038973f157c2ca8b9f1fa545be1668eb49fd3157c3078fd91fa52f0692783a4959b21942af86430c1631040a38bc1224a10345668dc71fb23fa2709ce1320ed2f061d58bc1111d44de1878eb5158942f621a925d087142de37290e91d2a1c4c92484f6a0ff1bac3768086a01310148534f599eb22c927f3c0df1d913ec62af86e5022a1c4c252883f21523ec418b926a9cdf06bc7374f9596c21e345ba4f5b8abe285c01fcf5b08de00fc0228cf09eb7157c2ca86411fce153424584b49e071b2426a8f6f00d63f5a112c2250e793b26184921d07aa0a6c1db46018abe3eac2ca917b0c0242da13fc27f201122f643290fd1d9222c420a8ff3095e22f48d384e29d9343f443287e90e5e45bc2574eb986222ee2753ce73190538be00b801b007d2dfe3df8ecc870b177c2af907f01ca0e1490385df070a2dfc01c88589c4321943448e208d1f43a422b91548d1b44dc53c422b90d208ac346868f1d911a36115886900ca22fc1fe8ec91eb61a347534dc9870a137256ac40f214d048e37288390922173c93b85b110b2048c026422b80ca08ac37686eb107621a41fb8373250e498c0a78c068c0f46a43c0422b80ca304411545fd9aa200621fcce2f112d08ae1fc8607034201942fe808d011e1fcc18a822a8d6b0fdc35a460780ca1d3c1fc886900ca2ad490b910110962b5441e860695ab019443491ab00ca0fe456a8ab58a5614bc39b422b8e9e08aa2fec0650e9e17f403291f71b92023442591011569372603288690bfa0fe490b814d0342122c7ca8c07a4460ee256ad10122aa485c4258ab5980e3c0a525c2cb058e1ce2425c2cd05a21ce22fec06507f214bc55a45d38e9e01921fcc3f90b47019446b85d287f321a403283f90bfa212c41c86ed1496053c47b8a170c2a213404884cf0b45292e41c8eb8942f21a40a78a1711ed212e03283f90e92292c6a8884b011e49f2525c06507f21d2443491cb10961f8487487370c2a12548f2484b87f237240328749081644022d1c66304f205ec2d143f987f221a4425883900ca1bb4375808b029e185429285291e6a1b9447b8d430e9e1cf411390bc9097212c03283f9045a499a50dc275076d212e1fc886923f239221fcc86914360fe441c884b15aa053c50bca4b142d0fe66e4806507f60fe490b51cb8ad615b49355101a2aa1d745e38738943701943a7806514361b9437686eb15aa191c6a191ca94fb0b5c3f94a1b80ca372450d8a7c9d131dec8d4889894fb4404744856b14f944062b683172201372693d8dc8a4fb1f84558527b80ca30463a488d5182149ae02180450e75372635a8869216e212c6e452678e9e3af2425c06510721bac37686e51095469e29485251b892b5603288390dd61bb456a8751234d497e465805ea3570c548d54f57803600640204eb98dd61bb4020484b9d723d5c022803f109547de39d873705aa1fca56ac0650dda1bac41c886911ee182c90780451e6a42f216ec2dd16b508ae43487390456075c56a90d2a397153450b8045007e12e28d3c86911ee182c9078045007e3cd425c51558e7636fc39b5119811a1fca874c5290a4a1cda778c529022a18540a78ef1144501963808064a06f213c5794c0790d2301a7e4c6db0ef93e0e37386e901113bc637386e90115301e18b8c069c873bc444d420d855208325fbc171087513de252871309ee01ba427caed15de24d457544a58e2e0aa438940658aca0194344886517ee173c91e85af091a12247e488b311763d5c2528fa9081e3b6c85b8dbf00820c5408a8eb90b9e3e0c66a809f009a213c81b44a787fa22b2252cee317650966051915480cb09645fb868b0d0e15942e78e05207e3b9c03287b321d2310c42c8039094e12941ff804d12624a2c24484b71e6a153427d845f00d620cc7214ee78b9e397a536cb17163e2c745368b149c5703341984dcb85de0ffc92f4a5d9c5621ba3b1ca5d15262b1c5d14041808a01042da4455871223543b1885480c721a4047808d029a021c031827909ea03a212cc3f704b21ad418783731f7a01348fb82110fde31d443485651c92113c0ed92630462115422c82c7059a0ec41dc83bb1d5e10e446a911f1c2a173c77384b70cca14cc8da861f0c5228a44ec86a50b762bd47338aec8d6b232c35a425986e631d408183f70fde47dc1878fbd10d215946e58e7f1b4a028c93584d309261854305814704b2198c27d85030a62197446a82f70ec620a27c1c0fb06f2499c7de48c785da088c13141158dd20452167c2cf076d17f646385fd1f06192465250df90e621c43c691a69b970ddc73f90df06ee39fc6e54cf1897a12ec27c854c894f173c2b280fb06f233c488c84a70b61446688c80fb06f212948e552798b9e33527b7c6151ede183a6e5c6870d1616940518dcaa4ef12ec22a8de0a1bf1a1c345801921bd39fe18784091cfd486690c8adca4e3080438a4d1b81f6346a933c75d06a9498e020804306a9497e21c843324ab05cc0dd415d82ba21ca5cbcb971ae9494e9028c929e5b3cb42bd50b187de42c235ac6b500bd492e7d9889c9c2b385459c4c479176311a924c06b00d21ee2922c069040a2f4a91dc7a718e548c638c80390e293a9e0518fa91d4d488e6f68278a3ef) (ReplayFast.packedGroup 6 0x1c1c0a8440f891a0546031840f0d121de40a88edb020630642488a0d0fe103f6020868910ca03f46fe88b9115103f6031840f0d121de40a88edb0ce21fc4081914d18323b1407e8f4c808300fc0318b3d16ae1a24432840d224a22b43de860116ea01043f287e916de2da47e687870db628945138df913f21df41339137042232ea4e8d14d22bd23de3d4882280c723dc34480631bfa100c76d48f780c6159434491250a5a35cc2d648bd8dca1d0439b484d890a26744d28d8a8e0f103c4328c0109321fa460c916b069e35ea0ccc0f92091018e344840f0aca018c4328151115a3b6c3838689081e159403181511db621948b6914d198e27ec0c441518aca21940ce819909a23062031c0171ead01062b2840f0d12219450b80411db622b40a880630e0f230c3f840638d12103c2b28a1700823b6c01f88650e0e05347b7860f0042213403140418822478c00d804082a31594207868910ca3b6c33887f10e0e053430a8151020630da383cfa917a23062364c41522fa005c93146bd8dda29e2300c8b910ca129a1c0c20307020cea28dc2271f39103e01f840f0a360192207c08d01221a2401f8865081e2d5c59e85650c022dd42028a0d214e22b44588b6f16d236fc1688fcd0f0e289c4fc8dc1098244dc7c98ff28c031a2443284050c011ac659085b9164918e6372909c881f1a24048840f1086159443285b7247a16bc2448f02881f21942078689011a024476d88ad1b7e0b4489b461199d22d52302cbd3040201ba300c8b91159146e344886520111426219843921d64444155817307d908963a9822489e7296c21b403f8d12274401f44e38a82208a26ac22721a913460a88614895f09e4562445d845e349222bc2cd076108a6209822906220d62146c3750096231a0a5c2ed0a35043e02e90c881d31d7c87c403f8abe219401f86390cf2175430580e91d2a14fc8e840e9948a00fe01f80e90d12157c432810f08fa0a34432855f1a060c1c6e3883f0c161914257410f807e03a4344855f10ca08dc0a584571a060c1c41f84af073a043c77186411fe6117453344af90ca340c2af90090fd21bac3988f6f1e060d640cc924288af157c4328457016e08dc2af88651e7a12bc8688641040a129438d86e700ba384a257c55f10ca183c22c8a4688af42dc3a286e51e7a3914636926a829700fc07486890abe21943218c410c221164432855f0c861344308907f060e379a01fc03f08fa03a4344855f10ca052c146cd03021e3b8c6e38ff282970a34322803f08f211bc07486890abe21948048d030fd212bc7b78f03244a052c7629076851b00fc344855f10ca182c6e38d02807f1a24432803f051a190486880e9024a02dc25286e90abe1b9c41d8d0314ce1b2420183590eaa41620ecc20104b904963a286e5094900fe0748e210ade17a427986170c86478401f8b6f16c22c6c5ba8b2d23ce0f0451389f9024a2da43df8dc116fe142456a41259c4200fc5b08b1b16de13cc32180e923ce28947398393160e289c4fc86d523c21a242af88650e3a40246818a950f7a1fa43bd87790982105436486bc807f13cc07486890abe219401f80b7024a3cd430281510b8612d20a8c52508ae3dba092c03f10ca043c432855f01d21a2401f8ff31dc6340a01fc68910ca157c300861509e61904092803f0d62340a092c02109aa299c29281d8807f1a24432855f0c02185479a80e909e6190432284e302a2122c6b9859b1e7245ec01f8125117918064328689201218040a580170fd2340a300c4f30c0a1a24074855f10ca3fcc83f883f1c8a462a279c68910ca0a3222ccee3033222c21e5c3871a190a362af8fcf1fd103a634480e9051a11f411b83cb173d0f560fe900c8797190c51e9074851b03a418486891c42157c432903907aa2dbc5b0828d08c211645ba84f30c2e2e2a146ce2107aa2d845b7878516ae2b4c53488650abe03a4184903906320e3c344856f0bd223dc5ba8a0516d21efc38389ff0ffa1fec760853515aa185c317860b0982481c14683ca87ab2194074868907aa11bc23c84f321a2163c2c98ec9243a053c0fc816889e711e483183090abe2194907860109e511662af8643214a2b321eac0e910ca0e74868864107aa11640a78fe687ab0c241ea860184ea355222cc86501d20c241ce90d107aa2fbc3008e210d1239848e38d491722022c22c91250a46487c7e94d499a9239c47754bef881e43c247bd1c7159903a6344886501d211f447b8643173f2e7c23e855f10ca340c187840d107e3bc43f88bef1f052e7e23e88650e8a3ec256ac6d51c4e2e2c51389f917aa2f3247bc55f0c1e23dc0a38b9e940b38845ba8b6f0abe219456a91250f7a1fa43bc814d0c1e185430b84c11c4e2f2c5e6460190ca10440a68dec81d347e432187b321a21a242af886501d211bc2c780390c020c3c206883f115a1bbc0ed8275226d18062af886515aa44946e387e90c2a28147ad40e981d20c3c20685c30c0103a68fc86891c42157c43285dd0b3603a47178d030fe214b429191a69c5f1a24432840f1a060c3c16a927481d3177432090d10abe219489287e90a9a38bc208814d0c2a3dbc22b8f3901d243ac0d78125053210c2903c77b179647ba717cad517a2006471784b6a3f3157c43286890c1e051c30588f7173e371c89251e58f0e289c4fc8dc0a397)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x231c8ba84a3041a208a1fac021003a0fd439787149e4312245c14ef3803a370c7908ef29f6f412440247c98f923edc3fd50498ad2159c043503986de31d280cc619169d391e4648e46972b2e5488d495d8da611940168df90aa232e43e389411786225c0e48a31146a26cc4fa8a0319122a9405788e512ba1e148d68bcf1ace2f62808cec3111540363498016a01319a47164ff587660a7c0b7806e81bb03740434d9987a63662620cc4116d53fce3998cc320753fae89184389fb7456c0dd4c258c36309477b42df91b20b7a36ec6dd1fb53fa62038405002d3f9e2b18561010e20e47e7c47d01d13ec62458fab88de12d27d4c6eb092e3e4e2d6867d1bc316c46cd85ac951342cc89d46c781ce193c2cc41cb89223e4c2b38569010e3ea42db84911a323e4c2b48567107a20e40e585b31a2a1a0400b8a891b7e0b5c1ac41cb9f26159c2b48087045a072a240c7c115e9072e7c985a90b6e124468c88390ace15a40438de10e963eac3a9804d107a1cfc7d881cb06ce14fc1a884b70902350c90986c69f63023c88c4fab89223e4c41c85670ad2021c68c867f1bfa08b48b6873e9f531d146e14de19bc21cec110804c9f27346424885b70b6216b40cf867d0cfe3e4c00b9139060e3d84808874b14fa0d9c9434d199a3249427c9c5b7092249ca7c1c6e50e8a3d827b7c2a904113d8655a91549b6f2d945a8866916892fbe81d86211b6d1fce037865b05e2127a2b6c7391d7a1fca2b5c56d0ad6021a044d1572291021e043808881170dec7b1911117dd02260458089002d3d76280859c87f743ac1fd84369eb706e42f183ca9eb32cf43108b4a9eaf1f8c3f0801697b72f6c2da4d81892236046d449fba3c2149c4fd861b1eb13d364688c2d08693cf62478f529e232dd41fc8b76921b10d421c890d24b93c164628f5c9e071a443498491044a005a77dc29905f13bc61b58fbc9dd720d42ca859908f2039c0374edb918219fc45744d5803e45ea20ac5512085104e209841509aa005a764c991143d3a56326888c8587225c161889a98ef0e1c63b43dd8ebe333a1edc86307b628f432983dd1119341e27f8d069d1b105400b4d4786fe30aa509c5010b2928462ed8faa938b074477d47799ed233c22e2c7971ded054633f815084b30fa4445404587ee3a32011c7470045005e00b877904b2210a011c6e50e75006e17b87651da1005e2e7801680330dcc2018356802f48cc00d80170032351c2b289b7008a3ea42d986650a9e17145098e05004609648ae86950f82235c7fb8c6f10ae3bac8488389019a009c44b89c5146626f481d85831422185c02f4e218bb6480a2e2c5c51c4139762bf832e84b309641b980a284b3006c2db80170032351c41e82589c5f19342cc40a38ef216dc00c801b002e01147d485b11f52028c422883d233d38862ae8d469c27152c25b4e09906a062a5cfcb9f1066314a6fec5c9092216ca6f6c17b0cc10ed627c84ff0d950ebe1da8837075d371e5a0862916f1360e1838d829b3716ac0cf91549b232ad48aa819f0b61032e06585829af70c1c1bf8e0f187a08b43464d77809a12fa6aacc8d204203e48a84d49905e0d841964c5784be125c11387470dca3af428d8f9324d60c447628c571ac1344e2df85510c32211c6cd85828fa70f8c3d288cf111513b629684bc852b131c3e9877a82c3158423b859d00ba1c62068cabf007e2b6a054cc4f1842154481e886f0b020a540b084ed11fe23a402d8919133202a406883231b22344a054c00b015235da689cc2120e22a5446e44a790ce129a688cd691c113436034865e9a072de43348b4c996b3d845bc468d94f202cc3464c7390663c125fcc74917f10f5e1eb83ae98db19fc3624c4196f23b2c44b4c1984463b625ffc6171fe9286e18a8a1a97df44140374bd1840a01ba5e5c22717e92e7e3d28bae96473fac59e4aa998922d345ac8619167d0f6e431888b11120f6c69a4a9585fe1b8c4da47518ea22152539c6e51966097c2008bc6843b122c23884b882d301bc51e8c7281af174407d8387009604ac1e580d7035e29cc54a821d0b6612240b44a9594e603ec6894a7394e603ec0258387025603946888a951ed21d7c3b287530ece1a448f68e151ba2447a54ac04b070e03ec1e581af043a2e7c54a421d83ea087400c4a9580960e1c07d812b0087035c021809c94e7012c1c380fb0256035c0728b23152a29cc1e581af1552121c5cfcac900352aa6025838701f604ac06b80e516462a5453983e31a222aa491a806e955311b425d84b70eca14f479a91f509f62aa25c8c5030cb52dfe34885ac96470e1c0708ad5836a3c2a566cb6f0a2a2da205cc03f01712aa64478833106a117a363c545096e350c3634a9583ea0c2c1f191a494cf36f40374a478122023417582630eba10c2522c48b231d13ae4ef8d0b03d22aa462786d51ade367c2758321079226d44818fe50049285e3728e5c941b148c29786cc940b15445a749fb9646422c5884127965a049c58d486590c23c12402c6e5107d1c1e2f08bfe8d130a9415584368cf32f2c7e4467184ce3f22207c9ff100900fe01f867919690a5e3c987951205054678882d7115103f629c82e312d626c2031c1af052d01063f38f4e807f38840318b57007e2cf407e8b750082103c80c84c102a22da43008a0d16dd18068f28fcc82a3) (q (ReplayFast.packedGroup 6 0x20ae415882f20053ea637586ed066d3d2e41a88331de3170c8564edd906a20cc24885c91f25050607f81410179376e6e085eb10dd34a624186651cb1346e13983ae8b9b17347ef4cff9166217c45547c98da61f225edd04917b533e642080c088b3066c22c4c31861a3d2a14ac6db05291fbe1888d1a8d9316ec6ed4693a09249820f0c30b03c1038618380e08ac7159c7d443d786120f5a189c3071de1054e61880de81df15840a940df862203ba043c0df010d05160a280868283050404341498292021a080c101010d035606a808681b30364043414f829e021a05dc0bb010d054e2b18086816b02d404340ef8626021a052c0a5010d007e00f80ee81db007c0a9401d803a03b2300c01d02a5113e829812f060e15a4300867f0d261a443ae86c906a61fbc02685a50b56021c2278471097612dc22f87571e69180667c904b060e0d4c08185690fde113c73b885f002e43f4829812f010e00fc79884891dba11c42db85c908be130426b8b9d10862cf45b48b5716de18045ba46c9860e080c1118c270d920d4a67cd053025e0c1c2b4808f01221234382915921e234a4101823098472bf43108afa950b12342e885b28ad320f467f8a852092157407d812f020615a407d90490ace20f42018da524b6308c67c9099108533e68e48c23a3422b7a542c5a12092157407d812f19f216a408185670ad220f441a8af1167a2c6c5428b2d1846005468c4c23819a00fc5a58d3108062dd46d28c2306ba2c1a542c03f081a2a1486741f783ee1d7c12e4d098a7e123425a464f81c6193c6844c419a063102658ccb115dd457e0818d9683c307f40f042c988760b2421a4dc79b8e2d6a8aec6291ae945465a98ddd15d9452e82f80db06790c5e18a83169baf06e46eb51038b923452511cdd1167502ce881911107be0d44663842b058e448c46386832292369412688af076a20cc41a8ee31b7e288c059833ea2070d4421982c70676093489850c38a0610d42198175054a01ba804c85f12ae140c4454e8790760d540ed906885930b24898437d90be03944ab837d2206430c69e4dd381ca489a68ec61b201132c61c585e7125e3a1c6588b191ba60e3418380fb013a3ef4834841b1a393a1e1c58e8699631e74497838d0632179c6584ba382722e8a658c38b185603ec63a8cb123a544ee3a7885ca273454c200873b1ec20d3c75b51018342440274dc74f024712440918dc3209203ca740c9931332256448588dd00b62f643358beb8ab218723f6c55f21a216542cc8e9b08f21fb2432c83b1d022192079c0f31955284621d84330326296a2f6c5ed17d60192432c6eb0dda021a2f6d139142221942f651398c86497a208c411002d44de1db82cf04f13eee78c8d3d0f623eea88cc01701f216ca876c67f11513b2676485f6a19f0ee486783b0a06f40dc57a508d8d224232872d0ed0932371280cd01916813c6643190e49c732bb45a38b531c722c5a0cec1431e320ecc0ce85b2844308845fa4c6198c236ca871c4c721c53dde7bb85f4a20b194461650fb802e03dc2008d968d9343b436450f995fa154457d4e33811e02343fa40bd817a021a4cbc407086d07760b789970766077413c4b3196620bf458f4ba9975235d2502ca051681341e2128ba6934f341c44440f38b9e1d3c24880f30a5e37822bac867117e38ca289c51304e2257c4d3807f0ce615d2746ce8d115943c60438017114e11c45114dcb8372236421d4c79811a372a5cec75724752a46183835318f2204e0c88fda81070c1c20183511522231c457914b0fca36fc11881b3039e10e48e780831026192c3654a918cfe3152202c0410d050a661778405087106265ce8af706c22b7c1ad8a9105322be400188c308063ef441b80410312024a14ccaf707ee0d6c1b0829915bd43263c68b009feb11dc38c4cf78a0601747fa4a9195ee0d8456f835b15ee43247de87ef107a0c445488ba589122e925cecaf706c22b7c1ad8b9d11b223148648b0b004e2be414cc30f1f7903d6187843119ee01a414c83af076221a4758912101ea054a67bc30f22460d425cecadf03722bdc67b90c9087210d416d90c905460be47cd9123173a2c2c87d88aa973b0eec8648b05004e2be418783d3250e2c2458187c71739432620183f71616009c57c4cf795be06e486a8da101f633da6d0cda11a6933de56f81b92182432400b854321aa185c57b8b0921e210d41f7840307ee2c2c57c8e35143e306c44d866519ed43c65848adf0372430486480170a86435430b83bb00ba43c41f78403082e2c2c8ed87bd1c6143c60bd8adf037243c421c50c995be43540dc840101ee432421a843902f643c6151912107d943562f192589b430f946d050c9837210047a686510f56222441b8eb0a1830bbc8c94683978a1c2c34150b78372233c1be83e3186610ec86082f5194a34d483f509d8372178c36750738c9a41ca848c47b1ca941fe1f1902d91a22242808c74523ed2e464468b9111153cde1f590108d071a0c00b4bf7a05a17da40bc3e3194a1eb440b8bf71e6d41de37482069ca31b94728430d86160c3404340e181c20dac19e40db81b6021a463c683118d418e42f818aa0b32f4419d4ec7886a10ec16482f8918f1a1400b4317862e021a39ec52b033e005a176c2270e9a3b1c88d819d1bbe454437682270e9a1cf486b801705da) (ReplayFast.packedGroup 6 0x14d4316856f17aa3a04234462d96b62de436a878515b629c45538b411b8e031431688590e9e01945a78a050cd63e22316c5b70bce045c57a46098b9e351a1c1c3831885174e2e98b410026174c5a08c130c1212ee52b837f0712013425d460996e6174c5958b790f0e2d6c5a08adb14e22efc5b287b30b8a35bc5a786170c5e18b42af92791616176c2ca846100723d0c4ee89df179227fc5e68bcf145e38fc3fd890700b614d44af89a9099600345ec838f192e1822609c5d31682304c3ad88b69827174c5a085df16e62cac5bc8b5b16ca1ecc2e28d6f169e185c2af859500720e2c42c4b2b96562d02548c8cb06fe0f8c219843b0326108c0dd45d38e02174c6098b5b16e63f345bc45d38ade174c380875b16ca2dcc3c28b5b0ade363c5bc87670ade2d6c80c8a0516ca2dcc3c2874f16da307c58f836d119648045484c1f96162d945ad88ef13ca23cc6ba920115e922de1c588b6977f0dcc5df8c1ea45b20e482487370e72126491652519e063982927c6db208544de2a88f7a94570dfc51550778dd61bb40434bbf977e1d3c7d94f9b9a7a01741528a10977f3e6c5df87bd080633fa548c30715220d0c2008fda924f0d7454c45d78bae249a7cfc7bf16d92efe5df874f1f6626545b94bbf8eb61d3c83b8fb30ece1efc5b68b5d160600fc3418b47177e17145128e7313b63e7c2e7906ea0ef2dac3df8b709f372dcc3df874f16d93b2e7658b6a9e9f1f0464a4985907a165228fc0fb0e4a3f84564867d002d0be620183710372463c21a82a322460be47cd8351106e3d3a1a1c3e305920cea19fc867226d05860b08205130a166c19e84770619058619f8161068512ee23e875b0bb612fc25d851f20ed08ae434822b0abe20fa8e5c31723953e46183923e82c320ec0b0830c83f734f41f481fa86831ba47c841fb8cae34f451e820503f60d0441d8ff5061907ee69e82050cae28f42c9871903f63e427c1c8670771323664685d101f23e0c2d641458e2e1c6c41986e90dce1ed43d483d1028a44da658cb49196238f458c52439bfe0214349523d8c4a240a27cc06f21661b1427c8594a4770eec1e083b11651489e05d8dba9f5706cc21a843907be0be268acae7019a2cca57bcaf70b6e210c2e78b1a95ef2bdc4498a6d1f562c6c422800306b6437407d8c8d1a2a20f4903d2231f793eae4498cdb14d93d06375810088231f9420888ac97ff277c62786f910de11845ff44ed89da1fd2054c6210151066680691810332005a6a7cd4f192538ee2448faa9b7319f48c047258d0236e2160c72505821c7a6f8c19b1c751a764368f410d3a38147ca412b81b204aa6c3c36f0ba2012c3f7828d1be241240d78fdf1ed2005a34ec86d1b0e1a747a088451086374421085b70b7e489c3b2920700963f846f8828d1ed248d60ca8016a01b1a448064d8591b20bdc6c24d8790da361c91a4d858a9636126c3cf410a96361a786c6251e19361e7a082f711b2361a91ac421108921462a188509ad70dec17b8403080a283c1838d6b23ee0d440d991428e7f19f4730434f9b8a04041a786eb0e7d00ce41b803290a3230c428522f860e022c507883510660dbc61e8da50206040400b849308e6320288dc68b0d0e005a864c8211e4a1fd269cc0031651286646c8f5714323d5c00b82ef10411e361ba878c970b20e45c290488f1b03ec5ca911b092e037a34ec78d16a1138e3ca878d0ec510868f0835b1a721a7418390c91d623d5c2108c3d250e0d4400b822d23661bac79e4421a3c2432469c869d060e3ac47ab878322ae479c34e90c922ae478469c83071d623d5c3c184210e96138a912c09d242703ec11690491919432634e83071a720d6c8f087830626027409081cf2192106c19d50c9813a0c4c09081cf242e03ec18390c9082e0cea864c11f15091a769098d3923c24324912869ca44f1e3459b52139a7247845849213163a48961af91fd1f29484e69c835b23c20c1c8fe8f9524262364189841b1cd247aa909cd392426485a911c3ff0802005a386c3070e19485e8ab8312a427484c8f08d390f06485c04e8a850422199429791e72369485e07d8d38a427414c69ccd39240e43241b1920f9f2a38148f04d3996122bcc1b18f9506ba2c748f088d51a71481e3c68aeaa3f323648888435086606dc17a806ea3ef231c45751e78e96150440f51e591861f7c82a501fa03e065c300501fa4da065c0764d6b918a35aa66cc49b0b29265e0d989968fb733643ed901ea3c7377c1a851d18e8e02e28e3c5451e99469e0dc88d918ed2ca659491a58b9e336e3a78cda9897175c62551a1839e081a712ce2513cd2ca61b98f31165141de23e91f50a9a333c38d806d20ed467e6c18cd120be3e4637380869857176c9194b2b91963e42594c99516520dcc2e78c2b10b62caa8c9c9b90b0526562e79232916f177c42c482b83d220ac4ca46838bc248ca0a8c85f0d0622dc0a8518f83720dc421c468390be22dc341518b8cfe16b28bec22702a60d628bdc30d06812cae5958b2ea2eb100c1b78432a2d70bdc2a58765003620a43d287ad194a332416f81b722b314bc817843705ae005a87ecccb0f4a30b45de8891040234d22c6c58d03fa03ba878c68101f237f2867c6650b5648bc44b41ab830606aa84cc66f153929ce3a38a73170102a661080a92075412e18080c7065d))) (q (ReplayFast.packedGroup 6 0x107c2e5440791820c641ad835f03120bdc3ac885110421f9c00b840719c9172e627908b0ade1e541e08d9f10e6185c277869700ce25bc17e8c0b17c60cb44a68025017e0a5c2cc89450b6e17641c4800514ee3dd40f9438989de019c4c083c105fa0e2422a89b480f3313c8458783078221cc30b8063007e00bc4b782fd1eb2172c1ad88c10806101441b8351083e25bc03c85c10e4a450a2e5c32d017e39aa1c4c6e30f2a0e22284c4332332142220fc98901dd0ed646087e7118e163c3f280170e2a0ed438c4299953e29a45c740799182107c4638a4f0d661ae435f859900f20a6220fc8c1115e3fa4428854305ea107c85986ca8b1f20cc45643b5918206cc1da803f1022203c4cb86cb0d9a163c6f644ad8eb241e2226cf7b16d104de0178a69153e019c4c090ef193609b409b8ba287171d64851425186e2100c62a8bc5115e20dc3f284ac80c7094401f802f12de313c1e0886d05fa422c43987830c2e2aa45508f6d089a172c3c38b4900c62f8c0f1838a80c700fc18c835f06c20624573875905ee100c83c8f2500c61f9c4db45cb807e00bc62783c110e63db41288aa110da2aa430b8c170b960d6c1b08ae9080630322e5c3c1189e305c52c8a8f10e6189484584ef00ce26044b782fd17c60a4c4818455136a1b442f2438993023f743b9838888ab17bc7f281c1232911361e08c4f089a305c4618610889b00fc62783c1118633a45a4438b977a2d1c7bd854f21110e267b583a484a31bc41ee41c58526453c0e2402f84a200fc017806085472ad48804251878200bc12882a30d0621b480085db15510a8e627886d0b962e42128c02f24660182017c251002600ba128c25108aa001a128cc4f078247bc0f3802f989e0f04128802f054640a430889cf16a10a8e62786f104a20f0486f402f84a200bc62783c1166a0a8c37890de8547313c1e0908b0f0601944b78b370e861b9438a81e31d1e0d6c6c688d50c3d09462d1802f989e1134017896f0782235c151913b04a20d6c1c487490e0e0e2a3a4c3c105fa0cb45f1831915023fbc4e54251989e00bc15188d7078236341c591e904a2313c1e08b3b0c4236aa1c5cc4f207a2cda151c8d712de313c151838b10ba36343a48b4523d22d22151cb3307820bf45738d1500b20cb457e835b0ea100be4b78c4f07820bf401782a316662d1422688d7145a2b9c02c8f3315f928b646b8a2c889b21b45548e34854700bc62783c106320e3c1518b37139e224c436887324523dc455442a3989e0f0481e402f989e0f040178b39207a2d1a017c3c105fa24d436989b5005e2ccc5a482a308aa43e2151c96f13be07bc7fd8330805f313c2a88b3b1c6a23542a8898112de0f0443682fd06320e3c55485ef0b9e0e8c01783ef1396308c1518e8f06ba2b9203cc35b1dfd019e0338abb00f22b4c4b78bb511aa11345f18455155e07bc7d78ac6976b2b3c537cc4f14dd113646a844d15b6004c62f8006889b113422a8aab06ba2aba497c74d20f101e603c83dd989e1a7484540799082019c55d896f189e0f0417e838f07ba2afc068855f211621cc3c1861700f2001c8e89027017e0cc40f1923118e61c6a1eecc4f0782305c561807987ba019c55d85c10a9e25bc1e082fd00f217042a7832d1a920d7c555851f155d0f76627908b05fa26d4368806715761e0c1ee80671576179623e8bb487bb0d7c1ee8aae80cf313c71a856f12de18a43108ac3157e019c56980650bca033437ac92f155517962b7806500ea01cc0388053009e01441e082fd065a0cc41ad901915561794669876303de1bd280cc35d0deb49e455740678c4237bc5558abf0c52019c56141c58dea0712259c47d0baa166c2cf88390c2e12cc38c4f7586ba21227a3c2ef11b206e46e5843900ba458279bd04920c13b5e183809d02423ef2753c46f1bfe166a723c201214538a60a783b68b270184585835f16ed05862c9858f02c102e63a080b89bd31d3405c4dc78a6a199c3524db7907a234c8244d7b87c633ee18391cc996b2ddc5ad8843108a37442db85bf16822bd48b98b1f06be3f8407d8e11161612340258de9159248d2502c0ef0b8640941ce859b190a0134043806f09122812637d19d16b5307e3728bca9827039c51e43398b1a11f40fd859d0682039c51e83391121145e24285110a2e17d25ecc30314152e4665a887316f12a4694384ac81b303642cd49e1854e05dc03747a18f4227841ca4a5d8e02018481f8e290e9e01945488b2b1552447c70a91e114ba2d8c5b88b4d16d631045c9895d14652cae88f8db7165619a46818935168d2a461bf83e3119648045488bd9106e3cdc5c84bd987c60d0c19d8fdb011a44c25ead2231af52cae5a4866916a929c667d8732945f151423d84be8eb71d6c723479d8f3a1712502c4fb096d018670280608f3b3a9c512462d9ee61a32304c0e502c1174e1e0815c89671e0c43b43fb83660fea151c85d071606e421c843523320a8c037817b02ee1b3c2598f748977235c0014383876207b62058409002d01860309279161501860308b1f16e6174c5128e73072640fc5b241e78f3a12ea030c5d31452276450f8991144e27e45018a25124239cc56d8a71154e2dcc5df8383161601845b28785179e32543048b791a163d1c1bf81e303ce07b422084df1dae2ca41368c6f16b638fc3fd823f047a) (q (ReplayFast.packedGroup 6 0x2adc5638abf0dca08aa0adc1130132026c6828acf177e20045008e7307262b1c3a18c4c826f0d7437a411380ea01cc0388053009e1e0c27186e50e861c52078c0c115a636740608ad301e216dc1bf8e6481e3030456980f102222fe456741118fee2efc55240f182262aac05f80c115a6014403a805300e6013c0388095012e28044ff8921189e0464088835b01e20cec61e83bb07c6106c56b8d8d1b3e1d8a089c0c11b922b4a060c0c11085034e3a28714818321141b18aab017302c488b8ac2816316e42df8abb22e62aaa055c7cf05c501e6183907a80ef0c340454063a0821aa202acb5b0b722d02017c37b122900ae178806e804b01bc8598c8e800b0f0417e8319189e25bc01780630156078c0028b77004a2c2c2c9800312360cb45b280bf00562dec2598b40805700bc18c8063000a2ddc01280030d2e25bc1e082fd0b260cb40558b0b03ca404c553802b00ce313c845887309de23a44e682970c6a031c20f402580f201541198063000a02ac01580671302313c1e082fd16b6305c8458873052613bc474892b004a01dc00481c1178101e60318a6f000a2dcc17b802f16ee236403c835b06c22bd48d392230eca044a03cc06314de00145b980ab03c625bc62789df07820bf419680bf05ee36143b2801b0f06375443b8af50c2e03345a084b30baa2d942cf926908c23d5c7d38b6c80b31754795405580c629bc0028b73005e2ddc4c0896f189e0f0417e88731272056c4a68b5b07460d841f791a715e90096055898121de070403b4005805e001454f80590156260462783c1211621cc012805521de070403b82330ee602ac0158c4f21160f0443984ef0526019c47f806305fa0c6414b89b500063fe40d14055815600ac627908b078221cc277829300ce0164002802511d225f448c802f020a25bc17e80c1038a0d9419689b50aee1c3a012c02f14de2dbc4c0896f078221b417e8319071e055c317815b129a2d5c1d1835b11b206e41f790bc800b016405581e3005e26044b78c4f07820bf418c887300aa0014317862502b6253410783a303120fbc17b80d3168637a46ea4005989e422c1e0887309de02ac149802b00ce260417e88e9120624ac4a28025000e08cc002807900ee00240e083a1074a0fcc09f40778156313c8458293078221cc27780670056303a002c00517f90096055802b189e422c1e0887309de0a4c03388e9125623fc02a805913020bf418c869711b206e410781c5071226d40c48c7707de43bc64d81c1016217bc012813f00ee3fe202ac05914de2a6c02a80791692415c5378055153601e4436802f071e018c18c90b5189e422c1e0887301561a5c4e38d9f16921e0c0f18b5f23a2428a02cc0ab005629bc017806712de313c1e082fd00b22dbc54d8aef00aa422c439807906c237bc783829309de3774012405980b202e40038c4f078221cc84587830156078c1ee8137071647fa09bc6291bde2ba205ccc4f005e21b402c908b078221cc055878303c63db45ab80b920522cf48518f9480b300bc2268af1026e00bc1e08c4f0156078c0f78b6112de0bf402c8b3d06ba0cb405f84b2826f00bc226813710da0c641c78b0711b20dbc0b1444d826e1a5c4b78c4f078221b41c78873041e11344a68388889b236418c835b02c606221c4c2fd00ce02ac0158c4f078221cc84584ef038a26d42a782930d2e25bc1968577004a01e42e58a86841f02ac627908b05260f0443984ef0056019c4c0896f05fa33e41af8c9b065a253422a8577071101e60558c4f21160a4c1e0887309de00ac0338079247902e605c8de9041e2d8209bc44d0a1e00bc54f8507015600ac0338c4f0782422c43984ef052614245a586251f4a04da287c0ab005600bc627908b0a12472453b829715cd142605c869c889b150c46c80ab03c6313c1e0908b10e61e0c30b8f25103e0bd4297869d05be486c38d441f805218c42bb850f120504a62f18128822706e40898dca871317bc012416385ee488c2848d848227150c79288271e4e017408940ab92de0bf41e0833100523a3c0338981189e422c43984ef02c602ac20f88e9125624642268361136a1dcc1d083a5030e029c1c4813e889b0bf401780ab189e0f04845896f06620f7422687830bca2bc4066811d167917960828063005e2ddc62783c110e6422c277896f05fa0cc4014816300ce107c5d0897b01563a3c1b28455989e422c017898105fa26d40609208883f313c3ca908a81a723648c740ab87ba25bc17e83c10662313c439908b1d1e00bc0338795015615dc2a781630c2e13bc05f802911d224640698361204e2cf21c4d03d01a5068e34b802480f3313c1e088730c4a422c277806713020bf422a81c51369018e01780790346018c62783c116de231401f867f0f0e21dc30b8f590b8215742d68cd918d9068e03188c500f2313c1e0886d06320e3c674838906b60d7c1b08b0515de100c0dc918f121a10d488682f103460fb4463801723ee101e0bd85230d950e2601f80790782313c6748b49153629944b78be3052f019c62783c1211621cc3128389052d01e6031803f00ce25bc62783c105fa422c43987830d3a01e42038c0b17c60cb44a68297083e17943088a8b207a2a1a308c2fd07122ccc2bb80c70a1f143c4da45e5800a2a541c485771665107e0318c4f21161e0c34e8079080e) (ReplayFast.packedGroup 6 0xd841b185bf0b7a29fc53d8a8f150e48bc00a41b180762a9c0d88a7b108a0d7c8298a7e8363174401d8aa701f6128c82485af1592403201dc41f01f6115441e81b1150a00ec22644a386ea1fba22ac41f0ba22e0c244848d01be06c60d8841f10920d6c90341b1883e00ec0d88a8f0b722a1c7f0844d8cca399a0d8c41f0b6e21141ad80fb007a440c22681b10d0204b436684a30b65113601e80172446461c163918e883f107c53d8e6314ed107e53b841f239229fa20fc41f108616fc2de8a8f150e36e48ab441f86d20c1c1a9913d1b4a040c00b90490202124c42185b70b7e16b433e8a8e807b113454f803d14fe142426e8a9309de231455387c709c611544f7835b146a210c44c88970b6e0fbc332841f14f6080c1838313187a44f46d281031146309a20fc363083d13be547803d14fe11342778a9e89bb00f453f844d153e210c2878a8f1ba216fc26e450f8a1223444628aa3126a2a9a284c03d14fe113454f8a9b11b22a3c277cdd11ce21376543917314ed04461bd81110eb2080c88887a71e35026e3738e76807b00f4553844d153e231454788451ba2377404d835f150e29dc53d840322f2037a04dc03d154e2314547844d153e21146e88ddd06be2a1c53b809b14f500f62268a9f007600f422a835b06c20d7c53b8a7b04922a0c26e8aa3000a27ac64944e3807600f494044dd889a2a7c4688a8f1ba22a1c259ce110136127624480de88ab421c226c44d11aa2a6a226c455154e1134549893511962a8a22ac44d15261b4c01d803d007e22cc34188bb15162a8c5478a9b0b8a28946fc8bbf0e45113622688bf154d113638e803b007a235446b8a9b151e1f1c39389ef146a225c3348a8b03ce019220fc31314ed103e85182011a790f763b08a9b152629ec01b88ef06ba1e5c53b920115450e9638c80d990721ba437380d887471d14372849119561cec25a8d41039e148c8248de087170c1c113914906d245146ef8fa906790e263e89219088e3a221bbc08f07050a5e3b29078852738d41e08a2512e238aa029c6311ef9013e0278aaf00a62b4c1bb804f155e014c6218ad284574124107c491191901660db80588417170c23e8fe71909071641c9049039e1c520d1c5431e4e1b120b1c64b19ad056e0fd859d08fe11dc72a917a826f1d942a58ea3118e006c6c282f70fca005c0d9899700ba1b2a089cfe716f904463af8203067620ec690830c81e736148b587ab1859034667b888a81831d7c38a40b9893a16d2058c1b906de178c3af8f5b00963c2c89780f7145e01bc0bb8179148e005c29f8f691bad028e23784d480a7014c422409b81f643345f68fe1013314ac9114097891a309c2d681f5209102561b4875f233d01d61018d7a80a701d4561835b009e2abc0298ab306c22aac42185b70b722aec07d87ef20922e0c02584890255014e03a805281071ebc83f40778eb2332a03ac843009e2abc03a8077222a2aaa03bc5b7009e2abc1b085bd15662aec03b855d192101d62db8841009e2abc2b384890e4a2e0c2d68aab0cfa0d840519223227a2aca028c0df08de2612027c04f15a6210c0278ad300a20d8c555835f01722aca039c30f21c101c61b3808300cf094446381b92181014e56180b110850146847804f812a2b5c7038bbf012a2b5c0278adb1166034404c8ac31c0e2b3c5528a0713b23fdc555805118562aea028c097013616ec30c86ae809f044c038807300a201d4027805300ce328c04a8ad71c0e2b3c3e38aa513fa306c5008df91ce608cc65c821101822acc01388ef156e1e0c79740c19c9a383a04cc09515ae02646388ab28133178404a8ad711921d6c42b835b00a2014c038807300ea013c3b181ef034502567028acf00e201cc0288075009e014c0338ca3012a026434180c0813302547028acf00e201cc0288075009e014c0338ca30132030656d89351e622b1a04ccac31126034430d80951c0a2b3c038807300a201d4027805301363cc43b18797013239f204ac09506da2aca04cce05177d02562e78e05159e025466e8ac6812b01c4039805100ea013c02980671946026404d81ef0f2e0254641406780ce2b4c060884480cf04dc55980c100ce20f441d8e05159e04443a180f2826f0c1c03340c180ce0304033815b026e2b4a0adc35f01830c1c559409593be103a033c06715a6056c03380c115a5019e028805300e201cc03a804f02c61d8c03381e3012a068e04c809b0ff2253c4a889df1402342c56b8e07159e2efc3c287fe812b1d3c1ad805100a601c40398075009e058c3b1806703c6215442c88d70b6e2b0c04a894f12aa277c4ec92411a162b5c2f688b3157e19a456d409586b6058c03381e30466026404a82450422068c37686eb041630c45f441a386b6058c1198ebd14ea1374555835d17aa2aca0b1c0670922058c3a286e51ea61cec3de8f570fbe1f8c0e781a315b506160c282068347025c04d8103186e41245ed8bed19c22afc5618abb0cca1864654416383c62b3c3a286e50132025439d873704221ef41228a091549056e7e18ab281e33d5c48e406781e22acc0338fc315a5044603a807300e2014c02780510ec628e4657839280cf019c56b8e07159e03c45598111140239cc1c98113a07e2b1a033c0f11566044c0ad8ac31822026404d8acf177e200450089ff1ce6313c03383931e02)))) (q (q (ReplayFast.packedGroup 6 0x40fc5a281ef1c0e2d3442c88bb13b6279c4bb8be3165210448f287b092df1d845888e07169a2164449927915fa40fc5a28ead150230744ed47618ec2311c42c4909a4f229721fdd1db0a8615241fd801690b33b9c1b98e05169a018481f8b451692173c49a88590e9e2d1a482c4831dbd22a637486e512091cb651f8b988823224c5948ead0e5a104445447b1881a36d429791fb1212067c6f84019880634c46048cff201a169416a80188d130c247dc442f9172217c446888b080622e42178d350d121adc698442f9172430c281885f085e2d8451e87b102ea10dc1b78cf2885f1bc476187b7085e1a221f5c17907d60cf24a4c727129208624b5c0850b392556616902c92a330b48d7494da0423984602874b0fc2366a4a2c6110f5a41ca494c7571e95246e136826b11ad24664cf8726921f016c4cc490d81be0404834490b8cca442a207c75f081d241e3af83bd081f082c51e840e8d231a448c049058dce46cc743490380da3432480c1f51a2d23fe04385988c130394304912d01dd23de2ae8ef091eb0f8c7d046a3994a224469e82f5142117ae03488f705422f4a28bc75906d2467a286cbd1239d139e02e859c89c320e47e580ee8997195426d438990662eba143c75721450206040888b0caa30b20b2c5c116b1000600080fd8db61f1c2868897146628c46fc89f50e3e14446e040018f8e0e2435189bb000227e44fa8a2713fe210c43787fb0d3e139a000c51701fa063439389490e1e26a439587c71b823f240008a25144e37e45018daf108a1ff40e3823904310006438886f02ca0a1c27085eb0d5e000426546a3946228d462789f51406210c4378dc10ff6138435185388713145c3e389ab13620e244b58897108a399c8d68a310472313c4fa82e310e20a1c7e440fd8a2e1b6c3e3889919fa48644228e89146628c451a84e10a2237e462789f5140636bc42188711f921ff43fd86a3050e08e407e43898db6266c391818d24320e2424245178db61f1c47a8a351c3a1f3c15d85171c7d23d63e38a0313de1ff41598dae91db2efc82248eb8dce1ba402148e981220dbc9118cde91cb3f9c81347c9861e1f2400b48e383ea00ba384c30907ee0f341b38cfb0e120d441668f2c89a3157c88d84d122151f262058c068dc71a7443746e19eaa2dd22cbc8690dce1ba471442e186aa0d4c10890b08393230c2cb411d8f2a1e4c31a40af969627d45e78b6118421a5c534883710c6217c69b8b2d16ee02bc5b488e30a6a14dc08e8783147a1df40ab86e10dc607248d682e114e62c1a0e4c811039104765a58697106a047450b8b3d164611842a887c90b01238e34b8d3710be2ddc0578b6913ea2f3c5b08835112e28d451b8a0313b21fec3c1811d16461a943e4c20f1a311f0630e88d68a2f214c4ff41c98c6a1d8c3a1889d060a28c44c083a6815f1fdc5ab8c7d146637e470f8483146a280c51889f51366399c38e87c111262d2c41a81c916c247b43c28f4f179e3b043e491ad0992071c14188e30b5a170c05741c998fa28cc6fc8e1f1cce120c4498835106602bc23e8ef10b862fb43af8e59033e1a5429084b71c220132057cc7d146226cc5a58a69167a2c8c64485510bea2fec26480af0392145c00789a091c719945ab8a6910c2218c5a58b2d090a26743a88beb0d5d23860fe8c508533195469e8c2d0f62222a054c7430c69013e0278298806f00dc02780a891bb00dc0278e8091af013c01b90e291ab00dc027898a8a2700dc0278512919700dc0278b9a89d7013c01b84ea919300dc7c648ad809e238a42ec037228d215e027803711d9095e027803704ad215602780372419110e027844290a3013c01b8928902300dc0278f6a818b013c01b80c4901f013c86c47ff806e013c7c447f9806e3f923f7c03720d91f8e01b8ff88f1b013c80a4773806e40d21cbc037009e0e5a3b1c04f006e3e923adc0371aad073601b804f0399059e01b8166801f00dc0074751806e23823a4c03711c91d0e01b88dc8e5700dc0278b8c8e4f00dc027890e8e47013c01b890a8e1f00dc02788ea8e0f00dc027890480ff00dc027807e8deb013c47446bf809e241a02dc04f00b51ae602789028d5f013c5d04635809e23fa318c04f1b1118be02780371201189601b804f1acd187e5818b01126a2c12308d0b30baa3baa2f7c765096917b683383368bc306e42e885e11e55179618685ec8b3f230c846859e86873c5c104425987c60d0c76385e5106e09622f6c04306790b161628efa89cf139c29c4067918a019a2f2c43b054a3b1a2f0c54b21263d1c2e5c67d0d02005a2d9d02f0d99167e62a8016807b0c348a54037807a29ec01b8a970aef12443a9836f17962e546e18f408acf0bdc3a690fc8a470bd469a450f87ea1cea284ceb109df3d5c89944e38dca0c1c5ce92451bc900f601e8a9f006e2a5c271836306be29dc9128a7e89c700f484344dd89221b9448e87450fd21cec8a6915488ab19fc248879f1bfa42ac82481031e5111362488753170a1e7a1eec7530f1900f62e7803719b62a5a01dc7bd123900de36d803b007a2f0c4f589f113be23d4226845509ba29ec1ee803706ba33d453b44dda4f200ea22ac03b14fe00f47c3444d807600f47d6441f86e20944201900d1f7a20dc020403b80762a7a0d8c6910e5500ee01d8aa7036229dc20188451086) (q (ReplayFast.packedGroup 6 0x395c6678125035a42a44728fd909ee05a4306841310d505c607381530622039c3a286e5199e11f409281ad215223944b7855d068e0376035924901ba21840b88e44868f1d14372855d215a177423e80e71cae333c09281ad21522394123917c86231b9405041ad835a08de37280e70aba054c41f41ad8e8a1b9466780e70f6a15744b7883715b206b411b848b01ba050211bc0e70e8a11f46a086e5199e22f401188091e3d06b67ab88a682e343a426b40e78e8a1b9466781710f6a157423e8311046e06b43ef845d1f8222f479e801701ce122c0a04311860e0c447e042378e8a1b9466781710f6a1e942ae847d024a260c41f81ad1f82039c11b859d10d605bc27383d7068e102c7ab863889cf212c13c41ad8e8a1b9466781710f6a157423e822d1aa218e486b8017244606b4403880b14be139c21b41718e8a1b942ae90ad0bba013423e81251a82333c10e851d0f5e28f469e859d01ba27840b881d31bce3ae4779887b14960ffc21b451d930a25aa10ec55d114a11f43a286e5199e0874722851d23e926163a2847d1a8207f42ae81250dca333c85492490b3a13dc722808692d71d14372855d215a177423e8125199e3f04854924912d5260e3a286e523c611f409287451a821b946678227045a46840778e79215a1774026898301ce021c522806e9307139c531468f8e8a1b94248904902060404238868f08bd25f61bd8d8292df1ba47e7459981de16542cc847901ba01ba47fc0ef11fd203e17b8433186641e40c98f5685831b4c65e82c1129113a63da8840847f07a40b3cdc1052a132411f415f93ae2894519815f0d4a21bc439816709d2203a420c5dd1081133624984cc92d342345688017201a3f524aed137167924262e484910e96370c2b19049190d240e2ee860880e335ac03848bf906e43b245bc07f12d1165e374883b147e081c2cb8902897f1d5c23e85d50a96044c25f82010099044e3ab847d0baa152c85981131aed221e6ee8b52822f045c146801690f3128c824485986ce15242a1922323f11ec62a58f2b0ed7475469a4767837219342ec81632226443c3d8475d939226cc4de89d51a251c0616188d48de70cbc4b68975141623cc379858680cb1c04032470993223222316c6db172d17fe443900c8bbf21e42c04065932a3814032436d8cd2306c4c8889b058631ac2fb818711a901962b78909234a177c50f8c1b144a26f493c836d00c215bc03280191962154433485ff1c3638e22ffca211a71177e1b68629207e1b8a09ec0a702b204f22d1cbbf0b4500de06680368b47225c5188c4f0dc515d63b5889686db40fc702856f10da168c3b3874f223e15d41b68307117e331c1a58ff70c5915d62b785a30e9e01945a88b53189238144368575223d168e7028b510ade21b48d2806516a6447c2b78c49145615d67028b550f2e2c4c2d18a2510ee0f042ba45a38b9e2c4c73988ef19aa2bfa2bacb290a7715d445f8373094e01cc63a852f1c6d032e3bd877d098e1324262826d04de09ac2688a0b137214ec3578623019514ee1cb872b0ce60a12268c30507321d4444f86730e55092e125803888af25dc5d88e2e8073381401c8b3f207e2d8c4ca8b7916e2173c22b8b5919b62dac0328c41165649e442c8aa9146629747778e7312ba305222bc5cf19aa00e474d8039132a297458e903f16c62c242d1885916f22dac765802708ae277c8f088ee88af1b4c4f58a310fb6085444b88990ce623521efd0671b7500e62ed920300710b8664f87230a7500e67cb8013132a2de481f85db05c2441c026803916c62dc45b58ecb16b231045198df9197e32e4241821117da3964604837300e6040c8e98695060e148475a8f391e7649347c840398bb633544ca85db0abe00e49088869061e39243f68373071b01cc1fb83cf03b6115c1184039871a26545bc903f16e22dac17087b30bb6157c1b68c971f0200e483e87090b2a02dc7eb90d10c8217fc7af83df239e134415083ff08610e3681f8fe30f6600e462542e1871a0b821c2cfdf17061994241898d112d0de6295835503421d72170c8b70e9e004c5ac85df24063e641bc903f16c626545bc8b6b1d9628848e98385060e03947348d0314f23ad46af82e092b7334483448d3839e08c2185c30b11a52486037911102f2298a48cc95b0e5522ee3c389f7144a376a459c16d203d195606380cf0151055632a8d3d0c86218c87381551435210623e80d9175d1ec64c18c528bcf038c2f3476190721662341c7650a8e12fa2f3c38715a914f63de8cbe86eb0dd48d983548823123c2a084bc84c7218c1db42619232121211fc7bf1b823f2476087fd11ba11a211ec04b06ea045c00b8223047a01bc23c84bf09f61652095c0f70795045e0258375022e01bc55c846f047a087c8d9812a847b09841508262822f11e429e84be8033216408b8b4d1166006208bc761162210445df8b49207e2d143cb88590d0621b45a1927915fa295483785b70f622ccc5548d8f018a28945138a291ce6248450189d90bce342c71f8ae7047a08fc08b47b190b21d84588906f10823a4a3b0c411177e2d2481f8b450f2e2164341886d1686224c93c8afd06320e4c4ee8bad117e2f245138bcf211627ec6748d8f0dc6099c75683fd077648ec2ed8f990c2e0ebc41e923888231d84588927915fa47f4573835d12de) (ReplayFast.packedGroup 6 0xec205bc359207208c2040cedb03621f9c00b40658fbe1d34659883321d9018642f80808073284444840198f560062009c995207e004c2e783731cbe048c42d803900ca3852009ce21185601848d2813f0bae079c009824b1c1e254c05b821102061f7448591b884970c1c8839173009a176c64e9223083646042468521247e2fb479d8f39249902de2ed8d47007224d470789530422040c3ee910b0cca46da009c13f220e176c6a38e210bae079c8d2911f00c229845b38b5d160602dc7c7801316520fcc2ed8d4700721e5c5ff824b13fe2eb45138a15078624e442b87cd0ee502de71091a516ce176c09f8d470072175c0f38b5d0f2e0dfc51d911f00c2004c7c78bff1462092c5d68a270b8a004405b86652495092e8839173009a176c64e86fb0df2078c23091cf1b460e7427d841b096e3afc4a9413fa20e38848d285db027e40fc53680610496004c25d8b288497004c7698b28827f004c594886d220e092c001407b80f604fa3a7c03f00211ad63be891b0ef514ee89a89ea84e32464138438d8a06284a009c3731306004c18788690d6a157c41f85db14ea0e343f644af980e407c034816d095d004e29d80128b47219c0eb8ef911663e0a009c74f0d6a0dcc52b86b51c422614009886d00220184595911f0c36168c03049859f2e1ad2009c0130d69260e88386b58a761ad41b9803900ca048c7988e051c291b6636c81668e9f1ad401c41238e9e49e4091496b96522cb24adc06116ed02a626484c50151240e69e851e8eff25644d182711fa21dfa480c30706aa3dcc834415b8b3a056c23f87111c0108663578e5a838f08640e3800d1b1503861b583071caa038482c48ff8b86427a475c6e90dca23ac8d9836b12b523962468016917f1b9c7fa48a58a6e18d243fc3010e911eae7b2900c8c13054c5c04171886a10c446782c48033217c45c8f65195a3a32008c17100322d2c3d58b1100222d0c6ee884515ce0d7c3044171966600645a5801102e10a6642f88b9053221e642f88b92311204e15f88d48b3f219c020c8c30b3e0104806459f91863a7c2cf47af83fa32823d5c7af00222d0c00c8b4b1ba21eac5998ae71fc214ac90b480b8e8a44e2404c30706ce0c4c61e881308611fce63c900c8f5f00445a18019169637443d58b331c222b9a3d5c011168600647388b4a8e170d9c18383508c1312cc57e41558cae05522f3c16d0c0117964e880168b9b21e42e64599820616d228fc0ef2306166228ec75f1c8d13de1088e6687070c3c1c184e791660ee2247c9f50f010f961b8830f1521045e404880b11b21eac6528c2d0ca606dc21b86cb05ae0684297801680ef0bdc03b40ad8a961d5c40f408991b21dac44882df194900460448011169a234408b80ad162200645a5835f06c22bf457383e52139045e08b80111699045e00c8b4b015a2c4408b91c915cd00ae4688c2d1e9a10cc0db802a822f045c1b881b9238d045e00c8b4b015a2c44044811706be0d845a68afd15ce234491183e50a7e42721f2c8d10c9a194c69a865107ca1fca209cb9d22210d1e17b837b086506664628f050e1606648764327918a20dc45f8f050e1606663f48016815b00445a68d7b169a23441f1801916960c9c44880ad16660664421432783c209ec41a8019169621fc15483470f6e210c28085b7064e1654599434783c209ec43f88d1194a06dc1b3885921820a9e2e582de84f723445f288f5055233220f0c8d107c635ec10282031a6a020c83f81b70f4a0d9c164408380de34d4041419980322d2c2dc8327168503961b38307244610c47ed81910e1900460088089803240aa008c01916960d6c08b8199068e2ccc0088afd06c62b9c07285d90c12374c1838079054e338c88890b31d6a151484e40118826045c0cc834716660d6c183808b0c960f5c471890103ea087c19d8011068207dc0f082eb04f5004608b830703320d1c599808b0826192c1eb821f06962d3c0088b49168a24d45a38db90111104e0cc83470baa2cca008c11703320d1c599835b00322d2c0088ae706c62bf42ea8163860e022c325885911b2335c3628163083236941ebc0ef18c623fa0b1c30701160bdc219833b244607d408f80ef142500460dc85d902c600421a3c199022e00645a58843064f00645a585bd222e2b9a0ccc327022e066400c8b4b15fa0d8c1a3817116650d1e57380e51ba648840e7809c864f00645a5819915fa0d8c5738b43022e0d6c6e8890316650c462f2847504bf3b5c07d92170626454c8248f510b69066608b801916862d2c06b8ae70b7e06620d6ceaf1519066600c88431695045e1ad801916962c441af836115fa2b9c0d685dd0bce04ac08b8b49047a1d4c3af8b47168a24d45a784031b4a03bc07d8ac9033108f62ee85e70256157411e41178bba1d9408b412b835e04aa127c6fb064e21c210ec5d90aba147a0d6c01916960d84573835f15fa2ccc25180fb20922b240d685cb0b9906b600c8b4b02e337445a1412585ee372a073c8b30761037682485b48047039c4b7847d0e8a1b940928ccf035a42a44728023066e45f42ae80e7035a008c06e91cb02e229f428d417181ce123c12f40238e8a11f407381ad1a82122c10e824f0045037607387450dca333c23e8125035a42a4472896f0aba08dc06e86e502e21d1411b82a30aba42b42ee847d01ce))) (q (ReplayFast.packedGroup 6 0x15ae2b580108acb1594008455f8abe004240bc86100212056434801086d70a0c46e425f86d6097a057c861015d1466006851881670c1c059480f902a205a406c37b101d0ed683183b48fdb02347d540f586e203d20b1c37b02c51f9e4418f9a85270bf414945098e9614222b0c5611d4d07761b890fa82f705ec0ee47cd908605b239ac5ff0e6900962ea80248c0b1d64302415b83f6056a32ac06d12a100a6014865486eb037c1ba414181be050217cc8c505f11eae3b28d868ee7454409143f58dda0fd23b4c8d11b4100b601688ca8d7b1b9435e4731805a2322397d1eb032d1c6e1ff89108b170c3447543e5a4460f92208c74b08210946461825082c3162c0b0441f9186107a386c8c3026d01c646080708dc3170c71d46b186ce1c32356c7e123cd19e61f190088c9f017486145dd8bba193a31cc5c91a1118de16a8c6081e72344079437d91720df230ac7e11e7910164618404851b1d9414640e98dd203a2306d007032d179e2ae88fe8bb7219c4b443158fbe18e20aac31502a9088637682208baf1ac44b545cf8c6e25aa2d1cc6502d5139e69f80e6831306240ef44a99eae12a226bc60d002112ee30a8010895f2c64850800089531d341138f9d19660bb641d82ec894f3ecc0e2812301ce31f48d48bce885f20ec376822f0dd610ba250c6e70dd2040222cc0fb22ed114e4218196885f04041ac442986a20d9c1b780028027004c82d441b80262572206c013085d02be00980ae8787004c65a404f8026013a1d5c0130d590e0e0098f108397004c0e5437f802634621b9c0131599049e0098126867f004c7e94335802647b2166c01323b10a76009923684ef004c8ef4253802646f2114c0131a6d077e0098b0683b7004c5ab41d1802629a20e2c01316dd066e00988da832f004c5ba416d80262cf20b5c013163504fe0098af08247004c5b440e780262d82071c0130ed102ee56483ff187a000a05bcb1d0c362c4a04fc5c701c634aa01fc0b7081a0c3c433803f0176023404f835904520b3411783b10772489c0b680ec813f02ec048840d10ce00fc1c182cd013e0d6c4228013016e02ec01f8867012210341c18277059a0c3c8b48f8f05a2449433f826700222dd47ca8b6916ae3bdc51389f90efa1efc7508b6e817702ec80684a681770c3c01f840d0176219c07385a3013e31fc187803f081a02ec43380e70b46027c1ad812303be20fc1b981d1032e407c8dd806b02d6487409f85a9224904fe00980b7007e004429787e5094e46c442288c50291039e603813f01cd02ee81c830f081a0d6443380bb107e076c1188731201a44920a4c01316ea2d845838b5716363c045c489da8177004c187840d06a60d6c1ac8211016e219c01f80bb04623e3c0eb8ef907860ee41dd819b224a1ef44228b690dc227b451240bb881a3b1482440b98a8a12e205bc40d061e219c05b835901723be45628c8b059a3c544e2814904621b946f5871908a602ea0a4c0b7207102e6187840d016e0d6443380b903ae0b341d58c0681730c3c20680b706a60d6443380b902920aac3dc8501038a3b141138253066a35020e2c03f10ce0c3c20680b9077211641e1816d01da02ec41f840d017202dc3aa829c829302dc0a481c504a70c3c206835306b21cbc2149054838b02dc05c830f081a0524129886707720d4c1ac803f08b20f0c11880910389052605b903901720c3c2068867077202dc1a98359067e052422c81c482930c3c20680b706b20cfc43383b91d8a1b941178713002e11c40a4433f881a0c3c433803f011e02441e182310fd21b9455a9124853b0c3c206886707720d6401f833f07860a740488c0104610cfe187886708b227445d9429d861e10341a98867038b10a486340b9861e103443383b902da02dc1ac87b520720cfc14e900d039e203438d81c501710cfe43380b7207205b43da830f081a0d4c1ac822905aa0b1c82483350eae208c38d84a9093616c219ac3350e590a7643382310fbe22f43a091250a560a7486940b9817216ba05bc40d061e219c01f80b709ce0ec205bc0b7081a0c3c433803f027e0b441669055067e3ad41d9433f807e219c187840d016e04fc1689125012249b480f86e700d6135c2d485ab1e3904fe603827900d2407a05bc40d061e219c01f812304ee02da091d19b078502de4338267016e231c22840b7861e00fc20685a3013e0d6c37480b710ce403489284a70f7a048c08180fb002e1f9409f80a103cf004c68c8846827f004c7b68b6916de389c3c386788247219c894819718fd02de206830f10ce00fc0f3813f224a02dc1e18277201902de187840d067e0d641a9813f20aa219c05b82cd024502de09f81e7061e103419f88a7016d0cfe206830f10ce00fc257813f224a10341878867007e02441c182cd04e6027c1ad837f067e49b480f806b09ae004c5ba867f0b562d6455e900f167d0dfe187813f20aa00fc433840d012245bc1c1413f881a0c3c433837f027e106c60382d11f05106e01f901f00d205b475d8ac486ff079c206830f10ce00fc1e181d706fe0d621e1c3b10bce0ee21bfc1e705a2005c29784a700262dd407d88c524290dce187803f081a168c1b7809e84970c0405441e7881a0c3c433803f011e023409f819f032e449425087c90766168c75a413f80260c3c206835306b621145ba41238852) (q (ReplayFast.packedGroup 6 0x4fc17d81db10c60f4c1fb898f111e222c1d8813102de3abc30b88b9119e256c47686ab0d4e191c53381708d4f218c1e9888b1172256c447898f02de04c417d83f707620d9c1b7816b147e1a9c13a814f0dce11c438c46ab905e19a45fb88968c07053c30186e7107d1a9e30b882f1a7a01bc0b686471aea19a42ddc709137100a63c186f1241e1f2c014896b10c6233c77e44b187ee0ec40398d7f08663be48a044ab8c8e01ba217c5b71fbd0e9e0ed8669122d0606467908080531bc439b895b0f96483c0ed8783005219a44534085874e1e0409884c1097501ee136826f009d00a63c1878f0f221bc490787cb0e6e0214255856f005201ec08f816a82ff1a2c343801680f7256c258807b0fb21f5c3de87910f1e1e140ed81d10f061f9c0c088cf0b76077c0f787990d5e1cac0bf86ad0e9632ac911842f002d0866418813e83031f643eb81d112da25d44bf89d907420e9c1dd83bf0d5e233c39588910302185c10c86aa80f712c44ad87910f1e1b540e887e7116623242aa85530d4e227c0f48a33146225c44c089f50f320e9c02d86f5135224ac03d8d8a9193256c36a82849167076c418813f1c7a34044dc47e78f22076c0e8878307e20fcc45385510c3220c409f87e71c7a235c7bb47e78c3215443f389c90c39229e46788828edf0d6c1ae8fbd027d12c64ad87910daa076c0e887830ede233c2588883902e222c4448647185920c63a584be8fcf033c4de89710b0e1bdc3cc46a78ade076c0e88285113e1f8c5198635137a25c431587990dee07bc42881df07ba0dfa2ddc8cf125d00a6378920f03a2076c36a87910e6e256c04287830f1e1f2c25580130962205c091865702d600a44188dcf127e0a144bb89dd13de0fbc3f3888303be07bc60a8e190f3208440169187209606a61ae813e805307440ed86d50f2212c43c787830aa61f9c01487ef0fc625ec4ce86350c5606a40ef8883113e28cc4de89710f322dec37b83650b7616220d4c62b0aa607bc3cc897312da25d45d689ef1836276460a8e19197e227c2b88211090a0fbc28591870d4e06a409f47e78daa09bc0f487e703be084c473892d13e11f9e13788cf1106227c51889810fcd220e46788171bc6191c44447e7902e0e841dd888a8f8307443f787e312f618d4364836516f5195e4678be48963154430c8941050a27241f883f30f8217d2255c6f10ade256c36a81d1105e0bf40b584ab0026233c1f1807906ce35ec5f288910452205c30b81790cb217740368a31113e0fbc3858d2319c512ae37882fd02d615bc08fc8cf07c601e46bd8be511221f9c40b81790cb201b46718209013a4142042c6f10f96483c08f808484ff314c419894c823f05b46298833129a05b2042c6f1241e1f2c0b687370f06047c3d48c5310c620d446786f11122195c69e82f51106023c0468e331a66432463d84ab0eca12c42cd81dd0d62021413f4883a302233c4488d3d05ea195c408d22323211fce5078016823f1bc490787cb02da314c40b88cf0e6e1e0c3f988911a7a0bd408f902f0cc11fce378920f02da1ea62658c2c8f0f182c92b80108e6f1bc490787350f9517764d985dd099217d22eec9b3136a322418188108917235c3c043df86d20c1c4478e0b067a0fac0fa81ff209234f41ef445d883e07241b388c300e21fca0a0c78710be20cc0a0808f01221fa445387a8828311443c3883310be05048f087df0e9634947a9845d156208b424585dc82831e1c41a88330f06114439b87eb002e1d1450b847108f61c540fe81408e6f11443c38833106a220c3a287369107220c00b874520d5220e3c18745142e420c245847b0e2a08b40a0c20500de036c0a040dd9fd21fa42ff849921ca0d3c06e47cb838a1e14073478788061e1a3d4c61523c11e1e22883070bcb17fc60088b1214e17922eec0ff198d13a63c381c4897f12446e18f36893b12144ce89a10ea21f2c3874113822617742744113897e044c3d4828688a3114424e473590be0102228c8c5080611441938199106a1cd2228c67f10da231420188af1dc6114441b816b110636fc7fe4883918a114441a8403115e14b42e48b7e90db101441a886d0d0a040c61c486d918a100c040449d82d62c4c2018dd11086211458785a306b6384407d849d06a51f963f281c890d7403408181010b5a124c00b486986320d842e7800515e5218618c883713d621141af81891d323b6242dc8370806433242bc837106a03ec5c183791fbd203641a85b7170616b433e837e8b9b0bf48c6436b8dda08b48f140978b92172c04b801685a702741698312851b0a342e585cc85cf0ac41b540ab81560b9a12fc02104bd02ce1b380b28fcf1d3440640f587ee03d22c6c64d0fcd138e3a284e282f701a40bd415b8b1a056a000c78700011af641d86bc80c322e4030458b8dce162a33cc8b90cf1197e4318fba8bd317a432f46958bd221aa330c5e90d29196e2f486608cb317a432d46018bd21802076c5e901d9184e2f4865889b317a426c40118c260042305c60b0021183e3078010829f053c00844d389a60042320c6410021191632280108c9319240084147828e00420a6c14d0021180e30180108c87190c00846478c8e0042345c68b002119ee33d80108cef19dc00846758cea004231fc63f002118f631e80108c7718ec00846878d0e0042267c4cf0021) (ReplayFast.packedGroup 6 0x20541878e49022a180c16787c902fe1234382407d902a3c64445864721cd003e052896b03be048c36d8013001205b406d802901ce076c1fb830f144204fc1bf81550aa2154c40a800f18fa28cc5188df913ea0a2464981e500fa058442642898a9e039c1088359094220fa0f2c12318fa28dc4ec8a3113ea28cc6fc86db002607443c183731926079428586a5050f185c3148181032d0796242899d134226943878d8b21320a243c6400f82da154c2aa896b03b60744337866d0c62003c46a872717e6267c5198df924a5003e0b6855503a2076c33685530cde18c42a88815144204fc18783f7055e003c0b0c267057636641d88197077618a4718400f8cca154440a85530aaa153c36d81d102c2324c4f589f50f02362c26089a90976003c0a681bd002e053c24686e71e3905863328551102a154c2aa854f061e074424192050e0a26746c9875102d6244c3b781e51ab9055636d8bfb12821994334866f0cda27dc51988150aca2fcc46a82bb0f0213045eb860b0c2e432a052c0db001205b401480e7014a224c00183670246047418386db03b605845198ee50aca05520b0c3071282153c0aacbb9013504761148917102d0296449802901ce1e0c0cb800309d20d9c052883310721ba404d40a586ce1d5c389847b08e2444401e850c801300a4073878302aa065c274800912d6008c5d78123032e0294088816b000a28c45f983ef09421d52052c893000620ec41c883302c2104a004c02901ce008c0aa819709d200a407380db03b6004c23b8815032e1e0c004884108fa1d5c5d782870b86179c0268ab910761ba41a081ed0e59002609186db071e15bc0e8878302221d640b5840f062e002408d80a5029e11245198a31023a2502224c8150abe225c5f9866507de183c1d982718c8243aa08ec6db0f261e5462789f51e1e047437a89590ab6112c2248d4e82371ba4754400982d61e4c3ca856f03a21e0c4f58c4f1ef63c3c08d811d0012003449e411b93de28d444b866f18d62fcc4f589f50db60e3c08d827108961e0208dc8150abe1b6c1c781d113d627bc62789f5146a225c5f98c6b0cca19bc13887811b1613044d4860b00b6046c787816a84e30aec13844778246065c07381db0f06186c7728a31189e21cc7bd86dd0776153c2ac847708fa2ebc14385c309ee165c2ca447782463b945188c4f146637e436d80e703a21e0c088875902d63c3c08e8743037a103c60183370bcd103e37384770e25055601480e703b61e0c20783d30cbe4074467864302aa19a407780231f6a28cc6fc837304220fdc6f9830f09420d62207c40f00520ef407345fb94623b92207c96b0052039c0fd8893081e000a28bc6e50e8e49c2287c2291f6d12ae32484aa89ef15742e1847d073a0f5464281fb140a01b42f444e3a0923f7a1c0c6e50e8a08ac48e84910a1d0c460a783b8848700fc4b541218f161e2431a40db8052039c3c180db048625ac17e816b0b160c440cb84e919d60dc4189809d0eae138c82f8120862325ac17e816b0b160dc417d83e31af603841c081fd0621097e23a825e89c3205c3c342439442036a08dc6410c8a01bc102811b04ea487445f808682e305e482840db8052039c3c18171032e13a406d824306ce13dc0b0812f0bf6044404d416186ce145c0b084e107aa026a27bc36705f61e0c27b88390bf63d8c07790f30a1917ee097904889ef1e0c17d83670222104c097809b9cf2026c486441386ce3d8c286847f060716741a08bae8487036c0b8819709d220b417d802901ce076c0b582fd12d600fc1fb895b04860c84181861b0c5205b42af82bd217e00441dc860f18ba130413386650246004c3038c7c864316dc491837e8607090c0b8816b05fa25ac01f895b07ee036c0cb84e9027e20bc01480e703b60c0c1908d7502da157c15e9095217e183c1dd8c5d0cca004c1fc42bd8abe0af2190c2fd12d620b417d81db03a226e461089bd18362f244ea8a25213221cc31783bb112e0ec433282670aca1e0415ac4c10c15090e0b8816b05fa25ac01f895b07ee036c0cb84e9027e20bc01480e703b6074430b841302da0dfc8ae89b9137e30844de8c1b11e227545128235213221cc556862f07760c6c190811d113242543918eaf057e0ad4546824303bd104e0b582fd12d60fdc17d8783175e0a1c37484a10eaa1cb214dc3f70c82191487590bf00de0ec414d8275117e053a181c95b06020bfc17e81970f2a20bc0e88669060602a42fa89b313aa28c484c82350e02226a1cfc4f700e5036e4198171032e13a401480e7073e05ac20980da873f20cc0cb879509d204fc417802901ce076c0e8878305fa0bfc180896b007e20544ad861b0cd20c0c05485f5139226f46ba8baf02d90c0e0cb882f1e1a0f2450f876d0705036e01480e705f60d9c19d81fd00f205c40cb84e903a217ec4b5830506060e7c0ab80db023a10f43a1439f90660e7a2fdc83314d60e7e5ce850c82e320bc17d802901ce076c3c1817112d60bf40b58be707c6256c32b8229102e00e444888cf038a23b44dd8a31136602bc3ba839f0bf500e64198d7b040a080c0fe8d2d06ce0f8c43e81fb07d6248401c906709fe0cdc389890106aa1d04891465782e225ac17e816b17ce256c1b383e305f6076c32b888f11da185c0fd83eb02da0dfc2868bb70c8e26e43348c5882e3))))) (q (q (q (ReplayFast.packedGroup 6 0x2f430580d3099e005a03bc8d900ed002e3c18009001643ac2a488d9017a034c2e58e0c81a70bbc16a8824817b43ac2a483f7061e23640398359084e335c2d286ca814f1d0450c401da1d6152446c801d010b0bbc1688824803b0f3c13c85cb03ae1b2c2138072801700243c18181241e02141fb830f001642541d8801d05ee0bd41778a3f1c8208ea00ec3f711b210dc0db81b30c020072005c0090f06060490783f711b2002c21b81b70366007430083af04ea029a00ec3f711b210dc0d981b7003a413c048830f1b7e0b441ac83af015303b4936401d91b2005c3ab8f24801720cc00487830302483c04282f705ea0bbc054800b040e1c5440e82a6801702a40db82ef106602141fb80bd002e050c1d7817d138a007438a87190b22002a05ec8d90a860b7c29780ac81530bd4053c833173a01ba042c3f7061e23641b383cd14d6245421a8433067a08140fe81b305de09e434483af102a03b405a405b8a8619dc365403b902a053433d83b3107a183a014d0d5027d003e2a58e528017236417a881d21663aac0db86ce801300a4073800912b6021427481970532002a006c8b910be34c42018d790c6e461a005c00912b600a406d874f001e048c36d8085038a1e2c3c481db02da18642a884e9032e039c0e887830836282c4b0894113d627fc4dc896313ee002c2db837f001a161c05f803b0cca19ac33384e300b60484067816b07aa4244185405b8aa21efc36d892513361c8c02d85f90992055202dc5f31efe04f201dc0bf0e9e18642a881d10bea322409880a702b202a40de904909c63c8401d91b3017a0c5c4b5400d8246071400585510db625844b18a0b12da18643df80e703a211842bf800d0bea322426484c708d6264c4cc899b00b6121409981350e521c8c10b8730801b16dc09181c50f7e199434f84e30dd20f54074871902d6077c1b9880303c608e4197400b8db615444a089f712c2258c50589b90c321efc0e890cb0b06034c335866702ae002c00684c9087e17e43c0872902b20ae40e6415788d6264c4cd8155890a387a069c5510bea3224264846b02b2243a042c00912b6034c01480db001e039c09186db0f06107c0424141973a491488e40858eae076c3a7816d0c320dfc3a78551008220cc0428712827318642a88b9681a700244ad802901ce1e0c1c48040810b1184865403b8e9e18642a88665201a32242fa861d055e04e446b400f8052039c372800912b61e0c007803b0e822ef418a87df0e2622f424d85eb104609348d0403b8052039c004895b0f0613a40cb8a170e8a00ea03dc0dd0bc900ee42f86e51172269a007c00912b60c640a040098052039c3c1800f0dca00ec0b5807b001207f4069407b80760c1c0b540098052003c01d816b0f06039c3728009040a034a004c029001205b4007803b02d601ec4b580850f06039c06086e503b607440aa84e9038a23b40cb878b0f12143c7db88170aa205bc4ea8a311b8e22743b1874502ae05a20b7c81703a226cc31280ae82ab00a4007803b02d6039c37287411a1e12448aa81030d6102160ed87830c2e18a430c8197102e22d203dc029007605ac007800902da039c0ed8783061201ec5de81fd02aa021430b862920ea065a0aac551102a3eda042c0290076039c00786e50f0601ec3a0871308c205ac5de81fd06120024060816d0b0226e47db800902da036c0ed88150cd20212060c38106fd02162a880c080f700ec0b583090f0600a4073800f001213a40cb886307b241d44028fb71b6e23840b8403b80f6003c004802901ce1e0c042896b007613a40cb8e8b02aa1b942b28df282ab0c64372874510c61c543898a3f134e13fc442865900d205bc10381d3076d00ee007802901ce1d0437280db001202144b5816d0076153c2a8881502c205520dfc317102a005c2fe884b0621058650e868b09dd00ee07387410dca076c01d86650cd2287440a856502ab0c5c41f403b82da076c06089b9007628cc518894113661dc40aa80e702da076c6ba85f5027e1594107403b81ce00ec44b41558f060a1a060cc1b0aea282a042c00700f700a403d800e80ff089c2b6407b983e039a007c7830052039c06d8009001e055403d881502461b6c009856500fe0f4c80e86490c8e01bc10082e90caa05fc1338275010a0fbc1d68bf3097628c4260848e810b2054060883b0c060eca03fc02901ce036c004800f02aa159403d8815061e0fdc1b783531cfe36942508103020205fc603801709a6051c249860b1d66117a03dc96b0052039c06d8009001e055409186db002605b40ed807b032e13a4314811102d60a7474e83c1144e15542a983f91c6227e4337866d07e2058203dc16d02461e0c2b282330db6076c0e8811d1106233c0e2878b0f1201fc2aa855300f631f45198a31146e25c46fc898113ea276403a816b0f8209bc3c0808507e60fc40b0851115b902162b2808507421a1c345817f0776488c474845914b6223a0b0c70f009e26a48b3407b8db61994337866d02c22fcc518898113ea01ec04241618cda19bc36d81d107de0fc41cb87630e1e013c4d289a104de362c4fb89711bf212146498211037e1c2c3cc816a80ff1b6c4a089b517f627dc51989eb0cca19bc3368bf314a20e5c387807f134a1e344d0894b038e324c2418485175610fc865415582460e9c0b640a58aca) (q (ReplayFast.packedGroup 6 0x32607981df119a41fc44881810076046c0b583bb12d60324073424f824608ec079804d03be152c46687d11126002436d81d10c7a193469a91050ed6194c0b682f50f5a38cc2a8803b01ce093c360825d0fea0abc16b82d1055a078c5ef89dd18362f845e48a0b15ba239c3bd8fc9052a0bec22384d11b3225aa12ec0e702da15443e880090db60744283852d096e11846a18f431a9610f407689dd18362f845e4821511ce3f24268898f12d5093e2a5843722c2005c2e48a0c847743540dc83710ed108e64b5823187ee366204ccfe1181a02647084217913619947308702840313d426c41e58d120f341d786011029075e372874509221cec0e79049123a0b544de868f0b6a36cc0bf87a50aa218642ef41d39b2216b20e6c00912b6048c0098c7d0db632ec56e87db0ef63f2433782b9088e09820e3c76504b9070618690f7010d06f63108414835f1e8c0f886fa81f306bc07c41718aa239b20b7c5d9232e31a20b4c04b0eca1b5c154826482b30e346164137837204dc3d9415783d2144a0aac9df189e093a09bc8d102861edc27e8136828f28cc5188a351ce626cc4fa8a031b2a1bec6e88f4f179e1ff43fd8ec108820a2c23482b1038214d44c982e70efd03e607c85d10795050e17882ab093d04f61e783d1151102ae337866d112a200c14787cf116e02aa09bc8d11a6a1b3a09ac49d198104ce2e1839d204a1244730804d096e13ec290854c81b7393c4dd40d986320d7c0c440b58046241c3af8f4b08fa0e7430b88f71076179c1a0896f0dce02d42e18693090612347f383370b5e199406d813301b204d47f385c312de179c3af88f70dce0cdc2d7900d0d26123441d8fe922fd04d67cf8b7282673f9c2e1896f0bce1d7c47b86e7066e16bc349848d107604d44ad40d9920e1d7c47b86d10bce0d042e1847d01b225bc373869309063d2c1ce8617107602d42468fe7066e16bc33280db02662dcc09acfe922fe4032099c133026a2db458b8aed1876221a09ace170e3d04ce0cb8b1d23922bca06dcfb3112e28cc5188df9189e036c7b38b6a81b70fe429383bb03da0eca004c00900161f2c274819701b624cc0b640db8012002c3e584e9032e036c246867d0b9238242d6411b86ba41fc0b540db80161f2c274819700121e0c06d811a82434a1c09040db81b6124409186db0b92120c4ad8add13d623440c5888307b620d42a8896b0e4a3e2c3ee816a8237002400584e9032e036c3e5811b0dca404208dc78300161f2c27480090b92046c0ef9223032e036c4ad88ed038a1e2c0e881230db623440c5888307b620d46b2855112d616b409f86650b960abc09a870b02d60bf40998285127e0efc1c883f313f2122a09ac5c9031620d42d685cb0b6220dc4688349058e04d435d8438826b24c41a8890d058e11d46168432824335841a9411b8ebe046c82485b109423b8408040db9fd2442205ec815029e183a053c3e90c2102167e2896a810315440e889b30bba32244b5813104c500ce5ec885c803b01b4034865a8017021400e800911b202048b8800b0f06002446c80811122483c00e81b3014e00ca040c00b003a002446c87830c2e020431e8d350ca2194c2a882f501b602f40d981b90d8604fc0448f57024210cc1ad836f06ce077c0b580cd0eae039c0f786f305f60bf44b5898f1b3218040768273046249b4022412183663d5c09186db037204fc2b788d907ee0ffc911841d178e25ac090816b060e34b46bd81ff0a1a4144469868d06a904862a8856f019a373c4dc8583101a326205ec009010234d417a863d0aa2185c005801d11b210dc6d6843b07ee488c0b5837112d6150c05e813f0d9a048c06685b70db6373c8c940db91b220a479286c301b5020600489090101024e31d863f00dd0206907801d00121e0c019c75711b2152c41482ef1b0a34bc02680ad00661724276400b803a002446c878300164414907854b0eae1724414842b0d99002e0048909027a048400e800911b21e0c01980811b0a002a040c3ff082e4322005c13d001223643c1800b103e20842a182ef084a457c00b400b8f060024090801d006604f446c8e331a3e048400e80090f06005c049800b026900ce46c8405080622bc0408c55026e0ed44698032827b1d5c090413592d604fc09186db03be0eec46c80910fca150c16f86cb0d8a1064213842b1b2e476c7eb84a10b4214a426b8551026605ac1f186951ced04ce066835d0b99048600e800911b2483c61685491c1902f6004854311b21e0c3f0876b103e1d04907408582da002405e864d010902f60b68009003a3de2042c0090226483a00ec00911b21e0c00e920f010a02f446c88911a6a1adc359876b05ea456206dd223086d02f661686511111021646c88370b960ffc177808512aa22442a480d306a217242138f2a810b1adc44084368077062c41988d90a961d5c5ce88290a46255200ec7570f06002446c8085003a00ec68f8016810b150c297881e807723643428e330159007646c86e514320a8c0d9819f187a3b148be81850e29002e00488d90f060c3c1fb800b102a007401d90950762051c042806f05ea09cc13a83fb002e15ac29785290c1502161fb830f102a00741d8803b11b201b42a4808504f2005c77c8677099e0d6436285a10c15007640a83f7061e23648758549003a0ee40a686750aca) (ReplayFast.packedGroup 6 0x3f1a0dac0f902b504ae11a86a50d520b8402b875a81eb04dc0ad8091004e04ac00180f50bae210a07ac37111520f4c18780f5046206d451f8a3d1d161c6423d86588257056c01388430b6e04ac251820109c612343304137804e056c09b82098006098a0fdc8170ad6026a0fac2e7108d056e013815b1bf5073e5748b131bde2cd20adc091004e073c03a833902b6205c43d84f683ab488c09041cf826e0ba20adc1fb07c6056c4474137816a024609b81cf012204dc0ea8a2124dd07560488137004e12cc1574137804e482c048c1370122073e6bd80d70383027490981468123009c0e0809109ce2bac7428b00821b0b1c8984091804e04dc6bd81e303820134183857b046204347c780e303aa0a2c04881cf085107561f792230e0628cc73986fd108611842db8ab88123070408680e3009a04dc1b38d7b1a5a0c1c1f180270412243483480690542419c08180e50122124c42185b70ef2228a086c1371af6009c086822d03aa1c2c91192471cc237ea086c1c1009a04dc6bd8d2d07c6009c104806d0542039424c88430b6e0dfc349846f02190706013813707c634b46bd81f5041e197482482b31bf620cc1b3830701160704917847324463d4426642b39af607d482483e3243e34b418383df107e3b0c3db86ef1086419c2db838c85172b8c7388b24841f1d4c1c5414785a6234c04e4137804e04dc107814714422c9c00188430b7212cc59b4147841e04dc013814700060f747d984a32092210c2db85b9070a12cc59c4147826e051c131ca2124c9085e06c8844828f083c09b837107ba3ecc7c78217149a1e140a38897113219941f785d108c5085e5108136841f04dc0138b5105ba2c4c7e18aff09460f748248b530ba20e1207cc0fb040203e456488e48403128c2e89049170504de01381371bf5074e1b783d307ee263c1878eaf1b3223a46de8da504f105be5728361161d04de013813709ce2bac6738b14826f0ba42bb8027026e15bc0ac83ef24460ffc10b9181146628c451a866502fe39cc6fc89b313ea280c4218ced0b4616fc3b982630a2a1e6c3c291ad05661b620acc36f0b86392c6d281d30ac104de57491c91625042657785bf16a9020e2378dff0b39009e4688843004e2dcc041818b07b624cc41a8817168215442de8af5222e083c5988b6d1d4a120c6b24083804e2dcc4218b6501062d042de8af5222e2c7c51081091662012c58587851d21020e0138b6516e6210c2db88d10c9a017c0418b0b059e2c7c598859315820e4c0f7854f08ae279a041c0270c9a2dcc42185b7026e1574222859505be132c230895523e23b0c4ee824724862f8460284831c3e2db2013c8430b6e009c0c58837010605bc17480d186e2215c7df402791a205bc01381b906e203ec8819223231e24ec8c34027908605640b788d104024414329828b004e218c1fb830f01a10a2e69683670396419c828890c8403210c0ac816f11a208044688d2d1af60d9c12c907f1ede06dc828420180be009e1739229059a16f40138ae082df210c2db802b86160a2c1b788d10aee19740b786c50ca200ac911848d0a6216b422d820086170dbc46885cb07fe1c6c5078ac91c9600ac41d883d0b563e120b7c36f0a7e15140b7428b902e0a2a0acc64d02b20c2c1b8809886170b3c174c84505cf43740c44159908616dc2ae872502b236e43f9416fa44600aa09bc64d11a206e409b816f12a90b7e0ac88370c9a41fc1c6808a8593282c4ee896d1bed0a2e468863d051619d413986c509e240c20acc64d11a23a540ac88888107062c41b808307c64212041c8d107c635ec1b38205059206dc041402191a2008402f42d5902e18f447a42a786d63dba010c65311a2008415342d19f521d82167c64d11ea41fc6bd82a90c210376468864d00be205c2af888303163a5415591c5185a13847ae407b81ba20f403d40a59c4a1bea03ec8170aca3ae41878e490dce12840a7807d017a05fc204918480fb01f444280a4857312446e28f36855f288c5aa42ad8e8a12fa153c86307b2222a03ecf1900fa192451e428d851a2bb2151c5c90e8a158c06f87451dba0a263a284911b863eda0c6c18d102509ce2b286750b5908962b2879e821f124411285cb089900861ec830910c634d431e810f04e60084021828880ff1b943a3851b18ae0b5c03f428f902e0a2e33a863d0aca182a144d05101d636c205ec56b01790a1e17f887e850b120c29e40dd80f617fc06e80df1162125c8b685b484eb1ef46028e61092241848b281031b8a35f43308101009a458a0e9c069120500462ce80112016183a086c5c303a6038c08641d38b861574248813320ee1d4c0e9427390c609d450d83770c0100860108db101da023478a837682b7304c0ad40a79a9a029c4a28d4c810f0f5c04385910b4e3202132c06d0049098e6ca8aee84c339846d487eb1e0503a62e1855d16fa11f42f3875f120e02d410580e90c2e002c47b81970f6a1b9c851851d066e01bc2d785470d06199412a8ba710461ef44508e2d12b50976004804f04ba09bc8d589ea84bb07443938631133e1214394424f905e0e6c2fb418182da154400481d1127e250414289f913920fcc3be86b50c461892064c0c902461d2c2a58d350f5a23344c340c98e3a032208dc2fd12d50326091823b027e002412780c9194a045c0db85c90f61))) (q (ReplayFast.packedGroup 6 0x27744f38c1b179225dc0758e6b11da3d3c05f8bcf0be20cc41c8889e80eb0034468864d00be25ac17e802b03be07bc0048767027e0d7473580bf1ac501660148075001a193402c8c53106a193488988d111220f9c012405980b23292014c029004e039c0b6816b001a0eac0758027038a00ac0ef839313ba2f2400688ed1e9e2f3c260826700fa1544147407d8056077c1c989dd1582373c17d8238805301f407383ab012205b40b5802b03be003439a895b019202141ae8028810b154401581df001a032404281ef05fa373c4b68bf1005101f603e823b001902061b885e080fb00ac17440398aa207bc36a82c9109100661b38d7b07c6233c015870b08660bd4671400d801a00641838367010235ec1f188cf005601f43d287d3112200e40a38eb101e102061f188cf23823d8c351407d801a0064467830706ce35ec69683e3005601f40a3804d1202040c3468fdb20a207e46d6806b07d60d0c448880f10321f7425c407d86ce35ec183802b023e203c1534019801a00645cf808103b6003400c80910e6a256c334816b119e1e94791896b05fa01f404dc12300261b6c0c04081801a233c00c87a51e4600ac39a90bb001a00645cf88cf0056036442385b706fe0dc44548081215d01f63d288cf005603c462287410dca39442008103134e3b1441a8837040e061475880691ebe338200cc00d0056006403e88631442314c1bf81f480fb003439a802b217601f400c4081906e034203ec02b042d01862db837f085e2e0c07d837106f23efa00cc00d02d6039c1d580190e6a256a00cc00d03b60064334806112d6218c4c78a2118a604c409f816d1c7a18642dd40618cd2002c01581df05fa018413f816d02720862030c2fd0246004c47789dd18362f845e48a0b113e085414a85590aae0fcc12e4019812200360158027038a076c030800d07c60c1c6bd836700fe07f4102895b11da002400c8669137628cc5188a35140641240e0809b10c602bc4b5827d04d646b43fd82db0a6e03940478fdb087621ec43e84f7064205b40eb82530c321b6c0404019801a01846bd81fd06ce00ac0fd400d80c2009c0ed816b00fa1d3c14c8879081a05b430b83d30aa225ac17e8019001a048c316813e80fb018401381db005607144ad88ed001201f433489bb146227d413b8863061e0a241188671024501f6013802b00fa09da030c02703b600ac0ef80e701c21d3c03f816b03de00241d586fb13ca23cc00c800d00c204fc71e816c81c3009c073802b12b603841f18d7b03c623b400483ab1b9a22641f78809021a1c2a070c02712b6039c01581df038a05ac13b830f0462099c476839323862f3a048c817119e024203fc02707c61032015c02b0e6a03cc03f87a501c203e42bb80f481c3233c3ac87a5095a159c07040f3919e0f8c1bd83471866108c0c98c99194a20dc448833b03fe34d406b8fda80ff03e4015807f119e0bdc0ac876524463c9c8c0407f81f200ac39a857700fe03d43d682f70eca233c6668c2d01e6205c255888c81eb0bdc3b288cf199a30b414b90c9112238cc16b84f281e701fc1bf88430aee3e3c03f816b02da076c09f813903a6046a075c15112b5038617b88cf022e432479f82d70a9230b41d48954815706cc20084388123220c3d68ca5095634ea03fc0f30055010e0f684368057010c1f1912700860f8c01585c3099634b490f91d7120500ae013804307c610344ad80e70056076c1bd81c5046605b406b813f06fe15dc091813700fe199411485651a5a487c1ef80eb238a12ea03fc7c70cd2024430c91a3112d010e021802b82a217240154043808602ac013816b01c205b407c802700fe048c36d865d06de1bc4119895b11da00240ed81c503a204fc0e9896b05fa047409c80f5146628c451a8971128227d45018fc904de09b413587e3128625940f982e30f32229440040f58ebe159475c8c7d113219941f78e4b0dce1224238883f0b6a1c5c22f84a502060d3479a84d304fa12e400b825505b1038605a80ab804e0714073895b03b604d40b68233001205ac0e8857701f2048c09f837f03a625ac17e80ab0aaa154c07089dd1372274c4b680f510a904de0738009038a074425389bb172646b41588283146e119c4ec86c9115904d62b7802701ce256c00481db02d607140e8857701f2048c0ac83ef07ee0ffc911870312d646045198a31146a19940bf8e73136627d4501825b094e2e4c3cd826f02cd03d6066862b0f321b242c4909903d219b437b804f14a2096c51a40e198362f846358f09026902ae36987c71cda25045cb869b140228cc0558898812319a40b84027804e217c03a809120c609ec6bd4091804e01d433c89570e9e024432c81791a590246013807506ce2f9c4ab837d0b1901d601384510122036403a9063053200340f34091804e01d4831804280eb009c42f8015004e024403a8451001a018406c81e680c3217c45c840311563b8c698852f0fe20b2c0308ec30f522042048c019004d01d6013885f002a010e698885f1172100c455852f00323b8c3f8845905d6443492a9174804f01d4013804318de0f8c5ad8e8323e501d6021802716b6467403a8043163e3f0c2598b0a80eb010c58f802724562d6a021c09102b603d42c580751a5a35ec07081fd04be010a07ac13701ea0244013807d036a000c5868af90bae) (q (ReplayFast.packedGroup 6 0xb602c816d005600b41bf841f00b205ac015816d005a256c1bf80391442001c4b5402d82d600b4006874f032e00fc4b58d5b008f107c09f402d801a1fdc0e8819701ce05ac0ed807f0246256c02381df0da600b403180f9027d018e006819703b618a408280cd027205741dd83c112d60fdc40a8057835a4252016c00d06de0bdc3b281970c5205ac073882f05fe0c0402b915d0b0243d409f802d00960a0436b4057937a289437140478da618a412081ef237e015c04090030d721abc4a789d513d628c447e8967135a0adc11a821b00c61cac0d3804680af20bc17f830100ae00b44f1407f801a065c0ed862902d6039c03f91e5001225ac1e08877144a00c44b88a8103bd01fe0b5807f010b077c018c36f006101fe07381ef001a256c0cb81db0c52039c0e887f700120eac3718a25143e28a473989bd12e2306c4ec86ff08ca119c314807f065e15e4821407f905e0a1c6ba90f5126e26bc0d5806280b300ac422807f00b22c3a03fc02b108a408c02cc0d9108600e63d5837e80630bb45e5402b806200e40b5802b00b2077a015c8d900620d6c01585b70eca361417b805d041a0aa46d28cc90346488a02cc35b06ba178409f40318056242401c812302da05ac073803100b201d638681de80b30124004874f0aa21b4c0f7805880bf0cb4662887680bb0bdc00d88d906de02ac0e380538446087c6df85cb2092426a018c0310a9600e4484802b0b6e039c09186d302da05ac02984610ae215fc4da8a0b13d625b419781ef03be006c14285ee80a700c4484802b0072039c091816d02d6014c02f81df00ba361202fc6d303de305452989dd0ae6282a029c0310072242401585b701ce048c0b6816b027e033452981df0da6361400d87830f7a352c6778551090609ca018c0391212039c015816b06020bfc09186d302da074402984650e8623e40048031020a011c17e896b11b20fdc8d3918f03be0b6c0f780a480630034091800902da15fc0cb813f00be0c0417f8bdf13ce25dc1998031078e00b202fc46105f607bc0ef876500361c6c31c87f480a700340b5882f02461b4c0b6819700a6002437c89e511e601d42c34053801a065c2be832506460cac80d402b801a00e40b6816b032e00ac3a788c1001200fc4b583c117de0334862813e8093003417e82428057242401c812302da05ac073895b00920d6c02f80530a9e15442e4872504e600ac244848d0202005c1ff893080a70034369816b032e282c4ee81af00a501f61fb896a80a700340cb816d0da6282c4dc805313ba26d44f5894f02d61fdc03e85830c2e0d6c36990d5027e0d740ef87651b0a006c17b87830f7a1bec77a8e1880fb1b4c0e880cf019a031c19486af0dfa23ec4b3897b005a011c1b2821504260b94122405f8246003418d831f063a0c0417f882f0da605b40cb8c2900be00b43d18cb710a9017e006882f063a0c7c0cb86330b0626fc5d68d0a80bb0bdc1c38168809300e4484804902d9015e17f882f00ae2ab431980cf00be01f2024c95b0246039c02e800d02d6065c03f800d032e05ac0248081879218cc067815c8093003446c85c90a961b4c0cb81d1010215442aa85530cea401469786cd0c2e04fc0d287a1019a1abc35c88fb133a1d24415891f13d6046428c804881030034369819703a226d4505891f13d628c44ee896d0fb6380c1ca86af11f61cac0c18081027e03345f8811903de012202fc3c90c66017c2c1405d801a05ac073819700ba01fe3d183c703e2344202ec0e702461b4c02e816a80fb330c42840758c2e188403a405d801a0c0417f882f032e020409f80cd00ba00b455686331ad9017602e858480bf270c4de8977144a0ccc37b887680bb237c4df8783175a361437e81ef03bd00e601c8845161e01740b74039801a242402f874f1f1e00e45b1869d037a003422882fd007e2c9a01cc05f00721a743a7862112123e3c2a888c108a237bc2ed90c50087010c5714039801a152c02f874f1182114403e867f0b92176c80286cd165e05d417e8def0cb600e457984ff1612012c341407d88a21c3406c405f80be210c2de808115d501d633a869880bf017c03a884500bb0d6c06c812521aa01746c2407580be242403a8e7515e901d62e480750a9621141ad82e706c223646c282f700360a343c187bd0da605545188899112e0fbc33284330c9e10b203ac00d1bde2bca02fc9090b922c7c82e80fb0056003458e86211ab21a7426181bd19fa0bec1f78fbe80b3282c4ee896d1cba1bfa021c3c10077373c85c402b8cea15942d74029a1e21d2c8308f572459009e33a822480430f44021401991b20bdc1b780ab0951003600c800d03c2003400c89330042009c0b58027038a003400c818b102e05b42a888d107b625ac17e906312b620d42e482a30246026c48284e48043003400c87a5007500660068029059e003401482d500b205b42a8801900fe00844b588d112b623b401583ab0012039c0e883071a5a35ec1b381e304b21bec6e681b703722774828813f17921a3406581cb120100660068019005101660068029004e0066053805920fe045c1f1801910b20ffc2e5808880b3194c6a68837216e00ac00c8d2d06ce2164911905120ce30c43b587e120d100a600688d1005600a4326805f00b2077c0b580e7075625ac0f782fd00ea071406e83931582) (ReplayFast.packedGroup 6 0x5840f681bf011a1a2c06e414d822a053400185d7108d053605e8c1f00c9037640a8d0f0aca07b400b814d0976183c0bd84f501b906161bf8221045504560328023017b02f408a8003108a256c0b681db01fe18a40c58122822b02f408a895b02da076c07f8629024606141c7818b8016004c36d8da719fa289c50f89f918361df46358c7d057619bc46a418585ee076c07f862902d601943ac896b05fa0f040f5815d0303078c0668dd5027d05e640a85652072021402b8f49094243ac269849308ea117a02bc3f71442015a08ac0bd0229051680780ea822b00e442340bd908a0194074800312d6076c4ad80ff0016004c68e875708fa157c40a81151f8220ec3738145029e28fc10383cf076d011651083f7061e157440a8e491d720a6c37384a1017a0af40228eed02fd05262ae875908fa08f42e1820b0bce0524921848d244505263ac859b190a1ed412387550e25036e1fb836f0eb228847258e7f1b4a103c78a87b507a22a3475783ae80eb2fcc63e818d1b5d0196422802d00be230400f80750246019406d4075908a00b4092816b00be23040738075009203fc74b83c10bb625aa06dc8d9005502063c18e4280b301641fb808509263d22016c84512b6017c34b816b01ce03fc0e8801f0ade13ac518802d038a036c08d402d803e211402f80e711b20204015801f005a017a040c56f02d6074434b80ff09d628c44f585c102462b746948c7c80bf2114073816b00be071400e874f003e020409182610291020607f879703b61d3c2e28a250102287c4c88a2713f2280c73981d10ade096c641823f1f4d017e42281db01fe00743a7861b01ce007c1d586e3144a076c73980090df2118407f816b0e9e186c02490430a9e167c4b583c10b86017a064c9e9142a3c3c357401d908a00740b580c9003d05d61fb830f144242541d88eaf058a10da064c0e703b6046c07f81c512b60eac06d8c5b0f2e28cc5188dcd1ce6110c7a140af810a3d242a086e0811303fc0028a31015e226a042c30f20721c6c6b0401d908a039c00f80c9024621140b580e701fe00745128e7313b6021200ec84501ce03fc00f80891add0036006801c82e3003434a4169801a17a20b3c00d0cb50596006861282b7003443440b7801a02da0acc00d0c190526006814882af00340b24155801a10820a9c00d15ed05460069036827300341c14137801a46d209ac00d08a50496006920e823f003488f411d801a1cba08dc00d066904660069210822f00348cc410f801a1ee2086c00d033503fe006819681eb003458e40f3801a2bca075c00d167d03860068b5881bb003433140d1801a0fb2067c00d0f75032e0068b08819300342ae895b03b605ac0cb81d10e3a1b4c004801318b63474064896b102a032c5128a27143e39cc6fc89f918363d1437d8bcd1f92380c0ab88968197347462d86d3142a35bc78786170d7e1abc4af80cb0cca19b4337860b0e5613047448bcd057e30bc4fb40cb98fa399c5188dd910a5032636982fd000a0f0474b89eb146234443ed8daf1c063c240f48948818f1d9411e40af87de3d2202fc5950b36185c05f805e814f288457a40a58c360db2033c37100cd01662e0830f0e360292015c5d50e96152c015805921660aac15288271eae06cc2d940a58b963962048d165129900b63a685d50a963ec4110802d021d022630b894d180a170c168405991b21d2c015854b130e42ca016cc0501fe3d5a010c1b7004100ae3a585d521aa49a40268f5708223b441778016803f0034015801f01ce05ac0e2802d066a0164006835b032e05b43a7862101ce048c3cb886f144a39cc4de8c8311de0ca40ef903b0b6e100c07c8da51c960dfc8248489231501660e2800d032e05b43a7862102461b4c3cb816b171621bc5128e731906095c093803f801a00fa016c00d003e039c0cb802b038a1e5c0b6816b00b2076c314886f144a26f4016874f1c7a04fc87f814880b30034015801f038a05ac0738197005a0c9c201803f170225ac0ef82f9124e04fa016c01f12b6039c01581c502da05ac02c8a251ce615dc006816b005a065a02cc00d032e1e5c399805881030f1c0f88d6880b300340cb879723d221c44b583bb102a0fdc1878059076227741338bc91fe101660068197148600b64ed81de803f007c0168b0f1f862bec3e680f906fd00b600f9023108a03646e880f9039d007e006802b003e2c3c59f8b3b005a2ce470a8fc315f62e1c59080050087218400a402d803e2c3c015884502de036402c885b0331007e006802d0e9e1544462845100560204422835b01b20d8401f84031f1e478400f8621008606e48c7910d086a0bc446391f707da101c3f8401f801a2114016845101b20d6c2018da5118a0d8457981b91eb6012c8d985e3086a329c0bb801e810300b42288327108a0d6c76a80d8805b2114006802b010200b406c836101f240da040c02d0056211402cc00d01b20d845218bcb02a6089c37686eb17020dd41f78af510d22bbc2408ffe805b2c7c006802b108616f45708a2101f22bdc586402b801a01640cb816d0056076c314816b005a1d3c01f8551001225ac1e08877144a26f48ae8046805b00b402c802b03b605b4006819700ff18a43718a25144e287c6fc89f918360732016c02d00560164031c95b06b605ac01881df06ba04fc003824912d5)))) (q (q (ReplayFast.packedGroup 6 0x564421403380420ba4019840306de36940108f492092210c2db80a306fd00ce00383c3006612bc58b4033800e0f0c010884506c22bbc0008aec80630fdc04285651e92134c37380d0804303e4010821708a100a67de8ba501bd008607c820880331884764886e800f001c019802100320624014802ba1ba06a40b540298066001c00c88d9005200ac00f4007804200cc1ad80310312010407f816b03b60d7409f80070e9e00fc3ef840304a2186c004896b1d420f04419883710ea2a445128ab51ce61d044ed80e6800f01040108033006206240b5835d027e0d6c0238741000e25ac18783e522420dac3f091b3092a22f2003c041006600c40b5800712b5011e020802100c600ca020c033004200c406c8451004200cc01880d905ce0d6c0018b0d061e01cc890822d23661bac2844031983e00c2019c04100661144010870d00ce062406c81a880830104010803308a201440c480d906ba011a028c02106b6230c201803f05ee45d421c811702e6181420f8f5f0b1d01060108033007e11443a7835b1186100c02080ff0246076c004896b01ce186c1e08875144a39cc47781df05ee45d421c8173083e3d7c0dd8bc503222eea020c021006600fc22880d911860bdc8ba81170e9e0d6c201843902e605a400f8da501de031c0418f48806700cc02e816b00420d6c2f0813f06ba077c020816b00420d6c2f0813f06ba01440ef405d806600841ad85e105ce0104010835b0bc20b9c028c01f0b82152c6c280c900ba17bc28082a9019d01062a585c91b0a032402e87110bdd00de10e80d8806700841ad803302d6256c01b8041027e0d740ef82f701ee41240288065061e036c5c3806101350196019895b03b600dc02080510cd203fc30d816b0042173c1e0801302710146010835b02d604fc1ae81df05ee03dc82481db01fe03c42e780e902da18a414981e3038e088c0bf80c90b6a1c140818101002e134c0684041806601040b5404b820a076c07f8a2112d6001c7f6800504660fc41f98a3106ca31ac39189788083256c510896b0f56001a01bc03303b6256c0b58021003e00dc09f835d03be0104334804b0eca03242e186e117da39642a0809e80973d24044807c808305ac010813f06ba077c06485c31cb205fc38d80df00a219142b0403786b603ec7f085c71c2214ac01b8661011a06540d0812d0096365a01bcfe102fe03ec51080bb12d500ce01080650de202bc1738041006e292458f80f516262c5c57085a3016e19a40af89bd029205bc3ae8551207617d42c0810b0186137c22087310d5211ac36f89d3132600cc05240378082008405780650fee0d8457a8ae901e62904334861b017a0dfc0b7803713aa28c435482c30131010603280af00420b9c078856506b60bdc07b8759019201042508103020211c406884d32446005c63c822303b21c4c13e8807029503de10f81f680831594020817f0b6903c61fb817881ab26943e886db2066362c13787488193122424692231e9102f6010814905cd02be51080af0f5642ea057c0210f56036204cc1830255019600f806521b60264010801f00ca0d6c1b08af515d22bb4334839f06c22ba457a815b0bf5027e08186608133007c03290db003e0194010836115d62bd45748aed00420b9c2b7876501320fdc05740998da60d8452080f321ba173c0ad82fd13d628c47018c6b1e121c9c3958707133e03245128941202e4774160406580420d6c07d8fe114420264708852b24463ef406f809f008205fc0ee801702d20bdc08b8e6e80832b2405d80d9161900860328021007e1d3c020841f106a20dc4368061017a018442340d189123c72032c02100ca24a402040bd81fe25ac0b5813f1ab605b2014c8d903720dc48608029011e100407b80ab086a04a417a817707ca0342014c7410dca3d5c00b8739117a150c1168495103e46cc3da80d50251008603280210e8202f407886810052044a08ac40b1035044e2a585c90922113489f40f181e2019204dc0cd00ed024e538889680ef03fc81d89b91792154409181d10012004c36d8bef14161dec1e383c905fe092a01bcc21006e40ea010c0bd00ca026c04981450eae236408a8077004201342f0814d1a0e43aa010c1150b92044c3ab854b11b212f4517848d02ce005c1778020829b236469781b91596172a03bc1150b92044c46c807705ee006c0b381b7141a00820a2c1b311b2152c3408e7a813721144b58065017a024c0b580ff07820bf4091895b022605b431080090026026c36d89f2822b17242a588d91e561b140db85cb0f6a0bbc00740dd989e27d4437877b0c2e0ad2049c0bd00ca236433a9005012618fc3da409391b219d4802800f05ea024a05ec0bd028a04540b6855103b6256c33480ff0c3605ac00580dd1b4e347489a8c2505fe0c0450f87d70fb228c4264804f1322226c0c38c8881bb154433480ff001634740de8777184902f60a2811500ca02f43a086e5029a000c06e896a829b03fc0ed816d0c52002c52182f702d603fc032874112d6049c0c081ea828b02f40328145029a000c59281150dca211c2db837f123a12445ce8d5507023d5c8758835107a06743da414d80ca05840c28846828b053408a814482c3008c032414d817a019408a814d108e01541bf891d07021ef43c18d1c829b019405e814d022a1d0437280dd9a1e) (q (ReplayFast.packedGroup 6 0x1c2c8fc806d071a13e406985ca800f190426d40058002051c6e940039ae200060038001000600740148005064e017c0ef82f9005500160148003000200b4000895b000600a400e835b02d603fc00f85c10aba1cfc39292230242005c41d830f01be08bc4b5849706ae00142d68a31219d00a600080ff02d6000c00e8031007e25ac1e0800709d22314201874f00520d6c33f90c5002a22bc09f802b106e00ec77181df1db205b46df8e4b019a124c4068bee8063000400180310056077c0918007038a256c3e380290006001c000895b003a0d6c0b580ff00ee02d4021896b02da18841e081391c6219941f780331b4a4122018c01d0002001c01480b100c900a600f80030002001c08d840306b600a401581df1b4a03bc00e867f006500a600080ff02d60074003811b007e25ac1e081c502461efc462840301ce1e5c8c782db1d9d00760008029003a000c016cc1f03be0ab40154029803e00742ae8003000215dc830802b03bd00760168003003a100c1ad80010ad200c40b680290002076c07f874f0c3605ac09f8e3d137a00fc512829c8063000407f81db003a1d3c30d8003005a0d6c2b4803f053a28944b8816b12d60f0417e85e708fa170c07480bf073a32140ef833102d200ac0f18503074900b600081db01fe00743a7861b0246001c0e280e70da62e2c230800102d6039c00381c50e9e03fc091879d03de077c00f80f90006100c1ad8e4b1b4a03bc2e184d4803b000409180070236000400e816d000e07144ad87c7000605ac01681db01fe18a402586690aa204fc5d48896805b00040ed80ff003a05b43148007038a256c3e3816b03a200b44b58277053a0bf400283c101f2289451389d5146238c409f837f137a27e484c8a5118d60e5c83880d50e4d00b60018001144200ac01881de803b001c000895b008a0072001c00102d603fc00380030e9e00b402388c5033213a4024883310ce25ac1e0805d00a205b43108875144a25c45f1832d03c6033409f80630e8e00d438a8d410a02043a031c001000e000c0168047033201440b6816b009203fc433896b078213a43a7862110ea28944b8832d019a0be409f405180a2017202fc403170101760018001000e00b4023801f01fe0664433896b038a05ac0738a9903be06644198d80808f00b4001874f000e00040b580ff03b6017c30d84e91dee28944de805d02da15446ba8047027d017602f8051804600b201dc835118a19fc4578007187617042d6852d0fe2179c1658a5f048d00b60018001024601443a78007000207140b580ff00c625ac274800507821b6c4f5802d02da1544310803a80a3000409180030e9e03fc0ed861b00a205b42a8816b01fe001c033405180ba0142033c4e90092493a02ec03f0005014600080ff00061d3c0ed861b02d625ac02e80bf0bce00040918003000e07140b5801f00be014401f896a80a303fc00289eb005b19fc2e090971cb1000e000806700ea00b4028800312b61b9407f80230e8a17242488cab1dba05b41d18f930e761ef4310847b20920fd48758ef90f060fbc67e4067805a019c02840758006009c0284067800e000460f827680a3001c00081c5024601ec0ef8067071e01440b6895b0f8e000c07f80750c4213a40498cfd01fa22ec33988d51bf21f5203ac38f000e00040e287c701fe159433a881509d21b6c07e80dd13d628c403a407b80ce0004003811b000601de3af808507ee18e42388f4880cf0004028816d000e000c0b580ff04ee445409f80cd09d2049a028c0070002000c08d80510aba170409e80670e4a0fdc2ae85c10bce2df46dc8fd92166346c00b40679442014600080070236007605a82768007001c000800304ee01440b6810d03b6256c0b580ff144204fc00e8067077605d440a807389d23472033c0cd0c5221cc0ae8a25105e26f48ae401d8002019a001c003183e0072033c00711d9014600180230039000e003800100a209dc001895b024605ac033813f00e605b41bf80cd00ee03340ed80ff0c5207144ad87c7021a01ec0ba83bb02b901de03b881480f718a4416882f22ba26e46108c1b17c2275463588990e4242644094073800e0004028827712b6048c00e80458aba001c00081c50f8e076c07f830f07ee13a468e8815008a3ae414f90a90b86147a033c00700020144032ca2104ed01460008123003a076c4ad816b01fe01440b6862901f204fc066805d12d600c471e8551014a26e202ec2fd0ba5014600080e9003900060288000806b050c28b402187e600d2000c007000221141ad802101b20b9c58f8a21055a054c58640218002008460f8227003e1cfc911812110762fd201bcef7006d0086010805188061144000807b106e2e0410b40478e8a08ac48e84910ba2354c3f4900d223100860108003108a036482682e6806f1ccc59a40218aee000600080f50042011a019c5c9019216b2010ca21000e0004019802105f20462019c0510002007c01080f5006e2112000c0010042211458b836115da445406c40018066000402e40438b9203241394001908a00841b080430002018c0534043908a00cc010800101b244541b0815b00862bd2000c0010065018e1fe886717b901762288001163d014605880208067001c58c8217000e2c64010884506c22bbc0588037003d008601980f50042011e8e480f28083) (ReplayFast.packedGroup 6 0x54202bc005005e2e1c01580571cea054202bc005102a00cc02683f71bea015c73f8da5014e09e202cc03f000900be002802f07ee016412680cc80b301341fb805901950006043800081ab079400040d38266000204bc097000103461eb8000819f1ebc00040cd8e160002065c809000103260728000818f238c00040c3a0ee000205ec947000102ee286800080f301e400040b986960002017c02f000102de67d8000816b0d0400040b390ca0002058c1cb0001022e0458000815f1a3400040ad8d7a0002055d0a50001029e1798000814b1f7400040a3a28a0002050d1110001027e8e08000813b3794000409b825e000204cc09d00010256535800081274194000408f9ec60002046cc350001020e6638000810330f4000407186ce0002032c3070001018e19d800080ab0cf4000405386120002026c3cd000101161028000807b07f4000403386d20002015ca2100090086000855d060e1a447f48da5227a21ac1a9400580020014015802100e20096012806480430084000884506b60014031802a80430004422802106b600cc015c001000a0084422802b080601341ad803d118a01c402f87ed0166038c2199111108615142db87dd097900f60008845004200ac0028cc7009a0d6c02d88430b6e0dfc08187dd0d2200a40718cf08057000482980048043000400283071832331c422835b080636948248d7310d5001601580210546001201dcafb06c62b92015c001004221141ad802b007a00ec097890d0dce4124018800502e2007a002c845000a00f4010803b06b6043402280010dca04bc021904910150116000884506b60014015803b004200f4097810d000200d42868043121a412491186e7020d00f601e803b008a03ac07085b9026900f601e82ad004100f60228001004200ac002884506b60f0c08680350a1a00042c583071f7a03ec90b814707de0cec23d8a8507761c6433280808043000401d802b000a211401e80890042011a01ec001222e00ec6fd80010056027407d921704222a14332852f10860ae402a813680770004422835b060e3d8c01d850d00a600f2030c55d0b822a22029c64b077900f6422802b007600041ad8033860e3d8c2868033000d00ee0158845007a0224002835b008e00ec39f8028808f006c42783630c3d00ee01c803b003602241ad855d10860424030807d126a1e5c57682751a3900f68b98000805700f4422835b01f2014c00083070e3600ac047804680a70004422803d060e0d6c2ae8f6304ca022a01ec57700020c1c07c8005078621141ad8053224e02543af820312fa0eec888837f184e11ec7d1803d07de1e0c3818a31189e21c409a4053800a047c07c8e7102a100a6000830703a900160008005012220c4010c1cb1085006e065836301e500160108845000a03cc1b180cb05ee0d6c04188d90156006c0148001060e1724029871b012e2702041c021008200160108001222e047400080d7000900ee580836315d500a601480008043020c010884506b6007400f803b001b0004022804d003a17240a287dd1c26023400684ff2222059c1a18290811b00042e481450fba01140268e1311b2401469385cb244624c48fc846d12190226585836315e9021631088d90036361434e87bd012633f433283ef0c9e4012041c00105ee008446c884506b60c1c00e804b808a02ac38d802b008f000404b910280732bfc1b18ae880430084421402b800235843584021805600e401087570096011c1bf4021908a01f41ad806100aa139c5768af514822ba456f861b0042287c37140218cd2186c3698c1b17c226447018269004230fc3878727049e268450585190ff101f61b185bf15fd01560008307108a0d6c002831301f6485c0a38a8500aa0fbc19d866507760554721406180020c1c2b2806122e6001c7b19111239e01bc15080e500eb1a1c8c0403980020c1c2db8765019200e4045854708f212d2015c8430056175a02fc32700be01d203dc4910aca1a2c2cc40758002231403a407780020d9c1838d0f2272048203ac36708060d2c3f68f1280d700041839165014101a600086e52489019e00083070fbe3a841b38cc7039220cc895819f0e7a3d82012c001118a331c01a850d00da192c2a285d5004a16a4362406580020d9c031c44f06950176829800080b7000446184030696331c22e8103036236fa01ec0010406411a007c00110b20d9c088875700960134007806b07c200f48fc84712446121c25c400f80020444025804d0eae216446c87b50a1a02b4007847b05de351425c405180a2000446c836700d606dc31f91f900b6488a028c0010222012c026875710b223643da850d001e02b431d847b05de02e428285250fe9012e00083670eae0c1c2c58140809300041b383070abe3d8c3da850d08fe19041814047800223dc1a085e6808b445c000404380020c1c1b380350a1a01b43858fbf187a040c6138fdb04063faa01dc00102220c1c1b385e1025e240482484a102e220fa01ac00106ce0c1c03483e122b6449c763402d80021574016403380020ef428184f6806339dc000402d8b821b1c544806d0a1900ae0008b250b7e45cc57140298baa058a00fc0010aca172439287dd04e5007646c80010aba17043638725003a488c1ff867d1a4e228c27c864b03f2473a00ec00110b20d9c2ae85c10d8e))) (q (q (ReplayFast.packedGroup 5 0x10c1f784e919f9002e00480010389002600589090011002e004800f0e82019c000800312b6004c0b681db0c5200240078065003615440b28669003a002c7f98da7003244d405f8a25026227544de86a90c4e069423080cf1ca23edc3da817107a205f2005c0010015007600780090e8201a400980c101621e9c04e401b8012003c3a086e50aca01da007c00f0036000c000801302da002441880b11fe602fc03880090aee00a40568614803701c403280090e960dac2b58831002615dc014807b21ae1a1c0578eb680270244004400f80020492006c0330b860082004c05b0006000400d800d12b600240098d1d001e076a00dc001003600744ad81230072002400086db009a2054017802b03b500e6000801312b50076000801b0246256c009800912d600740ed8051001900be000800300a605b43148da719fa289c1f789f90d410076000800500061b6c0b686291b4e33f45138a1f13f2306c3be8c6b04de0e641cb87ef2085006e024800d803a006c01780710019007600e802f05ee00cc46c80650095007600e802f8006000400d80e712b6076c30d86690002000c4ad8013027500ae40a804d00a6236403884b08037007c000800303b6006c03f816c8037019400d8071011e001c050806f05ea01d4064401b8abe027c05586410141001600081d0800703fc000c005007e000c00d802b0ade000c00283f7000100ae422835b000600140298095009a1ed402a80b5175d006e002804d005601c404a8079013617b463a401180a629cc026807107ee025403c80b7002231d4943803d22620cdc13c8431075e063c076400180560014029804d011a01c404a807901020334031803b002202ec03080b5224600f4064855d00020434508401180da01140494003800600ac079801101d616f409a401180060014008869702ae006c02980c70116192c068401b800600ac00d88448023000c015804080070164017802b008e000c0088005002f014c026809500e202dc1fb8c75022a15ec1d780d50151000e01780110d3a001402980330146182473f811507de005c24c873f069e0f0c3de8d1d11322d440018a30802300e401780050abe205401980111c9209c405940118abe205401880bd01861bac0a78010808f02c44214039800a205402b402f80b200bc01c88450056011c0444039908600e4043802f005602141bf4039908600bc01580390112211201cc087003a1a74017802b000a21141ad803900fa015c77b8c6715d900ee015803b1089021e0028815005e015a042c84506b6003202bc04d1bea15ec05b402f800a00fc002802f170e00cc015805710860dfc2de8af5010a) (ReplayFast.packedGroup 4 0x3400980071486005a006c071000e0064372801502e2006c006822d0132026a00dc237000d00660008005000e00240078003001625ac00a83ab01ce05c44ad88ed00e200a400c850702da15443108733144e287c4fc87ff0efa3254339866904da09ac26288d70e1e0f144d885391d9900660358006802b004c00a800700e21594014868719c203ec04d868e802b008c0034013802600040b6800700020024002800b0006159403880290d0e338407d813f093216b42db80e712b623b401381db018a3f343148e232131004e003807100521a1c730400da09200c2003c009000e003401280010012000c00380b9042213a43a781db0a760dca006c00d000e020c02e8103014a004c2e4867f1dd20052009c0010016000c00480e702461efc36d84e9000e1d3c0ed861b1cfa2e2c2998461067d0036005800101ce048c3df86db000e000400480030016001407c803309d21d3c032803f01061c6c006896b020605b404b85510c42076c01b80c5143e19ac3ff40078016000c00480010026001c091895b0f8e046c274802d02da18843998cfd144a0fbc6fc80cd04220dca009c01f000d003e0048003000213a2003c0090016000c000812312b61f1c0ed807300160024000810d0236048c4ad87c7006a02ec00380010012000c0ed816d0c52)) (q (ReplayFast.packedGroup 3 0x3400380050002039c004816d0c421b8c00983ab143e15444b587ff001611540ed400b8006001400580110cd60312004c00d000e36a43f5800880270044001800d0002003c005801302da18843718a251ce6039c68583ab037a070c5c58465145227643e287c30f7a00fc001800d0002001c008816d0c4225ac18284550572013c0ed813f016219ac54e4009801a001c000800b000600441d580e700120d1423081db0c362e2a009c001001e004c5128e730f7a039c7a18461001300340038009068a494406940138012000400580030022003400380e70b8a017c0ed40118e9e00360048007002a004c008800c8027) (ReplayFast.packedGroup 0 0x3400384dd001a00fc0018011001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476229 : (runProg 6 (evenMask 217) (s2476229,get4 s2476229 0) p2476229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h52 h53 h58 h59 h61 h64 h91 h96 h100 h107 h122 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476229 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2883 u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,Z3828,Z884,Z884⟩,(R u96 (R u91 Z1566 91) 96),Z2306⟩,⟨⟨(R u71 Z301 71),Z3194,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,Z3948,Z1057,Z1057⟩,Z1744,(R u107 Z2415 107)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3373,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨(R u57 Z1226 57),Z4041,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1950 70),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z688 7),Z3591,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1415,(R Z2138 u58 58),(R (R u53 Z2726 53) u61 61)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2907,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,Z3874,Z928,Z928⟩,(R u96 Z1622 96),Z2335⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3245,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),Z3974,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1831 100),Z2444⟩,⟨⟨Z560,Z3434,Z560,Z560⟩,⟨Z1274,Z4079,Z1274,Z1274⟩,(R u71 Z1993 71),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z732 71),Z3651,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1450 u61 61),(R u107 Z2200 107),Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3052,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z965,Z3903,Z965,Z965⟩,(R u1 Z1647 1),Z2360⟩,⟨⟨Z424,Z3298,Z424,Z424⟩,⟨(R u7 Z1129 7),Z3998,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1852,Z2474⟩,⟨⟨Z607,Z3486,Z607,Z607⟩,⟨(R Z1320 u122 122),Z4122,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u100 Z2043 100),Z2674⟩,⟨⟨(R u1 Z798 1),Z3713,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,(R u107 Z2250 107),(R u53 Z2808 53)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z3137 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1001,Z3927,Z1001,Z1001⟩,Z1693,Z2380⟩,⟨⟨Z459,Z3319,Z459,Z459⟩,⟨Z1176,Z4016,Z1176,Z1176⟩,(R u6 Z1914 6),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u6 Z650 6),Z3531,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1391,Z4150,Z1391,Z1391⟩,(R u121 Z2098 121),(R u100 Z2690 100)⟩,⟨⟨Z840,Z3778,Z840,Z840⟩,(R u96 Z1519 96),(R u100 Z2266 100),Z2838⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2888,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,Z3832,Z894,Z894⟩,(R u91 Z1571 91),Z2318⟩,⟨⟨(R u71 Z309 71),(R Z3205 u122 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1067 6),Z3958,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u107 (R u100 Z1774 100) 107),(R u107 Z2420 107)⟩,⟨⟨Z538,Z3380,Z538,Z538⟩,⟨(R u121 Z1249 121),Z4046,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1962 7),Z2573⟩,⟨⟨(R u7 Z701 7),Z3602,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1419 96),(R Z2143 u58 58),(R u53 Z2756 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2911,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z935 91),Z3878,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1626 96),Z2341⟩,⟨⟨(R u1 Z376 1),(R Z3258 u123 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1102 70),Z3978,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1836 100),(R Z2458 u64 64)⟩,⟨⟨Z576,Z3445,Z576,Z576⟩,⟨Z1283,Z4084,Z1283,Z1283⟩,(R u71 Z2000 71),(R Z2620 u59 59)⟩,⟨⟨Z752,Z3670,Z752,Z752⟩,Z1460,(R u107 Z2209 107),Z2792⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R (R Z3076 u52 52) u58 58) u59 59) u188 188),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z976 u52 52),Z3907,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1655 1),Z2365⟩,⟨⟨Z433,Z3302,Z433,Z433⟩,⟨(R u71 Z1144 71),Z4002,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u53 Z1869 53),Z2484⟩,⟨⟨Z618,Z3501,Z618,Z618⟩,⟨(R u91 Z1356 91),Z4136,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z2051,Z2678⟩,⟨⟨(R u1 Z806 1),Z3737,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1500,(R u107 (R u100 Z2254 100) 107),Z2812⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z3150 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1009,Z3933,Z1009,Z1009⟩,(R Z1715 u36 36),Z2385⟩,⟨⟨Z468,Z3327,Z468,Z468⟩,⟨(R u96 Z1191 96),Z4024,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u6 Z1921 6),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z661 70),Z3550,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1403 91),Z4155,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u121 (R u107 Z2106 107) 121),Z2695⟩,⟨⟨Z854,Z3784,Z854,Z854⟩,Z1525,Z2276,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2892,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z3839,Z898,Z898⟩,Z1576,Z2326⟩,⟨⟨(R u71 Z313 71),(R Z3210 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),Z3964,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u107 (R u100 Z1780 100) 107),(R u107 Z2425 107)⟩,⟨⟨Z549,Z3386,Z549,Z549⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4054,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1971 7),Z2586⟩,⟨⟨(R u71 Z717 71),Z3620,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1430,Z2158,(R u53 Z2760 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,Z3882,Z947,Z947⟩,(R u96 Z1634 96),Z2346⟩,⟨⟨(R u1 Z386 1),(R Z3263 u123 123),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1113 7),Z3982,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1842 100),Z2462⟩,⟨⟨Z580,Z3458,Z580,Z580⟩,⟨(R Z1294 u58 58),Z4089,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2005,Z2633⟩,⟨⟨Z772,Z3696,Z772,Z772⟩,Z1476,(R (R u107 Z2220 107) u123 123),Z2797⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3098,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z984,Z3917,Z984,Z984⟩,(R u65 Z1673 65),Z2369⟩,⟨⟨Z442,(R u96 Z3306 96),Z442,Z442⟩,⟨(R u71 Z1152 71),Z4008,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,Z2488⟩,⟨⟨(R Z627 u69 69),Z3510,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4140,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u57 Z2070 57),Z2682⟩,⟨⟨(R u65 Z824 65),Z3756,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1510 96),(R u107 (R u100 Z2258 100) 107),(R u53 Z2817 53)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),Z3937,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1722 100),Z2396⟩,⟨⟨Z474,Z3335,Z474,Z474⟩,⟨(R u96 Z1200 96),Z4029,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u70 Z1935 70),Z2541⟩,⟨⟨(R u70 Z670 70),Z3566,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u96 (R u91 Z1407 91) 96),Z4163,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,Z2119,(R u53 Z2706 53)⟩,⟨⟨Z863,Z3792,Z863,Z863⟩,Z1549,Z2287,(R Z2855 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2901,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z919 u27 27),Z3861,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1616 96),Z2330⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z3968,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u107 Z1789 107),Z2436⟩,⟨⟨Z553,Z3417,Z553,Z553⟩,⟨Z1269,Z4059,Z1269,Z1269⟩,(R u7 Z1977 7),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3641,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,(R Z2166 u122 122),Z2765⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2942 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z956,Z3886,Z956,Z956⟩,(R u96 Z1638 96),Z2356⟩,⟨⟨(R u65 Z411 65),(R u96 Z3294 96),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1122 7),Z3988,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1848 100),Z2466⟩,⟨⟨Z596,Z3472,Z596,Z596⟩,⟨Z1312,Z4117,Z1312,Z1312⟩,(R Z2033 u36 36),(R Z2642 u123 123)⟩,⟨⟨(R u96 Z784 96),Z3707,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1480,Z2235,(R Z2803 u117 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3102 u122 122) u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z995,Z3923,Z995,Z995⟩,(R u65 Z1682 65),Z2376⟩,⟨⟨Z451,(R u96 Z3310 96),Z451,Z451⟩,⟨Z1158,Z4012,Z1158,Z1158⟩,(R (R Z1903 u69 69) u117 117),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z638 6),Z3517,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4145,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u57 Z2083 57),Z2686⟩,⟨⟨(R u65 Z832 65),Z3762,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1514,Z2262,(R u53 Z2821 53)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3184 u58 58) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3944,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u100 Z1730 100),Z2411⟩,⟨⟨(R u107 Z507 107),Z3351,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1212,Z4034,Z1212,Z1212⟩,(R u70 Z1944 70),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u70 Z677 70),Z3581,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u91 Z1411 91),Z4167,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2126,(R u53 Z2713 53)⟩,⟨⟨Z876,Z3806,Z876,Z876⟩,(R u96 Z1562 96),(R Z2301 u61 61),Z2869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z2884 u52 52) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z886,Z3829,Z886,Z886⟩,(R u96 (R u91 Z1567 91) 96),Z2309⟩,⟨⟨(R u71 Z302 71),Z3198,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1060 6),Z3951,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1746,Z2416⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3375,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨(R u57 Z1234 57),Z4042,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1951 70),Z2568⟩,⟨⟨(R u7 Z694 7),Z3593,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1416,(R Z2140 u58 58),Z2753⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z929 91),Z3875,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1623 96),Z2336⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3246,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),Z3975,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1832 100),Z2446⟩,⟨⟨Z561,Z3437,Z561,Z561⟩,⟨Z1275,Z4081,Z1275,Z1275⟩,(R u71 Z1994 71),(R Z2617 u52 52)⟩,⟨⟨Z735,Z3661,Z735,Z735⟩,(R Z1451 u61 61),(R u107 Z2201 107),Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64) u188 188),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z973 u52 52),Z3904,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1649 1),Z2361⟩,⟨⟨Z425,(R u96 Z3299 96),Z425,Z425⟩,⟨(R u7 Z1130 7),Z3999,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u53 Z1858 53),Z2476⟩,⟨⟨Z609,Z3488,Z609,Z609⟩,⟨(R Z1321 u122 122),Z4132,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2045,Z2675⟩,⟨⟨(R u1 Z800 1),Z3715,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1490,(R u107 (R u100 Z2251 100) 107),(R u53 Z2809 53)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z3138 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1002,Z3928,Z1002,Z1002⟩,Z1698,Z2381⟩,⟨⟨Z460,Z3320,Z460,Z460⟩,⟨(R Z1184 u32 32),Z4018,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1915 6),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u6 Z651 6),Z3534,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1395,Z4151,Z1395,Z1395⟩,(R u121 Z2100 121),Z2691⟩,⟨⟨Z845,Z3780,Z845,Z845⟩,(R u96 Z1520 96),(R u100 Z2267 100),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2889,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,Z3833,Z895,Z895⟩,(R u91 Z1572 91),Z2323⟩,⟨⟨(R u71 Z310 71),(R Z3206 u122 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1069 6),Z3961,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1775 100),(R u107 Z2421 107)⟩,⟨⟨Z539,Z3382,Z539,Z539⟩,⟨(R u121 Z1251 121),Z4047,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1965 7),Z2579⟩,⟨⟨(R u7 Z704 7),Z3610,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1420 96),Z2148,(R u53 Z2757 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z937,Z3879,Z937,Z937⟩,(R u96 Z1627 96),Z2342⟩,⟨⟨(R u1 Z377 1),(R Z3259 u123 123),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1103 70),Z3979,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1837 100),(R Z2459 u64 64)⟩,⟨⟨Z577,Z3446,Z577,Z577⟩,⟨(R Z1291 u58 58),Z4086,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2002 71),Z2623⟩,⟨⟨(R Z760 u32 32),Z3689,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1462,(R u107 Z2214 107),Z2793⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R (R Z3078 u52 52) u58 58) u64 64) u188 188),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z977 u52 52),Z3908,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1658 1),Z2366⟩,⟨⟨Z434,(R u96 Z3303 96),Z434,Z434⟩,⟨(R u71 Z1146 71),Z4003,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1874 u5 5),Z2485⟩,⟨⟨Z619,Z3505,Z619,Z619⟩,⟨(R u91 Z1360 91),Z4137,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u100 Z2054 100),(R u100 Z2679 100)⟩,⟨⟨(R u1 Z811 1),Z3739,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1502 u32 32),(R u107 Z2255 107),Z2813⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3155 u117 117),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u53 Z1013 53),Z3934,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R Z1716 u36 36),Z2386⟩,⟨⟨Z469,Z3328,Z469,Z469⟩,⟨(R u96 Z1194 96),Z4025,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1923 6),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z664 70),Z3551,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1404 91),Z4156,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u121 Z2107 121),(R u53 Z2701 53)⟩,⟨⟨Z856,Z3786,Z856,Z856⟩,Z1526,Z2278,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2895,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z3840,Z902,Z902⟩,(R u91 Z1578 91),Z2327⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3211,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),Z3965,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u107 Z1783 107),(R u107 Z2427 107)⟩,⟨⟨Z550,Z3388,Z550,Z550⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4055,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1973 7),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3632,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1431,Z2161,(R u53 Z2761 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z2939 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z951,Z3883,Z951,Z951⟩,(R u96 Z1635 96),Z2348⟩,⟨⟨(R u65 Z396 65),Z3291,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1116 7),Z3983,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1844 100),Z2463⟩,⟨⟨Z584,Z3469,Z584,Z584⟩,⟨(R Z1295 u58 58),Z4114,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2011,Z2636⟩,⟨⟨(R u96 Z775 96),Z3697,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1477,(R (R u107 Z2221 107) u123 123),(R Z2800 u117 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3099 u122 122) u123 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z986,Z3918,Z986,Z986⟩,(R u65 Z1675 65),Z2371⟩,⟨⟨Z443,Z3307,Z443,Z443⟩,⟨(R u71 Z1153 71),Z4009,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1889,(R u57 Z2490 57)⟩,⟨⟨(R Z628 u69 69),Z3512,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4141,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u57 Z2072 57),(R u100 Z2683 100)⟩,⟨⟨(R u65 Z826 65),Z3758,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1511 96),(R u107 Z2259 107),(R u53 Z2818 53)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z3938,Z1032,Z1032⟩,Z1724,Z2398⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3337,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,⟨Z1202,Z4030,Z1202,Z1202⟩,(R u70 Z1938 70),Z2547⟩,⟨⟨(R u70 Z673 70),Z3568,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u96 (R u91 Z1408 91) 96),Z4164,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,Z2121,(R u53 Z2707 53)⟩,⟨⟨Z868,Z3801,Z868,Z868⟩,Z1550,Z2291,(R Z2856 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2903,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z924 u27 27),Z3866,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 Z1617 96),Z2332⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),Z3971,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1826 100),Z2437⟩,⟨⟨Z554,Z3425,Z554,Z554⟩,⟨Z1270,Z4060,Z1270,Z1270⟩,(R u7 Z1978 7),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3642,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1440,(R Z2167 u122 122),Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z2943 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z959,Z3896,Z959,Z959⟩,(R u96 Z1639 96),Z2357⟩,⟨⟨(R u65 Z412 65),Z3295,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1124 7),Z3993,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1849 100),Z2468⟩,⟨⟨Z599,Z3477,Z599,Z599⟩,⟨(R Z1317 u122 122),Z4119,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z2034 u36 36),(R Z2644 u123 123)⟩,⟨⟨Z787,Z3708,Z787,Z787⟩,Z1481,Z2236,(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3103 u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z998,Z3924,Z998,Z998⟩,(R u65 Z1684 65),Z2377⟩,⟨⟨Z453,Z3311,Z453,Z453⟩,⟨Z1163,Z4013,Z1163,Z1163⟩,Z1905,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u6 Z642 6),Z3519,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1375,Z4146,Z1375,Z1375⟩,(R Z2086 u43 43),(R u100 Z2687 100)⟩,⟨⟨(R u65 Z834 65),Z3763,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1516,(R u100 Z2263 100),Z2823⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3186,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z1054 u69 69) u117 117),Z3945,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u100 Z1731 100),Z2412⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3352,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,⟨Z1216,Z4037,Z1216,Z1216⟩,(R u70 Z1946 70),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u70 Z679 70),Z3582,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1412 96),Z2128,(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z878,Z3823,Z878,Z878⟩,(R u96 Z1563 96),(R Z2302 u61 61),(R (R Z2880 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z2885 u52 52) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z889,Z3830,Z889,Z889⟩,(R u96 Z1569 96),Z2311⟩,⟨⟨(R u71 Z303 71),Z3200,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1063 6),Z3952,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1768 u36 36) u43 43),Z2418⟩,⟨⟨Z527,Z3376,Z527,Z527⟩,⟨(R u57 Z1235 57),Z4044,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1952,Z2570⟩,⟨⟨(R u7 Z695 7),Z3595,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,(R Z2141 u58 58),(R u53 Z2754 53)⟩⟩,⟨⟨⟨Z35,Z2909,Z35,Z35⟩,⟨Z931,Z3876,Z931,Z931⟩,(R u96 Z1624 96),Z2339⟩,⟨⟨Z368,Z3247,Z368,Z368⟩,⟨(R u70 Z1099 70),Z3976,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1833 100),(R Z2456 u64 64)⟩,⟨⟨Z567,Z3441,Z567,Z567⟩,⟨Z1277,Z4082,Z1277,Z1277⟩,(R u71 Z1997 71),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z739,Z3663,Z739,Z739⟩,(R Z1453 u61 61),(R u107 Z2203 107),Z2790⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) u188 188),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z974 u52 52),Z3905,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1650 1),Z2362⟩,⟨⟨Z428,(R u96 Z3300 96),Z428,Z428⟩,⟨(R u71 Z1139 71),Z4000,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u53 Z1860 53),Z2482⟩,⟨⟨Z612,Z3491,Z612,Z612⟩,⟨(R u91 Z1351 91),Z4133,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u100 Z2048 100),(R u100 Z2676 100)⟩,⟨⟨(R u1 Z802 1),Z3733,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1491,(R u107 Z2252 107),(R u53 Z2810 53)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z3143 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1003,Z3931,Z1003,Z1003⟩,Z1701,Z2382⟩,⟨⟨Z463,Z3321,Z463,Z463⟩,⟨(R Z1187 u32 32),Z4021,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1918 6),(R u121 Z2516 121)⟩,⟨⟨(R u6 Z653 6),Z3545,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1400 u27 27) u32 32),Z4152,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,(R u121 (R u107 Z2102 107) 121),(R u100 Z2692 100)⟩,⟨⟨Z847,Z3782,Z847,Z847⟩,(R u96 Z1522 96),Z2268,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2890,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,Z3835,Z896,Z896⟩,(R u91 Z1573 91),Z2324⟩,⟨⟨(R u71 Z311 71),(R Z3207 u122 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1071 6),Z3962,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u107 (R u100 Z1777 100) 107),Z2422⟩,⟨⟨Z540,Z3384,Z540,Z540⟩,⟨(R u121 Z1252 121),Z4049,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1967 7),Z2580⟩,⟨⟨(R u7 Z706 7),Z3611,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,Z2150,(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z939 91),Z3880,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1629 96),Z2343⟩,⟨⟨(R u1 Z379 1),(R Z3260 u123 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1105,Z3980,Z1105,Z1105⟩,(R u100 Z1839 100),(R Z2460 u64 64)⟩,⟨⟨Z578,Z3454,Z578,Z578⟩,⟨(R Z1292 u58 58),Z4087,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2003 71),Z2624⟩,⟨⟨(R u96 Z768 96),Z3690,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1468,(R (R u107 Z2217 107) u123 123),Z2794⟩⟩,⟨⟨⟨Z188,Z3095,Z188,Z188⟩,⟨Z978,Z3911,Z978,Z978⟩,(R u1 Z1659 1),Z2367⟩,⟨⟨Z437,Z3304,Z437,Z437⟩,⟨(R u71 Z1148 71),Z4004,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1879,Z2486⟩,⟨⟨Z622,Z3508,Z622,Z622⟩,⟨(R u91 Z1362 91),Z4138,(R u91 Z1362 91),(R u91 Z1362 91)⟩,Z2061,Z2680⟩,⟨⟨Z814,Z3746,Z814,Z814⟩,(R u96 Z1508 96),(R u107 Z2256 107),Z2814⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3158,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u53 Z1019 53),Z3935,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u100 Z1720 100),Z2390⟩,⟨⟨Z471,Z3331,Z471,Z471⟩,⟨Z1196,Z4026,Z1196,Z1196⟩,(R u6 Z1924 6),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z667 70),Z3563,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1405 91),Z4157,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u121 Z2109 121),(R u53 Z2703 53)⟩,⟨⟨Z858,Z3787,Z858,Z858⟩,Z1532,Z2280,(R Z2853 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2896,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z3841,Z905,Z905⟩,(R u91 Z1579 91),Z2328⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3231,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z3966,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1784,Z2432⟩,⟨⟨Z551,Z3390,Z551,Z551⟩,⟨(R u121 Z1260 121),Z4056,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1974 7),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3633,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1433,(R Z2164 u122 122),(R u53 Z2762 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2940 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z952,Z3884,Z952,Z952⟩,(R u96 Z1636 96),Z2351⟩,⟨⟨(R u65 Z399 65),Z3292,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1118 7),Z3984,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1846 100),Z2464⟩,⟨⟨Z587,Z3470,Z587,Z587⟩,⟨Z1306,Z4115,Z1306,Z1306⟩,Z2019,Z2639⟩,⟨⟨(R u96 Z777 96),Z3701,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1478,(R (R u107 Z2222 107) u123 123),(R Z2801 u117 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3100 u122 122) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z989,Z3921,Z989,Z989⟩,(R u65 Z1676 65),Z2372⟩,⟨⟨Z448,(R u96 Z3308 96),Z448,Z448⟩,⟨(R u71 Z1155 71),Z4010,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1901 u69 69) u117 117),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R Z631 u69 69),Z3514,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4143,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u57 Z2074 57),Z2684⟩,⟨⟨(R u65 Z828 65),Z3759,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1512,(R u100 Z2260 100),(R u53 Z2819 53)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3182 u61 61) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1035,Z3942,Z1035,Z1035⟩,Z1725,(R u107 Z2409 107)⟩,⟨⟨(R u91 Z503 91),Z3339,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u96 Z1204 96),Z4031,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u70 Z1940 70),Z2548⟩,⟨⟨(R u70 Z674 70),Z3569,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u91 Z1409 91),Z4165,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2122,(R u53 Z2710 53)⟩,⟨⟨Z873,Z3803,Z873,Z873⟩,(R (R Z1555 u27 27) u32 32),(R Z2297 u61 61),(R Z2858 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2904,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z3868,Z925,Z925⟩,(R u96 Z1619 96),Z2333⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),Z3972,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1827 100),Z2439⟩,⟨⟨Z555,Z3427,Z555,Z555⟩,⟨Z1271,Z4061,Z1271,Z1271⟩,(R u71 Z1988 71),Z2594⟩,⟨⟨(R u71 Z729 71),Z3644,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1442,(R Z2168 u122 122),Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z962,Z3900,Z962,Z962⟩,Z1640,Z2358⟩,⟨⟨Z417,Z3296,Z417,Z417⟩,⟨(R u7 Z1126 7),Z3994,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1850 100),Z2469⟩,⟨⟨(R Z601 u5 5),Z3481,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1318 u122 122),Z4120,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u100 Z2038 100),(R Z2645 u123 123)⟩,⟨⟨Z792,Z3710,Z792,Z792⟩,Z1486,Z2239,Z2806⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3104 u122 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z999,Z3925,Z999,Z999⟩,(R u65 Z1685 65),Z2378⟩,⟨⟨Z454,Z3317,Z454,Z454⟩,⟨Z1164,Z4014,Z1164,Z1164⟩,(R u6 Z1909 6),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z644 6),Z3521,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1389,Z4147,Z1389,Z1389⟩,(R u121 (R u107 Z2093 107) 121),Z2688⟩,⟨⟨(R u65 Z835 65),Z3775,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1517,(R u100 Z2264 100),Z2824⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3187,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1055 u69 69) u117 117),Z3946,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u100 Z1733 100),(R u107 Z2413 107)⟩,⟨⟨(R u91 Z512 91),Z3353,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u57 Z1223 57),Z4039,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1947 70),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z682,Z3585,Z682,Z682⟩,(R u96 Z1413 96),Z2130,(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z880,Z3826,Z880,Z880⟩,(R u96 Z1564 96),Z2303,(R (R Z2881 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2887,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z892,Z3831,Z892,Z892⟩,(R u96 Z1570 96),Z2315⟩,⟨⟨(R u71 Z308 71),Z3204,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1065 6),Z3957,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1773 100),(R u107 Z2419 107)⟩,⟨⟨Z537,Z3378,Z537,Z537⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4045,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1958,Z2571⟩,⟨⟨(R u7 Z700 7),Z3596,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1418 96),(R Z2142 u58 58),(R u53 Z2755 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2910,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z933 91),Z3877,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1625 96),Z2340⟩,⟨⟨(R u1 Z373 1),Z3257,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1100 70),Z3977,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1835 100),Z2457⟩,⟨⟨Z574,Z3443,Z574,Z574⟩,⟨Z1280,Z4083,Z1280,Z1280⟩,(R u71 Z1999 71),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z746,Z3668,Z746,Z746⟩,(R Z1454 u61 61),(R u107 Z2205 107),Z2791⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z975 u52 52),Z3906,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1653 1),Z2363⟩,⟨⟨Z431,Z3301,Z431,Z431⟩,⟨(R u71 Z1142 71),Z4001,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u53 Z1866 53),Z2483⟩,⟨⟨Z616,Z3500,Z616,Z616⟩,⟨(R u91 Z1353 91),Z4134,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u100 Z2049 100),Z2677⟩,⟨⟨(R u1 Z804 1),Z3735,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1499,(R u107 Z2253 107),Z2811⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z3144 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1004,Z3932,Z1004,Z1004⟩,Z1710,Z2384⟩,⟨⟨Z466,Z3323,Z466,Z466⟩,⟨(R Z1189 u32 32),Z4023,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u6 Z1920 6),(R u121 Z2522 121)⟩,⟨⟨Z656,Z3546,Z656,Z656⟩,⟨(R u96 (R u91 Z1402 91) 96),Z4154,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,(R u121 (R u107 Z2104 107) 121),(R u100 Z2693 100)⟩,⟨⟨Z849,Z3783,Z849,Z849⟩,(R u96 Z1523 96),(R u100 Z2269 100),Z2841⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2891,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z897,Z3837,Z897,Z897⟩,Z1575,Z2325⟩,⟨⟨(R u71 Z312 71),(R Z3209 u122 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1073 6),Z3963,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1778 100),Z2424⟩,⟨⟨Z542,Z3385,Z542,Z542⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4052,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1968 7),Z2583⟩,⟨⟨(R u71 Z714 71),Z3613,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,Z2154,(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z942 91),Z3881,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1632 96),Z2345⟩,⟨⟨(R u1 Z385 1),(R Z3262 u123 123),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1110,Z3981,Z1110,Z1110⟩,(R u100 Z1841 100),(R Z2461 u64 64)⟩,⟨⟨Z579,Z3456,Z579,Z579⟩,⟨(R Z1293 u58 58),Z4088,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2004 71),Z2627⟩,⟨⟨(R u96 Z771 96),Z3691,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1475,(R (R u107 Z2219 107) u123 123),Z2796⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3096,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z980,Z3912,Z980,Z980⟩,(R u65 Z1670 65),Z2368⟩,⟨⟨Z440,(R u96 Z3305 96),Z440,Z440⟩,⟨(R u71 Z1150 71),Z4007,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,Z2487⟩,⟨⟨Z625,Z3509,Z625,Z625⟩,⟨(R u91 Z1365 91),Z4139,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2064,(R u100 Z2681 100)⟩,⟨⟨(R u65 Z821 65),Z3749,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1509 96),(R u107 (R u100 Z2257 100) 107),Z2815⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u53 Z1022 53),Z3936,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u100 Z1721 100),Z2392⟩,⟨⟨Z472,Z3333,Z472,Z472⟩,⟨(R u96 Z1198 96),Z4028,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u6 Z1925 6),(R Z2537 u117 117)⟩,⟨⟨(R u70 Z668 70),Z3564,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u96 (R u91 Z1406 91) 96),Z4162,(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,Z2117,(R u53 Z2704 53)⟩,⟨⟨Z860,Z3789,Z860,Z860⟩,Z1534,Z2283,(R Z2854 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2898,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,Z3854,Z911,Z911⟩,(R u96 Z1615 96),Z2329⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1079,Z3967,Z1079,Z1079⟩,(R u107 Z1786 107),Z2435⟩,⟨⟨Z552,Z3415,Z552,Z552⟩,⟨(R u121 Z1261 121),Z4057,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1976 7),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3635,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1434,Z2165,Z2764⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2941 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z953,Z3885,Z953,Z953⟩,(R u96 Z1637 96),Z2354⟩,⟨⟨(R u65 Z405 65),Z3293,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),Z3987,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1847 100),Z2465⟩,⟨⟨Z590,Z3471,Z590,Z590⟩,⟨Z1309,Z4116,Z1309,Z1309⟩,Z2025,(R Z2641 u123 123)⟩,⟨⟨(R u96 Z781 96),Z3703,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1479,Z2223,(R Z2802 u117 117)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3101 u122 122) u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z993,Z3922,Z993,Z993⟩,(R u65 Z1679 65),Z2374⟩,⟨⟨Z450,(R u96 Z3309 96),Z450,Z450⟩,⟨(R u71 Z1156 71),Z4011,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1902 u69 69) u117 117),(R u57 Z2496 57)⟩,⟨⟨Z633,Z3515,Z633,Z633⟩,⟨(R (R u91 Z1373 91) u123 123),Z4144,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u57 Z2081 57),(R u100 Z2685 100)⟩,⟨⟨(R u65 Z830 65),Z3760,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,Z2261,(R u53 Z2820 53)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3183 u58 58) u61 61),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1041,Z3943,Z1041,Z1041⟩,Z1727,Z2410⟩,⟨⟨(R u91 Z506 91),Z3341,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u96 Z1207 96),Z4032,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u70 Z1941 70),Z2560⟩,⟨⟨(R u70 Z676 70),Z3570,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u91 Z1410 91),Z4166,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2124,(R u53 Z2712 53)⟩,⟨⟨Z875,Z3805,Z875,Z875⟩,(R u96 (R u91 Z1561 91) 96),(R Z2299 u61 61),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2906,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z926 91),Z3873,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1621 96),Z2334⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1093 70),Z3973,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1828 100),Z2440⟩,⟨⟨Z556,Z3433,Z556,Z556⟩,⟨Z1272,Z4062,Z1272,Z1272⟩,(R u71 Z1991 71),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z730 71),Z3645,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1445,(R Z2169 u122 122),Z2768⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z963,Z3902,Z963,Z963⟩,(R u1 Z1644 1),Z2359⟩,⟨⟨Z421,(R u96 Z3297 96),Z421,Z421⟩,⟨(R u7 Z1127 7),Z3997,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1851 100),Z2470⟩,⟨⟨(R Z602 u5 5),Z3483,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1319 u122 122),Z4121,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u100 Z2042 100),(R Z2646 u123 123)⟩,⟨⟨(R u1 Z795 1),Z3712,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,Z2242,(R u53 Z2807 53)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z3132 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1000,Z3926,Z1000,Z1000⟩,Z1687,Z2379⟩,⟨⟨Z457,Z3318,Z457,Z457⟩,⟨Z1170,Z4015,Z1170,Z1170⟩,(R u6 Z1912 6),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z647 6),Z3524,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1390,Z4149,Z1390,Z1390⟩,(R u121 Z2096 121),(R u100 Z2689 100)⟩,⟨⟨(R u65 Z837 65),Z3776,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1518 96),Z2265,Z2837⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3192,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z1056 u69 69) u117 117),Z3947,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1736,(R u107 Z2414 107)⟩,⟨⟨(R u107 Z513 107),Z3372,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u57 Z1225 57),Z4040,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1949 70),(R Z2566 u58 58)⟩,⟨⟨Z686,Z3589,Z686,Z686⟩,(R u96 Z1414 96),Z2132,(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z882,Z3827,Z882,Z882⟩,(R u96 (R u91 Z1565 91) 96),Z2305,(R Z2882 u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476229 ok2476229)
