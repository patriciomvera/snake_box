import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211569) (lf 155653) (lf 155653)) (node (lf 96218878664867) (lf 136351522422836) (lf 96218878664867) (lf 96218878664867)) (lf 127008023060679) (lf 123710025212121)) (node (node (lf 1695879) (lf 3391835) (lf 1695879) (lf 1695879)) (node (lf 3959840787) (lf 138552827412566) (lf 3959840787) (lf 3959840787)) (lf 8707854109071898132676) (lf 16712016101)) (node (node (lf 14563942549) (lf 1106053) (lf 14563942549) (lf 14563942549)) (lf 11584834534455803985946) (lf 47834326425623) (lf 131407411994799)) (node (node (lf 15101075617) (lf 16643981319) (lf 15101075617) (lf 15101075617)) (lf 106115691389089) (lf 68725718556701) (lf 8523849849))) (node (node (node (lf 73733) (lf 3359035) (lf 73733) (lf 73733)) (node (lf 7315234853) (lf 12886425658) (lf 7315234853) (lf 7315234853)) (lf 1477220814650114056) (lf 7181475939)) (node (node (lf 3422724115) (lf 3506533) (lf 3422724115) (lf 3422724115)) (node (lf 103366442524820) (lf 128658162139236) (lf 103366442524820) (lf 103366442524820)) (lf 16040714443) (lf 13355938164705535475754)) (node (node (lf 120407194820755) (lf 14228168788) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472891) (lf 136903762043093) (lf 1071986469257216176)) (node (node (lf 55528088969251) (lf 13422362641) (lf 55528088969251) (lf 55528088969251)) (lf 6644342851) (lf 139103322218701) (lf 3449251))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 15033958496) (lf 3154468903) (lf 3154468903)) (lf 58829979639883) (lf 1603340847750348836)) (node (node (lf 12147925139) (lf 3285391) (lf 12147925139) (lf 12147925139)) (lf 105015642742935) (lf 8265082710607389065360) (lf 15906726117)) (node (node (lf 12684894365) (lf 16912523388) (lf 12684894365) (lf 12684894365)) (lf 1564735) (lf 16711950553) (lf 136904768684216)) (node (node (lf 56627600613411) (lf 16643981329) (lf 56627600613411) (lf 56627600613411)) (lf 55530505183301) (lf 53332690001951) (lf 3244303))) (node (node (node (lf 1679517) (lf 3178833) (lf 1679517) (lf 1679517)) (node (lf 8781505959783715651750) (lf 139651399532616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497035) (lf 1612349146650951718)) (node (node (lf 12282159251) (lf 3219847) (lf 12282159251) (lf 12282159251)) (lf 136902151184567) (lf 1531274456545771540) (lf 61030076833839)) (node (node (lf 14966595743) (lf 13422362631) (lf 14966595743) (lf 14966595743)) (lf 106115691372703) (lf 999920078253801626) (lf 68726792364093)) (node (node (lf 22542605918217) (lf 15435874344) (lf 22542605918217) (lf 22542605918217)) (lf 8412670172895966150788) (lf 140202833862863) (lf 3391779)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 837765199746654370) (lf 12886392886) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023109831) (lf 123710025179297)) (node (node (lf 927837191354318982) (lf 3539291) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 31339638579221) (lf 126458467762266) (lf 31339638579221) (lf 31339638579221)) (lf 6375989323) (lf 1117020816129425608)) (node (node (lf 972878684649324680) (lf 1187973) (lf 972878684649324680) (lf 972878684649324680)) (lf 1548349) (lf 1540278906820018198) (lf 16040960233)) (node (node (lf 6644080675) (lf 17046683655) (lf 6644080675) (lf 6644080675)) (lf 106115557105825) (lf 123709890978005) (lf 211114689265784))) (node (node (node (lf 1122437) (lf 3506491) (lf 1122437) (lf 1122437)) (node (lf 12684992683) (lf 119859250413626) (lf 12684992683) (lf 12684992683)) (lf 128106595147973) (lf 6913024067)) (node (node (lf 3422773267) (lf 3424615) (lf 3422773267) (lf 3422773267)) (node (lf 1499191) (lf 128658296356966) (lf 1499191) (lf 1499191)) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 1286173) (lf 14630821978) (lf 1286173) (lf 1286173)) (lf 106115557138605) (lf 15101272279) (lf 811091)) (node (node (lf 55528894308389) (lf 14362001425) (lf 55528894308389) (lf 55528894308389)) (lf 97322144410151951708749891) (lf 9298167940976811344076) (lf 3383707))) (node (node (node (lf 237585) (lf 3342663) (lf 237585) (lf 237585)) (node (lf 7449600047) (lf 16644571256) (lf 7449600047) (lf 7449600047)) (lf 12175328519692063703115) (lf 130307497435301)) (node (node (lf 12147990677) (lf 3391859) (lf 12147990677) (lf 12147990677)) (lf 855785096552431766) (lf 5704933395) (lf 139104127639781)) (node (node (lf 14832607389) (lf 1187847) (lf 14832607389) (lf 14832607389)) (lf 69823216705583) (lf 51133398278219) (lf 2072763)) (node (node (lf 30239724199971) (lf 17046683665) (lf 30239724199971) (lf 30239724199971)) (lf 97926681079912863791333380) (lf 69825364451407) (lf 3178773))) (node (node (node (lf 385041) (lf 3391829) (lf 385041) (lf 385041)) (node (lf 11879702701) (lf 125358553464916) (lf 11879702701) (lf 11879702701)) (lf 7315497029) (lf 131407143297191)) (node (node (lf 14429905047) (lf 3441021) (lf 14429905047) (lf 14429905047)) (lf 16711622837) (lf 121510599237829) (lf 69826438291503)) (node (node (lf 12819095703) (lf 14362001415) (lf 12819095703) (lf 12819095703)) (lf 140200551866551) (lf 68725987057755) (lf 16980353213)) (node (node (lf 89462576903014139050622984) (lf 17046683688) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56629748359235) (lf 122610245099679) (lf 3375401)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 119858981978166) (lf 1417261) (lf 1417261)) (lf 8486466157489772093574) (lf 123709890896033)) (node (node (lf 401425) (lf 3342687) (lf 401425) (lf 401425)) (node (lf 33538661720085) (lf 139652607492186) (lf 33538661720085) (lf 33538661720085)) (lf 7449862223) (lf 61030211084331)) (node (node (lf 50031738724379) (lf 12214255621) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860077) (lf 122609976533143) (lf 16040927409)) (node (node (lf 6644129827) (lf 12080021521) (lf 6644129827) (lf 6644129827)) (lf 869299194305118368) (lf 121510733455565) (lf 3187075))) (node (node (node (lf 73735) (lf 3162431) (lf 73735) (lf 73735)) (node (lf 12684992677) (lf 128655343566906) (lf 12684992677) (lf 12684992677)) (lf 128106595131529) (lf 1876069)) (node (node (lf 84672462880915) (lf 3359083) (lf 84672462880915) (lf 84672462880915)) (node (lf 34638307581975) (lf 136355146301546) (lf 34638307581975) (lf 34638307581975)) (lf 12396644407632502292496) (lf 59930565189677)) (node (node (lf 4093878293) (lf 15301910628) (lf 4093878293) (lf 4093878293)) (lf 139101174472861) (lf 123709622493385) (lf 2039929)) (node (node (lf 125906229436579) (lf 15033171985) (lf 125906229436579) (lf 125906229436579)) (lf 111063963566275) (lf 9298154428528259072156) (lf 3178765))) (node (node (node (lf 9887797121271134814212) (lf 3490121) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12819243183) (lf 117661166649416) (lf 12819243183) (lf 12819243183)) (lf 129206375243971) (lf 129757741613220)) (node (node (lf 7822230220957683957892) (lf 3539315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524279136309) (lf 6107586627) (lf 16980484301)) (node (node (lf 2080595991) (lf 12080021511) (lf 2080595991) (lf 2080595991)) (lf 11732412989545260630046) (lf 50033349713947) (lf 1925339)) (node (node (lf 100617059360931) (lf 12482723880) (lf 100617059360931) (lf 100617059360931)) (lf 125908377182403) (lf 105784551419033653416149022) (lf 3211543))) (node (node (node (lf 385055) (lf 3539285) (lf 385055) (lf 385055)) (node (lf 3691421747) (lf 138552693194836) (lf 3691421747) (lf 3691421747)) (lf 14832738507) (lf 127558852591782)) (node (node (lf 7896026205551422750854) (lf 3383707) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638710399019) (lf 120960776315076) (lf 16040943823)) (node (node (lf 1297054836638056464) (lf 15033171975) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 9371810785588751548590) (lf 51133398294557) (lf 8523735103)) (node (node (lf 10920724719606218145800) (lf 109963242962996) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 56630687883331) (lf 8265145767599913156766) (lf 3162411)))) (node (node (node (node (lf 1597587) (lf 3473719) (lf 1597587) (lf 1597587)) (node (lf 3288703013) (lf 128655075131446) (lf 3288703013) (lf 3288703013)) (lf 40136939708425) (lf 1013431976714698912)) (node (node (lf 1450129) (lf 3375461) (lf 1450129) (lf 1450129)) (node (lf 11363464594523139899412) (lf 136354475212896) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966989007) (lf 61030076801099)) (node (node (lf 10404368998033204142098) (lf 1572997) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11658900734477227884572) (lf 999917878962077846) (lf 15906513073)) (node (node (lf 11476983971) (lf 12482723857) (lf 11476983971) (lf 11476983971)) (lf 1597507) (lf 139103053766813) (lf 3260675))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 13423345736) (lf 1433647) (lf 1433647)) (lf 8560226109437932765320) (lf 1603340847750594628)) (node (node (lf 46732801187861) (lf 3506539) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437260579666835849238) (lf 139654620758136) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 123709085556937) (lf 68726792429613)) (node (node (lf 10537361557) (lf 15704563818) (lf 10537361557) (lf 10537361557)) (lf 9298023808194401697964) (lf 14564368585) (lf 16712007864)) (node (node (lf 1026919682161262724) (lf 15435874321) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 46734412128323) (lf 53332690034767) (lf 3293453))) (node (node (node (lf 1286277) (lf 3293515) (lf 1286277) (lf 1286277)) (node (lf 16040452267) (lf 126457259802696) (lf 16040452267) (lf 16040452267)) (lf 1053955576194228418) (lf 56631493189671)) (node (node (lf 47832447049751) (lf 3449251) (lf 47832447049751) (lf 47832447049751)) (lf 106115288719541) (lf 51132995624981) (lf 9298226494919463764140)) (node (node (lf 6375858207) (lf 12482723847) (lf 6375858207) (lf 6375858207)) (lf 106115691405487) (lf 12765561280206010400794) (lf 2072701)) (node (node (lf 819750800901554310) (lf 14362001448) (lf 819750800901554310) (lf 819750800901554310)) (lf 125908377247941) (lf 123710025195679) (lf 3277083))) (node (node (node (lf 1433745) (lf 3473751) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 125358687682646) (lf 3959873587) (lf 3959873587)) (lf 15906513101) (lf 128108608659657)) (node (node (lf 14563942551) (lf 3178881) (lf 14563942551) (lf 14563942551)) (lf 34638576115755) (lf 990910679573102740) (lf 16040911023)) (node (node (lf 123708011454623) (lf 15435874311) (lf 123708011454623) (lf 123708011454623)) (lf 106115691421881) (lf 68725987057749) (lf 17114718399)) (node (node (lf 58827831877675) (lf 123157382692916) (lf 58827831877675) (lf 58827831877675)) (lf 118210990497987) (lf 9371950412022486253726) (lf 3391789))))) (node (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 129204361732267) (lf 138550545711156) (lf 129204361732267) (lf 129204361732267)) (lf 118211393151171) (lf 123710025212113)) (node (node (lf 1433759) (lf 3440987) (lf 1433759) (lf 1433759)) (node (lf 92484965266054652776169490) (lf 139652339056726) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1695823) (lf 15638241481)) (node (node (lf 828750302433935496) (lf 139269) (lf 828750302433935496) (lf 828750302433935496)) (lf 11584825526706189451290) (lf 52232641372183) (lf 140203773452495)) (node (node (lf 8265006124671624773776) (lf 16644104312) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691323553) (lf 105180088500219139439820828) (lf 8523849825))) (node (node (node (lf 172037) (lf 3391803) (lf 172037) (lf 172037)) (node (lf 7315365933) (lf 109963645616186) (lf 7315365933) (lf 7315365933)) (lf 1477224663142154248) (lf 6778806339)) (node (node (lf 5570207763) (lf 3539301) (lf 5570207763) (lf 5570207763)) (node (lf 101167217803412) (lf 136354743648356) (lf 101167217803412) (lf 101167217803412)) (lf 14966972615) (lf 13355938164705535279146)) (node (node (lf 837756402579759250) (lf 14362001413) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665325) (lf 14564384981) (lf 130857723101360)) (node (node (lf 55528894275619) (lf 13422960712) (lf 55528894275619) (lf 55528894275619)) (lf 6644359235) (lf 139103322218653) (lf 3482023))) (node (node (node (lf 9740061023700435124228) (lf 3342661) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228243499) (lf 15302393956) (lf 4228243499) (lf 4228243499)) (lf 58829979607107) (lf 130307766132933)) (node (node (lf 14295408787) (lf 3309935) (lf 14295408787) (lf 14295408787)) (lf 104465954168998) (lf 5839167571) (lf 16980484331)) (node (node (lf 14832378013) (lf 17046683653) (lf 14832378013) (lf 14832378013)) (lf 34638576148527) (lf 16711885001) (lf 2089213)) (node (node (lf 30239724216359) (lf 16644186232) (lf 30239724216359) (lf 30239724216359)) (lf 55531042054213) (lf 52232909938767) (lf 3260687))) (node (node (node (lf 1679533) (lf 3211601) (lf 1679533) (lf 1679533)) (node (lf 1450033) (lf 117661971955796) (lf 1450033) (lf 1450033)) (lf 5436448837) (lf 13208364209366475784230)) (node (node (lf 14429642899) (lf 3375485) (lf 14429642899) (lf 14429642899)) (lf 16711622839) (lf 1531270608053633044) (lf 69826438324303)) (node (node (lf 10671579287) (lf 13422878792) (lf 10671579287) (lf 10671579287)) (lf 140200686117047) (lf 1810525) (lf 1711436585126035516)) (node (node (lf 31339370061863) (lf 15704342568) (lf 31339370061863) (lf 31339370061863)) (lf 8412670172896167501956) (lf 140202833862815) (lf 3457315)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 1053937981860438178) (lf 109963377180726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7896134315035445444742) (lf 123710025113761)) (node (node (lf 1187857) (lf 3277149) (lf 1187857) (lf 1187857)) (node (lf 33538661834773) (lf 128657491050586) (lf 33538661834773) (lf 33538661834773)) (lf 7449731147) (lf 1925227)) (node (node (lf 972878685320429704) (lf 1089576) (lf 972878685320429704) (lf 972878685320429704)) (lf 33539064504365) (lf 1540282755446259734) (lf 16040960209)) (node (node (lf 2886000675) (lf 17046757502) (lf 2886000675) (lf 2886000675)) (lf 106115288670369) (lf 123709890977997) (lf 211114689232992))) (node (node (node (lf 1220741) (lf 3522875) (lf 1220741) (lf 1220741)) (node (lf 11879686309) (lf 123157785346106) (lf 11879686309) (lf 11879686309)) (lf 119311039013061) (lf 6913024035)) (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796951) (lf 136354877866086) (lf 31339772796951) (lf 31339772796951)) (lf 1712209) (lf 1941613)) (node (node (lf 1946378261) (lf 15033171973) (lf 1946378261) (lf 1946378261)) (lf 106115557138589) (lf 136903762043081) (lf 811059)) (node (node (lf 55528894341157) (lf 14362484822) (lf 55528894341157) (lf 55528894341157)) (lf 13356277955) (lf 8265136760400524181660) (lf 3178761))) (node (node (node (lf 368657) (lf 3375433) (lf 368657) (lf 368657)) (node (lf 91277957943850287122169894) (lf 16913006716) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 113813212455107) (lf 129757943210180)) (node (node (lf 14295474325) (lf 3424627) (lf 14295474325) (lf 14295474325)) (lf 104465886920854) (lf 6107619411) (lf 16980484325)) (node (node (lf 8117414157133615939732) (lf 1187975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216705567) (lf 51133398278171) (lf 2089195)) (node (node (lf 56628540137507) (lf 17046839422) (lf 56628540137507) (lf 56628540137507)) (lf 117111478853827) (lf 69825364451359) (lf 3227925))) (node (node (node (lf 647185) (lf 3424597) (lf 647185) (lf 647185)) (node (lf 12953460911) (lf 126458065109076) (lf 12953460911) (lf 12953460911)) (lf 7315628109) (lf 130857454854342)) (node (node (lf 100615985488019) (lf 3473789) (lf 100615985488019) (lf 100615985488019)) (lf 16711688377) (lf 121510599237781) (lf 13503584176538449985582)) (node (node (lf 14966579351) (lf 14362402902) (lf 14966579351) (lf 14966579351)) (lf 140200551833775) (lf 53332555816989) (lf 139104060407996)) (node (node (lf 10920724719606218145828) (lf 100067638165556) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 47834058006599) (lf 140202699579599) (lf 3408169)))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 3020251173) (lf 123157516910646) (lf 3020251173) (lf 3020251173)) (lf 8486466157489704943750) (lf 1013431976714764496)) (node (node (lf 663569) (lf 3375457) (lf 663569) (lf 663569)) (node (lf 11363464596172608782372) (lf 125359358771296) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 100949364644900102929465414) (lf 59930565173323)) (node (node (lf 50031738740763) (lf 12214902838) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860061) (lf 122060287959238) (lf 16040730801)) (node (node (lf 87650737709102135901454371) (lf 12080783412) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 869299194305052832) (lf 139103053766869) (lf 3195139))) (node (node (node (lf 188423) (lf 3277119) (lf 188423) (lf 188423)) (node (lf 15906218149) (lf 136351925076026) (lf 15906218149) (lf 15906218149)) (lf 128107668971721) (lf 59930162520133)) (node (node (lf 1220629) (lf 3391851) (lf 1220629) (lf 1220629)) (node (lf 11437260579666835947558) (lf 138554169589866) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027448525) (lf 68726792478797)) (node (node (lf 6241361941) (lf 15435874309) (lf 6241361941) (lf 6241361941)) (lf 139100905971885) (lf 136904298930389) (lf 25233924152)) (node (node (lf 125906229502117) (lf 15033573472) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 9298167940976408625308) (lf 3195149))) (node (node (node (lf 1286289) (lf 3539273) (lf 1286289) (lf 1286289)) (node (lf 16040468655) (lf 119860189937736) (lf 16040468655) (lf 16040468655)) (lf 129207314784459) (lf 1062977070777794724)) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (lf 66524279136297) (lf 6107586579) (lf 16980484269)) (node (node (lf 6375596059) (lf 12080701492) (lf 6375596059) (lf 6375596059)) (lf 11732696719070832476190) (lf 12765570287955625001034) (lf 1925307)) (node (node (lf 127005338427555) (lf 1572904) (lf 127005338427555) (lf 127005338427555)) (lf 117111747322053) (lf 123710025195735) (lf 3277079))) (node (node (node (lf 647199) (lf 3359063) (lf 647199) (lf 647199)) (node (lf 3959857203) (lf 139652204838996) (lf 3959857203) (lf 3959857203)) (lf 15906480331) (lf 130857387475110)) (node (node (lf 10805764245) (lf 3408255) (lf 10805764245) (lf 10805764245)) (lf 34638710399003) (lf 120960776315028) (lf 16040943791)) (node (node (lf 123705863954589) (lf 15033491552) (lf 123705863954589) (lf 123705863954589)) (lf 9371810785588751548574) (lf 68725718605901) (lf 8523604031)) (node (node (lf 10920724719606218129416) (lf 116560312827956) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 56630687948871) (lf 9371954918371161194654) (lf 3195179)))) (node (node (node (node (lf 1597603) (lf 3506487) (lf 1597603) (lf 1597603)) (node (lf 4094042157) (lf 136351656640566) (lf 4094042157) (lf 4094042157)) (lf 1477224663142154308) (lf 1013431976446263456)) (node (node (lf 1712273) (lf 3391845) (lf 1712273) (lf 1712273)) (node (lf 11363464596172608667668) (lf 138553498501216) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040730831) (lf 61030076801067)) (node (node (lf 87421711769747) (lf 13422362629) (lf 87421711769747) (lf 87421711769747)) (lf 106115557187765) (lf 122060220711062) (lf 15638077617)) (node (node (lf 93469629776035) (lf 12483436602) (lf 93469629776035) (lf 93469629776035)) (lf 4765294659) (lf 123709890928845) (lf 3326211))) (node (node (node (lf 1237127) (lf 3457347) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 14228652116) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443753096) (lf 1603340847750594596)) (node (node (lf 10182836931262867980292) (lf 3178861) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437260579116744491030) (lf 139654889193596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14027432137) (lf 13429720636300764741676)) (node (node (lf 12684861595) (lf 16643981317) (lf 12684861595) (lf 12684861595)) (lf 9298023808194401697948) (lf 16711885013) (lf 16711876792)) (node (node (lf 1026919682631049348) (lf 15436226662) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 55530505150531) (lf 69825498701915) (lf 3326221))) (node (node (node (lf 1417349) (lf 3342667) (lf 1417349) (lf 1417349)) (node (lf 12819226791) (lf 128656283091016) (lf 12819226791) (lf 12819226791)) (lf 1053962173263995074) (lf 1612349146651181126)) (node (node (lf 10256632915856606773254) (lf 3473785) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12416639157) (lf 46734814781461) (lf 1957999)) (node (node (lf 10805829787) (lf 12483354682) (lf 10805829787) (lf 10805829787)) (lf 106115691405471) (lf 12765570287405265141786) (lf 8389501021)) (node (node (lf 1035923583015338118) (lf 14630469672) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 7822338331541218279556) (lf 123710025162959) (lf 3178785))) (node (node (node (lf 1695889) (lf 3490135) (lf 1695889) (lf 1695889)) (node (lf 3691405347) (lf 126458199326806) (lf 3691405347) (lf 3691405347)) (lf 14832738501) (lf 16712016103)) (node (node (lf 14564139159) (lf 3211649) (lf 14564139159) (lf 14564139159)) (lf 34638576050203) (lf 1761367) (lf 17114718415)) (node (node (lf 12953329821) (lf 15436144742) (lf 12953329821) (lf 12953329821)) (lf 106115691421873) (lf 53332555767837) (lf 17114587327)) (node (node (lf 58827831894059) (lf 125356405981236) (lf 58827831894059) (lf 58827831894059)) (lf 127007083520195) (lf 1843297) (lf 3506477))))) (node (node (node (node (node (lf 548883) (lf 3309875) (lf 548883) (lf 548883)) (node (lf 102816082649251) (lf 139650057355316) (lf 102816082649251) (lf 102816082649251)) (lf 127007486173379) (lf 123710025212065)) (node (node (lf 1695903) (lf 3473755) (lf 1695903) (lf 1695903)) (node (lf 1482805) (lf 123159932829786) (lf 1482805) (lf 1482805)) (lf 7449747535) (lf 136904835899593)) (node (node (lf 972865490509791368) (lf 1187845) (lf 972865490509791368) (lf 972865490509791368)) (lf 11584834533905444192282) (lf 1540282755446358086) (lf 140203773452463)) (node (node (lf 1335331) (lf 16912449543) (lf 1335331) (lf 1335331)) (lf 106115557171377) (lf 105181121531399715726917660) (lf 8523817057))) (node (node (node (lf 303109) (lf 3440955) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651620) (lf 116560715481146) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1477224663142137864) (lf 6778806307)) (node (node (lf 1812127763) (lf 3359079) (lf 1812127763) (lf 1812127763)) (node (lf 103366241058964) (lf 138553766936676) (lf 103366241058964) (lf 103366241058964)) (lf 16040714439) (lf 13355929156955920744490)) (node (node (lf 981871590655615122) (lf 14362386518) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665309) (lf 123709622509769) (lf 130857454665904)) (node (node (lf 29140078370853) (lf 14227767313) (lf 29140078370853) (lf 29140078370853)) (lf 5570650179) (lf 139103053717709) (lf 3514795))) (node (node (node (lf 9740205138888510980100) (lf 3162439) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 15436611686) (lf 4228243495) (lf 4228243495)) (lf 12175256455500821782594) (lf 130307766132901)) (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (lf 104465954168982) (lf 6107603027) (lf 15906726093)) (node (node (lf 12684861589) (lf 17046741118) (lf 12684861589) (lf 12684861589)) (lf 34638576148511) (lf 9150593986187843240136) (lf 2072811)) (node (node (lf 56628003282983) (lf 16912449553) (lf 56628003282983) (lf 56628003282983)) (lf 55531042086981) (lf 69825364451415) (lf 3293455))) (node (node (node (lf 918828892453732484) (lf 3342673) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1369121227842879504) (lf 119860995244116) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 6241787981) (lf 131407277777063)) (node (node (lf 12282224791) (lf 3391869) (lf 12282224791) (lf 12282224791)) (lf 12953526453) (lf 12544200348022960848916) (lf 69826438324271)) (node (node (lf 12819095707) (lf 14227767303) (lf 12819095707) (lf 12819095707)) (lf 140200686117039) (lf 53332555817045) (lf 16980484317)) (node (node (lf 31338833174537) (lf 16643981352) (lf 31338833174537) (lf 31338833174537)) (lf 1630279) (lf 122610245099727) (lf 3522851)))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 1053944579064430763) (lf 116560447045686) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8486430125394151096454) (lf 123709890961617)) (node (node (lf 139273) (lf 3342685) (lf 139273) (lf 139273)) (node (lf 29140480991253) (lf 136354072559706) (lf 29140480991253) (lf 29140480991253)) (lf 6375989319) (lf 61030211084387)) (node (node (lf 972878685320413320) (lf 12080021509) (lf 972878685320413320) (lf 972878685320413320)) (lf 33539064504349) (lf 12617996332616565440534) (lf 16040960177)) (node (node (lf 3422871587) (lf 327697) (lf 3422871587) (lf 3422871587)) (lf 7121298999747529801888) (lf 139103322218715) (lf 211114555015264))) (node (node (node (lf 1351813) (lf 3178813) (lf 1351813) (lf 1351813)) (node (lf 12685025453) (lf 125356808634426) (lf 12685025453) (lf 12685025453)) (lf 128107132035269) (lf 7181459523)) (node (node (lf 10403094675) (lf 3506535) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680279) (lf 138553901154406) (lf 34638307680279) (lf 34638307680279)) (lf 53331750412361) (lf 68726792478821)) (node (node (lf 4093878299) (lf 15033475168) (lf 4093878299) (lf 4093878299)) (lf 139101174472885) (lf 14564384969) (lf 679987)) (node (node (lf 99517413499043) (lf 14630469649) (lf 99517413499043) (lf 99517413499043)) (lf 13624713411) (lf 9298167940976811344028) (lf 3211529))) (node (node (node (lf 630801) (lf 3408201) (lf 630801) (lf 630801)) (node (lf 11879702699) (lf 17047224446) (lf 11879702699) (lf 11879702699)) (lf 120410416455883) (lf 129757943210148)) (node (node (lf 14295670933) (lf 3473779) (lf 14295670933) (lf 14295670933)) (lf 1515577) (lf 5839151171) (lf 15906676941)) (node (node (lf 1302559) (lf 327687) (lf 1302559) (lf 1302559)) (lf 69823216672815) (lf 52232909905995) (lf 2089179)) (node (node (lf 56628540203047) (lf 12080021544) (lf 56628540203047) (lf 56628540203047)) (lf 125907571876035) (lf 69825364418639) (lf 3277077))) (node (node (node (lf 253959) (lf 3473749) (lf 253959) (lf 253959)) (node (lf 12953460909) (lf 128657088397396) (lf 12953460909) (lf 12953460909)) (lf 100344827939109294114947140) (lf 130857454854310)) (node (node (lf 118209782145171) (lf 3506557) (lf 118209782145171) (lf 118209782145171)) (lf 1116998273120780468) (lf 119311307415701) (lf 16040943847)) (node (node (lf 14966841503) (lf 14630469639) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 51133398294605) (lf 2089087)) (node (node (lf 10920688686960707141640) (lf 102266661453876) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 56630151028807) (lf 140202699579551) (lf 3457321)))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 4094009387) (lf 125356540198966) (lf 4094009387) (lf 4094009387)) (lf 1646665) (lf 8302034753247350751392)) (node (node (lf 1187977) (lf 3408225) (lf 1187977) (lf 1187977)) (node (lf 11363464596172608782356) (lf 126458870415456) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448523) (lf 59930565173291)) (node (node (lf 50031738707987) (lf 12483338298) (lf 50031738707987) (lf 50031738707987)) (lf 68723570810925) (lf 122060287959190) (lf 15906709713)) (node (node (lf 11208532131) (lf 12214255633) (lf 11208532131) (lf 11208532131)) (lf 869299194036617376) (lf 121510733455517) (lf 3219847))) (node (node (node (lf 319495) (lf 3309887) (lf 319495) (lf 319495)) (node (lf 15906349229) (lf 138550948364346) (lf 15906349229) (lf 15906349229)) (lf 8560262142083443769540) (lf 59930162520101)) (node (node (lf 29139004465171) (lf 3441003) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437260579666835947542) (lf 139653681234026) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027448521) (lf 68726792478765)) (node (node (lf 6241624093) (lf 15436128358) (lf 6241624093) (lf 6241624093)) (lf 139100905971869) (lf 15101272277) (lf 136904835801273)) (node (node (lf 810742502000967812) (lf 15301640209) (lf 810742502000967812) (lf 810742502000967812)) (lf 46734143692867) (lf 1826911) (lf 3244301))) (node (node (node (lf 1417361) (lf 3162443) (lf 1417361) (lf 1417361)) (node (lf 11745452199) (lf 123158724870216) (lf 11745452199) (lf 11745452199)) (lf 129206509461699) (lf 1892455)) (node (node (lf 30238650327059) (lf 3375481) (lf 30238650327059) (lf 30238650327059)) (lf 66524279119913) (lf 1744981) (lf 139104127590605)) (node (node (lf 4228112407) (lf 12214255623) (lf 4228112407) (lf 4228112407)) (lf 11732696719070564040734) (lf 12765570287955625000986) (lf 1794235)) (node (node (lf 127005875298467) (lf 13422362664) (lf 127005875298467) (lf 127005875298467)) (lf 125907840344261) (lf 123710025195727) (lf 3162395))) (node (node (node (lf 9961593105864873607174) (lf 3408215) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3557187619) (lf 119861129461846) (lf 3557187619) (lf 3557187619)) (lf 14027432133) (lf 15638257893)) (node (node (lf 12416376981) (lf 3441023) (lf 12416376981) (lf 12416376981)) (lf 33539064487979) (lf 118761551593620) (lf 17114718439)) (node (node (lf 12953329823) (lf 15301640199) (lf 12953329823) (lf 12953329823)) (lf 9371810785588751483038) (lf 68725718605853) (lf 1720444884026638398)) (node (node (lf 1400875) (lf 117659824472116) (lf 1400875) (lf 1400875)) (lf 98530627489893313900199942) (lf 9371954918371161129118) (lf 3244331)))) (node (node (node (node (lf 873787397950718084) (lf 3522871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7315267629) (lf 138550679928886) (lf 7315267629) (lf 7315267629)) (lf 12101424440460528091144) (lf 1013430876934635680)) (node (node (lf 1543675923) (lf 3424613) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 139653010145376) (lf 103915996881045) (lf 103915996881045)) (lf 13893198023) (lf 58830516477995)) (node (node (lf 120407194837147) (lf 13422862408) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187757) (lf 123709622509781) (lf 130857723298000)) (node (node (lf 1351717) (lf 1572881) (lf 1351717) (lf 1351717)) (lf 5033730115) (lf 139103322218709) (lf 3350935))) (node (node (node (lf 1368199) (lf 3490115) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 14362869846) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 1603336999258325028)) (node (node (lf 10182981046450943836164) (lf 3244397) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 105015777091735) (lf 15101206733) (lf 13429788191944845393964)) (node (node (lf 14832345243) (lf 16644087928) (lf 14832345243) (lf 14832345243)) (lf 9298023808194401632412) (lf 136904298930377) (lf 136904768684216)) (node (node (lf 1368103) (lf 15704342545) (lf 1368103) (lf 1368103)) (lf 55531042021443) (lf 53332690034719) (lf 3162383))) (node (node (node (lf 1679493) (lf 3490125) (lf 1679493) (lf 1679493)) (node (lf 16040452263) (lf 136352864600136) (lf 16040452263) (lf 16040452263)) (lf 1679437) (lf 1612349146651181094)) (node (node (lf 10256777031044682629126) (lf 3506553) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 136901614297269) (lf 51132995510293) (lf 69826438324327)) (node (node (lf 10805829783) (lf 1572871) (lf 10805829783) (lf 10805829783)) (lf 140200686117051) (lf 14967087323) (lf 8389500989)) (node (node (lf 1035927981531652230) (lf 15033172008) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8412634141899923931268) (lf 140202833862871) (lf 3277089))) (node (node (node (lf 1302663) (lf 3539287) (lf 1302663) (lf 1302663)) (node (lf 3691405331) (lf 128657222615126) (lf 3691405331) (lf 3691405331)) (lf 15906480325) (lf 15638257865)) (node (node (lf 10805747849) (lf 3277185) (lf 10805747849) (lf 10805747849)) (lf 11584834534455804051498) (lf 52232641470535) (lf 17114718383)) (node (node (lf 15100813469) (lf 15704342535) (lf 15100813469) (lf 15100813469)) (lf 106115691421857) (lf 68725987057693) (lf 140203773386943)) (node (node (lf 58827831861283) (lf 126455917625396) (lf 58827831861283) (lf 58827831861283)) (lf 118211393167559) (lf 6510338129) (lf 3457327))))) (node (node (node (node (node (lf 548899) (lf 3375413) (lf 548899) (lf 548899)) (node (lf 129204361715875) (lf 102266795671606) (lf 129204361715875) (lf 129204361715875)) (lf 127008023044291) (lf 123710025179345)) (node (node (lf 1695919) (lf 3490139) (lf 1695919) (lf 1695919)) (node (lf 31339638579237) (lf 125358956118106) (lf 31339638579237) (lf 31339638579237)) (lf 5302214727) (lf 16712016073)) (node (node (lf 972878685320429716) (lf 1089553) (lf 972878685320429716) (lf 972878685320429716)) (lf 855787295844155546) (lf 1540282755446358038) (lf 9372022478413690945710)) (node (node (lf 2885984291) (lf 16912539772) (lf 2885984291) (lf 2885984291)) (lf 106115557171361) (lf 105181121531399715324264476) (lf 8389599329))) (node (node (node (lf 565253) (lf 3473723) (lf 565253) (lf 565253)) (node (lf 11611234469) (lf 117660227125306) (lf 11611234469) (lf 11611234469)) (lf 114912455614661) (lf 7181492323)) (node (node (lf 3422740499) (lf 3408231) (lf 3422740499) (lf 3422740499)) (node (lf 846777897163456660) (lf 139653278580836) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040845519) (lf 13355938164155175485482)) (node (node (lf 981886983818403986) (lf 14630469637) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021045) (lf 136904298930391) (lf 129757943038128)) (node (node (lf 55528357437477) (lf 14228267092) (lf 55528357437477) (lf 55528357437477)) (lf 6644392003) (lf 139103053717661) (lf 3547567))) (node (node (node (lf 900799099506311300) (lf 3227975) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468967) (lf 15705047146) (lf 7449468967) (lf 7449468967)) (lf 12175328513094859710530) (lf 128108474179749)) (node (node (lf 117110136283283) (lf 3359091) (lf 117110136283283) (lf 117110136283283)) (lf 101167352037526) (lf 5704933443) (lf 15906726061)) (node (node (lf 14832345237) (lf 139271) (lf 14832345237) (lf 14832345237)) (lf 69823216705591) (lf 1794139) (lf 2072795)) (node (node (lf 56628540153895) (lf 16912621692) (lf 56628540153895) (lf 56628540153895)) (lf 97926090784102505085681668) (lf 52232909938719) (lf 3326223))) (node (node (node (lf 253969) (lf 3375445) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 123159530176596) (lf 106114751783085) (lf 106114751783085)) (lf 6241755205) (lf 128108608413863)) (node (node (lf 14429708439) (lf 3416479) (lf 14429708439) (lf 14429708439)) (lf 136902151184565) (lf 1531274456545656852) (lf 69826438291535)) (node (node (lf 14966579355) (lf 14228185172) (lf 14966579355) (lf 14966579355)) (lf 140200686117023) (lf 53332555817037) (lf 16980484285)) (node (node (lf 31338833158153) (lf 16912449576) (lf 31338833158153) (lf 31338833158153)) (lf 47833655337027) (lf 140202699612375) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 1053944579064422562) (lf 117659958689846) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8486466154191170060422) (lf 123709890961569)) (node (node (lf 270353) (lf 3318163) (lf 270353) (lf 270353)) (node (lf 31339638464533) (lf 138553095848026) (lf 31339638464533) (lf 31339638464533)) (lf 7449731143) (lf 61030211084363)) (node (node (lf 1269787) (lf 12080685108) (lf 1269787) (lf 1269787)) (lf 68723570860085) (lf 122610110881991) (lf 16040927441)) (node (node (lf 3422904355) (lf 1187880) (lf 3422904355) (lf 3422904355)) (lf 869299194305118384) (lf 123709890977949) (lf 3162371))) (node (node (node (lf 1613957) (lf 3277117) (lf 1613957) (lf 1613957)) (node (lf 15906250925) (lf 126456320278586) (lf 15906250925) (lf 15906250925)) (lf 128107668906181) (lf 7181459491)) (node (node (lf 10403111059) (lf 3539303) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 139653412798566) (lf 30239992635415) (lf 30239992635415)) (lf 12396576851988690042896) (lf 59930565189709)) (node (node (lf 6241361947) (lf 15301640197) (lf 6241361947) (lf 6241361947)) (lf 139101174472877) (lf 16711885015) (lf 203416228479026)) (node (node (lf 125905692565667) (lf 14630920282) (lf 125905692565667) (lf 125905692565667)) (lf 13624729795) (lf 9298167940976811278492) (lf 3227913))) (node (node (node (lf 368669) (lf 3457353) (lf 368669) (lf 368669)) (node (lf 11879702695) (lf 116561655005256) (lf 11879702695) (lf 11879702695)) (lf 120410282221763) (lf 127558718357668)) (node (node (lf 117110136348821) (lf 3506547) (lf 117110136348821) (lf 117110136348821)) (lf 31339772813353) (lf 5839151123) (lf 15906676909)) (node (node (lf 2214846487) (lf 1105960) (lf 2214846487) (lf 2214846487)) (lf 69823216672799) (lf 52232909905947) (lf 2089147)) (node (node (lf 88858040197222780681601030) (lf 12214255656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 125907840311491) (lf 69825364418591) (lf 3162391))) (node (node (node (lf 385031) (lf 3490133) (lf 385031) (lf 385031)) (node (lf 864788446912544912) (lf 136353669906516) (lf 864788446912544912) (lf 864788446912544912)) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 118209782210711) (lf 3359103) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 121510330671253) (lf 17114718443)) (node (node (lf 8191210140627843104918) (lf 14630838362) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084410014100092207262) (lf 68725718605909) (lf 8523735135)) (node (node (lf 10920724715757726105608) (lf 12886376500) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 56630687899719) (lf 9371954918371161194702) (lf 3522857)))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 1335443) (lf 1335443)) (node (lf 7315234859) (lf 126456051843126) (lf 7315234859) (lf 7315234859)) (lf 44535120453701) (lf 1013431976714764448)) (node (node (lf 1319057) (lf 3514795) (lf 1319057) (lf 1319057)) (node (lf 11363446580124630417428) (lf 128657893703776) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448519) (lf 59930564976683)) (node (node (lf 10404224882845128286226) (lf 1572869) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570810909) (lf 118761685827734) (lf 15906709681)) (node (node (lf 11476967587) (lf 12215001142) (lf 11476967587) (lf 11476967587)) (lf 869298094524989600) (lf 139103053766861) (lf 3227907))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 139650460008506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7969930299079227113608) (lf 59930162274341)) (node (node (lf 46732801122323) (lf 3457387) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437233557518980268054) (lf 138555109113976) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15101206735) (lf 68726792429645)) (node (node (lf 10805813403) (lf 15704342533) (lf 10805813403) (lf 10805813403)) (lf 7084401006900703232156) (lf 136903762026697) (lf 16712007896)) (node (node (lf 1026915284114751620) (lf 15302008932) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 55530236715075) (lf 53332690034775) (lf 3260685))) (node (node (node (lf 1679505) (lf 3244363) (lf 1679505) (lf 1679505)) (node (lf 12819226795) (lf 125357748158536) (lf 12819226795) (lf 12819226795)) (lf 981897982156300482) (lf 61029808365607)) (node (node (lf 47832446984211) (lf 3408249) (lf 47832446984211) (lf 47832446984211)) (lf 1405189058262908968) (lf 51132995625029) (lf 139104127590573)) (node (node (lf 6375596055) (lf 12214919222) (lf 6375596055) (lf 6375596055)) (lf 106115691405495) (lf 12765570287955624935450) (lf 1144052859522465978)) (node (node (lf 127005875364007) (lf 14227767336) (lf 127005875364007) (lf 127005875364007)) (lf 125908377215173) (lf 140202833862875) (lf 3244315))) (node (node (node (lf 1302673) (lf 3424599) (lf 1302673) (lf 1302673)) (node (lf 3557187603) (lf 123159664394326) (lf 3557187603) (lf 3557187603)) (lf 14832771277) (lf 136904835916005)) (node (node (lf 14563860629) (lf 3473791) (lf 14563860629) (lf 14563860629)) (lf 33539064487963) (lf 120960574849172) (lf 16040911055)) (node (node (lf 15100813471) (lf 15301927012) (lf 15100813471) (lf 15100813471)) (lf 9371806279240076607646) (lf 53332555767885) (lf 17114718431)) (node (node (lf 58827026571307) (lf 119858847760436) (lf 58827026571307) (lf 58827026571307)) (lf 98531217785703672605851654) (lf 9371954918370892693662) (lf 3309867)))) (node (node (node (node (lf 1089541) (lf 3211577) (lf 1089541) (lf 1089541)) (node (lf 4094009381) (lf 139650191573046) (lf 4094009381) (lf 4094009381)) (lf 12101424440460528091144) (lf 6913040483)) (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (node (lf 103366442524836) (lf 126459138850916) (lf 103366442524836) (lf 103366442524836)) (lf 14966972619) (lf 13355938164705535475786)) (node (node (lf 120407060603027) (lf 14227767301) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187741) (lf 119311441764553) (lf 130857723297968)) (node (node (lf 29139809902627) (lf 1573009) (lf 29139809902627) (lf 29139809902627)) (lf 5570601027) (lf 123709890928797) (lf 3416479))) (node (node (node (lf 1630343) (lf 3178821) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 14631305306) (lf 7449485359) (lf 7449485359)) (lf 58829979623499) (lf 13134568224772871192612)) (node (node (lf 10537312403) (lf 3342701) (lf 10537312403) (lf 10537312403)) (lf 101717107859607) (lf 15101206729) (lf 13429788191944442740780)) (node (node (lf 10805813397) (lf 16912449541) (lf 10805813397) (lf 10805813397)) (lf 9298010295745849426076) (lf 15101272265) (lf 136904768684216)) (node (node (lf 30239321546787) (lf 15704662122) (lf 30239321546787) (lf 30239321546787)) (lf 46734412161093) (lf 69825498701911) (lf 3211535))) (node (node (node (lf 1417373) (lf 3490127) (lf 1417373) (lf 1417373)) (node (lf 16040583343) (lf 138551887888456) (lf 16040583343) (lf 16040583343)) (lf 5167996997) (lf 1612345298024710182)) (node (node (lf 10671546515) (lf 3187075) (lf 10671546515) (lf 10671546515)) (lf 12953526455) (lf 1531274456545771588) (lf 61030076833871)) (node (node (lf 12819112095) (lf 1572999) (lf 12819112095) (lf 12819112095)) (lf 106115691372719) (lf 14967070875) (lf 8389369917)) (node (node (lf 31338833174565) (lf 15301640232) (lf 31338833174565) (lf 31338833174565)) (lf 8412670170696942895236) (lf 123710025162911) (lf 3359011))) (node (node (node (lf 1433735) (lf 3359067) (lf 1433735) (lf 1433735)) (node (lf 3959840803) (lf 136353804124246) (lf 3959840803) (lf 3959840803)) (lf 15906611405) (lf 136904835915977)) (node (node (lf 12416458901) (lf 1089543) (lf 12416458901) (lf 12416458901)) (lf 11584834534455804051482) (lf 52232641470487) (lf 131407411994831)) (node (node (lf 123708011454621) (lf 15704580202) (lf 123708011454621) (lf 123708011454621)) (lf 106115691389105) (lf 68725718556749) (lf 140203706269886)) (node (node (lf 10994736874783114616866) (lf 128654940913716) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007486189767) (lf 12986944728738600452128) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c404c809700ae01541cb8395065a1b6433d898f0efa1e7c45389bf0c42026c04c807b00f226ec39186db0e0e19741b181c7132d1e863d0889c98870b7414f4c158efa1e7c46b8c15133d30ae1f7865e982b3054615898e98830d041a383930642266a61fc6dd0cb930ae04c80970352264c1968733059a0e5a614c2d9072d30564e3898f0132025c39982cd05a61e0460a477d931e1df40d48c3f1325226e1e086388efb263c0d48993033a0a7c4c788e5137e0c243be889b138e1ab43b1489b835230aa3bec98f0352264c44d89c30ac630a4318809b0132025c02b8055138e1b643c387811366267c4e58619072a1df43914c3f85ca267a61ec743138d30ee0e3865e98731d0c4e54c33898e13245684c318c421abc1e286389137226c4df8621186630c261bc67b0e7130c631c86ab0d5a30c261ac0b30545306604d8099183130ce6198543134530ce1e1853b134d30c64e3809b013201ec03c87270e461d0c33d87068f2723843c947b38f6601d2617c271056930b635386a108c21112615c99318530cb44cf4c138132025c1688c13133d309e4cb8363133d2c5e04d8099162d309638387228f631ec40284c23859a1cca610c1a9160d307e2da8774983b0f0c31c4791969e18e23c7c7910f1d306e1f785049827304c4cb4c198d561c9a60bc09917e130564cb89cb18270d8c1ca4c118132025c4cf87630f020c2418789cb07260d744cd4c0f8786303631c8c0b969a137a604c1f903fa15542a98111022a110c21f8ad08f7f03a43df485591be215219dc3ad08de0f8219cc33b00be0ce215fc195057e0a8a5d6c61f0c422aac3768ab096ab12f45d6433186622d52603c47908ea192a602c6f903a619b25eac40917a9300e23f80650b461b62600c47b07b52ffe2038bfd0cd6146c37c86f701de02225fec01b080e19ac33886f903b12fee549852714f12fe65fc8a550a4e29425fcc52b0a7a29da5fbc47b07c12fd637c872497e7025c04d89ab1366149c30d4bf180aa015c04d86d90e4d2fbe1388273140e1d3c50f48b18e861d1c55c85bb151916660ae81690725165e2cc85968a9b1d8c47187a91162231c34f854d0e5d2fb629f861a97d70cb41504be987fe19aa5f3c6f50cd52f96291851697c71bd438e4be18bb6184a5efc4010a2d2f7633e866c97b7033429a810697b31c9c129871c909f23144274bd78bb60ff428c4bd58dee19aa5e9cb4711ad1e963d288dc97a306f43364bcf85d21cea5e6c2e90e712f2e3d488ef0ee92f265be8922978f1ea4452865e978b23c444c4bc391b221da5e0cad70a092efe478887297632c2444c483392662ec4497435180ea0d443e188c110651f6e1f7865a8f9f1f3c46f87da91230c6c14f47c791221e7603a879d0f8d2ef618782fe97772294478884a9773132c2db8554976f0eac2064bb584e20a5a3f7c6cd00c91e9e3d387ee97672d3c5834bb1804e009459d4baf87ae192a5d6c6cd0e4d2b2e3688aca97570d8c5b04ba98f42202a5d3c7a110d52e961f78ba38c3e197a5d0c35705892e7e5c687ea973b12943924b9b880219aa5ccc25b01112e5e2e486e30ee92e5616e873a905b20b418c4b9385ce1cea404c8e710112e462e98514971f21345c6c8e711352e2e343873697131b743314b8787a613c23eac8df0fa92e163cf8b8391ae1cca5c0cae90cbd2df6013802316f92dfe1ec806496fb130c2714b7b85ba0b123f6c7a30fd92de636b806496ef065c1054b75880e146a5b9c8e711c92dc6170836305892c96013802316492dbe2ef851496db148439b4b6b8cf61cda5b4c6770e792d9e295873696cb1e7c4534b638b6a14525b0c2d905892d7e28e8b5d8bba14525adcb2103dd2d662f4851a90231e9c4084b578d961c9a5aac32f00c92d4e3d2886e96a318f45a7c4e3169b227c462886c969721bc5a4c897101d2d1e4738868968b2b844064b438a4e1cda5a0c8f111dd2cfe5788732967b0fb432d4b3b8c3e18f259cc84f118a236a59bc4b70c311f9e46987e6966b0b8439c48218f522082599c02500460a5a598c2e10e752c8659087ec90a31e944284b2f87e61414248865a965b0b9c39c484791a6211a595c6270e5d2ca626585c307e61412593c2d916212c9626284e29647147c28b4b218f462c7e46d8732963b1b2c3b54b1b8f522c6646a8732962f1bd43924b158a4a177430d4b138e662bbe577880896230cb41cb4b0f85ba0b1a586c273061e0a4a585c271059e071c14b865f100e2c2647888a4960f0f0c31e4b058c3e18ea581c5410e7513b61ec84ed054a0cac580c32900c92bfe262872e95fb148428a4afb8c9e193423e86cf00c92be6327864d08fa0f6a57ac4a515e92bde47888b095eb097c0444af38c421a9a578c89b15df239c46b4aed85661974575c81915d323144554ae783960734562cac500112b9605984e095c706743284ae18f46227a56fc1a913b92b761e184de95b7071c1594ad795ae21ca56cc4df15af1ea44334acf801206ac56745978b2e01923dfc52d0a2d1ece3df879580a21e543d94ad58f2202dc3c7c78f00112b4e05c8ad180122b3e028878f11be1ec2430c00910c2237c3c74acd91e2204a565c6d300c92b262008512958f0f0c52a4ac580ea1e4c47087be95871efc03a47a18f4223a2560c8c711e2235255fc0e90a2d2af650482d113dd) (ReplayFast.packedGroup 6 0x1cd44dd85631396315c2df868715ae268a56cc8130b66164c4d38b49136e2fcc26185630e6e1a1c4d183c315b22c5a2d9c813138e16cc2c48c25136516ce2f3809b012e014c02b85b30a82186a64dc3090ec51cd639a875110253046376866a974f2e9c26f486b91b221aa39ac67b0e6e2fcc6088c9b0e69227646c889c8e6b026c04c87250dea272c39a8c478f06271a608c677188e26da5f9c8130e8e30444e188130bce271c5f98c258f061d344e54c11984a272c64d8c10994b03341504ca38c4e1b7462c4ca1854a264a64dc7471025207641c881c984b1d34409c5e70136025c02980571026309430d85aa984b30944e18c9b0b3a26cc3a187851395327e1f78c9d8a0a196c63acae910f12c6e32d88a596362292635c09b01321b6c36e87230d8626fa612cc9b1872326c409876d0e8a1d9404d809900f201ec5b58c2498af026c04c807900f631d463587269883026404b83411882315c1ca4c418132025c6204c9b8bce204c02980570136025c30d85ae99330f942824bd397a6137a64bc683175d2d2636588738136026434087269027204c4398529135521be4378b4905292e161d984de90d32e144344873902621cc641c54113852c4604c809705ce2c42439c9af00a6015c43985c51396320c3a185b0992b1a0c39342b1856219823e0c7c100e9320e29a881291570fbc2844873902626bc26588ab1396320c3c089c70b3a14fc4d3856313461ccc46b88d511ce23c4434887309be14141d983c307de26dc4dd86cb191319d43254c839156272c04c8097059a30444cf8397065a264c611c2d5131d30463c089c6964f034c08148ab9026014c02b87430a6a16c2409c05300ae26cc2d585af0e86272c29d878513851ea636d87228f472c6c409479f812e0254174853b191917de355864c8be326fc37787228bcf17c44e385f70bce26ac59385630132025c02a80530f46270c3c3899f136616244d788ab18461ea43cf899706c60e4c3a782d9067d1e7e265879f1821308e46a8c229823231c39782790e9e266a3cfc79f11cb1bd437789bb0c4e26fa3cfc2cd0136026439186ab0e66235c3cf82e511ca30444c948ab8132025c3bd83948f4717dc2f38b2700f601dc3d18533115517c62f38b2700f601dc2c9859d0be11e8e2fb85e700f601dc3d188ab8e9a17c23d1cb270e6e179c4d585b50b1226bc2658c83132e2e544c9898f0cf61a1c34089bb134626dc1f7861f0a0a21cc43c87a90f4622644558c5b1911320e265867b0d0e1a044c789bb134626dc0e383ef0c3e197c453879f11921cbc1388bcf132517de2f38b2700f601dc2fb85890bf1179e59385e71396320c4e387830f0226cc4e1899f0a66324e175873a99231b6c3558722991f187c61d4c8d819a0432645c3571335322604d80990e6e19ec391868113761aac62989b6990f025c04a80e9190b0b8c0854c83964e01ec03b85930b3a17d2640c6270cb531fe1f28c5a98fb02cc63c4c7b81d22f9263cc3b309e9314e0d48b048bcf015c2f380530bba1d0c2d74bc5978a204a593c05700a6314c59385dd0bce16aa593c05700a62c9c2ae85aa98ef14bc5e74c75813602643924c738cf61c92638c6ab0c7131a626f8b0910cd31660e3865c964f314c4d386010ba626bc2628b2713861cec39b8b6b18d2264c340898f137626dc30f81a90d0e268c58388990f52231c397827118b131be1388b65838e1cbc32e8b651191205e46c881698d32e4c4cf4c6591ea22a646c88a896af06a41498b45160d2c9e62985d3135e269c262860118ca026c04c8b271326267c634899704e231bc46a87a9118e1cbc63889bb18e626fc31089b70cea2d5a639c74518c931c63138745137d31be6298b27132618044cf8c69132e31b6168873298d71b0c3834c69812e0254633c0e905be042a593cc650ed21d244cf8099012e01e403b8b2706ee0e4a593c099012e2c9a632cc5300ae014c2d985d30b61318e365864c98c321d447388c898bf071c4c74ad789860fbc1e1850515ae137a629c07b00ee015c029855d0b621d0c2fc4bc19782315260cc1a916752fc62f8874d0bed23be175899e913f2efc46a47a590f61e94399477d8136026437786c30e450ab662382ad0c6202643a18bf0855b0ab439ac54113650ab64e589bf188e1df4310809b0132306431d88990f5221cc46388ef0e4a1cd436d89a30a6e1ce44d384c305591cd64df86210efa311c4e585bf183218ec44f87a3101a22643d488ef0136026404b87250db61dd41a08739133e0b3439a82e707261cb44c98c5186120a4a623c77d137e188462989cb0d0e31444d1863b11321ea44528c4698a71df44df86210e86271c356863b11321ea4452868718a6268a62ec4c309bd316e36d865a98a3026c04c807b00f21aac60c867b18492c5e452874318a51cd63be89bf0c42026c04c873518321c9431d86db11321ea443988a5118e23bc15689cb162e3142156c5bf0e5e1dd428382ad18b3267c62bc2e1132d315626184e098a7015c02a86310db226fc310809b01322fc4391867b0db631463ed89ba95831cbc5608732988f19ec62389ba989f07543394c4d83aa19c2625c6210c75312660e83c3169d311e1f78c458dba196a3bec77d133d30565d387628efb30544e1877d05ce263c0d489928efb30544e18739182a270c4c781a91326)) (q (ReplayFast.packedGroup 6 0x34a601b84870792002442445778aee349e1e284de9a4b1d0c5014d238f2e215a690c9f70b6e27d268fca6714ca16dc5314d1d8e862a3a68dc55509c2346643588829a2f132c2834d1593a60b544f74d139a260b4c16a89ea9a27273416889ce9a2334446898a850b8a29da689c5bb0b7e29d2688ca9d150616dc54848b191622a62687c2790565343654c85691519342e2f585ed00293316067832b0541323e50c86ad142930fe3f7806507b219424c5c25904ba066a4c3c1d30ce5260e341864a92ff19f4335497b8946127c1d8497780ba01642d78b4892e700fc01d85168827128c209496f8c4e30fa4b5ca970ad22a2a4b3c3471411257e4af8963956a1ab4553495f956a254c553495b9956255e356863892a7188431c494f954e27a45578c8f143d17ce016802b054517be2f980850bdd011e04a80469297285447889ea928313d40a384f0925303b416248e7802e239a484c0610245240601f803d0ce5140641e865f0a020ada46cc19711b123c60d48b0c91cf031c470c2a3054208c40db48df8cfe1cf246cc2270369234e0d38b04803b249400e48d192422342467c919119d233648988cc9197250446548c7925a231a462c93d118923064a288c0912f24e444b488f923a223a443c90f110d220649a888090ff24c443f487b921621ea42fc91510bd2176494885c811324240444837921220da01cc0290071011e0148046804302340104043811a010a010c0310041010e0188042811324040444015802a0222009c013011100460088088803b25ac00e48d192ce0072467c95f003923364ab801c9197261c00e48c792e60072462c983003923064c5801c912f25fc00e488f92c60072443c953003922064bd801c90ff25dc00e487b929e007242fc95b003921764b7801c906f252c00e407f80fe007203ec07d003900fe01f801c807b00f400e403980720072040c081003900ee01d801c80a320dc0284009906e002203ac88f00e9216644788588f3723043cd479991821e623cbc8d30f2d1f2e46987ca8f5f234c3d747f391c21fca418c8df10611fc646f87f08ff323643fc483d91ce33123efc8e70fbd1f1647387c49077239c440482391ce208a3f2c8f10fc91ede47887b6907323c443f47bb90721eea415c8391055124e44b849288db225c23647e1912e1f82402c897110d1ff644b887a875323141d4424b918a092a0c9c8c503251cbe468872e8ff7233c39747f991961cba3f2c8c70e5d1f8e466872e8927217c249446d90ba11b21d4c83b07511f8641e83a885072014141424b8ffa092a112c7fb04491f7e3fc822483271f8c0c947c58fc2064a3ddc7e503251ede3ef819280eb1f1403a40518f7601423dac7b500a11e6e3db805080131e6c00447998f3200223cbc797001131863108afe89db00bc2764c138c3e31825ffc01517fd2ff600a8bfc95cf00d45734b898c4e2e221fbc2df199d09961668c1281bb00cc06e417181220992047c08f02e102f601180bc81b700cc06d41cf806a073a1fac03707e90f2601b83f6878f009c1e44045804e0f1a010c0210089010e01080428963024c25844af812612ba05dc0230175333617388909993026c6644c878a5e321a5dbc03f176d30060178c0097ef00bc5fb4413807e104a205c03f0815103e01f840e882300fc208440d807e10321efc02f07bd011e01c80468983026c26040d180560342137c09904dd2bd601f8af483bb00f40ee41d9807a0762078c03b01e10f6e01783da837700b40dd4183812e060a0edc03d03b50f8601783e087bb00bc1ee43e3805e0f8a0dbc02d036d06e601681b8836b00b40da4ca788de329a665cccd19950cee017833a9657060430c48c991ce23245954d09894e12643924d078e3e126c3934d058f06299a45bc8c5116d202e46c880a9167239c4594d03826e0e42680c4970cd533fe2658a6299fb12f430c4cfb8d8a1b1c03247bd8f7a01d266dc3ef19b532061f78c8099f3092412382b299ef04cc14a47b980a2223c3dc4cf58b8a33ce265850499e31ca431c4cef8ad22992676c71f08f21c92675c17f072533a630f8a688f271e4c0044ce7847a08ec1594ce58612218e05982949083218c470884090ef132c46c88770a0d338e36d8ce187ca19aa66fc1cb0c56197266dccdb0cb533762658a6499b71ca42844cd9897e1c921eac3d50c95140e28182b68fdf1b3c3f7484591be211266bc279068e0bfa1b9c1d505950dc61b9808306e133562d385a500c9334e2d085a300c90cde0308063066d33460b68374999f0d8407282c4999b1d343aa8a3699972a443a78a2895f32be4017864e999311e42604c0f8c3e303a606c4c51819331e47384c5198b23243974cc3838e33063138aec971f2e3c2104cbf838e16cc32d4b99807a2e6265ec02b005e13d265dc4c515b914ae2958b8a997306a465bc3c315b132d611683369967257c0444cb184e609c45034caf8a4213ca57fc3c315fe18e457088cc995b06a46548c529957187c3108aa88f7b237c3de4ca9968a0a4a653c3ad08b1318632d8bb10c71315e3978c610a092d26015802f09ed1df61f2877c8f8701d406d87c311821f4a58bc27305252b6626f8b4d0c791df606985088e6b31d428245b395d60aca156c5b317e62d244db87350efa0ab456c4735902616cc2c989a7169226dc5f9858d1366) (q (ReplayFast.packedGroup 6 0x2e4a76ec66b0ce21be40ec4edb8c4618943c74ed98e862512735c3c3160e0a5c3948e6a9833003c006800b0cf6220460c887a90df21bc2734ca99952368a703c02b0052381a6f6c6811bda24c276bc10d021205740c1493595ae24d276ac1a915b13b4e37d8088926b19ec49a4ded801e0034005867b0d0e220443d8ded12393b4605c8ecf878a0ef45684ecd8e8e2172765c51d09e5312e0d58c4a9d93071c31482b701ae1e5a763c06100be1b62762c5091d8731d432f4bbb9776108a760c3f107e62b1275fc333066a019275ec81d0e5d3aee360871c9d73132c3fc4eb7913a202c75ac63b1d671cac1494eb19cce18e2757c9b3002600444634acf83462b3a756c62504ea20f2755c2dd05852d2e14a8b4b09c13aa61728890848b0ad412282b69d4f13341f3850896ff13cc27a814916fd2c066628b009d4b191432384809d47004c00a803a9d4306040864e9f828a0cfa74ec149067d3a6e1ed86529d331bb43364e97833a2c3274ac26d03692f8625b8be09d271d4465385609d2315045984e8f8a662cc2746c3b319113a2e1ec8c889c07024c0468e029b4316742d0858d102624846d04e37876638da744c4bd0c393a1e0c082df02193a1626285549d07060430e4e8184da1c8a73fce5715012bbe57782949cfb061c10981fe9b1b06046c64e7b9072154a73cc115022202f26c6c2df1b1939de2718e7596a61fea739c1810c2d39c626189d69cdf10a41d583dc8f8f162427945d18f8e1742736c309162d39ae5a584e29cd3177c2ed8dac9ccf2b843f14e65806200d44ba81a903dd398e29a84f297e7025c04d8bf30c312de636a8b789cc3372c0d489b49cbf060472ec2df0721396e3a28747151539561df841a8bcf179c72a4e59805600bc490859d09f1179e04b809b0bce187272bc1810a52319a72ac0970136186a729c59d09e5394601b80330a11393e3d58020847707cc0f7823b02e139362ad8553022a04442b68ad09c9712ac30e4df384e60c346f94e4985aa2922564c5251591391e32d87290a09391633d873c9c87071c6874e418c56070432e4e3f875a11bc1ee4baf8cf22eba71ec4c509bd38ee31687969c730f9c7184e37816613da71ac52309e538260c88e089933130c64c4e338c9a194434283da9c6313342824e2f8ea2291a716c52f0e7938ae261850491bf150c46f4c8581d214bc64243a387460f22714c6c10c9531ee1f28c7a98c719d46314e258ad63892713cab10c422a8a712c1110aa9388e0eb867283a307441614cf784e633da5cdc679173533de1868cf69c431d1c4c24e1f8e760bac4f74e1d86960d245614e1b8d72234a6aac2791aa9386606985149327264c00880150026221a677c57919dd385e223885b00a2251c004423d847a07c22c1c5830f36222a70ac01310f5384e00988c49c2314ec39d4e0f813a133c2834e0d84da1c9a705c6dd1555382634a81fe9c0f03a40844e0589e629ba701c425134138061eb84f09bff2c5c6b38dfd833e2b426fdc4cf014a141a6fcc3d109e137de3a88ab09beb202443184f29be702e414c4df1899202dc2704def95d21f8a6f6c61f16ad37ae24785048e7f1a1c39f4de38f7a378c5614de98c4227fa6f3c67d1735379630f8b069bc71ec41dc87929bc3189431187929bbf16fc6d94ddd8dba2a5a6edc4c709921e4a6ecc19904112d8e0698b629baf0f6c3284dd589862a0a6e9c86f18a937463f28dcf913218ea5efc52d17bd37360ea84091b59372e046809103e5372616f838e9b8f0f0c26f8729160d08fe11f824703d537161d0883c8773131c1dc84de9b870ecc3284c87932e321c4d54dc1878619026dfc62114f936f66c789249b7728246dcc52f1a8936de36589309b6b131c31687f89b67130c2834db189861fe26d7c273061a02e414a416182c20e4a6d6c015002200f26d5c6a108c21a9a6b8c64f0c9606546b84da98d82369e33a864c9b4b1d445594da3835219026d0c33114751efe20087be9b3f15b46934d9d8d9619426cdc2d51acf09cc6b34d99852e136e39484db0c79365e0cf81a5186536565a282969b2721ac26f4d91898e13243c74d8f8a5e324a56ec4c50aca2b726c6c0e9020d362e16f82c29b13134c3cb46bd8d7a014445f4d878e8a2a823e2c1fd0f8936164dc89790f65360e0d48c7c9b03235c2918c7d971a202431e8c7d052d35fe05984f49afb03a428a4d7b8c5a35e6268883c9aef07140e08ac49aeb148c2784d738c9e192c6b8c233036935be365871c9adb301c2604d6b85be35a607482c49acf0c2c0d28292907f211441f4d6589a613440898ac49ac70c243b54d618d022cd26afc8251106302417e4d5d8956106a69dc5431a75356e0ec801b032a2be26accd3d1481355e1a38ada9aab0d1c15a4d53894a102a6a8c2eb0e81353e33a866a99c319d46704d4d86960d243d94d4b8f9202f26a4cd3d1499351e29d8d4585c61cea6a1c0d30589350608a8ad09a7f1f4406d4d3d8a76324a69dc67f0e6d34e63a28ab49a5b20ec2aa8d2d0aa534de5498a790b6e2a1a4d7c9af002a0044009885c9a6b0f1c00488429a6720741594d3184e620f2697c83915ee30243504d2d8a0a141c3e78151107a045c13a87970fad34ae17187389a531ac446947cf8c3e1894694414f8e8a2a5a047c14f0222045404787cf01b51f76047879b0fb9) (ReplayFast.packedGroup 6 0x176006800b001e00ac4a2802f118a1e14496853f003d00be00f805d001e003400588cf0d0e2cd2014c01f00ba00a449e867f166a2462014c02b128a007c01780290f0a24b425f867d0a7e10ea39fc74910bd00ae3a18058803f002c007800d003e234402c8935120e24b448788c4803f2474007800d0016017400f82df119d007e48c800f001a002c39f88c5121e01643a18945001a002c00780591dfa221c496873f118a00ac01481810206034c43d82d5167e00b4498800f001a002c39f88c51b7a0f0c26180590eb223fc00f81a905aa368c78b8b071e561ccc3958625016e02e446b88d50f3218cc5df888b08d63c542c2490f9db2016239fc02d12620f0c6de84c300ba003c006800b1e12221c6958d450a8224b460c867b113222844408bbf10a20fbc60d85fd0835016648c800b001a003c4658059128a1e043c1893d121e24b202dc53d0e7d016677b8925125a01741b1805b00b21d3c19f8e5e924b01741b1800b001a003c46585fb0f0e24f4170874d166a25dc343867b124a24826dec05d001e0034005801d1e5e24b46de88cb0f0e24f446782e11c0d36f648c800b001e003400e8f2f125a36f44628ed98f0a3b62797c00f00160034014805d1cae233a796c70b0c313cae1e18b4f15d93ca629e87369e4f0fbc792c4cb0b6e1412790c02f00523c82791c8d7171a2c1a790c4bf086d3c7e1398cac9e3b03bc1654f1b84e63bfa78cc24f07293c562658f1495db06a4576872b160d3c5e1db86230c793c562e285069e2712dc38e4f11899616dc28349259102249448e4e0780ba14bc7034925805a24c430f805d058a0b0c06980e9037a249426183ef1d893c3e1e18f058af23172779c4c310793b8626185089b3b0b7c0748ba08c0303a407dc529172100b6007800d001603ec4628d9d1196233c43d8ef300ba1e044a283630f0e24b4017802d0e66194432788d70d561c245b9877f1e0a1d343008ee10ec53676017802d1b393c3612d81da9e1709740ed4f0980ba00ac01682dd05453c1e16f818107193c161848e5f00b93bfe3a7885e9def0174015802d05b20a8a779c2cd05aa3bda02ec05d12313b3613e84c910790c9e19382a49d4313142b784e09cd7148c27a4e598fa20372699c1c71a6537f60d28dfc997b17341f585048be723545df88db109e0fbc60d841b0b6a12ac309408982ba03c202ec00f001a002c02e80890be5241e29d8cbc81f700bc01686810c9d0226483893d0112251407d890f8a82243a719c2eb1b6f150c39f4aed835239aa483c05d0112241c4a249158dc61ef2489c6750c9d241e007800d00161e042f9482f813e045a2f9c74911950c6618c879b105d01764898089122a17cc02e8906927311ac3204907928a003c006800b118a232c77e888705a224e43c2892d0f460604006800b001e3bf444382d1068e09e448388ff005600a400f82b50566034c7798105123a14a443d8925037e070c26180d901ae1ccc46a8b41177e2bb43ba8505091e0f9c5624aed801e003400585c51d9924e64a289350f0a24b249ac00b001e003446885351cb1017604489451226002c006800f0be6232c49c892d1d4216ec02e802d1b7a0bac57685430a76247449085650e7236dc49a8e3312613a86005800d001e17cc76688ca9bdb187c62b4db78b7e24d46db4aed805600a400582eb1b1e0434084817501e124e648a834704f21504006800b001e1d1449c87370cf6220443d86dd0c4e2bb2487c2eb1d4117ce48a808912263bfc6f6890f1e0a17cc49e4f0581121e044a24ded928a003c006800b1bda3c0e3c088c49bdb150478182790e6e0c3c017802b001e00340058ded09ea2342750c02b00523a82781c02b00520b34168893d1e0315047504eff8112251407dc7831259022607d877b01113be6151837905490226015802d0112243c485c2e505450226489800f001a002c3a1890b118a232c0448787125902263a7805b00b21d0c142833f01f617842f1808903022cde13583928c0300bc01584f70c0232f2485c00b001a003c2f9874f110e24543a6827112163b4c005800f001a17cc44388cb061e25dc49082eb1bda1ce207dc0fb1226003c006800b166e2d263a188ca966f2d2449687590efe0d941b3808900b201743a681811dfe2cda769c2eb16052d265a48ed292170b3c4854ed38bf61d643bf835d122a0d04006800b001e3b4c44382710f0e24f43a5874d127221744bb8921098a0c3c48388ff001e003400f800b1b7a0bac2db873b0e72357c2a1867b1786247460d88809deb03642834ed3805600b415182a506f21dfa093c73311aa2b3415b40fb9da60d9c02c800b0e861d3c3a68777024e3be407d45f3805600b477a40fb8016003400788cb125a00ac01480fb02ea04341758787118903ee0ba805b00b205bc07d85f3067e0e4277cc74d00b2002c3a781270eee1d0c769836700ba05e40b78ef91dff16c429a8cbc9df3186430b80fb0e260e52576c1c71df22bb277ec02b005a3bee19682a49df30b341678ef78be6243a77ac2e705453bce0158029030214fc082446588c6119462e4ef1826a04c462a4eef8a5a14525a4c00f001a002c2b1857916922342776c6ed1bcd18ce5a3883d0c66137a775c2d503523ba63108ee7967e18ea772c18107293b8e37b866c9dc324842b7885c9da71bf47694edf8a4e)))) (q (q (ReplayFast.packedGroup 6 0x26403c807b0e463ce439348ef968e31723cfc3631ad5022e07482db058d015602989b70d561b2c4e3899f00aa014c4db879f138601de3408b2c80ab01544cf88ef00f601e403b89930116265c167898e91df01ec03c80771326308c4e1408b80a635844db40558116266c02a89b30e9e23ba2f8c6810e6d022e3cf89c300f601e403b89930be2269c02a89b30af20c3c3b188e910d6202c04584c5184a26ba477c7831395022e139830f052a02dc586819d1b5e01544d9857900a626dc4a4808b120a137c1d9864f0d0a268c4c78095076a37fa3cfc0550f0e26ca156c055055a26ca2f8c055136626fc156c7871385025e33a866c80a717c46238097139601544d9807900ee01ec61389c70f3e264c6398c170d0e26ec4c789a318a622845a980530a7614bc4d38f0f1355014e623879f055a23bc02942ad8be201ec03c80770f3e264c623898f012e272c63989bb18a6228c40881a9055a351c279873b132e02cc1668bb48f3f309c4e385f1012e272c623805513661e7c5e789a70a5e150c2bc89ab1346130c6078c868be3025c4e585f11879322e16781a91b462d1458b4c8798e626ea641c197036d31ae0748baa98bf033427b4c47938601544d98c270f0e271a472cb47171a2392620c01701a130e65c688091d6917c604b85f11395309e04b8c38982f025c4e586310136026439286ef182d2fce13882b697bb1bd45ee4b1186421daa04bc097138601543c289b2937f34f44cf4097933e025c69e89a691cb33c426f4097812e26ec4cf88598cf6204e1758738812f01ec03c8077133e21644e38b1113263104409861f0eda026404b88e5072a0e5c645832106ee1ce41548687131e268c0d48b071132321c26187e491cb0b34170899718be09c42d9844490b301543c189b2902701544d98c6b188d179e29d8e44888b187c32e42f5832a06da155c8f505072f0c6d942658996171460d405580aa269c29a85e680ab3cdc4e3805513961e0464185e6831f055428340958afe0efc26f4053812e0254029810d021602ac06840578166034c08240559e6e026c04c805500ae063c13289bb0dea19d4391874b0db109960c782ab0bce14fc4d18bf309863cdc4e3809b0132099439186ab181e0a0c4db86270d8226fa155cf37138e026c04b85631e661862141c09901361c8c35583ef0986303c4db86c10c8a26fc4c7828310ea229c60d865f0b6a071c613877e85072d1c5b988c909c21d8c059828b06123282132c5e70a7e268c5f983ef0a82270c261809b012e025436d88e5193a196c2da88a7115a2ba430c8b470ffa236c2b185090e66138406982cd0166040a0c7cbf30bce15044e1853f1346130c79b89c70136026404b87270e4a1aac36d86f50dde23944dd89bf07de327432d85b5114e22b45748619168e2dcc45988c90ffa236c2b1881309be1a8434f85090e6613843b18547077e0ed40c782f50912111404e8265055621641414deb8cfa1bd466c4c738136026437a8c72892312446f54f3b83620a9279cc6750e8a1c1a79bc7430e8e026c04b8f370c32179c03b807b0a5217e279bc58d10253cd6356863a9e6701e403b807b0af215bc4d985d7135d3cc62618c9e9e5f16d4790cbbf183517c604d80990d561ab42f84f09859e32b277ecb8d10e93bde5788c1c9db309e46f74bf3935617745f94c8b84e209cc64589969d7f0ecc3254ea3821a042c05580f096ef0334279424d86ae0b6402f8e69027204fc183838d0ea609345bb829e9cd30b641504e5f940e28dc6518a309c8f0b1c78682c49c0f0a8c14f81451c0d390e14f832386460c940324e3185460a7c326864f028a11f4703c23500c937b65848bbf1c8d373623f814900c936262688d88826f15843aa815b026e048a6dec6f70bb612a26d6c4c5158134ae44e880b1d6618f267dc4bf0a62184a66ac51d0a25226e35b889a99a7265c0098011002a233261fc5891d9530665258c038f0229325bfc4bf0c39190601380250c812de602888bf0d752c0631a8eb295f709c46f64acf94f6390c5134acb885e30024bbc4c5189125ce1cd8e308017002c580494580163afa49ec00b1cd124d60058ea29263002c5bc492d80162dfa492c00b1b9924860058dac923b002c61f407f801601fa03ec00b00f900ee005803a8103002c040403d801600f248cc00b12e500fe005803e9203002c480490f801633523f7c00b0fdd241e0058cd291ff002c67d48d38016300a463c00b15950cc600583308b2f002c2cb488780162bea032c00b00c921ee113820888730b9421c4837827e0e4a224c7430e920dda21cc00b106e0cb403e803d007601fc224826d10f61d0c3b587491182334c21c88c705420e440808b930f0a231243dc6cb036e0a7a224c32d0e920e3c21cc743058e0dda11fc1b7054901761e283bd159d016659783f108921f82015c61f003e003c014802a805f12fc33e8438805b14242468506801f2c14469800e805735dc56181eb043a1e52014c1c5047e197200fc1a7001f0684568400d8986138c0d4800d077a0a5c14d872b04ee3bc431d879704461ed2006c1a304ea0a5a005c00d0016003c02c802b128a00bc46288cf1dfa221c00f8785125a12fc01689310052220430f8dbd09f621ec16a873311b623545748bbf00ba3c841f284130cb6184c3b7859d0b1a141449084c510b9) (q (ReplayFast.packedGroup 6 0x32927a9cfed1ea5406655c8abb0f0e2a72705ce0b1561405e55086dd153d40563c18a98a0272a944c289c5155a279c50e8a03005309c4014501195762a042df8a9aa013402453c500f8cc2296c1f78a7ca01b32ac5508627153d3c165418a9d1e0a29ca805ca7f0b7e2a62804c5bf1525401e13882b2a00b10ac801c47507b5400657382b29fff058c05780f09ffb2ab42b78a8897cf19ec5f34ffb87de130c20d88510ff53fe60308063067d3fde1a1834515853fd60e286e10cb93f160c0852905ca3f141cb826b04da3fd430b861b17da12f40238065028e04327fac5df0bb63f1a7e2c2e50a5206047c68329097a3a2430d80530bbe176c7e3826b072a3f143914fc780263f1a7f9c47508f618727f8c35f07293fbe37886f318953fb66018a489fd7317426f84c514e93fa60328f8d1f253f9e18987629fcb11ec7c64bed897e2fb27f1cbb70a253f8614087e49fbf076433948358a462dda1aac075106a0d527eec0cd1cd535060888d409fb7096c0ec4fd78bda3f5a7eccb4709bd3f5e2f589209f7319e470047058efe1c141658fb91f613d462f685eb0ef61ddc4c781d705963d4428889869fab03a47e9c5290a293f4616f82c89e9b147c7a64fcf89ee03dc2784fb59f9e3d441b587791f6a19ca685c0150806342a7e5c407007d1c1607787049ea33f3c1658f510e0a3f2c01d4fcf86da3c727e4c04702093f167e28fc89f9b308c3384fc188120d841af8fc09f97101c3394fc982da129c12f8fc7802200544604fc5894e05b412f80129f870d844a482d906be312c1634fc180263ed27dfc6f70df2312a7dec8c70ed53eee392871d045e09ba7dcc5ed01de19a428d4fb78dea1dfa7dac4070812004401f401d802a0044009801c9f67146c204898e9f63075c492851a9f5f112c254847507613eb63bf8fab8dfa1bec49a4fa980ca0f642784fa78cda075c4cd4fa586c61dfa7d1c49708153e8629a8f5909e53e7e0d882a29f3b075c1b582c28e0b1c0c3828c4a9f370a8c15088e11d4a3e327ccc04702153e5e0d98e070ca1342e685851a9cab130c62b49158dca2452232c4651ca93e5636e8627193d3e4e06482a09f2314fc04580e91ad20fdc5eb89489f1f15bc2ac4f8d86560ca40324f8b819601927c4c5210a2514de29b8b8a9f0f2d144784f8586222b427c1c59f11fd354e3368d530ce1081e10380129f030c7c18e80649eff19e44cd4f7d887e1eca7bdc35705853de62e28c9e9eef0fbc62b4dcd95321594546405380a63732703c0531c0d390e0298e429c63014c718494580a6251249ec053127924d602989349263014c498492d80a624b2492c05312492476029891c8027014c009401180a6004200ac0530029342e0298d0a921f014c48747ef80a61fba483c053120d23fe02988fe97ff014c5ff48d380a6234a463c053118d0cc602983308b2f014c2cb44ed80a613b2443c053110d2bd60298af480cb014c0324f7583562c1411182929ee7014c4908011002a004c01f866e9ee31bd45ee866b07fe25227b7c61f0c713db602985950b2201927b5c14119493da616d800b819a002a7b3c7430e8e2a4279ac6211e693d9611982a49c27014c00a8e129ec7128c2538c4e9ec32c245668c3b0e560ada7afca13038e2a52191c0530645002e0298ca50546002c7aec23102920cf27adc23504660a9a70ac0c9184b0b94150482d80a6005470a421b80a60b1c3388c250cd900a616781c70c3e06a431e889911462c2456687a71022111432f82b3056e00a40f58293052e123c0aa821b02621ef44164b5d8a4e2d727acc0530b36167c0324f5780a6004c008801510bd3d5612b82089ea7306455b4e0180a60f5c700864b0c9e250423f823300c90ebe24e83af08ad3d4607682ca98e7058c6394dbd881212dc6de4f4f8786106a7a6c3fd0a253d2e36e89fe9e9309e46634f478302186a7a2c7f10f6120be2ac855302a620ba134c2690e453d0e3108ac09e8309b41cb4f3f84f22b0279ec0530e3e1c7413684bd120e0cc43b54f3990d6317279bc6ab1e6712ac38e4f0f868e09e415d40df81be01f2760c1790c2d3ad6029860b02fe23fc39140a98152045a745c5270a2539360eb866c9c8b0d1c704c83d1bb323cc3ba4d97894625226c2c3ef0dba304a6bbc3c30986187c60d8cf110e9255e31089569a5b0f0c261861f07de33c443a88a718361dbc32d4cf1971a2d1c31c875b09bd33be1f78c129967130c6074ca193da09e44f5494b9296273a643c16906dd31ce05781229897014c0088934988f33bc533856f150931161ef8480987b039c28a4c2780a6004c00a8011119530960b48af4984709744904c1781de1452490c0531241256e345895a8b5b1ac462545a98b5201842d64be9899634b25ccc4c51c99007e012801e80bb009402e49cb806e3b024e3c0251b2d270e01a8d76937f24cc6c249bb8d9a3a2a3e7c3a70f9d26de3138c449367147472949ab842e38224d3c2551bb121ee0cb887a93470ecc21a488180a6004c00880151101267e0298cb293372fa44c7499787fe25fa4c7c0530022005400989009293014c5cc492180262482482c1b50ca121ce46b8809162d0ab613c82b681370b6404cc363058501ee13c88c880f30d1c687405581660a82029c05500f2014c43989b680f30ab44e3874300aa271c02989b70136) (ReplayFast.packedGroup 6 0x1d340b283d10756191c23d8563076619d43409019210a0dc48469089211f14a42895089a116344c8448a7120f22a02846cf8d2101421680c8563210a1804843d08b211229c454089e7210e280a845ca6f14662ac453f8aab1402130c62e862704e639d2844c781150628144f48a73210f0b5483c5085a0623d4a841c14702920a9281fc085207d40e63a681392106164c0b285892071420e0b2813920f71a0c60043818702186a83cc86918b941de16d82a282cb1d440b25047861e27ba15ec55d027105968238687208e0af409c847b02ca13a43a685931eda16241ee801b041e4174136873b17260de4825505d949a292c3c18a40a08f1d3409c81650b2b164c1e5c58920310af609c81650b2a13a43a68f6d09de1624043808304be414482383cb1d020dc40c180470579411e09c81650b1211ec3a6859307ba1a1c80c503f810e0dda814c68707b905963a381648677130c56c4165827211ec1f18bf720861d3419d816d2076059400a501f84f23ac21f0c5d320310cee09c847b067640fc8218bf707c610bc82386870e9a19f41f08707010a0dd424acf4720310f86254801502be186c80c41398ea21d543a381390d0204e480f83d10e9a40a41f0849506ee097c128807f20ee406482e80c309e541de8148377010e329c82990638a6a406224ac74d20c640a41f0835f1e061d3480f90190a6a125280fc1390d02407a820cab3143a2ab465189e6a03f1d3480f902906ee094412f906302720ecc83d90410b6a1a0c33a90190ba61c8c255907720f241fe3c0907f156541063a69029203e0ddc83181390c8e4104840c2e5053d41fe5388a81155a297c83ec4c31f2941ee8148377010e329c3238561015a3be483ac67507661a0c5db907120322cac255907720f21e0451a8ab314e22a045568a5f20ea280a83cca6f14662ac452e8aab14fe41d45005077946e2ad45398a61140a2abc541907584e6189c7fd4e5f945e397c4e850718a2614a480c4f03a03217547e3801500223c0c613501f82721a0409c90630e9a41c41f0835f0d0619d40ed902906be40642ea80152006407a839c4a709320dec3915071a0c60d7c3a6902902721a0c80c8b2b08ea12dc00a83daa0df11bc1d683daa0d73a040324acf941e2b3c4ec50699f1a0a92831c74720c540a60428ca72051418e3a681390d023d4a15ec105057a043282bc08706dd04e63aa81389d271b743ba41398e8e04e224ace9320a6329c24a8612a0a741ac2b04139a0c604e469e90529e973d2c4fe50539d261d348348377010e097c12d905720a609442e98723085a416c3444d858d5a3612836ca1f05a22812835c0ad09e541a682990630e9a04e4749835f1d1e41a42ea8fc70022309c3c08e12a0d304e483190531d1e0d7c7498cfb1c7e1a248348619026e0e0c00886f70e4541a638784b7131d419e16c88e0a0a71d34749906706ee021c12f825120a5419e831874d0272406429d8b30a0cb188451850639d261d341ba90570b6a094412f808706e20d041d9905320ba417c33d8b951496290c8118899168229343ba9061948e1b74522505f8e9a3d4a82ec6070e45416e33e905a9d2702147495057810e329c82b8560a0b719cc82cc3ab0815415e09c8083015a13cc217825104b6097c04390530a661c8c23a83dd075619cc344505595661b7455650538e46414621684750981412e0dc8236a04b1b747984abd8f06412c53341398eaa04e22afcabd14910596343902482731d1c821813902ca242421786870abe184c091501f98961c1c80e82c68273411c19d856102721a1c823874d067615840b6837506ee0f8409c85b520860ecc1ef83e3002a018c2f285d5094e0b8433d8723036e4034723837b01a60a7c80f8d05a0a234145385051a09628d452f8a81155a280c827c273209b0fbc72a504b8f06295454a8a931aee29da09cc74d02da0dd41bb9043204a00544a48c4b07be0b1c217904b02471d3409c40ad815a048a825c3810c3941265538a7314c22abc6bb8a82a08f097c12890430e4541164af8aba92130f7c1f180191211410e216847507c54106128825f20823e3219ec06100c60cf281fc42907560f7a1f0c3e11d26004c12b8949207e191c0cd4e9382da0594749503fa07e10b481d504188ea1c8a81fc01b07ba11d481d503d98ca328a81dc25104be1c8a814c16d02ca1582250c36d06d6004a1f0c3e10e9a128481485d50d0e04e2814c68719f604e63a39018824704e409144a18eaa1d3481487470942175481cc6812031128600b8087010a0dd43409019096e186409b838309421c8a814c0850eaa021c3a6837706ea0f8400d801707ba018423781230ac23d8c69e868898572a0c5578c2b14c1409e4fc878314092ef61398bbc889b0c3c64543e180360f84813844d205140de084810b027e034281ac6270cb940ce536862714d53d7e7af89dca04f0f843409026a0633e34817c2d9053d40b651384c3144940ae00d80170ac2048c03083db085e10a428950278eaa1d341f0801b0d060f6c042801700c2048c81350298d060f6a1f0c01b07be1a1c3aa8085002e006c1f0806102460cec3a690278e8e1584812c5d52033405480c5023a01a18f44ad902193fe06a44f1501f94c22aec5418aaf07de257c77e850aa03b0dfc3915015a03a405455b501d8f021e1454d501b85ca))) (q (ReplayFast.packedGroup 6 0x11a15ec2bd152d255e4ab895313fd255e4a98da313c524d63a38755126a0f3433d86870d0216d405683ad0ea2006c09c874d20ba40a4821895714e62aec5308aa7155e35dc6c78a8292af417480685b512ae0b9c7cd8b930a5e03dc55e8b6120fd255e80689570b6a14bc68249579926417249ac7470ea20f343a6867b0ba61a1c34085b512ae15041f18ff3030224d24abc74d0cf61a0434383b31a7a29345258a43148e28f45228d85147124d649a9049157524d680689351566297c5388aad204a2a0249aca43147628f45228d771471127652b8a6914f2413454f43cd815a0eb41e687470e9a1d443aa8019026e04e41d990191ea6186424e84750e360c247c68395059a24d44ab8ab915762c7e59f895e92af21cc5198ab7154627945008f8712ad21ce3c08733146a280c552909910e524d61d6874d0e8e406400c81370c3212dc7a987510eaa0f4483a449d96561c6c1c943cd8e8e1d54056874d20323d4c1e6842f21410f362da874d0ea240642e983cd1ea617642ea801504d604e41d98689208a24d437c84752086181c3058b1f20b6438c1ca81bd06123e34166849d0f0228cc5588aa313ca286c50086ad191512766508ab31c7e287455290991406188424e82b2a0ff2acc55686dd21390f367a98647079a0f441e78675194e262c818820c994f41fc5588ca7155543a653784c314fd439e1698a0ca1cb0b346b450e38baa0e4c1358014a1c3292486fca4d0f0a290286ec9f30352275a86cd0d914b5436e5c6895aa1b329b45548a7d21af130c60d50d583522792869ca0921a30b4c4e950cf8932129c39150cd8f062a5c7af896f1529432e4f086dd13c5425e37e9096a193128c2538672a13342644f350b5a16a283a056c755015942e618d901aa0f7290c58dc6ad148d0af62bc8a6c815b1d1c58d80ad057a40a63a68e4b9a7a41726fac2e71c212fde0eb82c2963702b415e85330f8e04845fb902908ea187407f873a893b31f440a442d8a822e4a15ec0ad02421a1c1ef41218d0202b621680ad0242164c83d4121815a10b43a682bd203103ee0728c4a815b1d1c3a6842d07661d4409086830cea02b407d849d18e640546398b1b1bea3d4a58dd053163531ce55c8ab5155e27a45308a1f1506189c16983ef217103ee21686830e9a41bc1ed80611c9640642e9856118e603ea85cd0b90e65392e2168683015a1d3433a8751041a40543a8842d0cea1d340568683041a392c863ca33156227945558a6f143629fc13c8ca30c4e130c6f74e4b87b611d47a9907f07c316d4595420d946e2ad455789e9143e375413c81c70c4e08343f140ad8e9a10b433a868302421d4409c80ad07c2127624e901887c30f84725502b85b635a2725c3db00c241bc815856118e6146c165840d010e076a056c74d085a1d4405690190cea1a0c1d990531ea62c6c55c8df595622aac53f8a5d07de26dc4568851083614d40c08e4a963737d43c08aad1502279c52f8a0315661b7431382d507de2c6a6faca37157627a450282d5061e09cc39988d70a6a37d2862c71b0729430e29a81810b6a185a83ec2c301ea0b2a829c53516ed02b63a680ad2031329e52e8a6f20fa29fa056c42d0d060f6c23a906f0e9a19d409087510c8e04e4056898b1ea62cac2da907f14662ac452e8aab14de29fc50082730c4e41324c5ca3715722ad455789e91baa281413982d502cb23245c140ada0ee02b42b085d502ca0b6484f826b0e46308c4c580ab0591059619e8164893b174c28e9053194e12742894c2b85460e1415240af815e00ea090c7510e9a10b432386830cea048482f90190bb205e429a8616841b2ba46154121810a329c04183db00c6083486181dd033601f409085610bb24062861c3f71ea5430651a8a2b0af2289285fc16b217d402e8058ab8a17f058c2b04dd59baa29ca0adc5d902b6158285ec60b0725056e0ad8618a177032c7d041ff86060bfc12181fe9a071bbc3bf4b339666243209dc13b1a0542e646d8ae9187542de1f78c3aa16b282c60d8a16a1671e1c61350b187de189c857c27918ad42b65358a631836293a41bc145106d261e13c8a1a9203263c4c38900a157035c4e540ab815600ea854c2cd0729429e090807ca14b130c75850a3861e0c0a84dc51701562462781ca81155a306c52f4ca199623282216c747085918561a38a0c885b1d3484d8bf70c2a10bc2168f02a14306045bf509f98960b12781ce831ea518563a6861521360f7423a8f02a13b297c5568a811c7e1f6c632cc650ee93c0e2ea85d90d123d4c82280131e05411637c9096963f2ae482289e9143e2b841698b1e926b4274008893512420b2a84ec6f903ae416a84dc74d203138fe51a83471439239e71f83472135022608688e70112042230ac74d0c2a2fdc80c46158e9a406484e861492af1e04551895715614276217842d0c25426e84d8a2c9c7f38fc50a509b92ae28c271fca19191e254a30ace3f07ba0f7c23a85350ac218540ad9052a13306a4501509784d61c8a5fbc58917ed425634383e2a127175425450298d0240a212bc25704a208da848ca1505a227ea6dfcdbf14f142368468a4a82731d5409c508d949242263c38a40a10b05a462541398ea204e2565c4e915950af62c4907a82730af409c50398b1e01921b8ca7109862a020b2c2db053d04e681c81390e8e) (q (ReplayFast.packedGroup 6 0x2a8c555875115621ab421985d30baa1764709826b13ca1d5451990c706be0e3c16682d9193910ce1f1868907c6003455b87511ea640643aa8a331626431c21989e515462ac43568aab204209b40c08c289d0702cc62a4c29872e30a41668c9d94020c3c78f4b13897e14947a34873902a0aca006c747001a0f8c80c8f530abb1a242c484bf0a623a0a217cb13162d00363a390eb0b6a0f8c3c090191ea62ab45528a710ba617542ec861f1502309c261826b0aba2acc82a8c9d07e2279c87b90f5061200342178ad314060b544394ad385b23b92006c4c3138a261449f8f810636117450182d50e66235c5c68b47101220f475685ad15a6003287bc78106be0d6421750f583020e4a2aecf5321d640642ea87810bb2309c13583e30aba1bcc75a868921e714fc5bf50f18da60cbc3b550ef87c63d4c80c855d0d1210ce0c084329d5f0054757455d8aba43aa876cf8106b20e4a875c3e30d121d1c8754d99971a20246cc883ca1d740644308f52a17f289c13989f4a10f28ac13989f89e9f024c04689a907de108a242c48f090a3d3a83ac28d09c5114e25e8452a0a70b0c50d4c3389ce137c05c8c329f8b051c0324ad384ee2b4a7cbc6e707e6196a6ffc1db059134ce16c82c2994f06f41614c8386b20d6c709482d802220b2639c8ff20d531c6379826b06b23ad41c944538d8a02b42294aef838a1ba422244538d8a114c2c58480931700dc01a865e92cf14c44b34121876631c409048c5844e320a460c3c50d6e18e2430c18117d9180625f85250c25011642180448b6706a479a44dd89ba0a6a1f1c7510b662ad43a38abb1572151c6658dff0d0640647a9878707c631cc16c90eb1f2e408430090bf198a1fbc032891d090206c422788c08c030aa416c804714c227a455c8aaf1312250c5398fc51506414c6ea8b2b0dbe17544308fc301a62d821f1c7471ea640642d989e90d062aec55c854719961d543a88dff140a34cc187827305aa0f8c4c584f70e6602cc57743e38ba60f8a2d9c7470eaa1d446ff90191ea61a0c02385b3210e41d487582d91f2e40843008cc5217e1fbc032891d090206c44624601a04218041f08ca6a10f1a0c3c08a35085e0b6415480470c02421a2d9d0191a6616ca875c2d9097a1c6c25b8f8d1f860e3a871cfc305893e5e0318f96a1b712f403250cd945e1b7451850bf818e13da83fc0e10075336e314865a85630fbc1588cda8f3b1e74432907e95c72b8c58650a1861e09cc17e50958f823b263158ec8847b071411e486187de189c4558ec510ea21e43fe81c1168e232442788dd012a0a0439981e50842108c1da8861096141fe210842308c612c2829ca8307de189c4c489431902229c4568b470ffa06048298a731baa23244558c9d04fe0a04069815720fd31ce7e28c72a10f297c5568ab30dba2a0464088ad0ffa229c5a38627130a24fc0c0905314e2329c26185cf1156421c41e507fa0fe040a217c9e7146a2ab42178a1d1c7e22bc16981c7103a343a849c5cf0ee9421e13f80d302060a0483fc0b301b6138c3e883b50f2541d651989e515622aac50d82791946071c1a388af103a0acc15d82cd01a606045ed810b0a52431a829c58920a541b64e882d3140d37fe32181208b6716cc6ff8ab71566279c50182d50e662ab436e8a5f11b62ba4640906c9bff37fc838c53509e134ce69990190b1241c4300898aa0e337fc5568ab7146a2acc4f38a0314e209cc31382d50e66235c41e84c320db18045404dff8f022aac5588a5d140228cc53786dd04e641b44538c811bfd41b646484c31bff180453f4d338ac6328480c85890b6627244a18989155e2ae451b8abb156a27a45028a1f20da29cc313830f0e66235c5b9880911923b343b18daf098e1acc6ff45b3994216cc689842f0f0222bc55689e7143a38fc69945b399422aac55889e51402286c51982cf1946071c1a385b2a0bf1bf41358260a0b7297c1f78a80a0931bec39150438df61dfa81cc4b30e4510ce30c84330c2d40a61728fe89c2700447095025898622aa810c58b20713f462948f469f370d5c7e84f8786b22cda4b3c58909e1231622788c48f6f1b7464e4495833e09d40e087b6885f1e0482043e38a5239ca1e6c6b50f650f2e25b8e80870312dc1c040ad824219ec05643ad85ce2382056c74d015a0f2c2c9812108f60eb41e643cb824202b423d867507960f3633e83e2875b19d4090c747024104de86e8a6882430f34056847b075a1d34056847b079a048409b83e3085e410c24a905e82430484056847b079a0eb2090c747024109664b38a4c82730fdc84f41218e9a1d441e687550242006c3238137015a11ec2b1813907663e1c7a990190b1e019412c8f8d210d09661368393046e184410782591d013e1e1d590709c97276453d8a7d141e36160e3903496b318441c94abd93ae071c5064935896e424a1e6c74d079a02b42c485931c95242630f87da879b1d341e645958c4e197a1e6c59501590eb6340909482b72a848108ad8826f1574056c139015a0f343a88747126a0eb43a6801b0eaa15841d583b30d021a1c33d900d026e24248218083217e076c5ac82cb041a056c55e8b3f946a297c5568a811536287453883ef0b7e09e472a4abd957a43343c19009114e436c54b4137875a006409b8b3f205134163a6905c967f14cc30b467f8cfe) (ReplayFast.packedGroup 6 0x2fec65fca95155e329e3c18aac8f431e844a94bfb889a3414226874d1fca1a04806868717f62aec5388a5f20aa363c8088c139e622a025fdcfe50d021d3422686871b1e0af25d8c52f17250af65bd82bd172329843c18a54857b403415e8aa714f2405c8048f30857b0f0c5c88bb114fa2a5c15e8bf98b7e2b5a5d8c6ad0dba33bc3c18a7697233c145a6895e96f7299c3c18a72889b3f9422685890a66184c2788715015911362268a451fca1a04226874d0d0e151c5bd8b910a4e3a2c5ca83e5149a28ec525900d1762290c8118a389763226458490610cb52e462fd900d14762e445408abb156624fc4e28a5f154a130c1f790550786304c32d86af0d62229c5a3910518b92e4651c8a431476291c51e83c312b6226458483ef136e29325bdcfe50d021d3434388e71d160f9451d8a4b1472290c52383c312971ab44ad8c1311321b74584894e91cf239c725444d9fca1a043438d3d16f6252c51789e1153e2aa45358a7b14b22ab435685271dbe0f0c59889fd089a285a4a5cb7b1fca34f42fd874d0d02329c4a582e116620b0c2938bf917f606f45408a7d14c6445c1e18bb10889252e5bd8fe50d0234f43a686871c96149c76f8e8b17221cec65083e501a60b3465f894b15762acc53889e7143a10cc501494b994232fc779894b2046275452d8a61141610cc4f84cbfa01a2a9c50a8a2d13be405c1a38cbea0470f0c811494b9132228c5848acd1022397c4a78d5512953bce5128a6d141a29a44eb89f30d5a3c22725ca51150229f45318a79222e0f0c7258bb19762256a653cfe51d223f9469e874d0d021a1c81f8d8f1de52dee7f286811a7a1d34806868709f62dec6538ef3145e2a7c5548a6b14b22ab488184b707861ab426182e112b63ac43c888a104e602cc5a989fd054231741be85630c31329e3a684fb1fca1a043438e9111cd2dee8068b7b145e2a7c5548a6b14b22ab488183c30d5a130c1708eb10f2209cc05982c5058627f415f83ac96f7403447382e1223228d455d8ab314e2297c82a8c8109860fbc4538ca71a62034c5bd8a02a233403488c89d514b6293c5118a5709864474139911aa23b1ab43f2889918a6446e21689f0a2330b8480683ef22321f6c45388ad171a1ff488d84c31a86142288dca6d14d23cd421690dca2330fbc806911309863b666a18ca7994e3b12473d00d09fe083488c8ed91c7e1f6c4538ae9171a239c30a84c30786446c3f146158c2a2892882d10509c53bce8068ef314f629445408a7d14c629e488b86ad078618e444c8b091c960d7c1b0801c9de70d0480684fb1de613fc8814ef386be0d847e18f57184e004c008801513262344447887f112e09cc26183c30d5a3ac227fc4fb201a083488c8ed90fb613fc4538a3514e23bcc50e4ed993aa296c5278a231416130c76c8ca289ff1f6c45388af15d2207447b877509fe130c696883d2237285413c8a2c89ff28945068abd04f20aec27f87e2a233444c88a90cd0dba130c1f789e321f6286288bca830dba29f288aca5b0dba298280bd017154d444e53686dd14e5440e8068a2f1552440c5565111845608c41c9486990d23152887ca810f0e29da886ca1d0f0e284a885ca3522131e1c5155107952a1e1c556510582661612881ca9f14d629ec52c8a170d5a0f0c13c90a4a20312f42c58b2aa1ff12f47c650fd859e280287dc2791bde30ea691cdf11a45223605c888ca1f30d941b38e129b6336c453f50f78366194282bc08520ad43be12b836ea1d7057c0b4810a9de709e477950c786ca0d9c61350a98dfa0d943bf505f959e27641698a0e9fcb1d340064f0984f20c3c784450191aa2b3446d8ae911ae0b4c0e382790a013f8616a88f09edb26e47a789a09e3f004c00a887e9d6b3ad452b41ad89ee238415181ad1ed93b9632f82af0fc90af615e8ab29d6b2a7c53490d714f132765178a27144640b460d4c83810a021c37d836f0efd31ce0bf8618985f0d9482f496781c600ea446c0b700b9215630f8b0500ba18e226bcfdd09ae3f9480d458580a222342c2470985a230ba1f1c13f02820a82006c7470019016605180bc801b003455d90eb07c62ae434489e90eaa28dc3849019154e2abc30f85d30baa176425f8fc704d6215463980590e66235c5c6812112cd01665418aaf1312250c4e4854714e6375402c873298e70b4c50f818106be42a202cc61f11ae236c46a88dd171a2dcc41e8ae9177e386c4608f6f050201641de87630626003a42ac26b0d56258c379872289af14e45bb40598c3e20f413f8281171a23042c087b110aa135c3c7895b00b12b4e6c88fe10f1d135e1de84d7107a0a0413f878e8e130034526455d971a3072006c747001905860b68160886709c430f81a9059e328c6cc88a6801b0f8c0068aa320323d4c55b843321de1a242ec85d51c26174c53f8aab0c3e12fc4f2855d15621ab43848a3318e6060455585d50bb2384c25f89e50aba2ac43848a3304d6174c1848b7f0a62431c1af839515a60b3478f8a0098e70c242b185890b161d8c5378f8d11c6130c5008c2984e61f92384c6dd04d6187c18e8f810636320c8108a0118a622645848af712de1a7c35081bd087a07d41308709015a12022aec4bf0bb2175470984530de62c4c639858f21e510ce7a9901907c615742194b1384d61bcc75a4433801a2adc7a9901907c6))))) (q (q (q (ReplayFast.packedGroup 6 0x114c88144ff9a0a17642ea86570e8e175c27f86148caf0b9c5988fc30586182478c909e89ff34142ea81230e8e175c17385d909fe0074473845384d61bcc58983971f1a114c67644ff9a0a048c3a385d70b6a130c4a584ff21ae21d443e8bc3168e207447a8b7d167e09e41a3883d0eea187c314862b0cae1b9c37489b512ea3c3c06c80d715892cfe50e8d77142913fe3a382e71a0a175c2ea85d91416223c1a3873904d613fc58984531f1a0e5a4a5caa714c2287c30f913c8c2b048c173913504d618545988fc30c120e5230aca7314c6185427f8047162615f62a08ea281a3341415e85d50bb2034215ec9ef057a1a0489242bd948a27bc3a38a3d147634142da8a4b148635dc51c81238d0e4492006c1230e8e32fc880800d057a1d1c3138da5001a440415e8e4b0e9a187c03b8cee857b329c725874d0e8e0af403b8a371c66252a15ec74d0e8e34142da913b0afa358459a86870ea20af455d8a5f20aa304a2bec74d0e8e44dc3a3874d167e01dc89d84c30e9a34142da8b2d0d0e15f42bc8bf904f2315c1f7878314c12cfe55d8e33167d45064538c3aa27b09e47bb4e4b8e8e280c3a690269c5f1f2405d4459832a076a006c459172229bc5558a331c9617642ea85d71c260034717913d0c3e189c5518ab1227f09ac36086f30e3d44f62eb800d04e629fc5558db1116a23a43a385d7157217642ea8e130b6a2adc18784c31a6221d486b8a5d11e6229c4c089c1127609ac25f8cd90e4e1b6c37986ab0eea2ac43b186a10afe16040fc8f971a99392e5c881229c5f29245c8c4591722392c2ea85d9227a29143138e2e97b31a1c25f8bd90e4e1934009822b0369392e22c8b910baa1764725913d1489392e22c8b910baa17647258a21227b0a140684e4b8e8e11645c885d90baa16d41428e4b01a3060417585411c66011c751810d0216038462580d104d60d7c41b4f298d024472725ca3b147a392c26182730ff61ff486b8a430d023ca451c4e4b94961504139830f1aee267c51c868717b21d0435589d3059a32b25ecc687097e2f625c8cb910e8e392c65fc74d197d392e313874d0e8e1d445598e4b156940b63928cc999921c7a5c8cb91194f2a543a68aaf0e8e329a5c8c45922021d1c2da8b91205a1d3451b8e33193a252c43a8d61196220f25c8c7470b6a44ec3a68e33226e09cc5c8904d14bd2e46261827318ae0fbc5c8513b8e8e29c43a68b7aa26f2a0c53b8783150144d600880152269223e00880150026223a89ac01311a144063a690c18e8e4172845c6870a861cda830cdf110a937de26683f118ad11666828aab1bee1d1c6828ab70ea244d48608d0514de28cc1398a7f098620f443a872f105644dc5518aab1302270449d8ab10e9a2ae4830818110c2186452e9101096e0fbc86b8cbd0a121dcc2e78bbd2142043c05281fd03f615843e0845907321e5a830d1352182341483082850ac6163c81087ef04da341c38f81810e0e422c12f83b3072608c43295137a18244d46828a3320c244da89cc8b70fc544de1398aab14de29fc6f7886114b937de3138df6a26b3414091457b817215ec270513381721382860cd0514913e3e00b90c09c2b0cac70a4325898a3e3a126c3250499400615a80d901ae4002007c641001d2fee5fd911ca11f101c8474f61838e3d827fac6271fe93e4616d8f909ee319f47b844958c561252898c6d31d01428e13990a29b1b14a46c6512f8bba3f52492c1d71249157e142855e97d70b645f54053846a014a364c6c90c9944b637081cd206944ae04f81fea25303dc7234d058e8e34127fdc7271a0e1302682d0611a0a2d0c7fd4e31836238c24d1c3e51345449e23d864a9a0b41844098d04a247189c3f24d059a0a448c83091258a820ba43a051239a0a41843a68f290ea228f45228a21147628e44f78a4d148e130c13986270dba408a890c22b0e4d447e0d88af89bdf130c30f8deea23b15046a84f3785ba1ce26f7cdef1e6d3fee3a68ffaa23708c40324ffba0ba0bac88d4f378986187c3f18ae1078624247fd86390db63cda88dd0610e71446639382530e0d445e3968ae50541441630f83c31ce9252e4a58a2c97f3287c5058a0f17f2285287dc47f08ee1c9a862c30f204d15f65498a2b14aa187c2be50c181da391a73ace7509bd42765028a6113d2375465c50618e8e1132811cdef0fb5407e4718762a013162429984f097772eec32d4f898786298278fc3c3203d3bce0088f1e9d1709e45044c35833a30d2226c7510899022606682e90a76022263ecc7d114d39c62a08d449ab31ff43fd4bfb8d0e011c17581810a82042c30d8ea302d243125d9c7e511322c1a57ec3c305420a7c059819d1765252e5138a25144628ac8608bf88afb277453b8a6714260fbc26190fa899f39c44ec444d8e9a113465f8bfb089a1d347f28681201a1a1c2678a3515762acc82a857d2022351c84e457d9576148457e8f890e76034c1f282cd136e22bc40e8d55143a0b8482e44cf97f611343a68fe50d0240343438cef1ab2298451b8ab512c62a747458a831a8e0fbc4e48989128627a450f894f129609e44538ae907820edc3f18b8d16e6133c007857d1fcd3a2e51b85211d16258c4f48a4d140a2cc47848a1e9d172e4c5264d599fca11346ac8bfa9c971e0c54b4d598f063562677caa70f062a4a5fdc44d0e9a) (ReplayFast.packedGroup 6 0x3dcc440801500260044340887f0c3e1a1c447803d19a61d344d787431232309c46884c50ade0f0c73a8ad91e3609e40ce8993199a217a42ec01500260044416803d19a62f644c982e7186e3a543438681111e21fc42e8c770039217644081c71f8e0054009801107de2e8c45687fd04ca217469e8b8a9d2b2f64596899297b30a147e38013002a2f6469e8755135e38cc89e801d0b8a475474a8ef2a3ab00744478013002a004446884c5007a334c138803f00720f0c2be8eaf0aca39d456b86211102225c8e8c67b182144f60098015002234f4142803918960bac29790369d2b1a0489e4bd99a7a004c00a801110be474400980150022234401e8cd31f8e0d1c41682cf04e20a144408b8b038e26bc15984c5102a34c430f86271de6225c34086c10e6e44f43268bd91d2a45fa01ec015002600444cf82e10079474e2db8f769233148448c51d180260054008803f124219ec33851cf819605f408244cd899a18b441e51cd829216c223ac47508f618628e5c5351bf140b6539857915752bfe51f8a4b148e290c50486210d5a09e457f44c1a05a13047dd4fbf81ce038c89b803a99932fd488a86f91991060e288816b1fdd057e1748c851ad2057c0c14bdf97be379c0738fbea39302cc06684e114e531f622086df0d3d2bc63998af11e69179e29d82eb1b1e38cc2f3874115062984557868113d20fbc63e8aa6a38f26b43a689c88913001404f83251d0a122422351c58b7e16dc50f874d14211306260806304dd470e0fd82fc91df23bc43a51c194ee2a042b48a749e6f19ec79b51bf80360eac76e423f8ed61b4c46386d1019e13dc11f801b07b946f63108a46a37729dc2618a66a35f19ec8924f1f94f2283c5288dbf1e3d37566ea874d19b9460e2058fa3010e46ba3d0c3c30f41337666e918314c5096612c8a20991f323c50e496392c62aea8dcca87151e1ab454551b79d42138c8daca5f07862a928d8ca8714ca2a2c8d88a52a36712f466d51b18c4231228d7c6f71f7533768c18cdca35b13dc02982a0a357292c2b78a3aa353096468751a78cf62f325fad11517e946962ee8612a28b14ec8a251a39d722a428d0c67b2239467e7938a90a33b287c55781c717e5466e0d98064a333006c8cbc1951aa546563658c96a3270fa41f68ac49b9b37345375191988e2a3c54d856514e1463e168918d84e236b28c5c62f107930d661a84e2a31305ac5f8518794de37348c184e0a30b17ac2895181a30646042705183898a130c53a5181988e1594547449b8936129c30d4f6b814204c4568442b819e0ba429d8f6b0219094e8bf864b010e094c215871ca2ff192c6838727085710ac6b6517d898a2a428bdc51501ce33ba8bcc1bd0cdd3e265398f89154d45de77a8a6ea2eb08bc11a8392a2e706cc3264873919221ca8b8c8a518b145be35986b50f69225e00a80110026225a5e8cbd1056545b68878a7ea2d71ff428451698d9e1c82777c0e71ddd33be0088cee8baf2d1c40485d709bd09160e381f0805b1ed43d88797005a035c12251618f1e1e5c3d887d703f20c2c08c8302844f4584523420b844e082a2bbc577169a30c28a4c0e522913b8601b80331dc225a2016c7bd0f1e035c0164ef594ba0f0c5514ac794ce2b1c5494ebf8d823afa461ca4700f62822375c8c30dd517062e08ef4a2cf19dc7f7516580661f0a27fc4c311ae235441e8bbf0c5638ac27f8db2a2c70e3c1ca8f811f1a08d40a0833ea2c3189c8afca21185227ba8aeca7f215e286a8add0591ae5456654a8a6714aa435c53b515794ce315453b515584da1c7a8a9ca930f0e2a9207fc39301fe0e3a8a8c9911cc226328a7c94915ea39bc3394f6580a63d928a6c1b10ca1452e559862115492e9652f8a81174a2a926fbc6291bed452616d82c49ce714d47395147835e1932859d0b31d5d42de5548a7d14b642dc4f14b1b9636290a825cab115461ab455b420f841e412a63ec61f04e230ec0d48c7ca28b030c27a4f738cf63dca8a1c40b1fdd44f657c8d73036a018c1ed4f738dea3dca0c1c3e3030544ee38184050cd544de6028012a26b128c253866aa22b094c127866ca227181c39b5103878606a44ea51019e6a440257acfef12922bd43364cef802a004c67751019b82296a7e6c9fb04e22852480cfcd12014276310909c9fdf19c4611866a9eaf1d345c54b0385d22c0a682cf8107212e4688a8a589717003406885d30eaa3412229cfef11fe1aa2068c00d01a20af629e8b8a8247189c35040d1801a1cc43aa8b911a0a0af406885b50baa176417380770246289c5178a25146e288c7ab8a2d0c3e114c8668f30a18329144e989ef148e10cc50450ab845a1c9a84fc01b1ae53c6613390ec8afb0bac0c0857c9c9704fc1cb400d8e9a00346c790c09c87444c53549bd926e25f44de87b29b4b24bc4ba89b50f6533be01f803b0a35329e07482e3194e35a2676caad1bca2a9266dc7270e3a094c1374cbf8d5a27fa653c949058d00f601d803d058d304e30f8afc96372c6c5254bc189862f021eac6cd07a92df602f81b3110d0c8e1918e43054206cc0648064815b1944056864c967f0fc466d494b8b6a25ca473c6811c5122365308c811569195e01b8033006a3b1230ac58118a9003639887550019175e446829289ff036485541238e8e34142ec85d50cae0b9c09184ff1102)) (q (ReplayFast.packedGroup 6 0x437c46589ef141209c486983dd101220f42628a3b0b3a26cc05980cb052a231c6b143dd81c6437c2948c190e8a291c1138a430c421d1c51f874904b2288452688cb13de434c5048731102a23cc6aa80d30a2a145c2da87750dba29145ef840705da011c8c7810b147605f430288c709e21dac19b83dc844f038c60c8745148e437c3a482591442293446589ef141209c48698777147a14a44678815044e2d8c6aa48cf8d961d1c51f8745148e20244678a451192131451d859d136633943b548cf90122d1c3658747147e19d46d3864b033a0ecc1498297061202cc3b589b30ac638f451d47778d961d1c51f8745148e29345048271133a257448b84cb0b8a089c404883b1af6232441e8a450c5e369c0ce829306120c2c3b585630aa6155421f8d40844f2934504881511e646a43ba81bd0db61b7404b8a4481c7232c4f78a0904e2434c398899d12ba245c3a687430e9e1d2c51f8a4b211a2884523904701c628f426582270bc617843bb88cf02ca2912467c9ef13a6233c52186211cce16ca467c0130cea353c89b8bf51ae612fc82c42278e9a28fc48b895d133a282486988cb13de1d0c5258731211a1d3c510874b148e411c0718a3d099609c464189930efe0d041138a45119e18845218675012e353c57a81bd02ee343c5f6881520b2202474b864e919f1d3c5108743149609c4614883d100e205468781bd012e274c4788a42844f282446589ef04e21cc43a1908d0e96291c48b895d133a434c3a68a3f14961d3c510904701c628f464189930efe0d0448084cb0c4e232411388730e5e205443a8807037a20ac3848b0d052a2ef417e809d01b20674059810f03ea066c05888cf07322ca457349938e9a28fc26586db0dea1bf452280130c4e05dc5f690231471240639887430e9e320c3a68a3f122e25744ce8a0921a6232c4f78a4b211a28843a58a47208e038c51e84cb04e2034c48086f50dfa291400988c902ee21d45f688ab14712406069874d147e245c4ae899d1412434c46589ef0e86292c398908d0e9e28843a58a47208e038c51e84cb04e21dfc1a08c870e12096c40a88c9107a291431080971485038e13885290bba145406980e301ce3eac3bf83410e1220545b98809104635ec5868bbd05fa0454088818704261e5c6a0916f0ae61d8a468c19503b123360de809691971cc4465874d0e862334468908c919730644658747147d23363988743211a12fc3a58a470e9e28848698a0913a623344808a45124319f4490490191aa2b3446b82790e9a28fc31388c90a02071c2628a3d056e240451d49218dea2fd47dd48d1a1a628e439989d30e86292c3a58a470e9e288451f88d7171a23445218aff0d5a28ec4a980cd0a6a31e2468c8d5159a28243a78a2104f21d2c52390d311a203347d08b7d0cea29143138501038e28f415b890181a62d7a468c8d5159a28243a78a2104f21d2c52387431496235c6bd8b73168e434c4ce895d122e28ec8d584c51d42137c04a883d11920ecc3178a450dea19d4336864b037a1aac3f782b70ec604a404e8f849197434c5048a4d21be30643a48745111e28845238a3b04f213144e988cb0e6621fc46b88d5148a20f456686212352355452181bd01a61b2c04b86750ce23b8c32586f920b2004c2948b6e9197274c5048749144209e43a28a4710fe233452288d70cfa20f4465862116fa290a466d0d30e65232e25f853f120e336c30e817d118d223e06685351ca522063fe8f1480172ddc7ee847b001521fe6518aeb15b1217e526874d147d20b6019803517e625523f9c2e5065a0e423dbc7f30f261cfe08a81fe8873132c81142dd898a3de201fc5c50f6d00f6173874080732ac43a58ab8805f0db4009401585ba0a82009c0111f8e1cfc44086f5131d004639f8881105a00f47098013002a004401f80390f021e144658eaf133e10e44c982d510be225c466887f0352188439988d7171a18f41d9802f111e2c1c468859d20e1233639f888100260054008803f0cea240242fc73f11021bb44c74319852e0a4c098822306311cfe00e899e89fb071c803401d802600540088b4911961cfc01e8e13105a004400a80131692232c21c899305aa1ccc46a8acd1682236c57488d710be3f1c625892115b223343a288970c4e26dc698801d06820b2a00ec85f1f8e1b743ba84fd0b6a00725a4c85f1f8e00f43c08e1295b30b4c0e38078803b33bc00e49af8e5609d413b879713861f04374865c90bb20b401e8e13189600540098921002221744cf42b185a6235456681c71a1e0d0c1a28279177e2ca484a8500847b235456681c705a6236c574865d0e560adc15981550c5219847208bbf0fda0ac406b89cb0f1e393c11e485f802a004c0088b49133e3334669885f0e9a26bc62580111242004c00a803d1c2620b44cf885d17b21d648598b5f003a132c56c4ccd9242312c1b182ca90bb0b34169885d11992f6601e8e130026005400888d10e9a26bc262899f18961ccc46b8bd913262eac669885f15b300f4709873315b2235a5ecc013002a0044468874d135e131478d8ad991921d2c44b491998522c6242fc0150026004413c8efe8e6b1cd4330485d86c60b2201ec99f102600540098011007220b401e8cd310ba3dcc44081c70e9a26bc3438681111e21fc42f801d07de2e8c45687fd1e4e15f4757485f90ba) (q (ReplayFast.packedGroup 6 0x17148264b8b84b219ec0148c7703c247f43a38e711a222e2c86085651eee28f2860ca9514ee187c1f7803f029d07868028a42805300a46dc802923fa1d1c12c867b200a3c840f08a4c9e432a1c53a89db151227dc1e181a9167639c444c8d111e4107863a481e09eef2b5c52241e184b219ec8fe9005147a17145218a45183621e4574884f10ea2e341f783c30c3e3ddc5d18421160e07848f2402984b219ec52290050eb2290c4ae899d13a628244f783c3038e0b3c86091a9005147f63a391f319ba47f42628d8f147d47f68f98a3b23e61d1c6c78cdc8f8b07043e251fb9512131453551f9950e131453451f793b613144eb51f580c6017c2d590f0a3e7351c12c8687008e401469e91f189d646f604491bc89d731dc8de423f85ce2e4c19682a109d608fa8f7ca0f099628426c3d1bd1a7a096433d874304e2361c34390050e921d14806820d23da1f8c45388f315c2397c85b8e9314b227846108a6aa3db403441e4d87a00a27ec7e68a151b0e47ae3a18aa69b0f401412c867b153e277c16781c71b0e0acc1a391e98e9228b26c3d00504b219ec54f89df10322ba46518d86a37b401452182590cf629143a191bd13de274c50481c7059e46a43a48a20a37b27bc12c86871472430640c8ae90fda20545c6861f13a628240e38c3b03520b3c0f7841916753dde30f8f7684b31cdc29d825899c728f42658a3e84b31cdc39c87450e921d1c3a190050a820ba4175852f0a860b8c6888a4319ba28ec84e8259194228f467190c0a13b1d143a18f67153a159484e4ce3a37a38246718e54a3cf02140418706a3cb274413989cc816302c403e4de99bd227ea8bcc3e522f1478e1b3839297f3285c5fc8a12a2ff4034704849d1cea0f0c5c840eb946e09cc502403b81d600ea84ecaa714e6427455a517d9476131451f509fa2fa29ca838d09f15113a4e1a38e92a00b1a0439b90050d021b2c39c82eb04a540168bf86810d961934115864b0a66241c3b590710e720e140da8cdb003640128bfc6cb0d021cdc2a0917e849f0974127871e84a745fc129864ca3bf06041cb43d58d060f528ecc47f046623fc3f786d8899f274c7a091d913ba133c4f4878123aa279a267cf4123b2277416680e1139e06048ed8fa923c60d9c00984b70df61864267872300a60e5a267c18123b63ea41b38013096e3d1c2948535099e275c30c856306ba274413c86fb04da0dec3a582a12052278c059847f09c21c7443387e50c4e477a8f1c18123b63ea45f689d50e9a276c1c883951a061dfc7db831b13c61b6c38989e113a2189c7a38279087214a44ec51db84d60d941ca4f419e82476a6a1cd431e2147864f186ad13bd3e660c08b7f1f31477e4f086210cea277a7a0cd150302344c16680e113d21e044f38ff107ee004c25b8f41120e477c30e4f41865e3d02839d0730ed5477e29491df13b13fc61358ff0a3bf0b3468a89cd03021e044f38fad0e922744139874713b61714265874513c612dc8c7861d0c32275429a84a709463e544eb89e11a9e277c31083c323bb1f9444c8867160e0a3c2714fad8ed23d0448340e183020d8c1ca826b07ee0b1400980e10bc23eb28edc9dd23b31e1c3c289e723af1d0c4f451d583020b9419683971c2a09b4463890721bd463e0c0853f0c390636315883d031a197a8b5c59d0ed544f61828f850ab1447e40288b8a1bf0cb43b550b382220bfa690c9f51a4216fc3a68a04a13f2b6c4ed4e4b8036447a38bc32d118e1c5c72582a084a7094c84ac22b04dd424e48381b3210141c636580770d021cdc5be906122fe094c13748bf819222fa830c90719b61dac25e8944917f0b6c15046bf917e1afa062c0c500f91b5e36b9172a007109c801504791a23b8a7d4c5e11f51408e2538bf0a00f17143ba4fc78e2e0e5a7d5d19b053d3ea62f180129f0b20144144b9d88163e8c5ce4f79894605ac0094f73a2d61fea78dc5330e6d3b8e77186711aa6416484f46f38de21bcc0094b8b953a13545c58a910aca0b8c5578a831a223c145538ad71b6e2982782c2e31dff1a0439c4ef38cee204a75ecaa7155e287c4f48bc5859e2f121ddc79307761e525e2c27118a62f1456d4eaf84f23af46874e95950a1e0c5484e4f819605242794e2d8a760ba406681089aa314ec6a84375810a021c1ba4e138c4e2a5a6bccb8d168e41822f6c5ed0025358e5e1886b19ba45648c090ac99cb1d441d786a899a718a46bc4ccd86ce0d9400e47018026074c103870104c1321e20381838a26176c28b81830a2531fe7ac8fa898f3193432581b307b2019260cc233036d305689a8fee8c83190449740819d4215bc60a407f86b6004a03ec07d010201fc0094bd99f123c125b7cf590c392d8e36284bd0e392d267c0835b07252bfe1758e2c95d70b3c5ab4ae78a822daa4cfca6f0ade2a32480c6f9120124f649e851a9327171454749018dee004a1d3ce1d21262b0a0c8c825110623a417f82fd0aa61d8c0c883a708c2085c6a048cf8e5200dc019850c9197289c13c8a0e8eef42343a190e08c0b1bd46f343dd8bba1dfa113c51d0bba144c63f877e81c7434c50488cb13de09c40718a4d18321d243a28747144209645238a3f044e290c31083dd147a132c2e2883d102a23cc8d48775037a1b6c36e8a450ce60f9485743dd81c630643a28a47044e290c3108747147e) (ReplayFast.packedGroup 6 0x1aac1a0836306ce0d948638c8f04f2058c0ccc6f51a021c720b1c67b13ce412c1698f430e66132c46a8a81159a17ac15a80d31f6502be33e84b50e39006637a86751b4e025c12788d0802f0c6c12682d906ae2e841618017060e09540cc820b1121005e00c8163002d00660578163003146a630184f1084e41628c0c51d0812144a8bfc17923c545667a390971f51086e10d82c2a28b14a455f514182ae459288dc6e71679430616f91dea17f158c5bf4ed198aa137c6f88ed0a16f0b843a05005a00a19ec4098a20a16b14cc5b5509d832a06d2802d0051441057e297815ea00b3ff4802504d8a6617c2802d0051a7a288281bc2e100b540167ab9037144a28bc8028a20a06f40dc7198a20a06f28b47ab8a29144a00a451a856f144613145178c0f0d5a1d2c518502d8b6e2b5a802ca29145a0bac51b8e3314464014513852f0e7540162e28ad70ade00a451a4ffd85d63bfa39ec53b0e793f5e0d18f991d593f2e0c082df072921064508b5318b912be1e38841095d122626285550aa6122408b8073088d3f1e0ea803a927324e426f48e591ae0f0c4724fb184ee02dc14b4f998e521cb46cc451f8a3e38027c7c1151efb09e43cb87930f823fdc8e14f77880214940c14e539ca616740658df9126231fc8a380c2823700ec08d80b09ed714d42798df90185375e30f82aa97f7008c5fd415f8a22057a685c4d5230131f60118f6a807f189c01f41258c4e31f2068c59d19f5031e3a680d080fb031c03e411b823601f2076c0ed00f902fe05f807c8187030c03e40c1818201f200cc0190249005e00b812481e3005c078451986da25221b4d1ab147d0cf681580e901160d8c1b6836b06d2342c4a48fd70a323ec40ed81b11f3e1d0c14f80c90fde0cf46eb451987fa14b428c4f618196167c1eb84f89e43171c06c8db29daf2a3c54d85b715013b260598ea09d87131451d4e5f8166034c0844e2d9ffa29aa6eed02d1539047e08f807c9b0f38c406282a08dff004c37f899a9b0711fc1c8838f028608bc0324d19852e138c4b98dfc89230b4c46d88d5047a2ba45668bbf1ec230ec06c87290e563b242488cf90f811f0e0668bea855f1cac1f784c510ea229c86b8b290a121f6c32f85c7014e0abc12387c282bf03a417180471f1e057c81b4ca7808e3c02646c3ef0996057631388c92281022606682e9008e10ac0ae8c7701120f64652911b0545057671682e90a7632340ae91451fba03c2621c0cd20ed3036138861f059e360a3d9c1130f652fee2aa855302560e745684335866a0a825fccb4d1b4524a613881a91ba11446171852f1afa2afc5fc89290a212fe62978abf081235f40b68ca697173f041b08671182a0b047d845119f9614441b94aeb82da2bd23d4c565078630322f7c0cd1dad15f654a8ddd153913ae480866e8967284c8e28a0e894327e45498a5515d6284a1efc4070cd509661848306847f12842048c4e83c311047be402987be34f43a481e1047e00a48fe874704b21a1c33d900514d2293c5328a6b13e6187c51282731ce236e453391d314c512763a18a7283c308fc1ef82e116621d1c12c900517d6078419687170ed6310c30791f505ea03dc58743df805247cc51d437d84e61fea155c3ef1d86306a11fc23f055609648028687008e47c2155c23f005228ea11fc23f005247f43a382590d0e19ec8028d8f1a7a29a45278a6513ae2834531861f07de30ec45388ad0ffa3c9c53387490e8a2c0c65091ec847f00a412c867b14d634f4275802904b219ec5358687008e40148de41e184b21a1c802823e82030d1c757402983c2040401482590d0e011c6c7818105d615f42a08bfb1f5a05ac7cc420da20a27c20f0c0291b1e096408087430e921d1433d9005201a13548fe81e1194220f44538e5f11e621d43a386871a22083485a8d87216e3a4c4fe41e18e86096433d8101005247f434390050e920b9c3a2832d0e2e40343b582a10ac62e4c059860f09c2219c58487e51cbe09e46c78bf8820300a459881e1055604045f542ab9ce21d143a4874309aa47f43a382590d0e19ec8028db9213a1ea40f08e7104b219ec8028745201a1d240148b3105c21d0c26a91fd0e8e1a1c688909d02f603e446382c5058e0d041be81bd1c121dd43b58fc7217e23d42b18f211e6221ac65d8a9e83c339c412c867b200a1d14806874900522cc4170874309aa47f43a386871fe23ddc1558331065a1da46c781e11a22427425985ef037a076c00d83df090210f43d48b8b1f8e34644fd8a2d04e612727e3ca59144627c432e8d31114d34667908565197634642a94b8b94aa2a148438a95087229da3d4cd11201a13545c88f4b219a3f1c7908d310aca21d48ac45ef85860b1c1bd87a917150aae12c802905c23ddc7f88e7109aa1d1c3b58391072e0d8438d871100260aac0a385ab08e239c401482e116621d0c3a382590d0e19ec6c780f70bde391c254801b081d0aae01482e107220d0412c8f770ed6158c73887450e921d0c26a91fd0e8e1a1c023867b200a2fac6c781031a224274069917f05563f1e8068b911e96433480b83c304e639d27bbc7671f8d183e3078fac999f16841984b8b81a603e41ca83411c120aae3ba82ab217d0786667801280531d0c12c868714721d1c51f802903c21d2412c867b18ee2e2c5048a45149a28f451082790c3e)))) (q (q (ReplayFast.packedGroup 6 0x1ab451643ad8eb20eb44b18d0120f619ec59a43ff8d6e1acc55043ad875a0d8c83d43ad875a0ffc20a86ab1f86342c33d8be70e3a1c7c2519113222a3842685cd0b002e1d648258fc30b6a1d348dc84cb075a003439988d5177e14141f28e231f522b927e1c3ad0efd342e7e18d0b1f8e249407482ca9f8f0fdc83d4fc39a163f0483d4d0b9a1641ea7dfc2c10ce53d8e2ed85df0025342e07483ad0d561d6428d8d0b035a0d8c24c89630f02412c33d871c9e670fdc0094d0b85be0b121d6c3ad0eb21bd468543ad875a468483d43ad8eb21bd41d64d018f02412a1ffc1e707fe220637b899687ff079c1ff8d0111020b12680c1ad20f5220616f907a87ff41ec79983fb07fe1efc3ac867d0d5606b4440904b1a0230840b58fb7059134063ac84b523123edc6804881835a0b844408fc705853cce072890112fd3c4e38f8d070e0d384659a84c09a870bac5254d0b896a34063c1896299271f944338ea0818f1cc464982e3018d324e3ac904b1a020bac52140c79c220a0c3ac8f57237215bc8fc8a9f201a2a8464985410a5e150c69b80c7002e079c43a8f3110761a3c2a94c939926290a680c759209638447ab91f9153e40348f08c8f038e1cec2a0852f0a8634dc00b82ab03cd309e1368f5898471d3c1644ad590120c3c13984cd15aa0a52610c9011e2622025edc0e71fa52e3e1b38fb6926b176c2ef88819202004c135871e90bb09ec8c54851880e10247df44b5926a2a4a055c6b50d5a369204ccf8d06f640e2006c09923c2003482582d3191e2c6c05582cd07ee12d41b18bab0586214419482f511023fc442e86fb164b0664572d1530f0e24d63568a9691032eac079907690a30e441c780f304da214225ac099001a0eb682582c98f02258a00bca7d0d5a29e2006c0ab01322c6c1668e33186e363c0f3900d001a323c04482831eae46e42b78b03186e3d5c66e801704f2401418d8afd222e25d44da8a79153e2d1c157401799ba39d43fd83c30ffa031a006cc37166239c46a3800d002e0b241d680f7057e1d5c1b18eaa875b005c5d58756859344a41d640ab81324784166825505aa412c61b80991636478412a82d520960b3470882831c66079c6c78f57237233742b78ed301550a0e53686ad14d1079e52d86ad14ad02ae80680ab10ce21b45df8ae11842031e69b8eb481573a8426f8df1164a025405c83c3076a2a844ba89b514f234dc35a87b50f2e18bc54f81c10555026658d82cd22962a944f380991406426416a904b1c66297c7088a71236a2c1c4508ae116a6363c538837109c60a243f1409993ce2c6c1668099191e0b4c8258e33011230dc5388c7703cd02661668b1b154a031c055809921c603946138ff1030240620d6c35f06c2004a0b1cfc3205502660558099059a2c6c55280c702c606b47c89018835b0b3455280c7035a0a0a0b1c09901562c6c06980e902c50a0e54084b512c60b3455280c722962acc35580af0e3a1c8c55690551fca46e42e284cb050606f4164834106f638243ba8ca511ea29c44359019222e158c8c74283859a25bc4539019168e06048c7853f17b6158c0838ae514e1058e54084b512c60b3455280c70d5606b4057871d0e46058c82a8fe5037a46e416185c506820dec3ba8ca511ea0a0c53841ad894e218480c4163896a2acc35580af0e3a3f9455691b912de220445640ab859a2c6c355874d06c62eac8dc83f7058640ac0698a810156058c04386fb03b6066415f8a9b016603347888a7110ea2d1c68541639846309c3bf91db212e182c8c4409996360b3404c83f702c62aec055cf9d0156004a0b1cb1b059a2a940638047013206b454083f71202452c3558b8f17ee2d84161801301a6075483f840502c629c406688e082c71db426190192096452c58d82cd096e09342258935095246e42da8f1510ea058c41e4b8f94be0fdc48082cd154a031c7e19015096e1c8c1bd8ca514e20dc457e485185ea0a9a04cc047059a2c6c55280c7013206b68158e5706c6406204ccaad059a2c6c55280c70d12297c4f3914b15661aac54083ef03ce29c46218ca5019a067419482f510a22cec1d981ad2372132c01f80991575214652f8a8107de22644508b0910a22e943ed81e50db63ccc21141e7955a297c54083ef154a46d40f38ba503be07945c78cec83cf229c4568b8d10a22cec0f38420818f38cc61b8a5f18ee351c55680c7197f29c463b8b0315023b5c8c88ad6912331dc5818a7d205a2a5a1d4c4cb1d89095665f89fa849b3e341c8838f02fe09b403241999f521dfa0b1ca5f0a8e279c3968aa515661ac4357914b127e27144c286ab10ea21e45e187fd107623d446e8733059a0b4c16a8c8f140606047f88163155a005c1fb8a350026240413f8281090602ac25b89630e46066416282c303aa41fc1cc8d410f26156c70e868f0ee9066613f8a5f0e5a2a94358893f138a26141a0837b0eea32943478a71236a2e641f383a882c71cb47ca8dd7157606f404c40ab8dea058c7db85b5154a2acc35886af0e9e28d48a5893f138a26143a691b90d5606642f085eb0932433c864867b15362a0474082f513ce412c265820b191e3d8c126827f04e6280c6158bab01a602ac788839910ea3504621883b23221552126c4cb1e861fec16687fd1a85082e13c82d31e85058e3a78a35154a2acc37a874d2372) (q (ReplayFast.packedGroup 6 0xabc140827f111b298469a894b10c121ce0c08aaf2392219c5848ff103b60b0c1b081ad06f6433c04c8bed0db61bcc44645a993d2179c55c82d3143e0b545028a4d059a0a445578a910ac6095453985a9213e0604439814700ca11ec23891c910ce2d1c88983911e1a0d5c7aa808b15060a7c4e48989036e192c1ea871114c21aa455a82af224521ce4f485e710e62ae2148c5e7157227a4029847f00ca051c148887385aa3fac502429188fe01940a1814700a61aac2f38abb155e2ae44f485632032167c539909f10e6098c75e8a1f038e300c39988d711b62d1c5b987ed09c21d8c0f5819d0522281417282a69d7b179c55c8c0305be0e441ab8733146e235c5b98763061e22fc502487380a6179c55c8abb2226300c1c983410b52427c35589e9155e477c17282df140a287c75e8271038e1b044398ab4a2270b341cb8a4ca193179c4f482d515713fae16682a09e0f287c16989e89ce319d47f24ddd8c4a303613f87e4873b1e6c3da87d90f2e0e7441740fb97ee03ec1624b67835a3c1a29ec231028a019201ec53d0079253e545856f14d91a163428b668bcf293471989e91ce2287c4a78089140a0b3c2f38a4c97b306bc032494f981a39c450f894f14c22a0c4f48a731baa00a46ee905d17b21a047798aaf1eae071c1f78d11055623bc31383b31c522ad25ecc02915762a0c5308bd9153939c6606894f1a8e29345418a61153a00a46b08abb17b32f644338bbf10b22abc7ab919e9a9300a482e4c69819a24b2606cd8f14992e5660688a6929f35242a08b6b129e28147ab909f155e150415e89e90be22a9c7c481a90c3e2cec44c8e711fd6287a4a7c94f1dbe29324a7c541172a29cc0148abb1eae2a442b7909f057a29845578a8307de44943408f8918d2253a859c6ab0ec542163cb85a6a0f705e45a4502d80c611fc66d4feb84e21f92477c8ef1c551cf6171873c9f8f13144644fc390ce2efc78a4f4d87ca33d261acb8d168e30d431e4b9381a62eaa2f7c533172510ae174853b085617ba708c3bd0c7924b615181b3125a0a8242fc5b70b7e217a482c0bd000644aa2d3c5c30b8e1f02199c90f0666243c0d982a5121e06cc2d3893109de194236ac0630daa24126adccc90981342e1388c8c81eb15042f880f496bb097c84240f596062b9c07a8ed3148903d676989ef1a160af42a0873b059a39c46ad8ae70e9e38443a6874f147e150439d84c5099628f42ee8b5d0a26320c07a8bb709ea28ea708c61f0052292c80287e5100e23c44e94d5b8e9e39c46504d0b9da6290a680c1790025323e3b185490d3d308e3a591ec982f1d2c80641d39dc62e04043808303a6450c8b383ab1ae52e066ad8ee2966739340cc4b2587861ab47f58b4d12a52b9655081e71965140e0e385030cc5149e2938b3092c7351c448cd3d1411062e07b8f4d031517b6060907f02110a0e2ef8c16848f197c123865a84ab0b6c65241e780e641ea0c5ceef002503de2f585ec818f3a047ac407380e640343ac80c720961e0457289630e9a46e407b8255001a062c136826b1f5212d41418dad04e6079a25acf591ce5062e3ac80c7209601cc3c0896315ca1aac1ff84b51f52004c0bc818b0e4e2fb4344418b8eb2031c8258ae50d5601cc3c08963096a0ffc009836703323ea400680f704aa1d348dc900d031634041398dad0506233c00b851d187912d684b86fd097e1a2438f40f781ee47821ffc4b7209103de3ac80c720961e044b18ae50d560ffc647836305b22eac12682c300c612f47e582f522b203dc61543ff8eb2031c825878112c62b9425a83ff00e62a7c5508759001a1d348dc900d1122005c467c4cb158122460e38891107a21cc453834118b21b6c1ee48918bba1d3446791f8896b1d64063904b00e600343c089630e9a46e4572900d0d5a2aa40e384b5112220f426284cb0506005c2ee88cf96be14740698513056e0f945c0881891231d640068b82896b1d64063904b0f02258c1ffc27903cf1d3c680415b84e206a4149880d100e2ba45668c590ee22b6a063cd3d0eb601cc806875905063d5c8dc84c51c66031c0f386ad07862aa4448815a875b1d3c80243a58eaa4012039c75900e6412c61b82eb20f50b2629d8b6a80e701cc83d418b82f21c4c25e8b4880e701cc3ac8787096a0b24055c5e3171d01ce35580731842342a039c0730eb2233c3c089630dea2c92039c75918460d048f08759001a233c39988d5159a235c41183ad191e340413c80ab00e6343c0e182c915421ae41a083ff0eb21d341b391b90026120c4de8313216501ce55086b9126e34041a08759191e0ffc0a683770e9a46e4399811300e609e446b88d5104620ec56682ff060a343c15a87610626062c06a81570aae15541d28e1681571d646478d0104f20d041ff878112c61d341b391b90026120c39988d711aa02ac411883b159a044c15a82ff060a055c3b086970aad02ae35689b5125e25d435a827911ae23544118d7b159a343c0e181bf0156350418982fe919f1d6446783650591233e3ac82c904d61be433e81e70eb200341d68c8f0d561d347db874f212e46e42da8d0b07ba182c25e80170726132c1848f8d0e66095465088d711b6235441e880910461fb45df88cf16023acc0c48b33052a454471c85050a0e2a84516809d07d70fac06c8f7c9a171d645724d019462) (ReplayFast.packedGroup 6 0x17ac6d38ac194fe26e64a38aaa803b19446d3864d155641444f29097059e00741fb8a1a9207136c3c3890312971d2c558490396e60c3c26d874d10c615a43b18809161a08843c3893b130219fc41d88230d66240c26884d313ca067c6a0879321461a5c2ab81fb0b7a16e4561413985be0d8c854877f0df604e2481c809161a0674187827316e6136c3a688630ad21d8c35585490f0e2a8c6d388c9155522ee142888d85aa3d023f8c8231af61a543f841878a9636240c390a28a931d3426d854910c72a343c38a848a9318c45b9830f0a9215a445e45498e9a2dcc5c6830f10c61d8c2a485ad0e9625aa2a4cb73061e218c3b185730aea24ac4b8874d0cfe22cc13987b50e9625ac310883d0a9236240fe86a490c718c445d47f19a820c0a26dc4db16e6218c3f88521861e22f226dc4db1a7a1d6443180f5111a09cc187880909b6158c29091c1120625ac4dc80b3052a0b3461b894a937309cc187880909b6218c2b18521137214dc27b8ac10cf62f9c82c8497010e3eea560c75910c603d44468273061e202426d85630a424704481894b12d526e63ac886301ea2234139830f1012136c2b185212382240c4b586f5129514862908caf0d761cea4a5c88d04e628fc522894789962322481c74b10c5136e26d85e7111a1fc45b9830f0eb203d48c888bd8ec622ee3a581e68fe31fc4446c74d10c7136c2f3483fa26a2baa3f8c4db0be2179c07a87590fe214ec8c847f190120c3c5b987630d561a0439c82cd107e2c3226dc4db0fe2218c446904d148522363f884db10c614cc40489d311e20b3c6a28a0890c734f426d47f189b6202418787830fe22a4c56f8b1713ba0b3c6a38a128fe31e0c52087f109b520fe0ce864c89b7136c7ab883f10c622343c18ef31525223640484db1eae218c3c18c37059a23c44ee4863907e136c8d08f56907f136c3b6875920ba2b9c7ab44db8eda2dcc187875909b645f41b48a3f20ba28ec3b185fb107e245c4ae863489b71db45b9830f0eb2136c8c88e950ec61e0c5bd89711256131431a883e89b746843b684db10c62a1c51f8f291d29218e26d8863147629a43408783223a299a431c783107f0c3c262856f04e620fc5498a4310122d1c4318a1505c2016c02385411d923a1a431c2eb1c66011c4ef8f01059e218a41fcb73061e1d8c3558b470d021ab65c2864a89b72dcc187875909b624cc5358979151238b48fd87630c6b1ab435b86b90cfe208c404830f04e634c475686230c6a35040ff8df31e89136e3b6830f04e6187c41e917d107e29948fb8809171a06a426d8298907f3374404830f04e60a142628b7b21ba275c58b8299059e02cc6c68a0c8d770b34431467f933a19fc4d286bb1a7a27023f8c6811aa11aee404804d009201a4035804b00ce1aec6d28fe113191f3e3c0874b13911aee35d883e8e7f0fbc36e8bba8d771e1c4d8899d0d76132c4d4867f134a1474404830f04e61cfc3e780b31d9613d47ac83d704da1e044e48b5f0bba0ffc854851318962e3c5db47cf8f9e0a5239fc51d0d9e1fbc7ac817f0f02185c2ee89c88d7719fc4d2806b00d2019c0268049009620245b9830f04e620f435d87630f021e1c2b189c9133a26c43e78b0d052a067405985a91d961cfc36087ef137a05fc31389b90cea1bd4335864f0756102c7d191350c311cfe6d3873316723db235dc6ab04e620f4318894700d601a4033804d12060124025882310120c3c3e78b0d033a06246d389bf19a6232435d88bb0fe21cfc3c747cf85aa263233fcb73061e09cc33f8763111a27043c091c7098a18cc4da87cf136a131441e894700d601a4033804d120601240258b470cea26fc66988c90c5637c435d879711791f3e44689c116e619fc18787630d56192c1d987ce911b19fc5a3888d135a26741758e33134232ec77f89b4911b13542a38f57238e1e0c4ce91a1136119fe26a88090af215bc4d889ad111a27047ab894b0166150433f85f1136919fe2a08809131a23c416682cf133a2654780867f216d252e26a8f5700d601a4033804d0092012c1878273052a0a64166854116d236940d4898c911b15bc41fc781238d1f3e5a384df0f0213148e345a987ae14c427a44958e9a25b2233c39f1b89117e23484670ec5114e0fe8494879309ac0c091df072a014c81d43a180c6017c2d842b18742154c715845f0f9e121c1e3883f07910a4622982910bce2aec5578ab913d22a444e4894313123d6484f85a9239a11ec6018181063628dc13c888d0c3e2a9c1ea8651008e0a74399810d056214a4541488d8bce2b0455c45a99eb2427c22982a10ac6179c55c873311ae2d1c8e444538bce406416689e90bce2ae416a8a0505a6287c4398a83149a16a47c6847708e211ec0a482910ac6166c2298a7290e7022c7868d6888a7287c0c08a91098a0c6c51b8f8d08ba0c245578873054606dc4468ab507ee391c7f8820908a5223631881811522131450f8abb13d227244a189890c4e252c3b186b51fe222344418ebd14c2011c593810310ea21e483f8b4711922ba41cc84df09c20a0413f8ff5210a2fea75ec1810d06218429f84351ef2041a593c4151156011c593488d8c4e2a4426289c910d62f0c45491a309be2ca47fa828104fe2234455914121ad22364a189891119252e54884c51392250c4c488e916e621ac5e191a309be))) (q (ReplayFast.packedGroup 6 0x11f4304917500c904de00e874b04e6043c01c8b73061e1aac3b1814101c6291c09b8b32847f2bac1b2867513a63f84521412f803a09cc0878b73061e1aac3b1814100720f342b1877f0e9604bc07190a907d504be4118341177a04bc3a68363147e245c5238573047d0fae00984b70a6a184a1e6c083015606641b680e2807309cc26d801d16e60c3c35587630282158c3a6867f1046260449d8a8d133e15cc2ba8173079a00e4041819906821d2c8508bbd156207f40fc81151af62b421e6caab06722ac441e86c10c3e2a8a01cc74d09b62a3400e88230072021c24181990e960d0455890a103f20f3201cc01d09b6004c4f2803917ea2bd4335877f0337181c8d440398eda136c5c68675154616cc01c418782e61c548d48fee82e717741ee851d16be33ec8d2851309e205a425b871515ea2eda0a0c5630dde1bd437d86fd0e163ea4009861902e61fbc8f6410f803a1d3426d8273030e043c37a814115560ce4464874d151a1bec37e8013098a29bc0738b5e8283043c0a0819b003a1bf47d486fb17b6004a0a0c10f0dea061c345801d10120c3c3ac8273050a23248f68a4502820b0637e8fa90df613a4009419b821e061c3a68ce3003a1bec37e801302f23ea43a6876d10122dcc1878273058247bc1688e9703350b0600e86fd1f5204e20cdcdd50d160b4414a80b30a6a186c279870f0ac619340f38762821f061c00e874d0eda20241878273021e066c160819907ba0fac4648dd50d76338a1f5ca4506df09ac7e5433995822a32160c01d0e9a09cc1b18a3f225e29144a38a3c84d3260449d8ac48337043c0c3801d03ba04dc38e866d166612dc28c41378d1600743a6880916e62e3418782850cea19f40f3819b0ec619042b1856f0ae615d411f877f033217845fb8e2303ae416416682cb161a3f3c09b423f8cfe208c1a0836306d60db48508bbd002607ec0fc811309061e544ae8ac283bb17741ee836b06da08fc7d982c11f69043e0c3868b003a1d345b9830f05de043c2ee83dd03ba09a433a81e703361d8c2b1856f06720fac391903b0c320e0c1b743eb803a0f7419c85dd09b620241878273050a12dc25e898f229e42a42af8b0d052a02cc27b81368673007426d8809050a02ac0b4855f16be04dc5864269803a17741ee871f17aa445400981691fa507760c38823003a043c1ee8341214207e40fe8bbd0bba1d3426d867f061e09cc13481dd01c61c748548367096e33ba134c8b31046260449d8a8d14362aac6bd8113022a35047be86b30249077600e810f07ba177426d8809050a038c854836719de0ffc25b83830c362c543448d130c3214742a48ae2821f061c345874d09b619fc4118809061e09cc08788c9107a18b431781dd23da2aac1f58a7a83bb061c26d8273021e20f4310868b003a1d344048b73061e0a14134867503ce2a8c54390910ec60a542b1856f0166398c534410f803a1d3408781dd04d31c7438f866d0cd612dc25f91150816006c0ec41dd89b6202433a819b099629fc4ec8fe114f1066e26d8809151a276c7f08a86821f1db46ea801d0e9a20241878273021e1aec53d84cb1511043e3b68dd5030e1a2c00e84db104620245b9830f0eb209cc14282ef0672157c5868295033a02cc134877f068242845de81f5021e398c2b18f590ec643bc12b81e702d219441e881dd033602c2134c76d1baa3ea429a84f30c0609a47ac46bb8f663ea484b86030c0e182c27986bb23b51ece3bf8ccd07fe12dc13683831eb218621f5ca17126625e41688b0d052a0674326868314b21ccc46a8bbf07d616d43bf8341177a2a242e385c31f1d0fae2828e0f07d6141a0c3c1870e96291a0c3c4db1012061c3a58ab115423f844f145f3815630820c3c4db10120c3c0c3819d162e1d2c142888d1561061e00e818706ce0d940098fa907fe12dc37d826d07061c7430c861b1eb21a0c3288549959641bc1d584a8830f00743ac81872152340c3bf86fb112e13a6328864d02f211d43a687110e1e45fc30c861b09d247320c3cda7003a17747d4909704d612fc30186070c160e541668651003a1d3426d83b30e962ac45458a7d1552296c26585f30e65007600e81870e962a5a0c3c90310120c3c13984db003a2a644ee82d5052a02cc586819f1ace1d64846854915261ecc49589710e9a218c33f883b10462dcc6bd81870ec61acc3f88d41107a0bfc85184c509960d0434b8a6722da155c2da8da721521dfc2918e6b03161bec7f14187925625c433f882304e615cc2ba87b51b4e061c4648a94920700744ee880909b62a6416a8b0d033e359c2a48a93125625c43a688630eb219fc41d882316e60c3c13986ab0d821fbc3b1896b025215cc6bd87b51a82061c17f90a3119220f41a091070d3a3edc2da855a8f670c3c1428141833a223458b401d89b61e1c4a5801d12060b345b9830f09b61d3443185690ec61e1c3ac908d050a0bbc35986b50f6643e44dc8395071e0504118833e93730b34142826d13ca06d4167819520a51ece2a484db15461d34431827309061bec1e683410efe17ac2518a7f1a9e26e21e6c4db1276260433f882321422ef40fd81110f6500764818b73061e136c3a688630ad21d8c35585490f0e2a8c49d89810eb2423433f882304e61d2c55886b3003a120c56f834121422ef40fd811102260f3256fc6fb0efe) (q (ReplayFast.packedGroup 6 0x20241878273003a004486482950166136c55c89e91fc22a9c3ac9019028206745b98a91023204bc3b1857f14e614d43e3412f8d6613a455a4119803a004440484db157227a47f08aa7152239c41878141033a2dcc2398141004a202400e84db00222ae44f48d9b0cfe1e6c3ec87b90fee1ec47f08aa7152239c40b98759203217ec187827321920a540cf89891046160c6c880b7107a37f40978629156a07fc55786c1023205346104173803a004452641378b3e221a056c53116fd00463c084db1492136c3c0801113c901c629a852921d100463ac801d09b640643c089810282009433f883b104620245b98b47061e09cc0d481a5033e04dc16682df052a286c0598cd7068e04ac04f90a10022297405685350a5229bc53f84c3012a1e6c3dc87b11bfa1f643fb8ad508ce39f40b980710ade0462056c30f16e620ec33f84db0282067401287810eb2007480c81a9034a20241398137059a0a54059882305be286c66b812b068e42840088a5d013e2a8c0cf8b47047e2ac405684d50ea22a344cf876316f2131404a40ad8d82260405e80ad0f922a341f5878e847f02cc0cf81a513022dcc11f87630ac604bc702423f93021acc34a845b138e20f20b9c19f034a26040128b471866116a008caa30302260425f88610a7e1a0c1b48b7f0b5216d42b187630d561c9c135826d002240842ef8a8d19ba154c604846116f104de26d801d02821e043ac901903522a8c0c0867f104620245b98b47061e09cc09b8a1b19ae0b3c14a80b30256027c0c380d31aaa206c3fe8173097e218429f868306d22dfc1e4816b002105ce0c380d31302009452e8047021a14d42948a6f14fe130c75380951bf904de26d801d02821e043ac901903522a8c0cf81a503022604012867f1076208c5b9830f04e60a141778ff10a9229fc09b83cd0d0619d4546804715560ce426585c50bee334c3db84831c3a05cc5de87630aa611846a04137861e2dcc26d87810eb2007480c814103522a8c0c08ff10a92009433f8273050a0bbc2af80470bee12dc09b823f04da14d45b745f783023fc40d680111f960e44072826d1d3e040a2afc1810eb214fc1b48b7f035a3f2c1c8826d1d39152672b804710c21a0c1b485df00211466313873e89d31b0405644738bee1d8a22dca6f03522a8c0d289810bf600940ce8b731bfa0fac5468583187e1d8c53f84cd16f10fae6698d7b155636a455843cd9ce24354551417389b626040a080250cfe208c18782730aea15cc0b982ff2146084c6a641738ae615d426d81410cfe09cc08a89e5130200940d48dfd154619d46698aaa8283050400e84db04e60c3c4048b17053202cc45d8ab913021d6480c8fed00460b3433f883b16e62d1c0c089e5030e0b3c50d8d8d1fe2039453f8011090605cc53784c3107a08fc7388675151a267c55583390b8a154c3b186290c5611846918446847f29fc53784c3107a12dc4c08b73168e04dc136836914ba025411f8b2b0ac640843b18a8d0d5600e438e86f1156108fe25b85d5094e267c11f4369896e21848c784a70ac608fe859871c82e712dc29a8e871e8e011c25183d70d0610d2097c0230afe136409787b48283136c1878809162e22ec0a08a1b059e27920a0c27309b600741878809162e0a6405988bb15462ae44c0875920323fb401182cd16e62d1c5c681811b1a3fc40c380e5002212dc0a085631e6a1d8c55886ab0de63a048108f5902e5061e08181070a7e011a0b9ca8d14de337431a41418302463c30e86190a6a1754537917719ba267c26f41378302477c25b8d070e4a34240298f2c825f38ec41e410fa3b63ea201cc62f0d6a1fc200ec01d0e9a2dcc187810f0d561d8c2b18039025e04dc67181730a3a1c2c8d24137825e00e45b9830f021e1aac3b18563003a1d3426d875904e60a1417781410bba3ea437e836504d604dc392823f059a061c54684cb14fd08fe1c78ff922c5061e39486ab10122e3414a80b309ee0ecc321863914f2233c5434141825e2dcc187810f0d561d8c2b1801d21520fac8548140825f00e45b9830f021e1aac3b18563003a1d343b687591baa17741b490a9025e050637d8d011e5904be3a6875916e60c3c08786ab0ec604bc7168369003a1db401c8dd50bba158c1ee8ccd096e2caa097c01d0eda00e46ea85dd0e9a1d645b9830f021e1aac3b184db133e0da4854874b0dea0f34097403996e60c3c08786ab0ec6158c00e874d0eb209cc0a0883d007217741ee81730e960da411f90a906ce38b4097c98f1b7a423c239845a807309cc0878039107a00745b9830f0d561d8c0a085630e9a1d64142812f06d208fc71683cd0e96253c3108187012e19d46a787ef09d217847d4913704d6075c6b98cd9237e2e72274c77f18e612dc57a423f8c4e187c4a786c1030f29a42b78a86825f09cc087883d05de00745b9830f0d561d8c0a08563025e061c11f90a907d71dfc1b383ea847f1d641428fa906ca04dc1358725047e0e4c8ba8ff900ca20dc27b8643184511e630f8a78847f2c4c0bf87ef201904de7d4836508f21c64303860b026d061e52286270c3e291c3608a42826f45d4032883709e504be139810f007200745b9830f0d561d8c0a0856310121d641e6812f0bc23ea411f813709d22fd4303818689d33ea4135874b050a19d47638fcb1a260a5405984f709e6) (ReplayFast.packedGroup 6 0x1ff4239896509d225b43a68121131240244b885bf0a1513a623089810d0e258401b803509b625d45d188ad0ffa00cc2658f270a1a25c42e280f50bcd136e2308681130111ce27d8ee088c311844a886550e623f944b684cb08b611be16a894c88c319543988fe512da132c01a8033006e3b1422d862712fa1d144c287810f0e25744c4897101c2117e4a682d312a9116e399889f1ca10ebe33e8bf4848b37c406b8fc2846700a454641bb93262a020dcc64f07562be20d2d19115023b5c53891b511dd024e2bf8d26809301244c640918d960cc48b5408d896e004a035c59b1d1101a629a8e5280cf034c384404d8ade3172025c011170501260dc89c104660ebc0dd89a903722704048899d059a08cc0338069009601ac024804d034a26fc0468093030209144de8519134214fc3c089c5089b3eb45bf43698b6a2182122c1b9138208cc3c08745138906ee0dc89c101220b4c4ca82d513220b3411981a5011621cc0ca81bb048902460dc89c104660244122c781138902464ce8233009601ac02680690092019c0488991048a26c43a289bd037227040d289bf0e92266443f89950dba1d1c4d682d903fe06746e587e916822c244b781bd05860d043ba85b50b8a3f544d44245846606e43c289c083ff0cb4817409181220234142824511ae236c46a87ed109e2efc0f88dcb22a207fc0ce8995046606e44e08369075f1e144d843698466019c034804b00d6012402681a5137e1d1c3a489ad13320ebc4d486cb04661db40d2852901d20da46e18e02875f132c67a86591a610da636584bf0d062f5c6b786c9223109160dc8733138108ce4e482330e86271211fc1a916b508ce0dc89c1047e264416a8733047e26444e488d7003a08ca11fc1b913821e1c4d8899d1392019c034804b00d6012402681a5137e024404680e1132a0b4c0e38b2103e1038616c80e084671d3c4cc41b986d226740d28e330372363c7b641b980ce01a4025806b009201344ce81b91322213442980110f4e26640ff899505c235841ab82c31b4a06f411941ff80ce01a4025806b009201340d289bf01220234167824483732674719807700ce01a4025806b009201340d289bf1b4a187c0ff8995038e26744d08bb1037107fe4ce875900ce01a4025806b009201340d289bf166a358459886871b4a268430f81ff06ae0d8c4e4852f13523d3c0dc83ef109606f45df8b0f19ea034c4d6850b0b6a11320ffc06700d2012c0358049009a06944df8d611b4a187c59a868713423aac0de902b037326a47a783ef178e212a0d2c23f075e27040d2899105aa2c8473041a5834a27141d789c1133a47544d887430f0a27220d2c04b009a019c034806b009208fc6d283af138207fc0ce81b9137a02440468f3511461e9c6e581ed059a0b4c0de8995133a0b0c1b181a4875f06e4025804d00ce01a40358049047e36940ff819d08b6012c035804d00d2012403389bd075e372a22dc67b00960134033806900d6012411f8da503fe06740dc89bd08b60ebe1d787ea88b707fc0ce8091011a07b40de82cd00960134033806900d6012411f8da503fe06740dc89bd011a024c33883e508b6108c46f89a088b721341d7cb8d1e6a0da211fc3af047e27021d7c45b03fe06741d7445b8cea07fc16a82d3132226544ce81b307ee40a44808c0707eb1b3438e43eba22206d21e6c5391f7107fe025806b009a01a40248067037226f40ff8991047e27041e689c507ea0fac4da43f585aa06a42d98b9f1b950fae11f89c103fe264416a83cd138a19d4048808d0f02272437a874f0cda26640de80110fd607c21e6c1ff132208fc4e082d5009601ac02680690092019c6318da503520ebe5908dca86d300a44e243398cf62bfa11fc859133907fe0ff89c10cf62cb44ce41ff809601ac02680690092019c0dc89bd047e0ce44e283691b4a079c31087810f0e26744e491c713620b940ff8f8d053d07fe05980cd03fe26944bb89a086d308fc33a80c9110d0ce64ce832d210106ee16681bb053d08fe485899c83ff060429f84b9231e186c1e48fa883770cb44ce41b98e8a08fc0dc89c5133a2cb40ff41b9837206ec6d489b4837726443a289c5037606f411987eb0cfe1d4c4cc42338352024404681ec837708fc74c41b9847e236419c81b90376065403182330dda339433742438d82090c714433991b208fc714823f0c92090e37687510d5211bc1d78c10847f1d144e2867b03ff1f3c4e041a58f0227220b9ce4103822e8c24783f4828305e4308812f8de61c8a08cc2e523bd02d60328f59170d00e63f786cf21750046187875904e62dcc40488230cfe136c00e8141033a00940088ab9131227a486490191fc2067c14a8aa7016605cc01c812919ee36bc09580b50fde1d8c53982ff2146060429a85a904861f1c53080471b4e2a440828e87155e034c50f8cd3233a071c1a287971032464c3fa8ae91356197a01cc17310120c3c139801d0022432414a84db157227a47f08aa70282067c6cd875920322624012819d0cfe208c5b98b47023204bc3dc87b50fee1f2c6c4883d00721d8c2b1856f14e61ccc46a8bbf120a02cc7658a83131200941398d7b1bfa430c707403980722de2097c54721920a54059845f0ae61d8c355812f14e6427c26f412fa19227a42d480471b4e060429a81051d0e034c3d1919c8233)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x406c7c683d309e900c621189810062117c01a82a50066108c4c0823f130a257429c80cd04aa3e341e984f90b36142a01ac031084611bc4c040318846260411f89850a1625341c688db0fda00d401881f104c600cc11f89850846260405689790f0237ac4c4403782c2186a019c423130200cc3998423130200dc4ae82a504a625444a6823f059a0b4c4aa80cd188609547ad8cc523b23e343f7847d05ea13e404d90628067108c4c0803712ba0a941298951129a08fc4c288d7171a00cc16682d312aa310c662819d0fde23fc4ba8f3512f900ce46a8acd11b61fb42118981129a08fc4c2806f006a00c4036803303de07c40ce821902e21ffc41883a512aa0ae415b82790f020d4a1d2c2a504a6310c4a8425384a625321c6c4230e662602129c42313020b54399842313020b5401b823f130a257415280ad12f200d401888d711b6235400887ed159a25640f88e65105a098c4dd87ef06ae0b7c7c0817b071900de12989750846260411f898512ba00cc01b83a512e21e044c4874d0e9e1d2c239894d12da25644be8969099618841058f7312aa09cc07089508a93176c8c04473854a25740568979015617748c0841da152004a1d2c42308e62602129c961015a25e401880370cea192c1d9854912e20e944808583095635b420e8bd5109625a45df82528b0702b44bc86750e390e962a480ad12f219d40428d6d074a02b45f189788a9302b44bc867512ba308405583a5931208fc1d2898488df11bc4a8450b8f0e25c211fc95d054a02b44bc823f0a1615245d789bb0cea0cc42afcffb0ed609b448745498d9608fa285c23f054a167458e823f054a02b44bc895d13760cc211fc95d054a108c4c0823f129a0b5416989510f86255211fc9750a1625442118981006a00c411f894c8a172574196901b054b0a944a6449584da241a230c3f708b724047d3441f87aa0c9e5be9028854b0a944c489650846260419389690986116c3c0878505aa26144b8895d23aa2542193c2a51312108c4c080ad12f20c9c16982d512aa25444ae80e902c6022c043840903aa24f42a443278846260439980350062235c46d87ed03de06741938955083e2544732895d015a25e46ce89590022318c4c2441f864e2554018803511b61fb40f7819d12ba07fc4c282a513120e96211878113010c9e018803511b61fb40f788d5159a0a944c480331e1e2fcc4a8819d12b23aa44ae42a592ca108c4c08035006200cc3a6896d098a2534285895108c2107c4aa82d3074a25843998b5b11ae23540ce8b4716e62b3426f84e1056e0ecc1e180b304f225d44ac8651064e0a943558c9b13090e961d28969015a18144bc441f8a1625444a683a512d2108c4c0841f0e6600d42118981129a00c41d289690a16254420f89650abe25845ad819d08c21d344b684c511ae2d1c27080b3015a25e424a8971084626043c389851df625722afc3a512d2253428589510abe107e2118981083e0d8c4ae455f92ca11844a6874d12da13142118981015a25e401a80310e66235c5ad8b47033a137c1d983c3122625d2285c94d0846260416a87430e9e26144ac801d803a2e0a24ac5dd159111863a6846112d90e964b28423130212544aa855f074911862b78460874b13ec770887d103a0e9224ac965084626043a6896d098a116c24a8971084626043a187871309125616680ad12f225741b18f9d1f523eda129c033006e142c78885bf04a5108e056897910b22572129c495131102b60568969084600d401b85a90c4e187c4be89750d82160c33086db0d022d0c39b825300ee1a145b6864b0c9a41bc46c86a88b53262c2c1c0ad12d2108c2c18c7712a1160e457881d0b06255441682cf1299160e21180ad1b7225a2211c981015a25a4211898912ba1d2c4be86270b061e7c4aa85a912990e9601a8033056e09e41d245a980de00d4018806d0066262c45787a7103a07c40f7821902e21ffc41882b9056e09e41a94583815a25a44a682d305aa2554635895089b717ac821442389b62554211855f85a6253226dc0ad12d2136c28c85498f0a25c228cc5db1fa9108e211894c89b72534056896908460b3426d8d6889d312fc3418eba89b706b44ae4423806a00c401b873311b61fb44278ae903e22e245d1866104c625f44ba86db0d821c7c391868312c212ac211441f85a640ac4aa43a58e9e2562090c12d1c2d02b61d2896d0996048401a8031006600dc056898109b62614274850d10f2213c5748ba30cbe19844ba86270db625f4360864b07661d2c4c4878312e21c7425584bf083e2582274c5c50b6e179c07a897089b702b40148980815b0e944b684cb024213ec05689651dc2195c43a86270c3e2d1c4be897509b61d144c244db8ade3afc62e40ad815a25c4239c7850f0e11844c440ad874a25b42658035006600dc05689890b8a1e04286898510f21d145748b8912f911863a18984815b257423080ad12c111861d2896d099604840188033006e22ac32b88790c4e187c427897d12ea3afc21040ad830214d443084bf015a3ea48ac8f5906ca45d21d2ce21074a26043a6878113110e960908655074a3c6c7ab43a58242118443e881d074a255459a895c874b1d344c4803500663c3c1d244618e9a26244b885bf006600dc28541218caa00d4019803708c2260426d89750c3e2e8c45388ad171a) (ReplayFast.packedGroup 6 0x401413989db12d22a1c0d48a3f061225ac5428b0d05320b34059805b194d25de30f815b859e056a4bac723096e12f483d801292e31d4c4b0896b150a25a48dc897113ee28fc173831b0bde3b7c150803d19ba02cc8d84971951628fc4b48a8712c22a3c4ed896b150a16cc44c8b090bce46845448ca312de28440de82e11ef525b63c185e692d71cc411985e70f062a3a4b4cffd147d259627a881a92c31cc411947e7810e020c5f841cf89761f9c0e747dd8e5a2c245df87dc92bb40d480740df82ee037c082455fa32a157a4acd1970c99090e33a82428ccb269c35486651e152556198876a92a340f4749455f8d9626ec33a83310122157a4a7c3ef007d25360fd81f903c1252e0288842928f294c2db8a54927b07f4181492d810e020c8a1439d86220e7248ac29d09ed244e27b83d91f19242e0fe8670920b017c8b4822b110d1f2e3e5846e9207033416d85231259237e54d854715023b5c7818f250dea3382462d19b206100be1b5802e913f14042d34897819e41a2446c1bd013521f606790f700c9217e0698d5490ab2f544808e4d0025214e065814a90972a0428e8a9a906f250c49986dd126d20c63a49018888b0b1c16281bd088920b609387e490371ad4359844890332a6453f900b0b6e1d34546451f8d06147a3ffce2503c11fde2ad85570c9215ac23747f59a26279487e8a1a8fe7259c28a47f183623aa23f4c8d5177e236c57487dd9dca14223e7c50109751f1e2d487d88f8733a4535447988f229ea222c34108891f0627a84488f7b12e4224444598ca1112134c9e70f062772024c04904d10e7602487dc806300c4024839c8b4f00c402485a68f7301240188ed08f6f00c40248f7c83c3012401881e0855f00c402482ae86a300c402483508f6b00c40248bfa892300c402484908f6700c40248d188f6300c40248d788777012401883ba874f012401883a68f3b01240188dfc8f3700c40249192832300c40248190847b00c4024823c8f3300c40248c7c8f2f012401889ae8f2b00c40248ece8633012418c4793809200c48b044ff809213fa016c031009200b22ebc0490062175a3c7c04922dd1cfe02490008e6f01248b24715806234d235ec0490d791bc60188ad28b0b01242c246c9809200c442a45d1809200c42e846bb809200c43ce4355809200c41aa4685809200c4619467f809200c47fb4671806201246a0465980623b6a32bc03100922452327c031009234ba324c0311b11007e0188049003d0176018804900b900ae02480310055003e0248031001d19060188049173118d602489ca8c1300c46ed4607806236422fbc0311bc117d601880491c3917ae02480311a9916fe01880491bc5002601880088b5300c43cc458380621e4a296c0490062357a285c03100923592280c0310f2d13d6018878e89af00c40248ac2897700c402487c08973012401887bc80eb00c4024807488fb01243cd447380921ee2028c04900a111be02487b488bf01243ca444980921ec221bc03117d1108e02489c2883b00c40248c088827290442f8a3c874b1fbc63c403d8d0e00f21a9cf35154a29c48a591b50c790ae6354847119c90ade5518f351561099e33e8f7684a7012401883ef21a21244399423f9eb23b2a0f7c029143906de5088a1514261ea450541979d162882093c987146501b65218f35148d00ce172803300da01be0c0852d00de2dfa036c1971f1a08fc0f7803300da0c6c1ea8bdf220e454c14881c70a5a049c28b83e5114a2e8a093d10b04f2441c14881c701a6049a0cbc2e5053e099c031819707aa06da0cbc03300da065c0ca82530e62406461780f684a700cc29682b704a5099e019825305ca0ae407b836506a605ec0328267071d0d4e07b836505ca0e4215cc52d056f144c77783fd0839094e036825282eb3e4c03240fd81e60a82036c747065a00cc29684d705ca1d0c8fa82a120521b4425d876b08f601b43f9903b089205b461e406d8a5a05d407e80f3086e14541fe85f4806701b43a18032815b0304150403380da08fc0f782e5057202b45a380330e9a0b948c8910f0e660adc1a99107074a02cc15188e1032a2f721d2c44d0f0e455a1a9c29122a6187c280874f22150a4614889e6857308fc5c142b78d06107a148c78713b901b6148806d0e8e094a148c06d03de1cc40198cdd052240644f491f50e921d148148a37156a0f541058aa68523337412991f50f0a27743a48745205228ac54b83d504162a4a129c731203101b603682b90972463c238847f0b36158c29f81811fe6186c03182b703de08fc17283a50eae0f5412984230d5223141a982a284a70b94129856300da14fc0c0871d086a1bb47bc8413020e006c05982910f021136540886914e1108e379871102da0e521d2c2e500da0ae425c918f0b36158c11f831b05420d4e059835310d20e36538878114e50d4e541878115010ae629f8f8d20360adc0c08b7f074240a215bc86105ca17542ec801304a714fc0c084bf07922dfa0f7c2e504a607ba152c53f030242fa0f7ca1d03de4432129c06d04a6284a036c53f00d908fe26782d3047e284c88682538f0a1d0c50f423f899e0b4c29f806d143a0b940f74219819a406c1948fa0815b060405641ef83021e0450f80ad821e2182037c4bf1e8e0f247b1406d83020b942264035830243ca019c539019a)) (q (ReplayFast.packedGroup 6 0x27ec8458ad713e10b8e1718681102628f2171c2e303761a044098a4485c70b8c09f80f9002e057c3a6805b0af20d4c1f788ef07661a044738813148e282468589d286a7422c340881314710bae4a583c685c73ff44f7402b84e237dc30f8afb035220f43f1872f0fca39d41f987eb10ea229c570881110ce0f142e08fb10af600aa0ddcd3b0376057c37a867b09f2204c3bf91350fce13020ddc0f902be34ec3a786f50cf6216482b8d5a81f30b8c61b80f881fb10247df851a81f335140af82e30a8603f40dd830914720d8c1c880f916e106ee6a2854301fa246c6dc8a5114b2005c0af874d00b6131409f857909aa1d64782874f14ae401430f82eb10ea38ac1f888bd11d2238c6b187f91072377470782731c4a1bc471740fd9a8a150c6dc801702be04fc2bc84d5037603f47828eb510ea0bae5b988bc81fb06ec0af830905c61d3c802830f1e0a290c4fd8363175603f41c841bb9b72005c0af874d00b6131409f85790c6232ec433886b107223a42aa874f200a22f417b8c170fc9069604f812b022d057e4b6813f827e38cc520413f94820bac77f815f14aa2a4c0d284d51eae2a54623813e834b2164520415f9b1e290209fca77002e2b5a084c029007904062c185f50ee900f6281803d101e297c34385ef154a469c65f8aac807b040417185ef154a011c84c803d0a5e03a46b48abf1afa0b1c8758d96807b042440785ef0d0e29c48da8a5f154a0df455d8a81037600f48c88ad711de2ab41f291d0807b297c3438a7102020b8c1be880f007a17bc8da8abb0a8204fc3a0867b19d904fe262889912c62282084c68714e217bc8a5837d101e00f452f81a5155a2aec82a82dd1502011c0808961146a0b8c29780e91b3a3214723810902be04fc5818c40834b04040d283530a222a021a9ca5f0d0e29c408082e30bde2a944f3804722962acc1be880f007a13148da8abb1406426465c835323222264450854112c72efc5a98f151cbe138a4b0c37d101e0bbc3ab494794e2464465d480f8d0e3d5c08082e3186d069679b81018d0e06947ab81010a820df442c905c834b04042a0837d0a5e40443438371150217bc5528a5f143a29c48c881a515ae0f9455691a70cf6280c84c8c1104e22a94559914b1cce0d4a080cb6b13ce1a1c538837d1eae00f426285ef154a2ab430f8abb143a46d40e38bcf1406404c16781008e7f187c5ca8c588e73128c163816d12911a1e69e8a4a8bdf3ff4525450f8b961dd2281ce3314950df684580f50e9a016c52f85031dae2a04265874b0e9e40144f3850f0d0219ec552914b155a3c0c6eb87fd037a071c1be8a1d1406026c52545c3880a460a287cd430e71140e6c78a4a89f31bd45b5877f0a1e2f9a259c01b080a3f7a250c6cd224d10c60328f8d028e0a82216c3c3169e3702209c43109f10b8605b80b90f810a46363917284d312e440d401788260a44719829105c2005c59a84b2802f0a4400b85e70f061d641348d1105c22cb4813842d12560aa413882cf0a061d545bd8ef3200a2a4c56390c511e2322c250880f0eb61adc35c862516a61a12281c29105c23542216cd511ead0b8614880171a2219ec0aecd3d1ead005e14887590b6a1d343a7874b00b640140ae8a7d14ee47041708a7b0c4e2764216877f0db6140c34386810e22294469b80170f52298c4b182791e121534690830905ce0e3a281c74b14fa29ec3139005165a2cd44fa8a0f0022229c62c442d852205742da82e10e9e40141a08363085a2cb439c89f5059a004440a8ace885b05742da829105c229ec3a58a7d0c4e1d3402d8a770d0e1a045288d37002e1ea469e8a6285c310b47db415d8a0616d47db82910a061d3402d85b70e9e401454a85ef0e961d3402d85b7152e189c26583ef02ba12cc1708ed882bb0fbc02d84cb0b6e09e40ae89dc8a070a443a7900506c612cc13c874d00b616dc2818a950b8617be71989468b871d2c54b874d00b632344ee4503852210b61b28367002619ec5f38f71186e44ec1bf8b9c85231d642da881922da423480c87870e9a2a142658139221a10b43a786f51f6e442c1a0874b04f22a5c14882d304161ccc54988d50cea2b345e8442d8b6a04e4886842d05a6133a216c5b5220e04e4886874d150a170c2e384cb12561ccc46d8ae90bde340c2168503152e1fa413e827b0c6b44b431a45ef86820d742f78279221517be46b88d519a62b3439f45038b6a04e48868fb70efe10b488386db107a2054453829105a6140a11ec23d0e6510b67db8d031c26441a19dc59d1f790116395827504ee18f4004804480b7016c51f423391e22d142d9405b9b1e25a45438e3314a600f469e8a65078603d4014919113b6016c4fb81a914ea0cec30f88591511016e0148a8f007a03d44b48a8700b62a2451f8b2d0d0e294c69e8c7714ca464453a8cb30e9601ca02dc67b165a28fa01eca3f00b625ac5428969150e10b4532823313ee3b7c17391af007a33745448c1314a508ce4b58a8504664684544423392e240143988233151e0c3c4ed8969150e25ac54285e712ee3a44508442d8e6208cc5478971200a25ac54285e713b625a454390b50bde3a3c54489f714220c3c4bb405b92d62a1451f842d12d62a1451f89db12d22a1c4fb81a900b620345708969150e34f488e8e3314ca19ec5298de51511016e4b08a8f12e2) (q (ReplayFast.packedGroup 6 0x28cc1b190f915320adc555899714ba02ec551904b0f5229bc80d89e514021fd411940bb8e861de452490f9132e1d3455b8d0d0e962ac41ae8363024e286c519848306ca0d0454684b30cea025c6a780190fde2f5446886ab01762e740e480cf18550ade3a18ab707361d743a5904b14920d0487c848306ba28cc1b18a1b024e0adc3a68d0d15622a3454c893b080628040088875114e17045378c9714ba3c9c53f8523230a0f9461d89e48b83131461485f088071d0c3a5839b20962ac43bd8779149243e4172901b053e02ec0d981b1205202b42018fae873729241b18a1b0e9a1d0c55b8d0d0e962ac4546835d1466049c87c8483068207241cd82e520360a8453780b319250ade3a68743156e34343a58ab1151a1aac0e4839b05ca0a8414f80c9033a1f943f78899056d0e6e3a68a8d1a1a0724262901b14dd087e2a886a4839324ec500830f0ec623a447187f91042134426982ff2142044c0fe87b681771d345468a7f099629241b1881906ba28cc0938a1b21f2120c1a08a99127629bc6e6883d0e5e1fec3fc8c571cea21d4402852d0736141c2e084fd1c4a107406b80bb0f921f3425c84f508fa072410f87ba817729241b18a1b14fe1d3454684cb10320d740938a33107a21d428380d715321fec4028e2516a6461c1a0893b1b9a1fe4296876d0cee02ec47e830f0f1119de6e68a6f151a29fc2658819153224ec41e87fb0ff221d45a988050a5a141c8c384fd1c4a035c23e830b017519163a68a8d14fe132c524836310320dec1ae8127146643e437d864506621b4481c464586122a341a0893b156e34343fc852c8be31cbc3fc8867105616fe26282ff05fa14b40888113022a07e40fd81fd0b7216fa2f7c6cb18c619d40d990608b2f223c3bb42eb9f8e29ba002c7631fda1d344cf4001800a0004175457b8d561b0c3658a8b150e188477b87328a8314942a0454383020b6c18d835707211506200867d189a321c0768516874309ac386819880ab06041b28367002612dc7d486190c360e8429a805487430d941b3801306f6014c824405593c21d341b28367002612dc7d486190df614841d08aad06c6285c1ae8a2f01ea2aac1698055009611fc4fe85b12106051c3a582a10db20dfc322872480ab03d45558363142e0b4c535836506ce004c25b8fa90c36186437d835d145e1d345448723203a0dec3078733155a235c0258b4713fa0154750452f84da2d22288c941126113f621f856d0aa50eb616c84bd096e06b412641898db61db40148e0b0a86158c3b283ad0a5e15040c084c10312241c7d68e430a56432c108826d059a0b9416f8b91072613f47a58a170e660d0413885108a5f00a4705876d0662168429745438a8600a4705876d0a8213048ea8e4321963d2c16a84fc8a8700a4705876d0a5e1db42a183310ed61b2c80b86ab21962aa40148e0b23aa3bac7a545438052382c3b687850afa06040c48e888a8300a4705876d0a5f1e142be44fd8052382c36d876d030206242958b910e66235c46a8b8d159a13f474489550d561b2c80b900d183913f60c086dd0b42241c7d6833104da0b9416f83931e9628641a084fc8a5712fc5bf8521a262241a288c76d106e235c46a8acd0a2229ac54485031b59144636e8adb1431140e5a387292066137c2708467077e0b84317862b1551062636d8189120e183489841898a5214fc26081810052382c3b688370db6140c22e86d1097a1dac79e90df0c320c241908fe51e9616d48668cdd219609cc16a873311ae23544048d31177e2c5c14a8d9b031240cc86c862d05c1140e3b680291c16255435586cb202e40348ea8f4b21960b5427cc1a91dcd13060c0859d0a6a01ac8788f8b09e50eb67f291550b2d01b60158a3b0a76274c26085f10e76290c16681a90e9601b4451881111e20eb2260c37d0eb241721bec37d037614cc6a2437d81ea179c52281bb0a6628244e9904d148625dc3ae8bc50ee21cfa0ddc02b1475057e272828b0ec500ae0dd837d005603d42f3815f09aa13047ab805b098a150470f8ed31472290c4e98a451a5a187c0d48a3d160e22643f282711b751306573802a88f3188457e4409813a0ad21becb0300550d4e03191b285c705dc072810a857b004c25b85db1fa108360d48dc683a70f0c4a941bb805615042f841b78cee074a0afc2bd005504fe08880bb01f316a43e6402ba11600ac07c8681179903e610680f90376005c0af874d00b604fc1718353201a079c0db83ad03ce13142bc8f1f04f2315c6fb87e50ff60fbc44c88670ffa201452b89d5118231547078e25001d0d4e3a5815e85c706ec0af820d0e9a04fc2bc8a9f14b22c943a58aa8841b31dc015c20d005614bc2f842cf90723a12106c20d037603e40af8c17059e1d3c65842cf82be1d3402d84c5027e15e43fc88e90e9e1484802420d805606ec07c815f0e9a016c262813f0af227f44fd874f0a563284106402b85c603e40dd815f0e9a016c262813f0af200ac5078a7913ea11e451e82710fca38cc4338cbb14a100ae17180f90376005c0af874d00b6131409f857906a600ac1678f2715ae21d47e688c90e962b92167c4c50af2285c54f8271078639d43a58caa805700ac52c8e33148900ae3a6805b098a0b3c71989d31486282448b802a859f1d3402d84c514ae282c48d89d500570b3c015435393fa) (ReplayFast.packedGroup 6 0xac5bd85271475179e2f38029007a00ac5368755003a337453185f114762cd481b867b149e253c53545f1807a00ac5bd45a3805604222bdd0051465146e2f38ab88813110c21f87c081430284204451785b6251445f8faa896707544708b75018110be13b850080b7160c33f401d803a2a1402d8a8d0f0a218c68e8a90870705540ac8db286ff21ec6d343658a6a0b6c634435d897e248200ec01d147d083616f80fa803b0074106825106ba2a3a128c70b0e1a1b4446383310b4605fc1c9861904be05b42538012841b0944547805b151a083452984bf0a7e456439f4251841a294c25f918f00b62a341b289f7041a294c4ed82d5097e241c197826d0e4e1a0c33e8a8715121ccc30f801d0db6236c5748c5921822842106c36513ee016c546820d150e0d7454782511512187c1bf89db03520e0c2ce867714c90e0e1b289f7041a2a1c4ed81a900b60d74547837f151a1dac1848321085e28a21bfc3650bf909461b289f700b62a342f8801d0dda2a2c106835d151e016c5468a8706ca27dc1bf876b06120c84514825113b50dfe02d8a8d124e158c2ce890714ca08441e1873311ae2e345a38fd718621a121b3ccfd12a908361068a8b00b62a341b289f706ba2a3c3a18749152228a41b38a8906fe17c4399437f803a1b6c1b289f700b62a3446d88d515d22b3464089b714ea0f941bf82d1228a28421bfc529228a145c42f8a1086cf0d944fb87491452105400e805b151a19d4631855f1202192c4ed819d05aa1ccc46b8809162e0c243b583f7237e30021aec51b00b62a34399805b151a0d944fb88d7002228a43c084b2841b007402d8a8d0e8a1bbc39f8a8e803b0834547801d06b90d6625f86830e3900761b3801d06b20834547836513ee016c54688d7002228a43c08a910efe066484b860b1f0d0d9e02d8a8d041a2a3c00e835906ce1fbc0bf839307421cfa1b3ca87041a2a3c1b289f713b60d9c46b8b8d002216cc514875315150d9e106835d151d0d661068a8f06ca27dc1ac84bd1f0228a400888d706bb146c02d873315190d66184820d151e146c02d8a8d06ca27dc1ac86ab06ba2a1c3f7831f0d010d764ed820d151e146c02d8a8d06ca27dc0d48c3917050d661068a8f003a016c546872304d6066439f420d803a02341ac8a871cb61b2c79e86830cea294c10683310ed212f4391838904d618747b38f6314ea2a242da853519ba3e52106c6cb041a183a1acc01d011a0d641ae820d0c161c641c9435d86b2007402d8a8d06ca27dc290876b0d561b0c4638a8b02fe18841c882cd09f2276a1acc05b151a0d944fb8309064228a44ed82d504a306a4217408d811a0cc42d084bd0da218641c48722811b023410688c70e3233aa106c4bd1e7a255438d8b58811b14843b58c73118d007602d8a8d06ca27dc2f8805b151a00745488687003a2a44046820d0e461b2c3688a8706620e0c4ed420d868212dc0d68a11041a12f4198420d898229941b289f704e2016c54684bf14a615ec79e876b0ac61ccc46b88d5171a2d1c56690710cea2a1c10689da80ff0d6403f401d86ba28a43a1805b151a0d944fb801d151d0236128837f0e820d9c046474186fe2a4402d8a8d0e361c6479e868686ff0dec128805b151a276c1bf8fa915220e0c543860f0d0f1e04547460f8a422c721c1c05b151a0d944fb81a90f022a3c290876b0d561b0c7748a8a86ff0e0c1bf805b151a0d944fb861b0c32183c54786870e7f1e04548468780b62a341ae8681809628a21b2c05b151a1a0428d8781152203843438a890e961bd4545873f06ca1d041bf837b053e0674468809715e22a1a3a0c6871512016c54686810f022a44055873f1ee2294c36c86f50e962a2c39187250f121aac33a88d7150e2e343108f35183a067453280cd1df11cfe02d8a8d0d021e04548868715121bd43a0468780b62a34340878115220384508851b0d0e1b6c3778a8b0c4e45c44ed468780b62a34340878115220384508851b0eca1a1c3d1873e8f13016c54686810a361cca343c05b151a1a043c08a9101c21a1c508477b8fd21cca3b2c05b151a1a043c08a910e830664172818123b51cfe1a0835d1a1e28a236cc4b7097a004c7c690a906ca09ac85e46a59ec63f42343c1c713b51a068ea8a8e8cef3c8c399451b8a3617f402d8a8d0f0228fc54880e114220b4c4ed4645808e395a28dc05b10c5058e43980e902c640ac7e0897b0a3517f602d8a8d13ee17c616a89da8b833d8c7ea45bf96fa336a259c2ef199511b67c88032880714e470043bb8a6a0e6e0f78a1b0e8644320f7c891141a00ac0f743798aaa154c04f8443087e1e72078c68b0c4e389c6a78aaa81771d345468a49153224ec1a090f906ba0d8c2418a33024e1d0c3a58ab71562343407880bb06120de4551904b0ec6238c476882110720bfc17e8111022604540fc81fb03fa12e426b81e10a1611241dd85530bfa11b21bcc0f10e861d2c55880bb0c8a29241bc83090e9a2adc6868a990ef20d741b18127146643e41a08a8d073624ec53784c50e5e1fec3fc882b16a616fa1cdc52318d24614727833f092e0ade3f78e8081e31d2c558877914920d8c1b3836521f2189c7138aab096619d404b8d4f1efe2f5424b8b9d0e3a011c46881d907060dfc3f781b901e2032c08140bb8e962ac43a18ab70ef21d345468a4906ba)))) (q (q (ReplayFast.packedGroup 6 0x18c43a1873e895f20ec07e84430aa50dae1f883bd11dd03f641d883d1d0a09fc33840c5818a03f425740c58e9e1d0c3a5819b06d603142e1877906db1c0c1b68d4e8ef31c0c043808903ce2a948a5800d11020664559893f146a2a0435886af0e66297c54d84cb11ae235446785b710e5170e0cd836b2292004c16d8bf6818b1aac39f86f5106e353c33a8e4d03aa192c5be83ab06da102c00983d500ca031408d436d89463eda1b5c02f06da1de41b583630e861d2c58d8f7f1a9e19d42e1487390762efc6ee82811c4a38e420481ee81fb00bc3818f5101f9066e0cd89ee8e2b189c36f8b3c84fb21cc3f78c96815320ec42e88c904fa102405446fb8c5e18b45a3883b18aa317427e8e85013e1c520cdc19b13f214cc3c38d248337066c1fb819b06c61bec3eec36f0025066e3e989eb0fba235c46d88d515d22b340cd874f1941066e044874b13fe273445e834111ce27d4265883d119237a44fe86750dea02ac7db8c15033230145fa8d7303361fd2473c74b13fe17741ee8fb70db636144fe48bd81121d2c15982b515b606f406989fd106e37a441e84c5099627cc5af89f48fbb1ccc29946fb86c614cc04386fb03321d0c4fc878714051ece37d8fa481e314dc29d84cb0b8a19ec2b28c5d11de39d443383e5168203c436d87748e7303a455f87391af9086e33e821a84b7075410d41cf8116096c81540038cbe091c0e780030e6d1e4e26187b283231cac0c841638036058a054c72d01511d5e39587dc89230fbc24845f9898a46da20fc679083d151e2a385f88b5f151c2d747518a8e1d5a2d8c5470b6116ae2a385aa88af151c22b401da14e007208fc11f003916462c8801c823b047400e45938b260072227c44f003917a62f4801c8bb3176400e45d58baa00722e9c5d30039163e2c7801c8b1b163400e458b8b1600722c4c589003917962f2801c80631d4400e4023804600c2244c56f09110de6011837882e709cc3c9416385b6058a003c00702e5175e2eb8b4a9163006c4ac423d85a608f2160c7430581103e8c1840e9123021c664479d8a8e251a24cc4cb129d113622685a288c319f4230419b8932066a005c523001500fe265803e8e0b417c29d44af9ea21c1205ac5310169118e23184ae89fb131427e42e180460b823cac53f086911de23b902c804b00943ce4027804e1e5238ac0270e2908360d6820c911f0b6487140af8dee02ba43bc0531b0521ce29c8f6090c714d48e7485980c63c6241bc6f5012d20c62ef8bda905b454c26d4819a21615ea409d1070a4d203e887853a8fef41b42bd47f58756400a267c4cf0d01038e07180b08e8f3d0434045618ac200721ebc747003901b664b83d70a7225043f7401592ce01b2002c01500091fa600a8e0a8b2f00542cb40bb802a02ea0e4c015039103c600a80f085d7005417547d3802a1fd23e0c01510611e2600a88188ef700544164127802a049a024c015009101c600a80708eef00547134765802a1dda3aac01522b91d3600a91768e83005477a473f802a412a39ec0151b611cee00a90f88e630054870470d802a4062385c01520291bbe00a8f528d1300547244687802a22c2342c0151759151600a85448d0300544f2467b802a2a6233bc015127517f600a8ab085db005417645e7802a286a2d1c015156d159e00a8a5c8a77005453f4537802a29ba299c0151401149e00a8aaa89b70054551442b802a1a22054c5530ab2054c05440a79a2e132c0538dfb0ff620142aa44138b521f4a1bec3bd06221e6219ac3ef0ef50c0600a8a7f14ba29bc6598aa285cf00543a6801d14fe132c40c8ab71a1a154a0aec74d003a16d407b8d17150102c600a8a4880ef21dc474406d817e02c201ec3dd09b61bf4009402b802a24ec5198ab1022a044420440298ac6317200ac01500da37d400a806d05ce0cd41be802900ee30dc01e8c771eae00ac00b8cdd14ce29a45318a6b1bae06f455e809b12d901b60368859002901b600a815d0b46104c2fd830113e601b46c7801480db01b4802827314d60cd466e8a631a3e306c43a88c9002229b43a2803c8827168c1be830114cd0df67698014866b0c0484585a3149d0c0669e801485d3004443a42c987de132c62b41ef8ce204220ddc64f11310056014803d005628ec1648029007a00542fe40898e9a007200ac089005200f400a81ba81130ba4014803d005636dc0448a3a836f032419a41098fee159c2ab40738d42253434f40158e7a14ec039806d085603346218047002a3d7420940f582260c02039c109005628ec299873b05d2179c084406d8e6200a401e806d0f0606da036c06d005200f401580f51a7a299a036c53700e601b408440f58a6e0424015807306fa03d429381ef04e219dc3a98d3d0eaa33748198e4314d62d944eb45378a6e3b4c29b8b0313dd14de2938029007a00ac33d89ef147614dc044467b805200f4015867b0e9e42e45bd467b805200f40158d3d13e519de014803d00e6363c0368c7713dd0ce64ac8ee3125a0762039c33900e619ec3a78d511a91183e3aa801c867342d403941b78e9e146a039c5a314760ce471991a70a4e07bc3aa8cdd13ae1d4c53689f3036e29a4310892900e60422283c4cb1ab2141a23fc47f08e21aa22fec06d13dd17c63ea84488a4f351c29345e793de42d41be45278ea61d3c014803d0bce) (q (ReplayFast.packedGroup 6 0x146c3a1820f0a3609a42fe80f506660db41f686ab09b6149c313843889270f545be8fe888731a0c33d80890a6e159404484c5092e192a1f6c5fd0b461acc35a820f0a3602241348537098a02c407a833306da149c31384db0d56159c1f6868f0d022d9421c85e70f3e14ea1f6c5a30e9e15ec33d85670112159429386770d02131431387fb0fc639d440283b3076a0c943288671033a07f40e0819284d3083c28d80b101ea136c2fe836d0a4e189c04483330d561a041348c970f3e0b263c48567059214ea134c7430b461d74293867b0bce153c3a185a3011219dc355874f0af6325c2b382690dbe110438a84ad07da124c4564269838e15a435986b50c4e09a4453865d0aae1a44444882b06060bf4088845f0cfd09a635986b50c4e232447e854b0222044c37082688a9f02ec31380890cf619dc2da85bd0b721dfc3a786db0af62d9462c84d109a6153c4538823127a1eda2abc627038e3fd432e87150d1e155c2d7c111022609a200acfdd07a2148c7ee8b7708f616bc841813d0362005224bc3b31ce9109e0448565098a16d407b8e850aa6389411c811303c10db607a84db041e146c355836d0cea369c41b86f50c96353c3468497084d1a36482909c86db03d426d820f0a361aac14280c50cea369c41b86f50c9606c47ed81d91a9e0db488a8721084f109c6b645eb8cea46fc325432f8e92168a107c20f0bd507be5fe81ef17fd083e07a84db041e0cbc29b85fd0eda0ccc33d86ab01621a9c33a84c50b76159432583b30d1a14ec62e8e7510ce1a4c73d468d8cf615942dd84c50d7e179c26f8e75068e219c3468bca8dab0f3c36a46bf971635aa353c3d70e19083e10785eb8af61db43e04221859a1f4c1ea8322841f17f433d8333065e14dc29387e90d02083c1eb870a841f189c33b84c50b7615943fc872f1c12083c441834b0692088410b8e850aa60454221844108461eec024432f865e1c2a2f4c347198516966ce85e68b270f44325432f8e9202c407a84db0b260f5c19780b101ea136c2fe86ab0ed6325c198856707b235d424c853a865f15ec05880f509b617f4199832f0b27157c293432f921e0cbc2c985e911ea23cc45485a48bd31b7433d85bb0eea3a4c1a085e704da37222d2c6dd0c4e164c48785a50d5620f4265853b192e09b43408ffb0866196c63d85e686670ccc05845398e9e15ea28bc0510d7d0cce396872b01ea136c33d85fd0cee0ccc29b85e90af6049c13985330a2e168c35a86b30af214e42f5853b0f1212bc43a8f1101a62eac38645eb8f3e1c3229cc0890e19145e093857b04e614cc16f827f04f20a0429b867b0cee0cb45f581ff0a2e02cc0d880ad07320f3c2c181630fa214ec3c483d70e5a159462a8867177e20e46d9855502a2036a199c0f509b60ccc2f4857b024e09cc16f8533194a033448943338666164c2c8860f0af6049c7b482730a650cce396872b01ea136c35585e90af6049c13982df0a6633146348333120614e463c853b0f12159c33a85270ea2223415545e98e921d3c38644338cea10ca2f2c3b31305170e1ec891512390b3e167886681eb18c439f80f50b571d242bd44339946149a179c4330bcd07be2d586f91c9903d631885c30e7e03d433d851b0b760f5a07ac6ab0bfa1abc35886310e7e170c07a81ef05e516ae2f485e5002512ce16d902b039e022c0748cd1096515ae19681ff17d60f5c3b581470b56018c17a808a8aa31a0465c87bf0acd0bce28d86b10c4219ec179868f0aa21fe444183d70aca154a2a8c4c507ad0bce33d8677041e0f5a178c1fd03961eea107c4c50aca1fe4704888306920d2c3ff855283df17f4318851b0c4202c4177812704e614cc39684d50cf619dc1968e6905b207fc3b5868707ae158c0a384af0b5621d403182f5058e034c0458ddf0a7503d62e186310e7e17f429b80b10e9215ec07a81ef04e6083a0f7c631016214dc39f85fd0b8603d40f7820fa03614ca0f7c6310e7e02c435585fd0b8603d43b585630a6e1d242bd83d70d0e146c35886af0cee07bc1868449041e1b8c34887790cae17ac444811310560c12107c6770e9215ec186846f050a1dac487826d0ac60f5c34385fd0a361884178820f104e208c45b88f30d4e11042f5877485e30f5c0fe82f10c923822107c57b0bfa083c2208af3117222dc40288f70aae0bcc3ba420f8cee11bc224857b0bfa18c42f58305022a044c25c8239041e0614324840915e6447c2a941ef8d561dac487826d0ac61d242bd83d70d0e146c35886af0c4219ec33b82fb0d0206a42b58293101a201c45b8821107207bc22086970aa115ae166838f068222f217dc6e30d221de47c2855081eb14dc3a4857b07ae1a1c28d86b10d5e19ec33b83090ed20cb4299827305f61b8c34885511052201407a86808aa30c0c17e81110bd503d60d486e304e61ac435786210ef215ac22485eb01ea154441242fb84e614dc28d86b10d5e188433b88bd06920d2c34081a90aa20bec412888311cd154644e880b0c7a38dc14c42fb84e6044417d847d03c21f3435388b5101639e414c454b907622cc47e85510a9607ba47ec83b1046239e181869703fa042245ec7751c1223cc268882305fe242c17e4873824e39123dec64908dd07be353855303fa13440f747798dc61b9434785570e07044c08887bc81eb1a4407a86568b87) (ReplayFast.packedGroup 6 0x24404f82ef0a6e13140f3856f023a146c340881b0faa0aec3558153015230840a687eb10ea23cc095856703c220c429d41e1898a17143ba8cbd069a12e2095c0b101ea17f42f38091013e0bbc29b84c503ce1ad42b7811d0a361a040b0867710361f5415d86ab015230840a6878f0f5e105425f82210e4e098c010841f10c207c429985b5038609c40f0812b0aa502a62fe85e705de13142b7851b0d0219dc29381c70152229c4b742bb8cee19d421985270152229a0b0c11d0a3602c40a980f50d02024429b85fd03ce1d64262809f0bce1aac09481610a4e189c15d8065097a060417f868316ca159c13882dd0a6614ec18d8f870d490bfe25e85fd0a4e189c28d87270e3a09ac8f38013094e129423a87950ace0b747e8853a857704a4031826d0b62060415d42f1897e325215dd0ed16923c4c4ba80130e1e433c30c4161825203d405881e7013e1aac33a8c2102f20584297806482c302c407a81e70d56058212fc0b91695058633a8c2102f2020c6d38c8907aa23441e78475126a354a0a9c0f503ce17f433b86ab0db61fa433a8c210e3e1c740a6826d097a195c0328129103504ae29b856f0d661ad426286ab110621ac6da87f90c5e0b8415d411d8e9e027e04885370bce03d42fe86770d5615ec09380b102c21cfc2d1809f01120f4c26285270c4e1fec402811d0a6e02242628b650d01047636f86e10d1e16bc192409f8bfa05842d186b30d6a049c2bd80910a6e179c33b851b068e027c2b782ff0eba09a204fc51b02c2168c39f80b1024e15ec04885e701ea17f4355825f02a619d4610809f0c5a18bc34a86ab0cea30842ec81790d661ad429b812b104a1d6c43582bb01660b842998b7d0c9611d47c680650b1e04740a542bb8a6e3a34272409f868e1cbc415812b0d22027c704412b868e1d7417e409f8ff223d4397882b0fca219c2ec86b30d6a14dc33b869103fa07ec3ae875b19ae0aec56485671cea13841da812b013e25920a9c25f0af6179c28d83470bfa05842d186b30d6a049c04880f50bf6149c3f48627119238243f2872f0eba1d6c45388f310ce20ac66b82fd02a607ec15d84fb0ba2123433181c70d010aee29b86770a7617341d3845f0256138212fc51b02c2168c39f80b101ea049c2bd80910a6e179c2fe86ab098614ec2e98439092e149c12f84c309921ca41a386770d561944325819d0d02071c2198951114e22bc3ae8823103a0bc466b82bb0c12054c72c425f8a36174c24b87e90a4e049c2bd85e70bfa097c32386810bd20b343e9829f1f1a12f47e8425f8ba619340c0847500ca09b4888871f04be3c4a24bc6751912099c610817908ea2ff41ed443981ea024429b84c30a76174c058817f0b1e14a430b4217823a15820b0c0f5024e15ec04885370bce17f40b084db0eee0f5c21c84c5042d10e61a3836c842f1cbc41586b10d5e1d642fd8677042e0c1417e812d08be23ec3c642178eb217ec10b836d8e86146a10bc691087105863ac80b101ea049c2bd80910a6e179c2fd85fd0cee1aac318874307ae146c2628347095a060410b836d08ba11ac23489551f5a0b9429981610d2a10e670485cb0b9210e20b0c347098a13bc18281150cee125c3c688b502c223e2277c825104e21ac45b84e5016e125a10bc6ab0422088c10b890705fa0d9c41185b51bb112b63a1851b0db61fa433a8f3c892f19dc6d5878d0c5a18bc27a88f8887307ec25c88f90f190db626285170ae2044417f882511060c1434b8558866718bc17042ff898a36d43fc862f0d2a1a4c338913c82c336d40b087f884d3209447a82ff05fa044c088869103f611243ba85c90971058631784f4812302c40b086ab0666024413480f5191217f429386270ace179c10c86510a661a043e9819d05f614ec1f78d7f16150bee138819d030235d47358f590166444414b8341100e2b3456d41618a6a03d206fc62707de3dca048c0f50a6a0ccc1ec80f504d21aac04880df0a3607ac1ff917f02c2004c32386fd0e3d07ae136826b1eb201947d4817f0c2d05861ff917f0e76004c16083930efe182c84b40df87b2037c29385e70bfa1fa40b08681194622bc574881d11ee19340f582fb09de41a429987d304e22b6c1a090f485f706041c986170682307a0f5c26d0e363d6448e817f0c390586323819d0eda149c1ec83d10bce17f434081c7194622bc3d381610e3e3c4c12f90f482c3098c13681eb00ca0b346c387d281bf0f4433a8da7184205847ac84ef228e011c06f4161984205e404186170c3a058449a87131f46234433740918bfa03d419983d90122168c35986b504d2179c33b86ab06123e042bd812706da0bec394862d0c5e1a543498671060620a4402875b0ab10db61ec80910b463e342998f810af6004447985fd0112162428d84f30a7a369c29390c31d250bee1ec8f81024e159c2f386ab05f6146c1e9852706da177429d83ed991a1a021e9c6750be50db68ac84b5096e08c439d82c10efd0bee1ec80910b463e342998f810af6004440a81270612179c33b82fb0b6a171429d8e190bce1f4c6aa42fb868e1acc35a88bd0eb60bea199c0f50e7e1304058426981ea1aac29882690e7e167427883d312aa02c2134c27d01e9083e33d85370aca131429386770a761e2439e8e751bee220c3f282c91d0a219c20a84e1078e04ac4a540f5841e))) (q (ReplayFast.packedGroup 6 0x16742a08c630cea32240d781610fea3b722a0c7490af6179c1a381270662149c2c6859d0a6e131448386d30d16027c26d87770ff21f9447a889903a6159c33e84bf04ce1c7429d86db200d14f649486808663195405882f38a4e1b74313868105e6159c2a5803485e7189c2a083310d02130429b81810dba152c3b5853d0d961c6425b84db23aa2d9c17985328a97130429b81810b1a3eb426282df05ca179c63785328a7b186429e861c8a83130429b81810da212f42d08e8906ce437c8c78b110a5216d429985670af6413c29d453d8b6a14a4798853a88fb11f44454521813e17f42b384db0a6e1d3442081d28a2f1d4c3a785fd12de146a200c67908023b72286c58b05763e3413686c702820e5a1f1c3e30fdd13be01885fc896b1ae40d5863a895b126c4ba44a58c1e15ea24bccdf039a18a428041cd99be197432d81cd0f351256294849486df14a47b1836f0fe512567b1917a891b167429a84f107b2255221cc7530af510ce2b7811c87d7036406b8048870f211c1d1850c86f70c7418f8c7e86df14a464342cf8e9e28d2088c57102220b3c26f43378036437c36a8954800300042724333897e1a0c2df432984ca14ea05ac5db016908b625f822c816b1dac28e89b309e205148a28bb7016a12fc21490aa86431fd4644426f9202393400984b7212a1c8208dc67504fa26ec2c98da7046214f4032823f233224b408d826f0026240425b872085ff004c4808e2285bb147427882830026240404888551c4639bc0e783368587021c25b86f7045b1c8c116826e83c3171486b41618cea44846d34153981a1bc209dc06300be16c207ac4590ca1027e04680b0812319d442a408d812203d40468537013e3d641368fcb011a14dc07a809f0b3a1cfc13e85670122167c2cd88c50a6617f42d186b31eb208442c4867706820d8c1ab81ad0a3615ec09d815300220c3c1398527114e09a431388bd0d02196c7208ff50ff2172c269879a813f023429b81e11ce603d2046c1e101ea0244046809f02c2186425b81ad1cb905860c080f4813f03d40c080f5013e241c1368091011a0b7c1cb41498e4e341c30882fe813f023407a80910d561cfc04f813b0cea30840d681791cb9027e2d1873f011a078407a80910d56027c2b386450bfa149c313853b02c2052416186db0e221f6c4538fcb06c60d5c28d857b093200442c5858f118a14ca161cfa51d02146c24c82bb8b16163c0324161897a12dc30881ad072609b438980651f4a163c24c851a8293149c29d83ef098617f431385630e4e1c7413586db0fb6229c4568b470ffa317428483b301a6194c22c81490f66146c15d84990b1d05260d682ca813f078443080f4811b078407a80910d56023404f8ccf0e7e191425f86830a4a1c9c1c4861a813f024404684d503c203d4355809f029205842a0885506c205e4077861916c20dcc5ff84bd07d63a6a0b0c149013e02340f080f501221aac0b082c306be0dec78942c3811a35ac048416186c61dfc01e90a90582116478e4149813e023407a80910d06191204fc1e101ea1aac39f818106cd02360f080f5011a12dc59586ab01ea07840468085013e02443d9851b0a76052409d85270fd20aec0b08ccf0e7d0aee25b8d070e3a09b425280650b1611ec2e287951e62159a0b0c4c30d06159c3ed82dd114e162c7c08f8d0af634c4299413b81ea12dc35586f70a421c7433a873e813f17f43bb86270256149a046c09101ea17f4355808d0eee189c293867507ee3082046c53b011a130c04f408d81ea14dc046832d1f1a0cac194873f0b36170a046c537057615ec35580f50122078429d81390a3614cc046859d1eb21cfc09d82311b4d02362998537057615ec35580f50122078429d81390a3633ec04689550e7e04ec33a8da7116208c40da408d835a12f47fc8619011a05840bc89008577078407a831d096905860d6808d0662368438384bd06ce05841c382c282771fa429380f50e7e168c13e80110ace229c3ed409f812203d404f874f01c204ec2bd409f8a76078404880f50d56146c15d8533065a0eb47c6873f0b46054c595851b0bfa162c23d85c51912027c5aa871d04d61c1a15dc51b0a76078404880f5057615ec7c083210b46054c25e820d03022fb429386190ace0b742c542bb850a04ee04881ad03c203d417782bb03020b7c7e58ff104da004c19f80e5027605ba15dc331097a168459541e181ea024435581e10e7e1ddc15d432fa0e606b217fc1ad07250aee3a4857b07ae16d48ea818105be0fdc2998fad1fe209cc7b180130a7641cc16280d30a0d088625f868307aa1c9c24a895483c303d404881e10cea1a0c293822106be0dba110c5fd0ace03d47d48f630a3614ec110801309321752110c4990bb1078604886ab01ea09740d681e104421f7212ec4b7094e1c72110c5fd0a4e178c2ec85df23ce146c29d835903e312642b341e1984220fc0bc816b16c20dcc1f5864c813f19d404f416184d60974391409f8a4e1a0c313809e825719d4610409f993e159a048c09f0122183a08ec4b70baa1862054c62d0665024604f832f0bfa179c048809f05de14dc26281e70d6a15bc08e851b0d02058433b881b0faa0aec05880f50d5602a4610814d025620ec0f0853b0b8a15542a981170d263b320f0c831184104ae07a8161016217f433b86b50bce) (q (ReplayFast.packedGroup 6 0x9a443488d711aa0f0c05c80b7107636643198bbf0f620ac21b6c785145627e413988bb0f0a2a4c4ee8a772376299c0d4873304d2235c23383c510123ab46cd849682471d1429984db0eee0db433d83d70c8a16ac2dd80b50e8a023434081230c9a14dc2b284c50aa1193605a80e91ad63f045f2412384e617f429387e918a622645a08b0915ee1f943ba8aef024a134c268834b024519162d583d70a76132c05a87450d0206a40468c291b9d190e08a81130091190626d85370e9a429231ac5c50a0d0bce05a82f30bf90d860bc8361072918463c28a928c1701fc1c946099432059450b443b8a6210ea0e7c2e502f60324086411f87a2047a0b9c62f02e5022e0e78459011517de0d680fa8be717dc31c45ef85be1ce46b5430584e617145a38809104620ec69884cd0586366c27e862f0c82117c33884410d3a17d418242d18d321a6c320830b05f900b616885c5068e09c446b88d5168e208c41d885d099a2d045668bbf058613f43ba8f210a2200b4371830b0f6d17a6355863718a21daa2f1c4c519fd144606b8f14891b096c60c4069816a123429a851100d1176e2658f42877344e43504023898a2d1c27084df1be220ec2ed83b90045176e2628b47107637c4270850108121f5c41741a5968e06946f887c68ba3068c14945b987ca1e522a7c5b90a9d01ee54b8a13152a01ec51545598ab21a7418244138c4e174205ac7430169025e376809681b7104c06d41a5898a2d1c0d240078992131c46d8ae911ae2e34224801f108a181c58380068ba3235c41e88db15d223543ab8ecd10ba18d225cc6210d6212e205ac0b50e61069641d84e1034a3a122cac2810e6d12e60d3863a81ab035425c40b5816a02c2282ce110f2d02d63a280b489670efc1da81530891108e38a8627098a0fbc06890d70b2a171c21144459a5230c42628621088a18f427184df0266188400f840907e21f82222c3bd004e140433885710b4e3a121bacc310b5a36bc3038448816b02d452643538d56231c31c8129004d06de0d484c50c421ccc7a188d704ea09dc5c68b470b5a18f41618026816b06dc3a483d7016a28ec26280e306ea29145238353144227bc1398d1502c90d4e1eb84450d0628e424c8a3d0a520d4a222c6cb0ba10dd63a486cb016a318c33a85ef04de0f5c68a8a3b148e28841ba883114790dd64f78c89076606742e28b8305f313145a38809107634c42718b1709fa0c2c05442698e6641e446b8563101239b43b541b781c602d40db900d07ae1d2451d8a21098a09a468a915f163109a65228a47016a28ec2628a43122e40340808a3d05f209a4292835284d3290c39982cd016a28ec8068a3915fa1d9c134894485f31b74262891705f216d47ea41018dba171401f83f307e20be439982cd088a034c78a8507178609fc14088f502010be646b88d5116620f45a08ddd0eea0d241a582f886a740ac16d8738858713142b8913280bb1aac463863b0c7204a402e426988560d4a10dc5d50e0d06de05a874907ae086c07181b70e9212ca0dbc3d70e9202d40db821b9476291c52189ef1442345426282731e8506de07183d70e9202d448b8a3b148e290c5108a3d098a188410d834104d20b340db80fb118e22041618afd147109a61a58349098a1ccc7a188d704fe22cc3b882f88437290c07189d30b8a188405a8a3b098a288448b82a90bb60b340db88c7043630d443a88f30a0a3c543ba83e501a61b6c37186e50ce6313c162897f11c20dd44a48a390166053457e84e30f221cdc184886b0d621abc140826884370ecc1e18a39097e19f410d871d0cd21e522edc5c50c4213143998f4311ae235446e8281171a2d045df8c310eea141436d83e512fe28e41e180d1160e044400f45d18dae41822b6c56d05c11726536862114d11676262820a890f172424385528b2f174c289451988d211ac62e44a78c460b8224bc2e1052d10be2da8c9888532e345a3883d20ea2c1a19dc2e10b0a374a116c5d90025046e2628d9e81a30ed422183e70fc102d63a280b50e86165c3988749097e167429880d11aea38d430e80cb01e60cec4638cb5164610a439340b58e8608b405887310b3a1b2c1eb916b0e92165c4f78d15148e288407182730236291431388cf147a02d47ea422d8162165c39887491a2a27bc5218a471442188413983d701c6233c1168a3c80eb12ec03a86eb092d0eae13a842e85bb04c4149422d8a3a167427889b30e922afc28c80cb0756103446382dd22d503461eb85350b3a034425f861d02fa05dc463854722d6021c253822c8b9b27fc4f889f5093227f22e1c9d923ca233a288c6430a2116fe06b87b685f30a0417c8af3088611043e745bd8996082a2d7c5b70b762a0a19dc33b0ec916863f489090a4d16360c0853500d515860d48af0831f00d46138fca82b305640c745578e862ad22a7c5bd09ad048e345809f0092152c0fe8123114d152e7208048866314dc262868b013e19dc3f187f91c1222dc441834b0d4201cc2b8841c835f179c439857a824722cc09141618a6e303c2b341498d16027c2b1858d0b3a14dc26283310a4e052426d81610cfa159c3a68c0b03a50586345814902c206bc48386d30a831c9c13680b0835f16742b18603097e14847ea853a829305841988527120e1b4c6318675045608c40a480b082c30cc429389070da6) (ReplayFast.packedGroup 6 0x23bc541414f8212022c0568785016a0cb4365876b0e921d140a78c630cea06cc25090288213022c3a4874507ae0424091c9dd0f0a27a2084c109154e287c5398ab50b3a28da084c10902461e145338a970b3a28aa084c785142502b63a18745021202b428d81ff0cf6022c2f385fd0d0202d43a483d70abe15ec2dd89510a4d04263a280ad0a66146c33d808b0fa617f43bb809f09b6179c340867707ae1d242bd83470b7606a4138863b125222644518b41159a20e44088b970eea01e46b382930dca06fc186810883ff1d0c3a280ad0a3607fc29b85330116179c138867b0cee1f4c2fe87490af60d1c36583d70aca13142dd82d518c632240ce83b31cea137c17c862d0c5e219c479882110720b443ba42d585aa17f20ffc7430e8a02b428d84db0a6e14cc04585e70cf61a0433b87d30bfa1ddc3a4857b07ae0d1c1388565098a16ec73a87fb0ff23abc2968b53037e0c341858df1004d040650289ff13d627344f6887f13f902b604580ad0e8a02d43a481010e86157c0a7919519420f5c3e985ef0f0a250c50f89e91a7228dc5578a6103771ccc0b288db11aa134c2688ae9159a114c2c187150cfe2b6a0a7c9dd14262a5c5158a9d10fe2a52080c14f0a9e1d0c080416394620594517410182c6053c05687450d961d240458ca107ae1f4c3198c890766287c4f48a73156a040451b41638f0a053e05687450d961d240458ca107ae1f4c4ee8a1313f2299c54b8a2b098a059454a8c89076604065c180eb898a2d1c404885d1af6138c26f8d9b0ad902b6045874919420f5c3a287430fa6048c05684670f0a2a0c2ed8d38815b022c3e980ad0e861d240918ca101d604042f741238c222a9a080c7d30e92328407587430f0a27a43228d3881d71d1454989dd13f2191454b40ad87ae1d0c05681010bc6022c3e985af02462a9c5418943143e281453980eb0e6609c42b286c311ae235483c85d710d20db45a38bbf12e60f0c7788e0f05de10da080c101015a1d0c04587d3024629cc07587330aca131477688d71f123f62080c08b0fa61d0c05681010d161d6439988d7171a2d1c404883302462a9c50f8a0513d229cc55782710586046c6298f750d79048e3c280ac82031e14075caa7156a28144f481b714e502b604587d3152627744fc8a67036e053a045c0b501d60f5c196874517d607fc16c80b306621d0c3a4808b0a6e1a1c28d867b0af6159426281010d9606c40d9876b086202b4238847b09c20ec4644816310ce0f9429387e91bda14ea080c0b507ae13142b287450bfa023433b81ff033a1ddc17a84db035a1ea42b388810a4e1fa40dd8b04811703ac05a82d90e860cc45f580b303fe1d1419683d70116040436581b103661dac2b18431015a0f54238847b076232241f281230b5e1e145418bc114e5048e53b8a97152a2a7424c8a54820302d407583d705b20cc404585e30e921d0c5f580b30e8a0cb4080812306921e145538ab514e611e453042f5816a0b640ff832d1a660e3c13682f486932a4c54b8a6708f22952091c461016904062f1900d020216bc3c28aa71506250c55a89e9146e29cc55785650aee31541b5886710da20e46ee86f115c2389425c844882034034549892b14ee28ac54b8a9502022a72045c0eb016a0cc40ff8123092e022a198c0b5065a406a091c0b501d607fc04580b505b207fc2b58717091903ae05a812307ae1d1407585fd066214ec1a487430abe146c293919503e10d2609183d701d60cc429d84cb0f1214cc36587490af609cc33d87450bfa14dc2b2850b19121d0c1d9851b01e239d462e88ef06960d24316862f10ce20e47428487022a0122285c0eb0cf6048c1eb85370aca0cc429d84cb0a661b2c3a4857b04e61d142fe85270c4e0b242f28e74866302d428580eb0cf6048c1eb87430a3616ec29987490af609cc3a285fd0aa20b5629387e90c4e0cc2075c1230a1e0b54075854f833617ba075c1230a1e0b543a280b50e920f5c45d854f0e86157c3c28a83156a03ac55784cb02c9153e45d81230a1e0b5436587490a9e318c644819d0e860ecc3c28a83146e09a4539454f85aa1d143a483d70e8618ca16ac745016a1b2c3a483d713ba29dc51589f9210e2a5c16a84cb02ca2a542af8c631912299c0ce83b304d1143e3a1850f0a9e17be3c28a048a9f143c05a81230c9a142e29185ee8213134426985830a1610242a781088c9b1d0c3a2874907ae1544319450f8a1e27e2319c8bb0f0a2ad40758a73155e15f626281648a1f1d1405a81230e92421c5158743153a277449588bb07ae2a5c319855f0afa2a548ca8a550c4e059439984d309a2236c46a8ae91682390432d8ff50e2a160c3cd85f50a1d18ce3a4908711760f5c53384c50aa2059454a4551816a125e1fb809082471d243a181230c660f5c3a284970e86048c45d8551154e2ad44f480eb0c4206dc0d48a731b021cca2a8c1230f0a28ac2a88a930e8a2a5c09189dd210e22ec24b86458e6618840d48d808c6728143c289f88aa309cc45d87851526277453381a90e66235c5c68b4710123e64756883d052e366c6d78fb10c46009c49c82e0892f1d241eb874502461d0c2338785154e2a0c55a8a05219203ac2ed44679526277454b8a7713f2421c16a85da86db178c1b68aa71506250c54e8a05219229cc4f48a3701d616dc0d485650e66))))) (q (q (q (ReplayFast.packedGroup 6 0x29c42e48a2504e60044467881514c644bc2ee852907ba283428a834100cd048e045819b11761d3c3a58089098a048c016914b123228d2091c19b11761d3c0918189809628b2091c19b016a22ec3a5812282c70044832883c816b1bd43a5867d0a7e12fc1d787250e3a3ea411788d30c25022e016838d021222ec045816317be1ccc46b8189002202d408488bb02c62f7c39988d7031220245a38b8d0f023e2453089e90352368c5838dc70ec23aca0c4c02d10122d1c5c68aa514be46d47eb802d13ce42645768da3160e371c78b8eb308d6088c170416382c6042445d808b0e66235c00880b50212058c45d81890e66235c5c6878115063e244f490790eb6368a0c4c1630212022c088802d097e19f420a88bb0dda1bbc3c0871d006a21840188943150627a435588ff0ac616d4399886909f204a446b88d5016e188c0088bbf086d058e0168a8106e200b4045810911762aec0168aa5127e1a2c4f390990e66235c46a8b8d168e20245df816314be3cac5838dc101722c0428c82230d79058e37680311e9a25fa0a7c781140904463c08aa68117042445d8111005a022c55941498ba61452045c02d154a24fc4f3808b036e183c51a412383ce1ccc46b8b8d2202440c4ab41118f020122084ca05020300b43c08a02816b1d4c5164069977e3c54018405d89f2275a02bc02d149501260168abb154e27a42b08ab4805b02d4016832d0092015c365909321bd00b6024805700d2012405a80570e8a1d0c3658221005a17f428d82f30292318c33a90f1021246640da402d80ae012405a86cb04420f5c3a4874500ba1f4c650802d144a13140b185eb0222053c084402d816a012402b874900ba32843e986cb04420f5c3a287430246053c080802d13c6275c2be89e0805b015c05a80490d9608840a787490e860604667890704da0e4c81f834107ae1d140168529092a40ec301851501a61ccc46a8acd0e1228342628608829f17ac6008c888247012405a818100ae1d2402e8ca10fa61b2c11083d70e8a1d0c19b895506ce3a242da85290bc604440808609005a278c4ea89d9017b42c44f0402d816a0f5c2f187450c121d0c0168937156a29f45548189047900b62f18165017a29ec5578933005a1cca088c6750671042602480b500ae1b2c4aa84bd0ed619d482287271ec60e241b3405d80ae012405a86cb0442011c1eb87490e8a060416f8e5707ee3fc47d685e300260d9c839825d0b6a0b1433a80d300ba22ec39988d5177e436464e8d1704e6059453d405d87ae1d142e6805c80af012402b91d5016902f65398a0d10fe29aa02bc0b5009213043a28056814309cc46b88d510122b3458b8297061a028405e87c90cb234c2075c1410725015e02b84db0eee0f5c29b85330e8603ac28d40f185123122075c5fd098a1a0405a8049029216ac0d48c2911322c1c06ac0350acd015e02b83d68117188439988d7171a20247eb83751a61015e02b80d50116475a06ac05723d5022e02b805d117612742ab81b700bb066c502405780ba0aa43e9805713be278c4e689d70c42463202bc05d05521f4c02b89fb15423f34534808b23d1034603f801302f20e42045c92f009221fc54f808b14ae36b4317862d068e1ccc46b88d5168e20240758b41159a0b0c6cd83bf172e01e46aa846f0892070c06a8500811714fc06840578e92017415487d31942015c53689ff146206a4262873311ae2d1c4048fd71a62046c6cd84a7052d015e1548ca1009202d40c087d3011606dc512887f00ae29aa02cc1a90c422e3440484b90c7a2c5c14b83c1061a1f2c02c40d1816a060401a84bf0cfa14ac48382511c19015e0d487331e86235c46a85e310122b342948bdf052e35540238056811727cc2ce89ec80bb012405a81810116277c4f189cf0e8e27344eb862105be3eb401a80471cae1ccc6d685c311ae09dc5888b8d00b9022e02480b50302022c49789fb1542285453488bb05be13147d68035008e395c3998a7911ae0c148f4408b8e92012405a8181011629b44ff8a19146222ec0d482df04e63eb401a804714b6395c1e187331b5a36fc13488d70d562e344ab408b809202d40c0862101160b343e988bb1fe23eb448689f313da00d4262804713e2395c1e189f50b8a04440688c610c6a1aac0698367065e0b12068c3c3098a02d402480350c42060413f828107ee004c25b8619093e03c444c88a116a6034427181531c5d03c631080b5097230c431e8353003e25541cc8c448117022c02440ad85be01ba045c621016a060439988d7171a202404581a9036e18f431d8a0d144a0b7c1398fad0bd1022e39988d7168e2e3446e8621016a06044f589f313da0b7c2628c311f5a3d0c01a8281008e27c472b83c3160e27d426f80d10ae2007a024c049066202b2024c7450e860f5c084851b0212022c3a481270af619ec2dd82d50bce0d1c2fe8049016a02b419686cb18c61dac64485eb03620ecc600840101e101263a2874302121ddc2fe84db0a36042429b867b0d02022c2f3867707ae1d242b284c50b76049c2bd81af0ff21f8c37286e3110613f4712841d0aa6155422181150226012400f81bf032504263a18123016a02b419681090d961dac2b1808b0e921d141eb814f153a287c5398ab5146e0b4c262827902ca2abc63186750bd632240d883b318023b7420083e50b5e) (q (ReplayFast.packedGroup 6 0x1743e9874f0af60c3c3b188e9225e1cf202ec02d0e96013c04f85a301121314293861f04460174016804f0112131464985a280bb022426285270c3e02dc73386c8809f09cc29c404380ce000c29385370a66136c28d804f059a1f4c021805d0986131429d85250506165c0a483f907fa03b400981d106be02c202ec02d0c3e14cc2d187e5113212d401685a30a6e187c3f288670126226441e88a70fd61f4c15484150a6601742708563006a02c202ec61f0cee02e405b828f08be18f43d68801103e009c01082d715de07040b881ec8087149c01682730af60a24143827704ea1cb430f85370b462d4402e80270d721b244508b530085017601686770c3e1cb4143828916a20ef41d58857078a09cc2bd851b0b461604270886710da2c2441c8ae11e6a1bbc1ab90e50a763e5c43080351f96111c2da826d0aa60aea027c00300ce14dc01685270a66136c2d1804f036e1bbc128805d0d720c540d58293168a2c12128c02d0a4a12fc2d183170b0202e41118295098a202c2e988e90c02186c3b182bb0d56027c136814080bb00b42d1825100b9097e2648607004e11242738b4d1181094626285d310c106de26d8533009e02c413880ad0bcd013e01685270c3e168c29d84c30dde013c3f2889910ce201c0db82230d921ae402e4223862e160412f405d8c3e1f944338807036e2264364805d0eba17420dbc0b71be21d7c14a405d8c3e1f9444c86c9004e1d6c73a404f805a187c2d1867704ea09dc02e83bd075606dc02786b9062a06ac3648eb7114623a440884dd0ec506de1e283bd08de0b840db83170b0221c4435881111d20a6c31b8762836f11bc170861480bb130c01a85631daa1a02001c067000627cc3e181b714e61d2c111802d14e2079c02e8a68844722ec4f941b7805a1e04538412180a2112443284f509620edc1f4841a800700b403380030112066c3a584c5201a0484552856f03ce08843fc88e90ec60c3c0db4221833609cc0dbc74f14590486001874b0242079c03381b6807b00f481d8012836f066c044856f036e22ec39988d7168e0b0c3d841b78e96066c0448aa9117606dc4f04121805a000c090874b00ce403404484c503361ccc0f4c8d518520b3a090c8bb0335000e01680030223044455240439d42183a001c10900ce0484001804303d2187c3c08a611f12088446b90c90e6508865c68b470852230460e8b07098e1ae43ad81a305c2139a021c02d14be46d437780430e66055e16687d3024706047f885c0808700b4556861f127e235c46d8b8d0852213c67684c50992131c0d481a30ba613d43d580431fa212ac2124003824607a430f8781150637545308f8907de35dc214884d10ea229c46b8421204a2cbc5d1873318da055c0f2800283d31e045574123805a2aec1b88a5f236a2ab4540861f085221d44538c1b0ede2422090c02d00ce042409081e9097e1e04557861f0dde218405685d31ec6287c262826b024627a20f4c02d097e2ab430f86ef10c202b42e98f63143a131413589e7024709c44948c9116c9048608488bb00ce0484016878112862abc5418dd50e66235c5c68b471fae1bbc01a85630f72386c4f44121821222ec0168067155a187c54083711576042439988d711b623545c6883d15d22efc1388f97143a04842e786ef1b66060401a82df01a6061c2b180b308990486016861f127e279c84c8504816b149425f86010c3a2c4c7b1406986c21bca033c02d00ce168c299853700d202243a5874f016a15bc262809f0af61d341878ba70ec501a603385370a6601a45ef874d02421f4c2f382710d0200b45ef85670a66136c2d1812303d2131401841e983d206a47958bb30c4a188c110412389b614cc0d48529013e17f43bb8c611b32174c2cb80b1109a3f441f28d5c8243011c72b80b081e30c3c478834710160642034c0670a6e14ec29984db01e2048c3a680690fa6179c1388681005a1d342b385370986136c2d18f2b0242189431181e904430b8435b8bf9012507a60d486b9062a32a2090c02d0ace136c29b84c30b4632e45ab87610c8101a601685670d1614ec261851b0b4619dc34081a9016201a405984e3085a219c43688710d721adc5df883915c220440188cbd160e3c5c2b785c50e5618942aa8553053237ec0904069808e130c0c082df1fe2040c06980e5002604a426f806910cd04a62b18432824703c4033853309b6048c3e98681005a179c29d851b0a6e168c33b80b1005a06a413884bf0a7e19f420a86ed0d1600d4430803119b22d8c2b185b5048a098c2d88129032618943118659001216a43d5885b0fb2008411087eb10ea07a48bc8cf48443130c5a3883b0022024c2448c548327130c72a89a31ce9048e016867d0dda393437f83f70ddd03c603385370a76130c29984db013e1ddc0c987d30246159c0788640824700b42d186810d1200d409185630af60c3c0ffcc29203d064e0338777013e14dc29d853309b6064c340802d0ace1ddc2fe809f0a6e130c26d85a30a42074c79585630ade19044948ae10516179c4758005036b060408e820c832712fc33e853b09861a040d481930bce09c43f180b115c2218431f85b5076616e462b4193805a168c29d84c30d02022c2bd80b1024700d416f820d06ae21dc057408b9852201c4784067805a022c044819b0e961d3c37a88bb0246) (ReplayFast.packedGroup 6 0xb16016844c801b00b400642b3805a3d72005c02d00150a6e01691aa853300b42fc4297805a46d2147c02d06e10a36016914a851700b45d24289805a33b2143c02d103109d6016881284d300b4407425f805a4152128c02d1e0509260169040846b00b471f422f805a1c2a110c02d0ddd0876016893e83e700b455941cb805a28720dbc02d0b4506ae0168a02831300b45384171805a2ab20b1c02d153505560168aba829f00b452f4141805a2a0209ac02d067d04c60168aa4822300b44f34045805a28d2020c04514860114088874b0082403411081310112233c53c4131805a0104088874b201a011454f89fb154a000c3a78a2d0022205445381210bba14745af851301a60f9462d877f1f4a0d043848a14824300b44164111808a00b408840498b120122022c0450082066c098874b03ce04845c18b8d0022314c3a789d0826300b40228041033642645c1802d13ce1d2c55981210c3e2e344048c530b5a1abc399802d156624fc04488d503d21cb41498319061a114c3de4121805a1d2c5548aad13c216cc45188111fc21d3c51740598a3a23fc2cf817f063e06dc30b40498ba639ca022c045009201645c187810022072a06ec6f30e3a1c7c25b80dc80b3053c02240498092011601680411406426402c8044814702d47ac859b0d8e09b4051814116921bca02cc02d155a058c016868b13ce01645c140c7816a3e0c051c4bf018e02d2050c861006a063c7ac81ad0d8e09b48674059805a24fc5c6880918a62cec6cd8b1708d20c3435e4045805a2aec37790990082280c0018059146a011405088a71b3a4102050c02d00b2011451a8ab313ce2ab449f8b8d1012314c3578121063101160168ab3157641544f38aad15022e0c016893f09aa2e344048c530d5e0c64452861f0fb62cfc0224059805a2acc55689e7127e2e0c139861f171a20246988c53167634a458b8297073e1abc18680a308de1f142804041805a010455289fb0f022a9c3a78188808300b402c80410e961c32020c0590e9601043c08a0500961d2c3c081ca808300b402c874b0006280c84c802d13ce1bbc55d8037008e04c40b1802d05de147449f84d50e66235c4048d9b00821ca40c08c67143a38fc0504131805a297c26a8a810e66235c46a8809177e04d43958eb3052e00c40168131127e171470786591a9504d639988d5177e236c3f688d7171a13e431e8041043a00c40f9841919e9010639988d7171a13e431e8469008101660168155026a1d3c40c819b00b21e1c54b823313b901660168135033605543a7881904e61bd4044800309aa24fc55989e702e2379c52f87331e86016446b4171805a176c407415582aa04d40cd8b830e9e2e3400882490b6627420aac02d229604d40cd8003005a1d3c51a8273149600b437a8089119e2a042a490c707b900de2988036826b04d4024c7810092281209ac02d22962acc0168abb14061bbc386800313ce426409a84f8806f19f425f803503563d6411a822f0e4a24040bc8036826b00b44f386ab0d5e1ac40d580470e660106016893f0bf6135446b88db11aa20243f681350082094450e817102a9094613882dd176907a601681e884931d2c3a78a30824309c409041558b1205520f6c1811f0e12520e5c753146d06de6388f6282c71d4c51a4135805a24fc09a816282e300b446b883b101206dc14d8297025a1cb40b88554836f02cc29a8e86835719f401a84bf1c1a3d620b8c5c51cfd01060168809171a135435e847308de1884401863d04760ecc020817114be3c5c1d5831900b21f920b8c67d097e10ea09ac133026a0a6a0b1c47d0b0d055616f81810a6a3fc408e82e3002503761358012803b00740b74071897e19f438e400381ba02c401681550fa60aa406e85a30a6e000c33d85790a6619dc038876d01121d2c3a784c5013e17f43bb857b061e1d8c471882110721e7c3c482e7083a193c2aa848b2142044c124835482ab037429b8003005a168c33d85790a66136c033874b0e9e027c2bd830f0ec623a440588f10d01037600180dd00bb22ec02e40dd805a037453880030f0e299a06ec02d0006037441641219b3a287206ec00300ba01c4044874b0e9e131406e812102c62e0a090c02d1e862aca06ec02d04e62062038c00300cf00b4386405d805a066c386404384e609c42d2857a800b0a545d487628007000c26d80670a4e187c29b85330086159c3a6800500e201743e991dd0986131429d80938ba63f52038c02d0b4602243a584c50ade027c607405d805a149c30f85a30cee17ec28d805d0992131c03880930346140406e81ab04be15fc23740dd862e160443740939b2a2c1a038c02d0bf619dc2d1851b00ba1314261853b0ba6131c264861f09b201c46be85e7012618e43778ae11fa2060447584b70c2e1d8c15d8309061e09b4305857a812702e435c86b708be0b843e88fd7039620545f982b302aa037202ec61f0852441411187e51d6239dc42688a70afe226435c80b722362c1c0d18120800b187c29b805d000a013c28d405d8e5a0a1c1448b50800b187c29b872d0852229c88d884d000a3cac3404005805a09c42f3827704ea1cb430f85370b4619dc2fd80b301720a341458cb71a5615fc47481210d7200146968d8d0a75010e016800309b6019c293861f0a6e14cc2d1804301121d2c2b7809f009e))) (q (ReplayFast.packedGroup 6 0x15a051c04504e605540a085c5031205c40f9853f0c4e064a024c067000a09f40488563003a028c5578a05146e29cc262822102aa0c3c341808b156a189c61488e30ec6218435580491ec5028e0338005003a1e040d5804500ae09f40c484c504e605c4341808b03e6232445380ad0491024600e80910172042405181738f0205260b88141029e03be3d282648173088408480b90147028c0aa40b98122019c3c08171008a1ccc46a8acd008e044456c8e57039502de36086f30d52081c84d4091844200d403340798a4a12fc5bf861302fe3d8c3f7804984d60bc200ec60f003a146c29981b7000a012433a80670af609cc1878079029a03bc2b380910ac616242c785370fde052429d8dd3098602dc05c80b1036e15ec18782730cee05ec04685fd0ec623a4471886b1b6a1fe4410809502e5052615d81b7002220540a4860d0a810526141814910be179a048c01d000a019c024807901de02c400286750122060c04181b5170101e600e857b000a012433a806700f2163c3f78c21016101e600e8049120206dc2998011102a146c002867500ce06540098e4d0bce233403c4195896e175459580b081df03bc058401d8c1e0074063c0c702a9007600e8100830726ec2c48535007213cc6d38f6b01962f6200ec0670092007411040918a52060a00ec781000a00740a0817b008a02440c480ef029e0a3c13981f3043a17ec088873311ae23545a38809099a34c45668bbf1b5e366c3178cbd032a158c2c283bf036a138c0e580b71aaa01e42c180d90386135a0cacc5518ba0efc05440ef897e218401a85d90b1e0aec48082b6812300142c483cd0cea0604739803923963dac08e85d91b4e102c0ca84ea803b1e040228005003a072c39988d5159a355406985290291007633a8bd50ba602440d681ef02f203bc1b9801c8307060c428814882f719d412186c1227e0dfa0a2c35703020b7c7cd8ff102060e440ed8145188104ee4308181006a17542ec82bb10b2004a024c60f0092281451b851b00960552024c04900ce001409d81b70cee14cc29385370af609cc0088875114e23cc058817b0ace068c29d84c307de32f411180310bfa02343f4862717120ee43f2824103f2219c1d3809508bd068e0db85330af6004440a82730a4e068c2e985291afa179c56d86808347174c1a38fd50bcd05ee0db830f04e6149c07881590bfa0234313873d11d20a943b1413b8092019c09d817b0bf61e0410e81ab02e206240a78141051e0114167873311ae236c46a8b471012208c698884f177e11946d786290c56435c3b981a30616161417082c4834736bc139821d162e0cec10982fc82f704ec0248067044200143c081ab02e20a3c022815902b707cc313891882b31a0c25f86c101160bc40bc85d904da0aec30c413b8442001403380f100621e0439988db15d2011c72b824881e3174c30080f10b1e1fba078c5d30c020bc413682ba80930884033800504fa012430780f10af606dc299851b0a4e159c29d801107de229c4db84ee81e30014033804904fa03c40aa8171059e1ccc46d8ae9136e0102078c60f01db1e04063ca050147012c51b408b8d82037202fc3cd008e26ec33a8bd51a9e35b448280650a4605ec06588510209016612188d91b51010601881f2800b0104002874b0bfa136c29981b70e9e15ec1198680800b04ec020851b000a14cc26d800303da0164051853b0996022c2bd80c70bce00dc02381810b1a03ac02f826d10b22d2448089750d5623fc3bb853c81d73d640c0858d1f0201944318fff10a5031e020851b03da0164045857b000a000c052c3570302163416f8d0481170104051853b09961714002853309b606dc33b80030022205405285e71aaa034c06b858d0d0200dc045804701e2196443185730aea01941088448814b01040db8533000a136c0018681006e022c02387770d0a14d40c0858d1d0e0b7c06582e31fe223fc03283cb0025028e00280410a66136c0db80030a3a1524051857b0d0206a405285e704e21d4c2fe85b3114620440d18292814b01fc1418901002609ac71181d704c2101c7cd820501d9028e00180050a92147427d80410a66136c0db867700220c3c40a8681006e06a44788567101a201c57088211e6a3c5c2fe80a30bce355403c8cd7014a06fc08985831cb1028e14181ad05fe004c203892504d60b2c38080ec80b3010428d81ed000a14cc26d81b70a4e016404f85fd0fd21a040d485b31132228c5a08b0915ee2efc40889b719463fd40928b0d07ca179c8a2853b0b8a132c3ba815906a1016602084db0a4e187c28d81ed036e001429980030d02016429d84cb011610e202cc51d018e15ec02c80a3085603740bc85df06b603ac30b40c78a3a1a0426d85270c3e06dc139830f02b632b42f386ab05061bcc06e80c7085507b6020853309b606dc01885fd0d0206a42d988a310222c3425240eb9eb209b418e80ea83470c240f64005808214cc00180670e96013c3bb85fd013e19ec0db80890ad2136c002853b09961f8c3fd8ae1100a18ec2d682e71772068c3a7802a800b1d2c027809f036e1d3c2bd830f000a1d8c05988e9113a18e41d98e6a82770104058402d805a04ea00ac02d00290bd6016875085e700b42d842e7805a0b9a0aec02d02b90b76016879c85af00b442542d1805a237a167c02d20b5) (q (ReplayFast.packedGroup 6 0x19dc3fc87fb110623a45a984fd0aa61d8c2218317062a11cc028846f1006210c3d783c7004213941bc823a800315bc1388b4716e620ec42e883d0ec613f42a98317062a02a40008408816f178c00286750caa18c43c0821d035605040c481cb022207cc13885c5016e053c3998dad11ae236c46a862d0c5e2d1c404883b159a2efc16184fd1e42144465e87930152160c26b8cf903860d3467381f7049502de2e28271082a12fc29f80350ac6064c122862d0c5e1bec0048875109233d41d183e5090e1e5444183b31e7102b6110800500ce0094042c18105be3fc40568085041902b633a8901002619b46a784b703aa101438e907f0fde02fc0c3407980d600140128067015a02dc17683cd008e031c0bb8078818f26ec33a89010a6a3a8c0be87ef110e0194115871e816f02b4002806b004a02dc03340c3800a009400e805905e902de33a83cd0a6a00e42c98da7116241fc13780c302ee3f22056c025000a01ac00e8067008605ec17a407981060f3433a8047208e14d433a888700f205ac431406b800a019c012806b016e02b205cc8d115f102de2ef80830cea2f7c294817701ce0dbc02381051882051c30b40ad800a19d45ea890100263fbc89b8b9b07be44540028675015a1b341ed8d72815b001433a83210e4101ae33a8bd500d6020c24a40798cea04dc30b406b8cea2f54035403f807e19d45ea80131fde44dc5fa87f51ae500fe33a8bd5007e01ae48080130cda00e4127403f8a3a19d40bc85df0c2e14547ac813702d24442012c025007e02c2024c43d0aa500fe01285270a36012400e8067000a00fc29d807900fe01ac2b3407f8d0612fc29d84cb0a4e146c299803510c201fc1ad81670ea617f404f87e923ce189c38e8053015901fe43080350a7e1a0c25f853b0996146c2e285270116151c2fe809f0fd2097425186270fde014c21a813d076601fc4798775068202b643b830705be07d42f38271077101fe0db85370ade2d1c5b9815f05d501e600e8025007e0124033800504fa159c28d85270a7601ae24c8078808709f407580c6807f009429385330092007401f804300d60bac03cc7530bf901ae4538d9d0bce1a040e38516807f001403380490a3a01ac03f4025804a2934012878100ad0096024801d00ce001401f8aaf1286009454184cb13d201e453080470e6623542488bbf143e22ac06980a5028901e60aa84bf0d0609f4539856f20f21ccc1d988d50f2a21845df842e804b012400e8067017200fc0028067003a012403c8a61140a05540568a730ade131439988d7168e20246ce8181057a0b0c04a8df109be287c4f48f87076a09c41848025052500fe080801d007e02dc0b940eb808e05e4052858d0a5e03aa063c535014a06042c680471f0203ac7c386cf04da12b400940b986b601ac2ef81790a52039c7e8861702de12f409e82f280d7177c0bc851d00d6185c6138b48816f01243c0873311b62ba46ce8753049102b628e807f86f601fc7ac826d0302477c7c3839300263d8c1c0407f8a3a0dec5f084f3002601fc13580fe807f019c02482ef003a0014341827d0f0208740b8818900f205042e2803f0d82022c1ac814d02221b6c39988d711b62ba47208b3f054a069201fc00500f205042e2827d031213140b8821d04be07cc08881650e6600fc46d88d507e60fc45748b41177e1e5c1c1877480f31a0c03c806f01463e041c290fa814721840c08f871ec5012605180b1014615ec0db8533002221d4293851b0092007403380ad0ace0ca40db8011102a09cc29380b70a3502b60bc857b036e14cc008881504e6149c002827d006a2184016816b02da1a046ab85e705be061c1c881470269028e11080c701460402048c179097e0242051c04900ce007400280ad0f0205c4051814f01de20c40a040a381721e040c48171043a05e425f86830122050401a856301461b041ac81110db608f443481cb0166039416f8186817305e42fd84d504fa1e040b8814f01de050416b85df0c2e3d6413680b90612166428a40b9829e03bc0a0804701720442056c781008902462ef85250c350126024857b01620014033801d0a6602442b381b7002221d440a82730a4e146c056853703c214ec05bc681008e355c72b85e6815b0014033801d0a6602442b381b7002221d4293851b0652019c002801d0a6602442b381b7002223cc453830f04e6149c28d80ad0ac61a0405b85fd013e1fa43138ff50e2a26dc2a6876307d21dd4474834b0ff2134c2a540b78b3e1fbc7ac851d0de63a0425b86030026080c15c8512815b14740db830f04e6149c76584f11bf22f8405983d9081a115c14a80b7101a201c40585fd013e1fa445b88e90c4e323c6144091836e0c3c13985270a361a0c13e85370ade02c404585fd013e1fa416a86270a99012600e80910ac601240768155035605c4022814f04e603bc0a080ad031213143998dad11ae18a43158b471012137c27083bf05c2366c08840ad800a019c00e8091009203b40d582211eb209b42cf87ef02e202b4023811101f20c240c08e570726072c1bb82570c8e0bea07cc11109aa01140aa80b984e6087472b81cb15b22054404882319a62c5c14a8cd7033e045407c8e78815b3d64136859f0fde164c3938d070c06103466a40498122158c00e8067000a12fc341827d009203b40d580a30116) (ReplayFast.packedGroup 6 0x2008c001003a0084008800100b21f4a010c001003a00043e980110e961d3c0cd8089117606dc02785270cf617f404f857b0ad2189c187879f0ec614ec75c88e8803b34540584011803a02c4010801d0a76149c28d8533036e019c2fd80010fa60b340c087471fe200fc0258567008e01e429b807f16e600442bd8357028a0e4407287530612004c04f81290ec501fe26183ef109a21d44538e2b197a173c3b78661038a079435d407983023fc429a858d05c6043400980cb096e126c3f7906a809700043e982cd00ce00fc010801d0a76149c29981b704fa00d429b85630986012c2bd830f00f217f404f862703fd01e6341853f006a09f40c0808b02b20394016810707aa3f12025c067007e09f400e802100fe04ea01fc0670302008400e853b0a3614cc0db80010fa60b3400184db0a6a02942bd8011114e23cc01f8567008e10ac2d082e3021a037406588fe807f063c43080a1068216d43f48774803b0074084402180ce008405881570001008603380010fa60b340918d14803b22ec000400597aa181403c4001803a02c400e8021007e012c000800501c6017e37a8d4f0cea2ccc1ae802f881e44ec017404b807e0074000819b0e9602243a78a45148e28f4510862704e6233a021ca45147a282451c825313a500fe0008021003a44bc07140238ad2299a010c765003b00040cd8005003a00fc010853b0bce008c021804f0073149c3a585fd0112023c1f68566804714ec0db80890f12008c37a874f1a9e15ec1f2808c804702240db867b0ad214ec265874b013e17f402786310a4e189c16487f90d06220c47482e70ec610fc18a8403041d008601f801d0002066c0028023004205040258171106e00e400c404b80be0222010c023000200140108043906e0f4c01cc6cf213a1bd46a780ab0cea00e40dc8f7101590086011803f003a00040cd80430112178c3a5804b126601545548a6b142e15bc1388223015a296439988d71b5a004428186b5004102b60c084bf0a7e00d48ac805307420e4a025c0890bc6012c047873311ae236c46a88dd11922ba45df827704e2244450780a9941a282c21189ce811f060425f853f006a21848ac80530bc23ea46668b3680971d2c536893714fa2864035827110c21ccc2da8fa9047213fa021c023000a00fc00e80010336010c650808f009628ba047c535007245642c681eb07fe0604021874b04fa01ac0448627199a0e4c1848e4f00ca444411482c10efe0664301826109e63dac0de80b3030a0a54406880715d22b343f2865f12ba132c26984d1091e248c5078a2700b61c12035caa9126e29f450c8a5b13c612443994023807e0074000819b0e960224002806b0bc6008c0a08189039607cc0b182710aca16dc0b281710dea19d441b8d4f07ca23bc1d98d70811b0ba4679406b807e0004044800500460504265806b02e20f343d282d080d700040cd8089007e050402fc4cb0e96023c0f9405189960cd201fc01d0002066c3a580890eda00143a78bef00a2017c0db85fd013e15ec29b830f0ade01ac01f808c811f189c0f48732807f000400280ab007d017e000802500a20074000876d03362fbc3a58089000a023402f818903e615f40b8408d8cea20dc3028bfd112202e202fc0010e96066c028805f003a1db45f78089011a1e1c2be8a66811b1e1c54a405f8f0e2a5a028c01d00021db40cd8bef0e9e1d2c04480050a3e014402f867b036e17f404f857b0ad20c3c035867517aa01e6448873b01ee3eda035c1b70ec6238c41088eb116e15ec2f386770a4e189c092877b0392134c268867f0b0607f410f830280bf014401180050002147c0a7874b03e600740e5874f008a08743b6819b17de022408881bb02e21bd402f4051800200962ee90a910620af200ec00103361d2c04482a90e9e009402885e3003a06dc33b853b009e17f404f857b0a6e0044187856f10ea22543b188e911c604e402c886b0ff220e42da867b18ba189c2aa8d1719e637c41588417011e17fa00ec05100020d8c002801d0dea19d47db8b33226a0fdc5f8401d8002022401280510bc61d2c3a7819b003a05c40ad8044803b007402cc13905be060408740518f3e0002012c0010e961d3c0cd80890f3e016402881b70a4e14ec02785fd013e15ec2658627061e1f9447187630ad2009433d40518002066c3cf80590e9e014402282730112050426581710e9605940f94059800a00041b186f50cea20dc7db83cd1a9e44d40ea915a80a30004011802586c614d42c681eb1f95008e000819b003b1d3c39988d700224422000c22100020554502801d00d601e42f180ad143e09c4539851b044615bc4a180c305de00140128059156a1ccc6d688d70c5e008435a80228003030c17780ad003a01ac03c85e3004a195403380050c62016405b81b70cee14cc29b853b0bce023434085fd04e215bc2e2800104460914010881510ea23cc78a8cbd1c720364028862f07d633e41a6877480a315bc3fc8e75110623a41df85550ec6045c18a85f0804315bc5b9885d00460c543b14001836e09c429d85c50ade19dc2b3886100021fac40a887511e60084316862f00a21dd415a8b970dca0faa028c62f0c5a14ec2e281b706821dc41a7834d00a2120c22085470aa6059c4428805116e23b4351876303ea0962028c3eb070e12ea010c1b70ade)))) (q (q (ReplayFast.packedGroup 6 0x84003803d00020b9413a818100aa476c1ca824d1f5206641d084750e22192a021c8d7168e02442f180a9144d00f600080070e9600f40708219011e009403587330c4e235c46d88d511ba2d1c5748091013900f600082e50042001c3a58089007a00cc0218c6900120eec03587330c4e235c0288279107a132c1344043800e1d2c044873311ae1e1c53384c500f500f600082e50112026c3cf8139011616d43f3873303b6116446b88d51f3e310c5a38bbf0166178c75090ac804300845228b830086001c3a580210eca40340f3808901860214052803d0bc602d201ec5dd190600f2052cb8d014a288413c8ec3107900f62ee874b011212fc3008bed005a234c0bb803c81872dcc5a38b8d03ce022489785e3107a288413f8a4314760a6c7b788c11d420df43b140ad9fea1112021c733000e00843b2805b11ae2e3441980ad008602fe000805b0a6a17747ee851319062eda056c8db15d2235c003874b00421d9402d900d011202b451e84cb016b065c41e40ad800212fc0668835031608fc1138f652075016e00080cd188609541188fa080a3281c5138051144500860008021000e1d2c806808900b628bc5358275098a038479f8a1680b71ccc003874b0042016c80688d711b6235446e8b8d15d220cc04e40a991aa2efc5038a31144a3c8420940a5941a3074505409d80022efc00380e10e96022404780250bc601ac3f288cb013a09e414080a8813b281c19a8a22810b28b450a8f4914d1016e01080070e9640340f380890e66235c46a8b8d16e620cc0908787050e3dbc5828a6713ba0ef41e281a70ade13140a98fe708910086010801104e90086010873280830004172800a804300043c380070e96079c10c88d7171a20cc46a8acd11661d2c044812114562a5c4ee8b05024a06840ce80211ebe284c03d8d0f09a6134402d402198860002003c221013a055402281710222008404e8041000e019c0aa803701160522020c09d02aa01140b8811100420004003809d008a01040338171075a022c0308093029e23140a0828f014901060b8811102aa02140e5887f0081017602e8000813b02b43c08a3712862abc00389e9003a29cc262809d143e09e403380b515061ccc11e816509221b6c55a84e914c102d64f48a1f038e02fc50f827914e6131403f8165156902760568781003a29cc262856f155e001c4a182a900ce00dc0458a8314c241e4434873307de0ed446b88db11aa2ba45df818d19e640942e3809d01b502b63c08a3712862abc00389e9015a287c13c80b500ce030c5418dd50e66235c24888c914c2056455a40c393d2071c07880bf808e1ccc46a8acd055a02e606980b7800206041728529021502d60278066815b00043c08007155e0214033809301160eb40308a831baa298446280a58e66162c46a8f2f1655028670a800081232f2448f407d80020eb416c8b2b0902114424f81ad0a8e020c01d8dfe809f00042c4803101421fbc027914d03620f6448e84ed1f1a09b411b820100fa12dc00985d91d8101f6740821b0c25013e05080910fde01f400083d907a2191c027407d8002162432884f710fa01f425e844f1d490286000858902fe0cac067814b09ee3cec08f4091874a0002030c00105b201840bf858f049a04740d6408d80020b6471881cf0fde231432583cf0bd9022e00082d90d06124a042c00105b2331446283d90b22317a03fc6830122022a03ac0011f1a22fc462405d9d9239a2027c07d20d1002600082e50a4631a2003c2210002001c02781710262050430f80090396019c10c8033051e0cd40a740098002013c09881710c3e001c0a08155008a087416c801d03120a3c39988d711b623545a3883b116620f45748b41177e37741408f9700ce0eb402e80090a02160c42d85f500ea171408d87750dd21b7425d84470226156a03ac00102e2050430f8f97043a160c004885b051e01d4286803507c2094203ac25f03e60e9c0fd8c2c80bb0fc459f876f1c55013e000800700ce1e045578a83154e187c0278a1f043200cc6ea833514c1013e0008781154e2abc30f8a37000e2a0c03382d9003a3754539873311ae23545c68b4716e633c441e8ddd11820ef47c480350ac63154027805d0d720c443b1405d92860da407e404f8002158c15d850d0422079c3cc8762803b000410c8066800f013c00380450e66072c0b8815511aa2b3456c8110800f013c00e8781155e29cc51b8aa7143e187c13c873311ae331c3c08a37009e287c13c8aaf003a088403388d5159a001c56d89e8800f236c574884f154e2abc30f8a7311ae3b3413c883d171a250c1a28343000e29847c481cd12b6121403a4007954e187c46b8b8d11822dcc2e9894309f60174300856305761d8c1088313000e27a203cc0010ba6060417285290a1a185a02ec0010ba6079c29284bf012202d430d804b07161432027c03f0441012e355812f03cd00fe033803780020b64091402183961e8c56c401d8002019c10c8220802308640004003850a000600180b100023454001c0010fa6004400e82cd010a06040018ff1006e14d42c68047021a0b8c06589010026019425b826d1d02187402991de803b000400e80010fa600441668747004206dc299867b00ce02243a5874f06c604e42b485fd013e15ec187876301f623a489a889d0cea16cc26d402180ba) (q (ReplayFast.packedGroup 6 0xdac009805308ba032c189831101fa112443a8153014e226400740cb8c3e1d8c04088e911c622745e188391bba386c7b780a70f69014e00081811f1a0bcc0648187054e034c0ce8d171dfa18ea009c001000e0b340098219006a00b42b1818117da16d429f8055075a1aac00686b90d6e02a407e8ff308e221d46d98e2b01a60f943ca87110d52269c1634013806a06045f68ff106c2477c0098053219d02a60008219005a10c204bc007012e00ba052c00104d609b403d82bb019643fc595409780ce001c166808380020eb40c08ff100f618642c582bb1f1a09b408c407b8baa08b201fc007007e00be3c08f06805300040d68f33111e074483f401793ba0b4c50940078052022400b802f0282132c0038045012e015c088807b106e020c0ea801880f71d2c0f981310e66082c46a81cb177e01ea04bc057000219f40488032805f005c02b8017000e00a4302874b03e60224022879f0396006413c813101523d0a014c001002e011410e80070442055403380e302820294014809703e600bc0e5823504f2035c2e2821903121ccc46788d50c5e18b45a08acd177e2e5c3ba85111e4233e43e740d784f2053c0238675016a050410e809d05760a3c39988d711aa208c266885d159a2efc0658d55197a0c2406c85be805f001c0528017008a08840aa806701c600a404b82f5005d00a6000800302820874098873311ae23545a38acd0052072c13c8d5501ae08640c4828f052e20f462e84e30cb204cc71740298002050439988d5177e235c5a382d9008e00a4076cf1501a603ae00082190302062408180b3053100a6000873311ae2d1c10c8141031206d414b802881c7005c0338221008a001c01b81cb04ce055439988d5159a355406980dd808e02da00cc0010cea020c00c8e4b03621fbc366889681531314020818880f7000416c836317563edc7ce80d302b900be33a80b50f0a058c15d81b4802f001c03d8017015208843b286750dea353c07180dd005e2cca06dc00105ca14d463440bf800213dc279864709d902a60008007002e01ec04b8675017e392c041878100ce250c51b8a61156a29cc39988d711aa2d1c5b98823107602a42b784c509be025406d83b501ca1d8c184831100ba117c2598a1f0e5618bc33883250ab2110433f40a9800219d402380b5057602a43f7832b019502a633a864b20de02a206dc6ab0eb61ab2041c0010cea20dc0488082819f05ac447408d80020b640238675011a17dc5ea8544815319d432580b5025617640bc80a908ea0192041c1d90106224436c8bf4817f001c00b809d800226ec7c68675016a01940678c24812f19d405a8243134e025a00bc0db017e005c044807b03ce291c51089171472290c4e986210e662bc446b81a703422e345b9895311360edc072846f003e192404e40dd8dea077200bc001002e036c04480bf03ce01ec06e80e101d61ccc46b8b4716e600942f180ed0ade0a643b180b306123092076ca6d14d2275c1058a0c81d7036c04480bf03ce01ec5118a25145a1ccc2b788e481bb079c39987870242235c5338a9714aa18842ae40178002036c05f80eb0e6623545df821900021e1c0448269050e005c06e8b931a2d03ae3c3807b01b6022405f81e70f3e00441cd8121050e24ac4ee8a9714aa18843998af10342082c46b81a709a613445c68b7309ea226c22480e58aea3f9a06ec12113ba2a5c50985bd14ed036e11080bf00f600743c08f89163d032e00082e502320604135826d023a0e4400981690bb2040c59580c921b5030e7c4895e817f02fc3a58220817f02fc3a5803100f6030c39988d7168e031e3c0804d94e63e240268a8281871d2c00e40bf80821d2c018807b0f0229cc7c484c50e6615bc5e940238ade008a04ec2811e8501ee003809d00f60d7405240b596fa0002054c2bb0bb2085a052c07b044102763b280010066001c033867d0eca024600086f505b22eac7d28f9d02d63de460a403b800219f416c825b1822220422d83fb0076223a03dc001000e11840194051800203840194043800214d406682e50302011c086403d80020b9406682a3036633148148c7907b246b2010c09b1756000406682bf20cd001e0108057000200840b88007008a00f407081cb04f200043a581f301120864021403d804205c4003804502c600f40a780510222053c3a581f30c4e022403581cb04f2071c02180090282132c2db82aa80d700043a581f30c4e022404d8bab0f3e06f40698141059e0ea2028c163011204c439988d711aa2d1c5df82dd1e4e01040a040438afa062201ec00100662eac3cf813901a61f9c3d2815c804300f4003874b0086008403d806b148a001c044862700a21ccc46d88d515d22efc51e8a3909960fbc5948c1b119e0cd445582470b8e165203dc02100f6010c01e80070e9602fc5108a45000e022439988d5148e28ec31384c51d161f92010c001000e01ec021803d00421d2c0448365225e2884522873311ae2d1c04888d5177e236c57488dd0bc628ec52389d3147a28e446482810845005600082db0112005419e4043807a0084003874b0d0601ec13e8085013a291400380890bc61ccc02188c311ad027629f84bf011217748d28bed08ee050c1794085800214fc25f868305b60ccc1ea8b7d07c6381c0ba82b30c3901ee01e876480ab00040458032807b) (ReplayFast.packedGroup 6 0xbe1958000802f03240004015853e0002007c2a30001003618d800080130b94000400780121d3c00340098442001c3a78001001e0554003800d05ca0c8c18d82a10fe203041e786cd00aa322400480670302150c1c88f8700920d6c15e8148801f000400682e5000e0c8c18d82a10fe203041e780b321721b3403381810a8612f47c3839101a20d6c22582bd09021e042b18a8314e63c1c434400d8002001c007874f002a003402440158002001c3a7800f00ce150c017400f8002001c85c82e506361d3c00a81550262003c023873311ae2d1c00b818102323e1c1c8835b057a050402980a4802f053c16e8008802b0004003874f21720b9418d800f008e1ccc46b8b4700ce060408c8f8707220d6c15e80c70149003e00080070e9e00cc006c54300cd00263078007800200f4007874b000e002400a82cd001a434c00b8a3d0112015c51d856f098a28842678a470eca245c51c805f148a0fbc31380e31d4202540598f9f054241dc7238309033a034c06b85091d8a1ad40fc887503c61f7a01ec007001a00248698057010a422200bc33d00010036003800900ae434c0078089059a1d2c00680151476005c8978a3d007a28845238917148628e431087a1004500f60038009002a005c869800f225e28f40448a3b098a1d2c0068057059a0d74522900d099e291c51089171486008c47488e311da227443588a90ff220e46ee82810159008e2b784c501ca1d8c1848311007a0a0413f8023004e364c441403d800237443f2819d10ce3a0c153402386220a0413f82f708120c9200bc0090ec90056003800921a6016c3b240138002026c66288c50fde26ec1ec80f48013000400780070086002402480e10116000400a83f7175604e403587e7204605c47bc8d4e801300040118181000e002400b8063006601a400780890ade13143fb8043059a1d2c0128019099e0b4c4888a0f1432285c31383ef01c63a8426f80b3076a061c06980df1d8a0a04157827f038a14042d380128047001c03e80178002003c0708043002a0224004802300ea026c045808d02721b342da87e708b219441d9878704d209d45338a5507de23ba004c0010086003c0448007059a033403680db00123e7c01e87f7002e01a41cd82d313b2132c2db874b003202f44f1403d8002002403680cd1756026c03a803d20fe0f6405f84710762199c0ed80870821010e000800f0112001c021821d008a04c40248bab01c2008406980e902c606242f181410aca3c442db8875168e0b7426f814f077a118460b8012808700040038043001e0204070806300a201a4044856f098a1d2c00684cf05a6285450c83c31816254a040c00700fa00040078bab01d2026c1b180430112001c166874b027200342da87e7012e075483380b301e61e1c1c88a670612020204bc001001e02242f1809b0046001c1668459050e40c414f82750f0e133c090826908ba0c240658a668087000400780210066010c0078021000e01f63c3801680430084000400b80160002034c9d505a6282a031d0e713ad01760008181049a01945ae80c9030d013633a804d097a0fd2026c0010cea0c9a007c00f000e3c1c3c08048801f0884000800f00ce0eb40268675016a028403287ef09421c7459586f7019e2402026c01d001e001c1668067024601740aa8a831baa29cc23085f701061bdc026886710da2efc57080c300c60754627877d058d018e0008007059a17dc37b83ad00c6034c83f8db3080a11542da84a880c700042fb86f703020eb416381870192030420280690cd50176000801d001e001c166806702460eb423085f70302020c02386f70f0204c40c48141029e171403188751c563c541f280d30cd6313c33980eb030e21b406480c115c20174034c8ff08aa3a043324063800206242308297000e0b3409181410106178c2fb86f7010e011c1d68b4701d6138c62e80b30ac62cac7bc8c4f20cd0176006828d1839014e46b88d5168e2efc076400f801e088201fc6f311fe1c8a007c00f000e00fc024c1cb05a6044201fc001001e05c400382cd008a00fc0a7815500ce08640c08037010606247f88141051e099424c887510f207cc5c68b4715d2044402486c101422314031805d1c524534029820908fe1c44034405d80020ecc1e784e30166061c7cf907e80a700048a6807c8093053c0b8828903be0a2a01fc00102aa05c410e803301160aa408881310c3e019c10c818108da218401a80830312050414785b50ac60dac0098875114e2ca40538f1515de034c39b818702a202cc68d401380062d1c41d883d18aa3a14140827f027d003e003802f0002019c1d68097007e001c16682190302178c7f8800f002602843f788c500c611743c08aaf128628dc4f48a8314c229cc2b7804908f612848a686510412067402982630e2211fc55a862701c60174184829d030e034c06b90250d6a07e43fe822481c7219c5a382af0fc9035e31383ef01a641fc8128ec51ee60e6443a81c503820a0444f84ae80a7000410c8a7303020eb41b091df0e460a7436d86f3030e2ad40698c8118ea4092024c3ef0c3216d486b88ef10ea0ecc41d80490901004e2158781155e2a0c5538a6114e601346f78b47055d003e0008097007e019c10c85e30302001c1668bed00aa00d42da85630f022abc4a18a3713d22a0c5538a730c3e))) (q (ReplayFast.packedGroup 6 0x136c35b86b90bce14dc008856f098a1d4c2bd81271c7a39d443386230c4a20843388cd6801f001c04f874b00cd000e00380b1011a001c0058537002215bc26284db0066000c0078567002623a43b18309002a146c3a5877700a100560468007012a002c0018537002215bc00785670026220c3a680330552131426d822f024614ec2e285551c7a219c4368bbf15c23c546fd81510be634fa009c00710d6004c2fe889d0006136c00581d30a6d004e0468007001614dc008856f000200ec3a68e3c8007023400380330002002c29b80110ade1314355809f00061bb401d851b0e9a08bc09180850a761c7474085c518ba23bc43383e5177e20e462786731e2a154c069843d17421992008c0070162023400380150a760044009800b0036011c0528063001a00bc0228127097a162c59585d9009600fc3bb86408037002425f8861006a0f2403d40158022174c00481810a523f4430b84bd0576011413691de802700cc04180118112019a007c4610001002e00380b10002027400380b1000e136c00880490012003c00e874b00161ddc0138680801f004401080668003001c05880070002003c02c8029000e003c00080590bce004c01c853a80270004012800f800e003c31880010e96027c2fe8089002a004c00d874f000e023404a85e70a6e14ec26587890cf615a429386270af6049c3bd90b1215e39d43fc85071bee238c44983f308c6220c06c80e50ec617fc27e839c8037001c00a8001011214ec2658789001e149c3a585fd0c4e022c0348567037a0aaa009c0070002005400d800f0e9617f42938013004600a63a7812680470224003862700da0b22009c0330025006e3f390a8801f0234003852700021d2c04f8089001e006c01185370ade023c18040238022006e003800f09b6149c000874b0bfa189c00d85370d021d3c003808d012a1e2429d809f0bfa02242bd8027006600f401180d300ed006e0038001001e136c293874b0bfa189c340801b0e9e009e0468007011219ec2b4853b0996027c09387f91ba2220c0d381a1177200ac173401b80420002007c08d000e025426d852700021d2c2fe8627013e02243b6874f0f3e15ec0078537098a15bc3bd886711c603943b18311002a17ec3c5811b08be23ea00ac08d012a001c000874f0af6022400785370ade1d2c04f85270bfa189c3cf84c50ef6238c3b18311024e1fe444185e70cf602ec21386810efe1b6c5b2400f80021d3c0204001800e02c4003808d0a360054007809f0fd21e0c33d85270bfa189c340801b0a6e15bc26280010102179c5b28ca304f6229c5a38b7311661d8c350869f042a10fc22187991d41003e3a98001800e02c4003801b0af60054007851b0a4e000429d85c5004e17f416a8127011607c2013c007002a146c000853b0b8a003c340801b0a6e13142bd85270d82019c01380290ace07841f78bc30e6a23d40de81c70eea179c1a08d8a8053003c34183d500b6010a013c08d000e17142b784c50db61b9c37483590ace07841f7887510f223bc41d8ae9076a3a140c686428003001c0468095002a006c29b84c50af6146c29380010bfa027c3f486270f0619ec01b81270ef606bc3fc88e30b9622d407280728003001c0078681002a006c2bd851b0a4e019c01b807f0bce049c02381c7000e023429b856f098a06042948001004e16d430b8fd1097a0bca013c08d012a0d1c0048181016e034c0738f0f057a205440b826b107a0e5c18481908037001c058800f01b6019a00ac60f000e02c400380150a76146c2938681006217f43f48627003614dc261822f004e179c0938b64804f001c00a853b0a6e130c007852700c2022c042806b0ace162c1f08c9e8037001c28d800f009e08ba00ac0070162183c0038527001e1a0428d822f01e2011c2bd80930bce071c01885fd194622bc40e80b91e1d003e00380b1000e146c293807900ce003c00a853b0b8a1d4c2fe87e9000e1a040068009030202041c885e7068231946514015811a001c03c801d0a6e13142b7852709b6019c007801b0ea6027c00a401b801a028a00ac00702c1003e003808d012a019c03c852709b6187c28d857b003a14dc2b784c50d0201bc29d85c515ae159c00a800f024e1dec0d7873d11321b9c37488831c3623043818e84801f12fc8c7802d001d00560038095011a149c26d8537098a15bc30f851b0bfa027c16a87e90c9e0a0413f889911c6386c4ad80e5004d003e00783f70de5003e019800f0d8a01d2007c03303023fc4054847f041221ec4d3801b0052003c00a805720f901be003868100f2007429b84c50af6019c29384db0c3e146c01b85e7024e0d1c0e3883d1d5e20541668f0f01a601bc06e40798c1e001c00e853700ce149c26d861f0a3615ec04b85e7024e0d1c34081c700f214ec261883d16ca3abc45387e9059a197c04383ef01a901e60038527038e136c1a3853700f217f404f87e91946330445382cd171a074c0378566812f019c0198082812b001c33b408d800e06da000c1cf0001021e28680008007000c0624085875a0002040c543000101f636c800080eb10c4000406b918a0002034c09b0001018e08c800080bf107c000405b8522000202bc09900010156060800080a7392c000405195fa0002024d0b9000101167c68000808740a4000403d97560002019c2d90001) (q (ReplayFast.packedGroup 4 0x2d40048181009a1bdc480805d0d9a128425e8c890c320f3c0b58055030d0036001805f0001001604680070002000c33a8631001614dc33d857900ce022437a874b0e9e024426280051a9e17f409380190a761e241f28c57082a33cc37d88748007001c058808d000e002c29b80110ade0004009853b002a000c28d86f50e9602ac03e8521075e19f44cd4003811a001c00a8003002614ec00785e7001614dc008856f098a136c2e2800d0ace1d3471e88ef10ce21ac1f38bbf107223a46d985110aaa1d8c0698309025a00240c091df030e1a0413680b3002e10b4032845d003d0036046800700361ddc00a84bf000219f400880130a761714001800b0a6e15bc00480350a7e00b41e4819311a6049c057800d01a1006e00a80010dda01c4363867d16c6010a00ac08d000e000c009800b0a6e00442b784c500021e2403386f50e961d3c3bb857b024e1d5473a83e512fe1d02009c013004a023400384db001614dc008856f0002004c133874d1c7a21b4570800f0ace21ac47487630612074c2fe80030002099c023800923be060405b875304d60e4407383768027001c007801109b6002c29b867b0026159c56e886d15c2019c3a581d30bf9004e000860500cd003e0468007012a1d740058001013e1bb4355800f00e21d34001874b0a36) (ReplayFast.packedGroup 0 0x1c058800b0002000c33a800d00a6001400080030cea)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h64 h76 h84 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1031,Z4060,Z1031,Z1031⟩,Z1780,Z2462⟩,⟨⟨(R u71 Z310 71),Z3735,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u57 Z1235 57),Z4130,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1952,(R u120 Z2684 120)⟩,⟨⟨(R u76 Z566 76),Z3898,(R u76 Z566 76),(R u76 Z566 76)⟩,(R Z1452 u61 61),Z2185,Z2845⟩,⟨⟨(R u76 Z784 76),Z3973,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1619,Z2348,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3589,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1076 6),(R Z4077 u32 32),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1823 u44 44) u52 52),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z376 1),Z3782,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4148,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z2000 71),(R Z2722 u61 61)⟩,⟨⟨Z619,Z3918,Z619,Z619⟩,Z1511,Z2252,(R u120 Z2908 120)⟩,⟨⟨Z849,Z3991,Z849,Z849⟩,(R u1 Z1650 1),Z2369,Z3333⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨(R u7 Z1122 7),(R Z4094 u32 32),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1866,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u76 Z450 76),Z3823,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1365,Z2059,(R u120 Z2780 120)⟩,⟨⟨(R u70 Z673 70),Z3936,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1534,(R u76 Z2268 76),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z902,Z4009,Z902,Z902⟩,Z1705,Z2389,Z3385⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3689,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1158,Z4112,Z1158,Z1158⟩,(R u6 Z1915 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u76 Z503 76),Z3868,(R u76 Z503 76),(R u76 Z503 76)⟩,Z1408,(R (R Z2140 u44 44) u58 58),Z2819⟩,⟨⟨(R u71 Z721 71),Z3955,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1566,(R Z2324 u105 105),Z3178⟩,⟨⟨Z954,(R Z4042 u84 84),Z954,Z954⟩,Z1744,Z2416,Z3479⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3564,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1051 u69 69),(R Z4064 u32 32),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1789,Z2468⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3741,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1272,Z4134,Z1272,Z1272⟩,(R u7 Z1973 7),(R Z2697 u84 84)⟩,⟨⟨(R u76 Z577 76),Z3902,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1481,(R (R Z2194 u44 44) u59 59),(R u120 Z2886 120)⟩,⟨⟨(R u1 Z802 1),Z3977,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1627,Z2356,(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3595,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1091 70),Z4081,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1828,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z385 1),Z3787,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1322,Z4153,Z1322,Z1322⟩,Z2005,(R Z2749 u113 113)⟩,⟨⟨Z633,Z3922,Z633,Z633⟩,Z1518,(R u76 Z2256 76),(R u57 Z2926 57)⟩,⟨⟨Z860,Z3995,Z860,Z860⟩,Z1661,Z2376,Z3341⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3651,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1130 7),(R Z4099 u32 32),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1876 u5 5),Z2586⟩,⟨⟨(R u76 Z459 76),Z3835,(R u76 Z459 76),(R u76 Z459 76)⟩,(R Z1373 u123 123),(R u57 Z2074 57),Z2784⟩,⟨⟨(R u70 Z679 70),Z3940,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1549,Z2281,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z909,Z4013,Z909,Z909⟩,Z1716,Z2396,Z3412⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3708,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u120 Z1193 120),Z4116,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1924 6),Z2639⟩,⟨⟨(R u76 Z510 76),Z3876,(R u76 Z510 76),(R u76 Z510 76)⟩,(R u76 Z1417 76),Z2154,Z2824⟩,⟨⟨(R u71 Z729 71),Z3959,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1573,Z2332,(R u125 Z3194 125)⟩,⟨⟨Z972,(R Z4047 u84 84),Z972,Z972⟩,Z1749,Z2421,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1057,Z4068,Z1057,Z1057⟩,Z1797,Z2476⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3757,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1286,Z4139,Z1286,Z1286⟩,(R u7 Z1978 7),Z2704⟩,⟨⟨Z590,Z3909,Z590,Z590⟩,Z1490,Z2214,(R u120 Z2892 120)⟩,⟨⟨(R u1 Z811 1),Z3983,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1636 u128 128),Z2360,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3606,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1100 70),Z4085,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1841,Z2541⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3801,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1339,Z4159,Z1339,Z1339⟩,(R Z2035 u56 56),Z2760⟩,⟨⟨(R u6 Z650 6),Z3926,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1523,Z2260,Z3052⟩,⟨⟨Z880,Z3999,Z880,Z880⟩,(R (R Z1687 u105 105) u113 113),Z2380,Z3372⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3658,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1144 71),Z4103,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1884,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z472,Z3841,Z472,Z472⟩,Z1379,(R u57 Z2081 57),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z697 7),Z3947,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1555 u32 32),Z2294,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z935,(R Z4034 u84 84),Z935,Z935⟩,Z1727,Z2404,Z3424⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3715,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u57 Z1220 57),Z4121,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1940 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z526,Z3881,Z526,Z526⟩,Z1430,(R (R Z2164 u105 105) u122 122),(R u120 Z2835 120)⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3963,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,Z1582,Z2336,(R u64 Z3220 64)⟩,⟨⟨(R Z976 u52 52),Z4051,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1760,Z2430,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3577,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1069 6),Z4072,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1803,(R Z2485 u128 128)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3775,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1294 u58 58),Z4144,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1993 71),Z2712⟩,⟨⟨(R Z602 u5 5),(R Z3914 u32 32),(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1505 u32 32),(R Z2221 u123 123),(R u120 Z2901 120)⟩,⟨⟨(R u65 Z830 65),Z3987,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1640,Z2365,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3620,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1110,(R Z4090 u32 32),Z1110,Z1110⟩,Z1848,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z440,Z3808,Z440,Z440⟩,⟨(R Z1347 u59 59),Z4166,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2048,Z2771⟩,⟨⟨(R u70 Z664 70),Z3930,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1529,(R u76 Z2264 76),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z895 u84 84),Z4003,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1698,Z2384,Z3378⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3668,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1152 71),Z4107,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1901 u69 69),Z2610⟩,⟨⟨Z493,Z3861,Z493,Z493⟩,Z1402,Z2124,Z2804⟩,⟨⟨(R u7 Z706 7),Z3951,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1562,(R Z2301 u61 61),Z3158⟩,⟨⟨(R Z945 u84 84),(R Z4038 u84 84),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1736,Z2412,Z3446⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3721,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u57 Z1229 57),Z4125,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1947 70),Z2676⟩,⟨⟨(R u76 Z560 76),Z3887,(R u76 Z560 76),(R u76 Z560 76)⟩,Z1439,(R Z2169 u122 122),(R u120 Z2839 120)⟩,⟨⟨Z775,Z3967,Z775,Z775⟩,Z1614,Z2341,(R u125 Z3252 125)⟩,⟨⟨Z1013,Z4055,Z1013,Z1013⟩,Z1774,Z2434,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1034,Z4061,Z1034,Z1034⟩,Z1783,Z2463⟩,⟨⟨(R u71 Z311 71),Z3737,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1237,Z4131,Z1237,Z1237⟩,Z1958,(R u120 Z2685 120)⟩,⟨⟨(R u76 Z574 76),Z3899,(R u76 Z574 76),(R u76 Z574 76)⟩,(R Z1453 u61 61),Z2188,Z2849⟩,⟨⟨Z789,Z3974,Z789,Z789⟩,Z1621,Z2351,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3591,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1077 6),Z4078,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1824 u44 44) u52 52),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z377 1),Z3783,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4150,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z2002 71),(R Z2724 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3919,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1512,(R u76 Z2253 76),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z854,Z3992,Z854,Z854⟩,(R u1 Z1656 1),Z2371,Z3335⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3641,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1124 7),(R Z4095 u32 32),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1869,Z2579⟩,⟨⟨(R u76 Z451 76),Z3824,(R u76 Z451 76),(R u76 Z451 76)⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2067 57),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z674 70),Z3937,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1545,(R u76 Z2269 76),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z903,Z4010,Z903,Z903⟩,Z1707,Z2393,Z3386⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3690,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1163,Z4113,Z1163,Z1163⟩,(R u6 Z1918 6),(R Z2620 u59 59)⟩,⟨⟨(R u76 Z504 76),Z3873,(R u76 Z504 76),(R u76 Z504 76)⟩,(R u76 Z1411 76),(R (R Z2141 u44 44) u58 58),Z2820⟩,⟨⟨(R u71 Z723 71),Z3956,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1567,Z2329,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z956,(R Z4043 u84 84),Z956,Z956⟩,Z1745,Z2418,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1053 u69 69),Z4065,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1794,Z2470⟩,⟨⟨Z315,Z3746,Z315,Z315⟩,⟨Z1275,Z4135,Z1275,Z1275⟩,(R u7 Z1974 7),Z2700⟩,⟨⟨(R u76 Z578 76),(R Z3906 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,Z1486,(R (R Z2195 u44 44) u59 59),(R u120 Z2888 120)⟩,⟨⟨(R u1 Z804 1),Z3978,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1630,Z2357,(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3596,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1095 70),Z4082,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1836,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z396 65),Z3789,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1325,Z4155,Z1325,Z1325⟩,Z2011,Z2753⟩,⟨⟨(R u6 Z638 6),Z3923,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1519,Z2257,(R u57 Z2927 57)⟩,⟨⟨Z863,Z3996,Z863,Z863⟩,(R u65 Z1670 65),Z2377,Z3351⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3652,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1132,(R Z4100 u32 32),Z1132,Z1132⟩,Z1879,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u76 Z460 76),Z3837,(R u76 Z460 76),(R u76 Z460 76)⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2076 57),(R u120 Z2790 120)⟩,⟨⟨Z682,Z3942,Z682,Z682⟩,Z1550,Z2283,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z913,Z4014,Z913,Z913⟩,Z1721,Z2398,Z3415⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3710,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u120 Z1198 120),Z4117,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u6 Z1925 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,(R u76 Z1420 76),Z2156,(R Z2830 u56 56)⟩,⟨⟨(R u71 Z730 71),Z3960,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1578,Z2333,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z973 u52 52),Z4048,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1751,Z2425,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1063 6),Z4069,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1798,(R Z2482 u128 128)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3758,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1291 u58 58),Z4140,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1979,Z2706⟩,⟨⟨Z596,Z3910,Z596,Z596⟩,Z1491,(R (R Z2217 u105 105) u123 123),(R u120 Z2895 120)⟩,⟨⟨Z814,Z3984,Z814,Z814⟩,(R Z1637 u128 128),Z2361,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3610,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1102 70),Z4087,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1842,Z2547⟩,⟨⟨Z421,Z3803,Z421,Z421⟩,⟨(R Z1344 u59 59),Z4160,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u120 Z2040 120),Z2761⟩,⟨⟨(R u6 Z651 6),Z3927,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1525,Z2261,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z889,Z4000,Z889,Z889⟩,Z1693,Z2381,Z3373⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3660,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1146 71),Z4104,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1886,(R Z2593 u122 122)⟩,⟨⟨Z474,Z3854,Z474,Z474⟩,Z1384,(R u57 Z2083 57),(R u120 Z2794 120)⟩,⟨⟨(R u7 Z701 7),Z3948,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1558 u32 32),(R Z2297 u61 61),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z937,(R (R Z4035 u32 32) u84 84),Z937,Z937⟩,Z1730,Z2409,Z3427⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3716,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u57 Z1223 57),Z4122,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1941 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u76 Z554 76),Z3882,(R u76 Z554 76),(R u76 Z554 76)⟩,Z1431,(R (R Z2166 u105 105) u122 122),(R u120 Z2836 120)⟩,⟨⟨Z769,Z3964,Z769,Z769⟩,Z1583,Z2337,(R u64 Z3221 64)⟩,⟨⟨(R Z977 u52 52),Z4052,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1763,Z2431,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3578,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1071 6),Z4074,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1820 u44 44) u52 52),(R Z2486 u128 128)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3776,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1295 u58 58),Z4145,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1994 71),Z2713⟩,⟨⟨Z607,Z3915,Z607,Z607⟩,Z1508,(R (R Z2222 u105 105) u123 123),(R u120 Z2904 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3988,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1644 1),Z2366,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3627,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1116 7),(R Z4091 u32 32),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1851,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z442 u12 12),Z3810,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R Z1348 u59 59),Z4167,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u120 Z2049 120),(R Z2776 u56 56)⟩,⟨⟨(R u70 Z667 70),Z3933,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1530,(R u76 Z2265 76),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z897 u84 84),Z4004,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1699,Z2385,Z3380⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3670,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1153 71),Z4108,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1903 u69 69),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z495 u12 12),Z3862,(R Z495 u12 12),(R Z495 u12 12)⟩,(R u76 Z1404 76),Z2126,Z2806⟩,⟨⟨(R u71 Z714 71),Z3952,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1563,(R Z2302 u61 61),(R u64 Z3172 64)⟩,⟨⟨(R Z947 u84 84),(R Z4039 u84 84),(R Z947 u84 84),(R Z947 u84 84)⟩,Z1741,Z2413,Z3469⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3722,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u57 Z1231 57),Z4126,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1949 70),(R u120 Z2678 120)⟩,⟨⟨(R u76 Z563 76),Z3888,(R u76 Z563 76),(R u76 Z563 76)⟩,Z1442,Z2170,(R u120 Z2840 120)⟩,⟨⟨(R u76 Z777 76),Z3968,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1615,Z2342,(R u125 Z3253 125)⟩,⟨⟨Z1019,Z4056,Z1019,Z1019⟩,Z1775,Z2435,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3560,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1041,Z4062,Z1041,Z1041⟩,Z1784,Z2465⟩,⟨⟨(R u71 Z312 71),Z3738,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1269,Z4132,Z1269,Z1269⟩,(R u7 Z1968 7),Z2687⟩,⟨⟨(R u76 Z575 76),Z3900,(R u76 Z575 76),(R u76 Z575 76)⟩,(R Z1454 u61 61),(R (R Z2191 u44 44) u59 59),Z2850⟩,⟨⟨Z792,Z3975,Z792,Z792⟩,Z1624,Z2353,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3593,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1079,Z4079,Z1079,Z1079⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z379 1),Z3784,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4151,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z2003 71),(R Z2725 u61 61)⟩,⟨⟨(R Z628 u69 69),Z3920,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1513,Z2254,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z856,Z3993,Z856,Z856⟩,(R u1 Z1658 1),Z2372,Z3337⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3642,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1127 7),(R Z4096 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1874 u5 5),Z2580⟩,⟨⟨Z453,Z3830,Z453,Z453⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2070 57),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z676 70),Z3938,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1546,Z2270,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z905,Z4011,Z905,Z905⟩,Z1710,Z2394,Z3388⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3696,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4114,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u6 Z1920 6),Z2627⟩,⟨⟨(R u76 Z506 76),Z3874,(R u76 Z506 76),(R u76 Z506 76)⟩,(R u76 Z1413 76),(R Z2142 u58 58),Z2821⟩,⟨⟨(R u71 Z726 71),Z3957,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1569,Z2330,(R u125 Z3192 125)⟩,⟨⟨Z959,(R Z4045 u84 84),Z959,Z959⟩,Z1746,Z2419,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1054 u69 69),Z4066,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1795,Z2472⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3749,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1277,Z4137,Z1277,Z1277⟩,(R u7 Z1976 7),Z2701⟩,⟨⟨(R u76 Z579 76),Z3907,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1487,(R Z2196 u59 59),(R u120 Z2889 120)⟩,⟨⟨(R u1 Z806 1),(R Z3981 u84 84),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1634,Z2358,(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3598,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1097 70),Z4083,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1837,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z399 65),Z3791,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1334,Z4156,Z1334,Z1334⟩,Z2016,Z2758⟩,⟨⟨(R u6 Z641 6),Z3924,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1520,(R u76 Z2258 76),(R u57 Z2928 57)⟩,⟨⟨Z876,Z3997,Z876,Z876⟩,(R u65 Z1673 65),Z2378,Z3352⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3653,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1139 71),(R Z4101 u32 32),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1880,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u76 Z463 76),Z3839,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1375,(R u57 Z2078 57),(R u120 Z2791 120)⟩,⟨⟨Z686,(R Z3945 u84 84),Z686,Z686⟩,Z1552,Z2287,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z916,(R Z4032 u84 84),Z916,Z916⟩,Z1722,Z2399,Z3417⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3712,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u120 Z1204 120),Z4118,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1926,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z516,Z3878,Z516,Z516⟩,(R Z1423 u84 84),Z2158,(R u120 Z2833 120)⟩,⟨⟨(R u71 Z732 71),Z3961,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1579,Z2334,Z3211⟩,⟨⟨(R Z974 u52 52),Z4049,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1752,Z2427,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1065 6),Z4070,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1799,Z2483⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3759,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1292 u58 58),Z4141,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1988 71),Z2707⟩,⟨⟨Z599,Z3912,Z599,Z599⟩,Z1499,(R (R Z2219 u105 105) u123 123),(R u120 Z2897 120)⟩,⟨⟨(R u65 Z821 65),Z3985,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1638 u128 128),Z2362,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3611,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1103 70),Z4088,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1846,Z2548⟩,⟨⟨Z427,Z3805,Z427,Z427⟩,⟨(R Z1345 u59 59),Z4161,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u120 Z2043 120),Z2762⟩,⟨⟨(R u6 Z653 6),Z3928,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1526,(R u76 Z2262 76),Z3098⟩,⟨⟨(R Z892 u84 84),Z4001,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1695,Z2382,Z3375⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3661,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1148 71),Z4105,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1890,Z2594⟩,⟨⟨Z486,Z3858,Z486,Z486⟩,Z1390,Z2117,Z2796⟩,⟨⟨(R u7 Z703 7),Z3949,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1559 u32 32),(R Z2299 u61 61),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z939,(R Z4036 u84 84),Z939,Z939⟩,Z1731,Z2410,Z3441⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3718,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u57 Z1225 57),Z4123,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1944 70),(R u120 Z2674 120)⟩,⟨⟨(R u76 Z556 76),Z3883,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1433,(R (R Z2167 u105 105) u122 122),(R u120 Z2837 120)⟩,⟨⟨(R u76 Z771 76),Z3965,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1584,Z2339,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z1004,Z4053,Z1004,Z1004⟩,Z1768,Z2432,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3579,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u6 Z1073 6),Z4075,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1821 u44 44),(R Z2487 u128 128)⟩,⟨⟨(R u1 Z370 1),Z3778,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1312,Z4146,Z1312,Z1312⟩,(R u71 Z1997 71),Z2719⟩,⟨⟨Z610,Z3916,Z610,Z610⟩,Z1509,Z2250,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z845,(R Z3989 u32 32),Z845,Z845⟩,(R u1 Z1647 1),Z2367,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3629,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1118 7),(R Z4092 u32 32),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z443 u12 12),Z3813,(R Z443 u12 12),(R Z443 u12 12)⟩,Z1354,(R u120 Z2051 120),(R Z2777 u56 56)⟩,⟨⟨(R u70 Z668 70),Z3934,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1531,Z2266,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z898,Z4005,Z898,Z898⟩,Z1701,Z2386,Z3382⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3677,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1155 71),Z4110,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1905,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z496 u12 12),Z3863,(R Z496 u12 12),(R Z496 u12 12)⟩,Z1405,Z2135,Z2817⟩,⟨⟨(R u71 Z717 71),(R Z3953 u32 32),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1564,(R u125 Z2305 125),(R u64 Z3173 64)⟩,⟨⟨(R Z949 u84 84),(R Z4040 u84 84),(R Z949 u84 84),(R Z949 u84 84)⟩,Z1742,Z2414,Z3472⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3724,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u57 Z1232 57),Z4127,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1950 70),(R u120 Z2679 120)⟩,⟨⟨(R u76 Z564 76),Z3890,(R u76 Z564 76),(R u76 Z564 76)⟩,(R Z1450 u61 61),Z2181,(R u120 Z2841 120)⟩,⟨⟨(R u76 Z778 76),Z3969,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1616,Z2345,Z3257⟩,⟨⟨Z1022,Z4057,Z1022,Z1022⟩,Z1777,(R u64 Z2443 64),Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3563,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1043,Z4063,Z1043,Z1043⟩,Z1786,Z2466⟩,⟨⟨(R u71 Z313 71),Z3739,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1271,Z4133,Z1271,Z1271⟩,(R u7 Z1971 7),(R u120 Z2690 120)⟩,⟨⟨(R u76 Z576 76),Z3901,(R u76 Z576 76),(R u76 Z576 76)⟩,(R Z1475 u89 89),(R (R Z2193 u44 44) u59 59),Z2858⟩,⟨⟨(R u1 Z798 1),Z3976,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1625,Z2355,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3594,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1089 70),Z4080,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1826,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z382 1),Z3786,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1321 u122 122),Z4152,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2004 71),(R Z2726 u61 61)⟩,⟨⟨(R Z631 u69 69),Z3921,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1514,Z2255,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z858,Z3994,Z858,Z858⟩,(R u1 Z1659 1),Z2374,Z3339⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3645,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1129 7),(R Z4097 u32 32),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1875 u5 5),Z2583⟩,⟨⟨Z457,Z3833,Z457,Z457⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2072 57),(R u120 Z2783 120)⟩,⟨⟨(R u70 Z677 70),Z3939,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1547,Z2276,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z907,Z4012,Z907,Z907⟩,Z1715,Z2395,Z3390⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3707,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1191,Z4115,Z1191,Z1191⟩,(R u6 Z1923 6),Z2630⟩,⟨⟨(R u76 Z507 76),Z3875,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1414,(R (R Z2143 u44 44) u58 58),Z2823⟩,⟨⟨(R u71 Z727 71),Z3958,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1570,Z2331,(R u125 Z3193 125)⟩,⟨⟨Z965,(R Z4046 u84 84),Z965,Z965⟩,Z1748,Z2420,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1056 u69 69),Z4067,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1796,Z2474⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3756,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1283,Z4138,Z1283,Z1283⟩,(R u7 Z1977 7),Z2703⟩,⟨⟨Z580,Z3908,Z580,Z580⟩,Z1488,Z2201,(R u120 Z2891 120)⟩,⟨⟨(R u1 Z809 1),(R Z3982 u84 84),(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1635 u128 128),Z2359,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3602,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1099 70),Z4084,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1839,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z405 65),Z3792,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1336,Z4157,Z1336,Z1336⟩,(R Z2034 u56 56),Z2759⟩,⟨⟨(R u6 Z642 6),Z3925,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1522,(R u76 Z2259 76),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z878,Z3998,Z878,Z878⟩,(R u65 Z1679 65),Z2379,Z3353⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3656,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u71 Z1142 71),Z4102,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1883,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z466,Z3840,Z466,Z466⟩,Z1377,(R u57 Z2080 57),(R u120 Z2792 120)⟩,⟨⟨(R u7 Z691 7),(R Z3946 u84 84),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1553,Z2289,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z919,(R Z4033 u84 84),Z919,Z919⟩,Z1725,Z2401,Z3422⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3713,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1210 u84 84),Z4120,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u70 Z1938 70),(R Z2643 u113 113)⟩,⟨⟨Z519,Z3880,Z519,Z519⟩,Z1428,Z2161,(R u120 Z2834 120)⟩,⟨⟨Z735,Z3962,Z735,Z735⟩,Z1581,Z2335,(R u64 Z3219 64)⟩,⟨⟨(R Z975 u52 52),(R Z4050 u32 32),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1754,Z2429,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1067 6),Z4071,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1800,(R Z2484 u128 128)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3763,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1293 u58 58),Z4142,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1991 71),Z2710⟩,⟨⟨(R Z601 u5 5),(R Z3913 u32 32),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1500,(R (R Z2220 u105 105) u123 123),(R u120 Z2898 120)⟩,⟨⟨(R u65 Z824 65),Z3986,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1639 u128 128),Z2363,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z4089,Z1105,Z1105⟩,Z1847,Z2560⟩,⟨⟨Z431,Z3806,Z431,Z431⟩,⟨(R Z1346 u59 59),Z4165,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u120 Z2045 120),Z2770⟩,⟨⟨(R u70 Z661 70),Z3929,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1528,Z2263,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z894 u84 84),Z4002,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1696,Z2383,Z3376⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3665,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1150 71),Z4106,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1900 u69 69),Z2607⟩,⟨⟨Z490,Z3859,Z490,Z490⟩,(R (R Z1400 u12 12) u32 32),Z2122,Z2797⟩,⟨⟨(R u7 Z704 7),Z3950,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1561,(R Z2300 u61 61),(R u125 Z3155 125)⟩,⟨⟨Z942,(R Z4037 u84 84),Z942,Z942⟩,Z1733,Z2411,Z3445⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3719,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u57 Z1226 57),Z4124,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1946 70),Z2675⟩,⟨⟨(R u76 Z557 76),Z3884,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1434,(R (R Z2168 u105 105) u122 122),(R u120 Z2838 120)⟩,⟨⟨(R u76 Z772 76),Z3966,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1586,Z2340,(R u125 Z3251 125)⟩,⟨⟨Z1008,Z4054,Z1008,Z1008⟩,Z1769,Z2433,Z3524⟩⟩⟩,⟨⟨⟨⟨Z35,Z3582,Z35,Z35⟩,⟨(R u6 Z1074 6),Z4076,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1822 u52 52),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z373 1),Z3780,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4147,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1999 71),(R Z2721 u61 61)⟩,⟨⟨Z613,Z3917,Z613,Z613⟩,Z1510,Z2251,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z847,(R Z3990 u32 32),Z847,Z847⟩,(R u1 Z1649 1),Z2368,Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3632,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1120 7),(R Z4093 u32 32),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1860,(R Z2566 u58 58)⟩,⟨⟨(R u76 Z448 76),Z3817,(R u76 Z448 76),(R u76 Z448 76)⟩,Z1356,(R u120 Z2054 120),(R Z2779 u56 56)⟩,⟨⟨(R u70 Z670 70),Z3935,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1532,(R u76 Z2267 76),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z900,Z4006,Z900,Z900⟩,Z1704,Z2388,Z3384⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3686,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1156 71),Z4111,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1912 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u76 Z501 76),Z3866,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u76 Z1407 76),(R (R Z2138 u44 44) u58 58),Z2818⟩,⟨⟨(R u71 Z720 71),(R Z3954 u32 32),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1565,(R u125 Z2318 125),(R u64 Z3174 64)⟩,⟨⟨Z953,(R Z4041 u84 84),Z953,Z953⟩,Z1743,Z2415,Z3477⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3733,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u57 Z1234 57),Z4129,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1951 70),Z2681⟩,⟨⟨(R u76 Z565 76),Z3897,(R u76 Z565 76),(R u76 Z565 76)⟩,(R Z1451 u61 61),Z2183,Z2844⟩,⟨⟨Z781,Z3970,Z781,Z781⟩,Z1618,Z2346,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z1027 u5 5),Z4058,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1778,(R Z2457 u44 44),Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
