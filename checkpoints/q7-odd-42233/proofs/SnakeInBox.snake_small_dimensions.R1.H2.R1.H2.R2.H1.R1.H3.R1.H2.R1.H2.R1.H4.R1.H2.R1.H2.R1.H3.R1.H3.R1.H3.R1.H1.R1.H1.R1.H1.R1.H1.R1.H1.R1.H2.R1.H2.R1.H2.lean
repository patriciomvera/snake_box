import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2300350 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15704342545) (lf 286739) (lf 286739)) (lf 15906218149) (lf 52232641470487) (lf 25502392380)) (node (node (lf 1187977) (lf 138553498501216) (lf 1187977) (lf 1187977)) (lf 68723570860061) (lf 1826911) (lf 3260687)) (node (lf 50031738724379) (lf 1630279) (lf 1933476) (lf 3342667)) (node (lf 6644080675) (lf 6376005711) (lf 13503521126143666798638) (lf 3408255))) (node (node (node (lf 1220741) (lf 128653061865496) (lf 1220741) (lf 1220741)) (lf 12819226791) (lf 119311441764505) (lf 17249067231)) (node (lf 46730922074131) (lf 8523341871) (lf 69825364418591) (lf 3244315)) (node (lf 4093878299) (lf 57729259987013) (lf 61030211084363) (lf 3490139)) (node (lf 1324083581831888902) (lf 16040845519) (lf 62129856946257) (lf 14630821978))) (node (node (node (lf 237585) (lf 117661166649416) (lf 237585) (lf 237585)) (lf 3825508373) (lf 136903761928345) (lf 17249050865)) (node (lf 2080579607) (lf 855787295642878112) (lf 140202699579551) (lf 3457325)) (node (lf 6375612447) (lf 936859236700815496) (lf 1071986469458493610) (lf 3285391)) (node (lf 101166882275464) (lf 123709085556937) (lf 1085498367919390896) (lf 13422362631))) (node (node (node (lf 647199) (lf 119861129461846) (lf 647199) (lf 647199)) (lf 1515673) (lf 123709890977997) (lf 3350935)) (node (lf 18143619768329) (lf 13624729795) (lf 141302345490593) (lf 3440955)) (node (lf 8191210140627843104918) (lf 7315497035) (lf 16980517101) (lf 3424633)) (node (lf 1053944579064422562) (lf 1744981) (lf 16711876792) (lf 17046683655)))) (node (node (node (node (lf 1204359) (lf 16643981329) (lf 1204359) (lf 1204359)) (lf 3288719403) (lf 1540278906820018198) (lf 141304224653533)) (node (node (lf 1204243) (lf 138554169589866) (lf 1204243) (lf 1204243)) (lf 12685107373) (lf 53332690034719) (lf 3490067)) (node (lf 10404368998033204142098) (lf 12027628456416746422278) (lf 16040648871) (lf 3391829)) (node (lf 10699552938607316860963) (lf 6375989319) (lf 16175194319) (lf 3539327))) (node (node (node (lf 188423) (lf 139648178307096) (lf 188423) (lf 188423)) (lf 1450033) (lf 136903762043081) (lf 1153061708313116862)) (node (lf 5704458261) (lf 17114325179) (lf 123710025195727) (lf 3277089)) (node (lf 12684861595) (lf 57729259970569) (lf 59930564976683) (lf 3375457)) (node (lf 11745419427) (lf 62128917192783) (lf 111225344864161882050265136) (lf 16107044869))) (node (node (node (lf 1286289) (lf 131954818023496) (lf 1286289) (lf 1286289)) (lf 169328817504276) (lf 9150593986187708924056) (lf 17249018081)) (node (lf 5838725143) (lf 1153025970560958624) (lf 9371950412022486253726) (lf 3375413)) (node (lf 4228112407) (lf 1663051) (lf 62129722712109) (lf 3408241)) (node (lf 32438747504683) (lf 8265082710607389065360) (lf 811091) (lf 14362402902))) (node (node (node (lf 1433745) (lf 136353804124246) (lf 1433745) (lf 1433745)) (lf 1531963) (lf 121510733455517) (lf 3547567)) (node (lf 10330428900450345598996) (lf 46734143692867) (lf 123709622460577) (lf 3350935)) (node (lf 10625473221738958618640) (lf 12249124497688531386436) (lf 139104396091565) (lf 3539321)) (node (lf 7315234859) (lf 1531270608053633044) (lf 2072795) (lf 12482723857)))) (node (node (node (node (lf 1597587) (lf 17046683665) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 122060287959238) (lf 2089087)) (node (node (lf 5570256915) (lf 139654083887216) (lf 5570256915) (lf 5570256915)) (lf 16980091037) (lf 69825498701903) (lf 3227927)) (node (lf 120409073885339) (lf 13893181639) (lf 1622182) (lf 3359063)) (node (lf 93469629776035) (lf 14027448519) (lf 16040943823) (lf 10200743941))) (node (node (node (lf 1237127) (lf 119859250413626) (lf 1237127) (lf 1237127)) (lf 11879702701) (lf 136904298930389) (lf 141304358969569)) (node (lf 117108257235091) (lf 12819308721) (lf 140202833862871) (lf 3227941)) (node (lf 14832378013) (lf 12101532530700077023240) (lf 13355938164705535475786) (lf 3490145)) (node (lf 12416589991) (lf 62128917192777) (lf 141303419363565) (lf 16912449541))) (node (node (node (lf 1679517) (lf 117661971955796) (lf 1679517) (lf 1679517)) (lf 170428463513622) (lf 1558297154224275530) (lf 3187075)) (node (lf 118208171548823) (lf 5570601027) (lf 1585320401457250336) (lf 3522869)) (node (lf 12819112095) (lf 12175256455500821782594) (lf 68727060930605) (lf 3359091)) (node (lf 10994520702001000833058) (lf 6107603027) (lf 206716307046456) (lf 15033491552))) (node (node (node (lf 1695903) (lf 128657491050586) (lf 1695903) (lf 1695903)) (lf 1414163272302936090) (lf 139103322218701) (lf 3178765)) (node (lf 84122774184073) (lf 11953868503918561476612) (lf 9445746397716005191840) (lf 3227973)) (node (lf 123705863954585) (lf 14027432133) (lf 1957999) (lf 3391869)) (node (lf 7315234853) (lf 119311307415701) (lf 2089147) (lf 14227767313)))) (node (node (node (node (lf 172037) (lf 116558433779736) (lf 172037) (lf 172037)) (lf 12819243183) (lf 122060220711062) (lf 210015244501054)) (node (lf 10403111059) (lf 4228341791) (lf 52232909938719) (lf 3490073)) (node (lf 981886983952629915) (lf 14430101703) (lf 197919610052680) (lf 3539287)) (node (lf 1351843) (lf 14966972619) (lf 17114718383) (lf 14228168788))) (node (node (node (lf 9739988966106397196292) (lf 136351925076026) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16174686381) (lf 136903762026649) (lf 17249067233)) (node (lf 954848892909928580) (lf 17248526521) (lf 122610245099727) (lf 3227943)) (node (lf 8117414157133615939732) (lf 110514274869385) (lf 13355938164155175485482) (lf 3359083)) (node (lf 828759099600830600) (lf 123709085573325) (lf 132507191877809) (lf 1187847))) (node (node (node (lf 385041) (lf 131955623329876) (lf 385041) (lf 385041)) (lf 466969) (lf 12765570287405265141786) (lf 3252619)) (node (lf 963857191877664902) (lf 6644392003) (lf 141302345490653) (lf 3506487)) (node (lf 14966579355) (lf 1053962173398221003) (lf 132507057873101) (lf 3539315)) (node (lf 102816082649251) (lf 5839151171) (lf 141303956054201) (lf 16643981319))) (node (node (node (lf 139273) (lf 139652607492186) (lf 139273) (lf 139273)) (lf 4094124077) (lf 8265136760400524181660) (lf 3326221)) (node (lf 7969822190145161576596) (lf 13758963909) (lf 7181459523) (lf 3408201)) (node (lf 15100813465) (lf 15906480325) (lf 69826572574799) (lf 3506557)) (node (lf 15906218155) (lf 120960776315028) (lf 1144052859522465978) (lf 14630469649))))) (node (node (node (node (node (lf 548883) (lf 15704662122) (lf 548883) (lf 548883)) (lf 15906349229) (lf 52232641372183) (lf 208915598770236)) (node (node (lf 1319057) (lf 139653010145376) (lf 1319057) (lf 1319057)) (lf 8389107757) (lf 53332690034775) (lf 3293455)) (node (lf 50031738740763) (lf 43435608825923) (lf 15839297700) (lf 3457357)) (node (lf 2886000675) (lf 7449747535) (lf 16175194347) (lf 3441023))) (node (node (node (lf 1351813) (lf 131951596797976) (lf 1351813) (lf 1351813)) (lf 16040452263) (lf 123709622509769) (lf 141304358887647)) (node (lf 46731190509587) (lf 8523341855) (lf 105784551419033653416149022) (lf 3277083)) (node (lf 4093911069) (lf 40136939708425) (lf 61030211084331) (lf 3277151)) (node (lf 11745419427) (lf 1712209) (lf 62129722695761) (lf 15033171973))) (node (node (node (lf 368657) (lf 119860189937736) (lf 368657) (lf 368657)) (lf 169328817668132) (lf 8265118743802991411352) (lf 17249050849)) (node (lf 47830836387863) (lf 1153025970829459632) (lf 8265145767599913156766) (lf 3178801)) (node (lf 2080595991) (lf 972888033719779464) (lf 1941613) (lf 3309935)) (node (lf 101166882259080) (lf 132505178579145) (lf 9445818464107209818288) (lf 14227767303))) (node (node (node (lf 647215) (lf 123159664394326) (lf 647215) (lf 647215)) (lf 2039993) (lf 139103322218715) (lf 3416479)) (node (lf 31338296188951) (lf 111063963566275) (lf 123709890961617) (lf 3506491)) (node (lf 1318945) (lf 5436448837) (lf 16175177933) (lf 3449251)) (node (lf 1417261) (lf 186922681647172) (lf 140754200232120) (lf 17046757502)))) (node (node (node (node (lf 1335431) (lf 16644186232) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 1540282755446259734) (lf 141304224522429)) (node (node (lf 1812111379) (lf 139653681234026) (lf 1812111379) (lf 1812111379)) (lf 12685107357) (lf 53332690001999) (lf 3178773)) (node (lf 87421711769747) (lf 12027664488512300269574) (lf 1949894) (lf 3424597)) (node (lf 11208532131) (lf 7449731143) (lf 16175194287) (lf 57349))) (node (node (node (lf 319495) (lf 109963645616186) (lf 319495) (lf 319495)) (lf 62125695688749) (lf 119311441666201) (lf 141304359002361)) (node (lf 5704491029) (lf 17114325167) (lf 140202833862875) (lf 3457315)) (node (lf 14832345243) (lf 12101532530700077023300) (lf 61030076801099) (lf 3408225)) (node (lf 11879637157) (lf 53331750395977) (lf 13577312605488510795824) (lf 16107217008))) (node (node (node (lf 1417361) (lf 136352864600136) (lf 1417361) (lf 1417361)) (lf 1387141674337337364) (lf 1794139) (lf 17248952545)) (node (lf 84023517438318590189256710) (lf 1153024871049330848) (lf 1843297) (lf 3391797)) (node (lf 6375596055) (lf 58829979623499) (lf 68726792478797) (lf 3441009)) (node (lf 58827831877675) (lf 8855378520966094717072) (lf 24831082578) (lf 14630469639))) (node (node (node (lf 1695889) (lf 138552827412566) (lf 1695889) (lf 1695889)) (lf 34638710399003) (lf 123709890928845) (lf 3383707)) (node (lf 10330428896601853558792) (lf 46734412128323) (lf 141302345441441) (lf 3547567)) (node (lf 10625756950164884652048) (lf 14027432139) (lf 16980484301) (lf 3187075)) (node (lf 4094042157) (lf 186922681532436) (lf 2072763) (lf 12483436602)))) (node (node (node (node (lf 1597603) (lf 17046839422) (lf 1597603) (lf 1597603)) (lf 7449468967) (lf 122060287959190) (lf 69826438225983)) (node (node (lf 10109185061857406386195) (lf 138555109113976) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 1135011022429847708) (lf 69825498701855) (lf 3277079)) (node (lf 102815008776339) (lf 14430052551) (lf 15973531814) (lf 3408215)) (node (lf 1351717) (lf 14966989007) (lf 16040943791) (lf 12482723845))) (node (node (node (lf 1368199) (lf 123157785346106) (lf 1368199) (lf 1368199)) (lf 1450159) (lf 123709622493337) (lf 17249067257)) (node (lf 117108525670547) (lf 12819243169) (lf 123710025162911) (lf 3309861)) (node (lf 12684861589) (lf 12101532530700077006856) (lf 13355938164705535475754) (lf 3514795)) (node (lf 11879637129) (lf 101553310987325458780586000) (lf 132507192107217) (lf 16912523388))) (node (node (node (lf 1679533) (lf 119860995244116) (lf 1679533) (lf 1679533)) (lf 170428060712982) (lf 1558297154224275482) (lf 3195139)) (node (lf 118208171532435) (lf 6644342851) (lf 1585320401457250336) (lf 3359031)) (node (lf 14966595743) (lf 12175328513094859710530) (lf 13429734148749316948012) (lf 3391859)) (node (lf 10994736874783114616866) (lf 5704933443) (lf 25233924152) (lf 15704342535))) (node (node (node (lf 1695919) (lf 131956025983066) (lf 1695919) (lf 1695919)) (lf 1414164371814563866) (lf 139103322218653) (lf 3195149)) (node (lf 101715094462613) (lf 13490495683) (lf 9445746397716005126304) (lf 3342661)) (node (lf 15100813471) (lf 14832771277) (lf 69826572574827) (lf 3416479)) (node (lf 7315365933) (lf 121510330671253) (lf 1925339) (lf 14228267092)))) (node (node (node (node (lf 303109) (lf 117657945423896) (lf 303109) (lf 303109)) (lf 16040468655) (lf 123709622509781) (lf 1720444884026638398)) (node (lf 84672462880915) (lf 8523341883) (lf 69825364451407) (lf 3522841)) (node (lf 1286173) (lf 7896134315035445444742) (lf 197920146923592) (lf 3359067)) (node (lf 11611185315) (lf 16040714443) (lf 9372026984762365821102) (lf 14362001413))) (node (node (node (lf 9740205138888510980100) (lf 138550948364346) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16174686381) (lf 136904298930377) (lf 141304224751857)) (node (lf 954848893111279748) (lf 17248526513) (lf 140202699612375) (lf 3309863)) (node (lf 1302559) (lf 119310502125705) (lf 16040960235) (lf 3391851)) (node (lf 101166882275492) (lf 123709085573321) (lf 141303419347153) (lf 1187975))) (node (node (node (lf 647185) (lf 136353669906516) (lf 647185) (lf 647185)) (lf 991289) (lf 14967087323) (lf 3260675)) (node (lf 963857191810515078) (lf 97322144410151951708749891) (lf 123710025212065) (lf 3522871)) (node (lf 12819095703) (lf 1679437) (lf 16980484331) (lf 3252619)) (node (lf 129205167022243) (lf 5839151123) (lf 17181909208) (lf 16644104312))) (node (node (node (lf 270353) (lf 128657893703776) (lf 270353) (lf 270353)) (lf 4094124061) (lf 9298167940976811278492) (lf 3162383)) (node (lf 7969822190145161576584) (lf 14295834821) (lf 7181459491) (lf 3424585)) (node (lf 8264866511433774596240) (lf 15906611405) (lf 69826572574767) (lf 3539325)) (node (lf 11879686309) (lf 118761551593620) (lf 2072701) (lf 14630920282))))) (node (node (node (node (node (lf 548899) (lf 16107044881) (lf 548899) (lf 548899)) (lf 8707709976289488486564) (lf 1540282755446358086) (lf 17249050845)) (node (node (lf 1450129) (lf 131957099724906) (lf 1450129) (lf 1450129)) (lf 8389107741) (lf 53332690034767) (lf 3326223)) (node (lf 50031738707987) (lf 47833655337027) (lf 1605796) (lf 3178833)) (node (lf 6644097059) (lf 6375989323) (lf 132507192090799) (lf 3473791))) (node (node (node (lf 1613957) (lf 136349643374616) (lf 1613957) (lf 1613957)) (lf 16040583343) (lf 136904298930391) (lf 17114718431)) (node (lf 5704425491) (lf 12819325103) (lf 105785658223678075989245982) (lf 3178785)) (node (lf 4093878293) (lf 57729796874311) (lf 59930565173323) (lf 3318163)) (node (lf 1368227) (lf 53331750412361) (lf 13577312605488510992464) (lf 15033475168))) (node (node (node (lf 630801) (lf 123158724870216) (lf 630801) (lf 630801)) (lf 169328817668116) (lf 9150562459341049888920) (lf 141303956250849)) (node (lf 5838675991) (lf 1153025970829459616) (lf 9371954918371161129118) (lf 3211569)) (node (lf 4228112411) (lf 972891882211819656) (lf 68727060930667) (lf 3342703)) (node (lf 1400875) (lf 132506252353741) (lf 1153054011731607728) (lf 14228185172))) (node (node (node (lf 9961593105864873607174) (lf 128657222615126) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16711622809) (lf 123709890977949) (lf 3449251)) (node (lf 18143619751945) (lf 1613893) (lf 141302345474265) (lf 3522875)) (node (lf 53328528793625) (lf 7315529805) (lf 16175177901) (lf 3473785)) (node (lf 3020251173) (lf 186922681647124) (lf 2089213) (lf 10200743953)))) (node (node (node (node (lf 1597575) (lf 16912449553) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 122610110881991) (lf 139104127525053)) (node (node (lf 1812127763) (lf 136355548954736) (lf 1812127763) (lf 1812127763)) (lf 16980091067) (lf 69825498701911) (lf 3227925)) (node (lf 120407194837147) (lf 13490512067) (lf 1949862) (lf 3490133)) (node (lf 11476967587) (lf 7449862223) (lf 140203907735759) (lf 1187845))) (node (node (node (lf 581639) (lf 116560715481146) (lf 581639) (lf 581639)) (lf 1369121227842879504) (lf 136903762043033) (lf 141304359002353)) (node (lf 83418980732527781374738436) (lf 17114325151) (lf 123710025195679) (lf 3178789)) (node (lf 10805813397) (lf 12101424440460528091144) (lf 61030076801067) (lf 3440993)) (node (lf 12416508069) (lf 62127843418185) (lf 13577312605488242360368) (lf 16643981317))) (node (node (node (lf 1679505) (lf 138551887888456) (lf 1679505) (lf 1679505)) (lf 4228325399) (lf 52232909905947) (lf 9482770506747171700960)) (node (lf 87421443301523) (lf 4765294659) (lf 193520556818512) (lf 3424565)) (node (lf 6375858207) (lf 58829979639883) (lf 68726792478765) (lf 3457393)) (node (lf 58827831894059) (lf 8855446076609906966672) (lf 2039929) (lf 14630838362))) (node (node (node (lf 1302663) (lf 139652339056726) (lf 1302663) (lf 1302663)) (lf 1414164371881812010) (lf 139103322218709) (lf 3178761)) (node (lf 10330428900450345598984) (lf 46734412161093) (lf 9445746397716005191888) (lf 3424579)) (node (lf 10805829789) (lf 13758980293) (lf 16980484269) (lf 3219847)) (node (lf 7315267629) (lf 121510599237829) (lf 2089195) (lf 13422362641)))) (node (node (node (node (lf 873787397950718084) (lf 102264782405656) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 118761685827734) (lf 210015244632158)) (node (node (lf 10134659219) (lf 139654620758136) (lf 10134659219) (lf 10134659219)) (lf 1564735) (lf 52232909938767) (lf 3375385)) (node (lf 120407194820755) (lf 118211393151171) (lf 15973531814) (lf 3424599)) (node (lf 3020202019) (lf 16040730831) (lf 140203773485263) (lf 13422362629))) (node (node (node (lf 1630343) (lf 128655343566906) (lf 1630343) (lf 1630343)) (lf 16174686383) (lf 136903762026697) (lf 141304358904033)) (node (lf 117108525703317) (lf 17248542897) (lf 140202833862863) (lf 3162407)) (node (lf 14832345237) (lf 114912455614661) (lf 13355938164705535279146) (lf 3228003)) (node (lf 12416508041) (lf 101553901283135817486237712) (lf 132507192107185) (lf 17046683653))) (node (node (node (lf 918828892453732484) (lf 123159530176596) (lf 918828892453732484) (lf 918828892453732484)) (lf 170428463366166) (lf 1558297154224209946) (lf 3219847)) (node (lf 711652314142883974) (lf 5033746499) (lf 193520556703776) (lf 3408183)) (node (lf 10671579287) (lf 981897982156300482) (lf 13429788193594314162220) (lf 3424627)) (node (lf 102816082665643) (lf 5704933395) (lf 206716307046456) (lf 16107044871))) (node (node (node (lf 927837191354318982) (lf 136354072559706) (lf 927837191354318982) (lf 927837191354318982)) (lf 855787295844155546) (lf 139103053717709) (lf 3244301)) (node (lf 6789122479188201341064) (lf 13758931139) (lf 9445746397715736690848) (lf 3162439)) (node (lf 10805813401) (lf 15906513101) (lf 62129856929871) (lf 3441021)) (node (lf 90673421238059478307651620) (lf 120960776315076) (lf 1925307) (lf 14362001425)))) (node (node (node (node (lf 565253) (lf 119856968712216) (lf 565253) (lf 565253)) (lf 11745452199) (lf 119311441764553) (lf 1720444884026638398)) (node (lf 1220629) (lf 69823216705583) (lf 69825364451359) (lf 3162395)) (node (lf 2214830107) (lf 1646665) (lf 1925227) (lf 3391835)) (node (lf 1417381) (lf 14966972615) (lf 1974385) (lf 14362386518))) (node (node (node (lf 13490135177) (lf 139650460008506) (lf 13490135177) (lf 13490135177)) (lf 1974449) (lf 123709622395033) (lf 17249050873)) (node (lf 1237015) (lf 17248526497) (lf 122610245099679) (lf 3195179)) (node (lf 2214846487) (lf 119311039013061) (lf 131407546245323) (lf 3457387)) (node (lf 96768164659336) (lf 132505178595529) (lf 1153054011731837136) (lf 10200743943))) (node (node (node (lf 253959) (lf 138552693194836) (lf 253959) (lf 253959)) (lf 8120639513) (lf 999920078253801626) (lf 3293443)) (node (lf 1253401) (lf 13356277955) (lf 123710025179345) (lf 3359035)) (node (lf 14966579351) (lf 5436448843) (lf 15906726093) (lf 3375481)) (node (lf 837765199746654370) (lf 6107586627) (lf 17181909176) (lf 16912449543))) (node (node (node (lf 401425) (lf 131956428636256) (lf 401425) (lf 401425)) (lf 8389107771) (lf 9298154428528259072156) (lf 3211535)) (node (lf 7969822190145161560200) (lf 14295867589) (lf 1594332548849745954) (lf 3457353)) (node (lf 2617548835) (lf 1695823) (lf 69826438324303) (lf 3359103)) (node (lf 15906250925) (lf 120960574849172) (lf 25502392428) (lf 15033171985))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107315312) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 1540282755446358038) (lf 16980484317)) (node (node (lf 1712273) (lf 136355146301546) (lf 1712273) (lf 1712273)) (lf 11658900734477227884572) (lf 69825498701915) (lf 3391763)) (node (lf 10404224882845128286226) (lf 47834058006599) (lf 15839297700) (lf 3375445)) (node (lf 6644129827) (lf 7449731147) (lf 17114734831) (lf 3506559))) (node (node (node (lf 73735) (lf 138548666662936) (lf 73735) (lf 73735)) (lf 8781505959783715651750) (lf 123709622509721) (lf 17114718399)) (node (lf 1946361877) (lf 12819325087) (lf 123710025195735) (lf 3211553)) (node (lf 10537361557) (lf 57729259986953) (lf 59930565173291) (lf 3342687)) (node (lf 1433767) (lf 62127843434569) (lf 13577312605488510992432) (lf 15704342533))) (node (node (node (lf 9887797121271134814212) (lf 128656283091016) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 169328549068820) (lf 9150593986187843141784) (lf 17249018097)) (node (lf 5838659603) (lf 1153025970829394080) (lf 9371954918370892693662) (lf 3309873)) (node (lf 6375596059) (lf 972891882211803272) (lf 62129722712141) (lf 3375473)) (node (lf 25841543503907) (lf 132506252353737) (lf 1153054011597390000) (lf 14362001415))) (node (node (node (lf 1302673) (lf 131955757547606) (lf 1302673) (lf 1302673)) (lf 16711622809) (lf 139103053766869) (lf 3514795)) (node (lf 31338296188937) (lf 42336097181763) (lf 123709890961569) (lf 3195197)) (node (lf 53328528777241) (lf 7315497029) (lf 139104396091597) (lf 3506553)) (node (lf 4094009387) (lf 1531270608053633044) (lf 2072811) (lf 10201735192)))) (node (node (node (node (lf 1335443) (lf 16912621692) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 122609976533143) (lf 1153060608667254972)) (node (node (lf 5570224147) (lf 138554572243056) (lf 5570224147) (lf 5570224147)) (lf 16980091053) (lf 53332690001951) (lf 3211543)) (node (lf 102814874558611) (lf 118211393167559) (lf 15973531814) (lf 3539285)) (node (lf 11476983971) (lf 14027448523) (lf 17114718443) (lf 1187973))) (node (node (node (lf 1122439) (lf 117660227125306) (lf 1122439) (lf 1122439)) (lf 1369155862660481040) (lf 123709622493385) (lf 17249067261)) (node (lf 86321931657363) (lf 1144019321196232862) (lf 123710025162959) (lf 3195173)) (node (lf 12684894365) (lf 12101532526851584983048) (lf 58830516477995) (lf 3473761)) (node (lf 11208532105) (lf 62128917192781) (lf 13577312604388730732592) (lf 16644087928))) (node (node (node (lf 1417373) (lf 139651399532616) (lf 1417373) (lf 1417373)) (lf 170428463513638) (lf 52232909840411) (lf 3162371)) (node (lf 118207768879251) (lf 5033730115) (lf 193520556818464) (lf 3506485)) (node (lf 10805829783) (lf 58829979607107) (lf 68727060930637) (lf 3482023)) (node (lf 58827831861283) (lf 5839167571) (lf 25233924200) (lf 15033171975))) (node (node (node (lf 1433759) (lf 123159932829786) (lf 1433759) (lf 1433759)) (lf 1414164371881811994) (lf 123709890928797) (lf 3227913)) (node (lf 10330428900450345582600) (lf 11953832472922519257092) (lf 8302034753247350751392) (lf 3178821)) (node (lf 10805829785) (lf 15906480331) (lf 9298240007368015970476) (lf 3375485)) (node (lf 4094009381) (lf 121510599237781) (lf 2089179) (lf 13422960712)))) (node (node (node (node (lf 73733) (lf 109961363914776) (lf 73733) (lf 73733)) (lf 11879702695) (lf 999917878962077846) (lf 210015244632126)) (node (node (lf 10403094675) (lf 139654889193596) (lf 10403094675) (lf 10403094675)) (lf 4228341807) (lf 69825364451415) (lf 3424537)) (node (lf 120409073901723) (lf 14430036163) (lf 66528037642313) (lf 3490135)) (node (lf 1315075282931302404) (lf 13893198023) (lf 17114718415) (lf 14227767301))) (node (node (node (lf 1122313) (lf 131953878499386) (lf 1122313) (lf 1122313)) (lf 1450157) (lf 119311307448473) (lf 17249067249)) (node (lf 702645114753925252) (lf 12685090993) (lf 140202833862815) (lf 3211559)) (node (lf 14832607389) (lf 119310502125765) (lf 13355929156955920744490) (lf 3178857)) (node (lf 12416589989) (lf 114912858317001) (lf 141303419363537) (lf 17046741118))) (node (node (node (lf 253969) (lf 128657088397396) (lf 253969) (lf 253969)) (lf 1515577) (lf 1558295504352788506) (lf 3227907)) (node (lf 963853893275631750) (lf 6644359235) (lf 123710025212121) (lf 3424567)) (node (lf 12819095707) (lf 1053955576194228418) (lf 16175177963) (lf 3506547)) (node (lf 102815948431523) (lf 6107619411) (lf 206716307046456) (lf 16107233392))) (node (node (node (lf 1187857) (lf 138553095848026) (lf 1187857) (lf 1187857)) (lf 1548349) (lf 139103053717661) (lf 3260685)) (node (lf 7969714099905612644488) (lf 14295802051) (lf 9445746396616225063072) (lf 3227975)) (node (lf 15100813469) (lf 14832738501) (lf 62129856929839) (lf 3473789)) (node (lf 11611234469) (lf 990910679573102740) (lf 1794235) (lf 14362484822)))) (node (node (node (node (lf 1122437) (lf 123155503644696) (lf 1122437) (lf 1122437)) (lf 16040452267) (lf 136903762043093) (lf 17249067247)) (node (lf 1677893651) (lf 69823216705567) (lf 69825364418639) (lf 3195163)) (node (lf 1946378261) (lf 44535120453701) (lf 61030211084387) (lf 3440987)) (node (lf 1368103) (lf 16040714439) (lf 62129856946281) (lf 14630469637))) (node (node (node (lf 7379382255801213173892) (lf 116561655005256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094107669) (lf 136904298930329) (lf 141304224686305)) (node (lf 1677910035) (lf 17248428193) (lf 140202699579599) (lf 3309867)) (node (lf 4228128799) (lf 972891882211819716) (lf 15906726059) (lf 3342701)) (node (lf 101166211170440) (lf 132506252353743) (lf 1153054011731837104) (lf 12482723847))) (node (node (node (lf 385055) (lf 139652204838996) (lf 385055) (lf 385055)) (lf 8120639513) (lf 123709890978005) (lf 3326211)) (node (lf 18143619768341) (lf 13624713411) (lf 141302345490649) (lf 3391803)) (node (lf 14966841503) (lf 5167996997) (lf 15906726061) (lf 3408249)) (node (lf 1053937981860438178) (lf 6107586579) (lf 140754200232120) (lf 16912539772))) (node (node (node (lf 663569) (lf 136354475212896) (lf 663569) (lf 663569)) (lf 68723570860077) (lf 9298167940976408625308) (lf 3244303)) (node (lf 1269787) (lf 7822338331541218279556) (lf 1933508) (lf 3195211)) (node (lf 2885984291) (lf 5436465223) (lf 69826438324271) (lf 3383707)) (node (lf 12684992677) (lf 1761367) (lf 208915598770236) (lf 15033573472))))))
set_option maxRecDepth 524288 in
private def p2300350 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x214041899f0ede19ac3be8a298c32289e14a82c8933f0214041899f0c0128964f285f51005288e2678a218c02287e490872a940f2804035806708ce11b426244bb809a012425884bb0bca11ea500c04d0092280450384b1097611e250ec087010a171430485c09437021c0428561143319042e34a07809a0124503845b08f1285e3ae866b0efa24b64968614942b145c508894b0b9d284e054824694230ec42664a0789ae136450385db1015283e3c18a0d8ec61b5a503c8131402129c3fd87f307a212044e6875d0cd61c6c3a8877d08a2172c50388030a561852503c5e7140d282e3f7808701020c4c1a24a098152241e48383e4936302a44d885d4940f2804026804908fe129c23e4a058e2e1ccc36c4a038e261dcc3a948b3880a22cc1f14a0180d6019c026804908b611f42f284c893ff270c4fec75f0cc61c244e3460d8c1a0b1a4a5c94b0ec127ee1e789eb815227ac4f149f98c56176a4fbc26101f927d613380fc93e7250c3ae49f1879e27be062840693db0d143f749eb8e0e03143358711080d27a61e783e293cf250c36449e58ae618524f1c3cf07c90fbe026804907de11e24f0c48d0c29277e06287e693bb0ec42d749db876216924ecc3d90c9d275e2f484c893ab1b4c3bf86948647102419180ea8ca71db432948b1916201924e9c5390a660d841a849d1814e0912316c087010a18b446746718ce2011a4e7c5710b81273612d85d2939718dc2e249c98fce271e1e789c0938b18e440949c384be174a4e0c0a907c926fe0c98502937b192c40349bb8ebe194633187710bf9193e328864e93730a544dbc277058d26d62e780a9136326c43b349b38bfa02a43bc89b191e60f924d7c7750ccb19943b085d2935b17f44c2c9850ee126ae03285810d061c943a149a98396073c2298451020204141a7834b1155269e45f850a934b18044d1c76f0cd61df445149a1848e092412b899f84ee0b2a4adc3c512b523de14888f6933b0dd41b884fe9337162c0d4850c92f70c644bd4999885210ec43149978b1617124cac083010e1fdc3ff842509e9264e436841f10bd26462f285e9112a121c43a498f829e056c163498d8b1a0ef42e2498b887a13d24c4c3110a1522fe2c588be930f08f42e349858cc6260e3af85ce9303069c0e0821b0a1925fe49d85ce92fb1d3c37e497b8b12142a4bcc54309fd25de0cf851492eb161c2864973833e093a4b8c29b12a925be475875e92db067c286496b8cd61c4420249698bfa259e473876e929b235c20249478ec61c524a1c77f0e211c9e21685e08dcf1db437340e381c61eb412f801b0032091c36586630ebe038c4a146f98702251a342c7270cc30194330868481c7031407146678762134a071c79b0cce038c37c82570bb91be637c8425083e10a43d187970f2a007400c86470f520ec44a683ea91a31c243b9872a8df3095c2f046678f361be420f87970cce007400c83ea8df31be42ed46678e1a199c36788dc8df31e6c05e801d0032005c32486470f461ea4468841f08521e5c3ca83b107d61c2433186f90e560cb4266830109021062468c01d0032005c46887950762259c3cb83eb0e12198c37c872b065a13341808481082d259e1d8801d002e231c20a848106020cb437d86650e5a1332468c01d00360064468879711e20faa4b2c56300a9258e2ab85c092c3226c300495f85f613fa4aec5670b8d256e2b185c68ad3159c2b4489b91361b324acc89b0e15255e21a85e092ab123430c49538626142a4a8c615129f239c3944221844201d24a6c70b09aa252e332872c929312442698947870618524a2c7730d95144e2b885128ad315a402a49438ba61eb24a0c767127f1ccc34c493d8626105249dc6650ec11a763b5869c927318641c686168d3f1db434f49378c7a177249ac40507161852499c5790c2924c611e82c8925f0c04496c5710a1524ae00e8019079e0f9a494c41f0bb5249e13185dc924b1804491c75f12431dcc3b8491f884a247632485da9237107c2f04919883e245e13185e0922b22a436449138c661772488c4870c31243e2408412921b106c25884129217006c00c8909848e241648286ca920f1c24482c66312071d7c2e94901849e1b4c33588ff8eba174a47ec5710a1919a633486d091f708f40e048f98ac2171a47bc28f00a923d647485d291e7199c38648f1848e23be38688ed8e661b3a475c7730e1123a63ae88e78efe1df235cc2f300291966032867f0cb21ae40d048e58ec21d8c3a548e38dfa1d3c3b248e18eb61ae236ec66b0db9237e032837d00e9237600d8019048d234618988d091b70bec1a348d9886a176a46bc7150ec61e0a46ac6470bb91bde3ad86f691a70c0428848d1883a1052467c5870b8922ee45d86ca8c8b19142ed48cd86261442465c27d048523262a78551008d231e20f8412918b141428083790aca0152461c5050a020de417f48bd873e22f2460c599073e01d245fc58900e91ce63bf8738917b089403a48bb8ee61d7a45cc0a9103d227e44f8006916f027412348b5818a0942459c7110cd61c1a458c67d115f011c32ac6550ce522b60d382268c9f193c00348ab800e011c327876b0ce122a63bf86d2914b229433d48a78ada0152452c76b0e09228e14d861691430c4c208489f80ca194c3b6867c913b19f4032489b8cca1dd244cc1a50a21) (q (ReplayFast.packedGroup 6 0x203c12d89df102626fc2e980e70ebe1d843b987630ee21e0c2fe8a43148b17dc3f54a438a86201c04380851483273c4514a3f852a135a51ec57112ed286e37586da93bf17bc07349bf81ce277c4df8467083a203c3f78a1b146f17cc0734a2981520faa50ec8e3065526fe07385e913be116c024804d101e11fc2118427137d286e3848802937f1fbc28b87e70fe6019c3c787bb009a09742e7875f0ee61dc436585fd0a86286417f80a9137e091a50cc011062e035420c4a0b833206424efc9eb101e277c07385cf0ebe1dcc3b885df140317cc40149fd84c20b024f5c5e901cd277e28b8a0a8e5f173c305c8e90c2911ee07b87e686bb069428640e786ba039c024804d08f6116c305880b101e021c04184f50e5e25fe3ba88ed8ec61d844e6472f94761fac32588070bea177c401460b810e020c32484f48c0b192440540e781ce190c30287ef06ba012402688db08f11816073862f0c0a039c30587fb0e5e190c3ff472f9026202c2438a3c81cf181440580e706ba1fec22d80870106012402684f50ffe11e4397880711b61fbc2f28813090e285246dc0870102236a397c087010a2802316c74f0e9918161ae86050bb50fce16f84fe81cf0d7450d80e71016179c034806b13f2166a073ca1b100e15c41ae845b010e020c0408069009201ac02688ed0a8618242ad84f50b361ffc23c80e707e60d1c3f743f38c5a0ec42d2897f0e95039e041808105ca0bec1f987ef0c5a0ec42d2874b0e9a1d8c3a786fb0ec21cbc19985d709aa039c12b89b181fa1f9a476ca1b100e15c41ae87fb08b6021c0418049009a179440988ed08f2190c27a49958b9e25be4b783e291db11b43ff84870c2a1df43bf872914221cc64af87ee87df021c0428a1886bb1fec22d8049009a0d7426584e507de1fdc4ca841b101611f4272841b0fe6108c3f784270e621f9a386c70d11da0912398c25f07a21cc440385171361267e14a82c6919f253430a43ef87de202c1ae8431087e1f9c3f987fb07ae233c4098985892e27aa467c35d07de202c0268049086226121f7c7fb009201341f784971026233c4c2c5e508f923e6180819f0a2119fe33f8064919f1fec1f7849710260d7427283ed085e11b44078087010a233c3f788070a2e173c3af87730ee225e42fe47098a2e26142ef43ef86ba1fec1eb84e50f7201dc3c683ef102623e42e9875f0ec21d743b987630efe1c243b8871d0ea61e0c388845108a6185430c8405080e08541c5814905aa019433e876d0ce61bfc4cf87f308da203c51685fd0c02201c09088c8933f0f8c1af83530a56172a47cc3ef10260d7427287fb11f211b43f9825f0fce10f43f7825707ae0214041899f0ec61e0c514499f8e161c543b083e3080a0c842e748f984ae0d74272899f101d0fbe12d85d30bca0fba382c9fd0fcd0fbe3fd83d70eba1dfc388835d0092013423e843313de1f9a1aec7fb01060204024804d0ffe11e423d83ef146e0d7407a82570c1a10e440584210fee120c21b87ef0e0a201c28b89df14211c161eb84830e0a287430a47058f061df43b1877f0e2a1d8439484050bae0c9619284cc86bb1ffc1ae880b086a107c3f787f70bca1c1431d8731810e021447c47059026120c40383b1099a1cc4399878713ca179c401435d86ba18362f28812876b0f5c24189ee86bb1f9c1f687ff090e0d7420e87ef076a1d8c3b089c2876b021c04280830e5a1e0c50886150c32201c2b882950c8218321aec7ff090e17343f387f7088e0f5c18e83b50ec61cb43c1835c876b021c0408715080a0c041a0435d92aa121c30a821507ae1ee403b84cf099a059437c80650cfa19ec3b6876b0dfe1c144e1875f0eba1dcc3bf871d0e221144202835d05aa0ed44f28352946f02f42f28813146e121c21084370fee1fbc1eb84070e221c5c3bf87330e521e1c5088615100e28762b88a1c946f1794409848700ce1eec06c8813083a107c3f7880b146e182c51ec08501061904403851714221cb439887630e661d843c385d70c32095c14a82c0946f204c40587e7010e021404189c3142a1d8440387630f06185430c8571052a183630685c2940315842e149df9296175a316c5170c5a201a335c4d50cc71ccc39845df8a8a17f226bc0bd04a1130e17b84fe89770f5c4f7445b8976130c4058633146e201c26b880f08b61fdc5008481147a0a5415487eb14761dbc3b8866b0cc61b4c39589df0bbe10d421887ef14221ffa4efc25704ca277c1284a3d8976130c4058633010a020c13182c88987130c25d84d7101e27343af86630ee228ec3f582a9010a020c26c8a39058d130e25d845b00d6019c2f784c2947709f43004a3984ee180251bc4bb0c6e281c25d4a258a86171a503c087010a233a26bc45b140201ac033846708da130a25dc45b140201ac03384c708be132222dc4d708b612ec503880f102612044cf44d788b612ec503880f1026280424082571252202c5168807144a135c20e87ff142a1fba516c087010a28b2512c087010a28dc335877d0c2a18642b8829b0fd617145128806946f021c04280810eba1dbc2e885fd0a86171c403851711b61fba079c0670f7603cc04a80d4946b1dec3348242946716943a3c77d0efe1d1a22dc4bb00d6019c26c845b098928c613b82c0945f259c3004a2d8b8e17142a18571145717f44b38614933f) (ReplayFast.packedGroup 6 0x1c44369825104a6067c3e187970fe21d9c399869905420a8c37882bf0e5d1bc6246849f00ca1a0433d87410ed61aa4336803b01d603b4053816a8d8b05dc16346538ca6001a32ac19f11f90ece01b826310b6095c42883b3062614440cf8a788c5f08b402386550d890ede3ad86f0876715c44a942bb841a082c12740378766206412c8037150a177442d85d50ebe1dcc3b886cb076e0aec0b18a7d05890ede18e87f10f861e5c1d98819150a00dc2ee885b04b217543b387330d3203143af87730d961d743bf86d304a6067c0df8193048609dc162816301da00ec336876b0cf6094410883b704661f143f985f110be299c151817311bd0ede1d9881904b22a14062803705860b2413b81630c5e0aec2ee885a857717544a082ba87671e6401b803d0f8a1fcc2ee885b04b617543af87730d9629cc119823707662a040ba816f00aa01d417c83b706220d02540c2c501ae09dc04e824494e70b0c0e1827714e3064c12146db807a1b6c5384a6f8ae22a0428643b3806e0ecc01e8a850f3202f42f8885f14ce1b6e21e817901fa29bc16243b38882178a15fc5710c260afa19dc097024e02e215fc40b0602143a06bc03d01e900de06b8a85063a00dc114823d10b20afc42d825b0b9e1d943b0875d0e9e1d8c3bf874d0f061b4c2f8885f067620640628a6704a6190c0cf885d0a1a15c42d385ad0a9e0eca19dca71151d0afe11e8859057e08a4319863d0c920cec2f0885f10ba215440c86db0356141c2a185008db714342888571066e25e436d4a6790aa123442d85cf0eba1dfc3888a87125e102a3c4c3010a151b6e4f085138e8e169a283c0c5033e096412986510da90cee01e844101f500de54287f30f3200dc13b828d05160a2442e805505f229cc31986490bc2217c42a84411032031412c862f0676144c0cf81af04a6141c36a85431511144e0dd819304861b4437587890a2518be0e181c10326067c121891504a500de06b8a850fe21e5c3f987990582058c01b885b04b6173c3af87610eba1d9c3b987630efe1ccc365872d0da61a6415d81c30382064c0ce819f0486091c1298125018a031c40c80ad14e205d4346885500aa1d6c1ad8675008e0a0c42e862f10be12342674037863a1fc43cb87c30c66191c32485e110be216442a84411032031412c86db04a6067c0e08037067603b434c87330f0e144e28989e08db7031424686d30db61dfc37587290d2a1e2426980ed13c2297c1d4803b0af6299a539c85b04b6173c3af875d0ee61dfc36586d3048629cc0c9819f0386094c01e8a8d818a206253ac8d713dd0aee01b803d1032031412e80ec81af02f454283ff0f8a2a4c11e8233046e0aec54680d7007a2a2c42d8a75087a17c45474a93817a2a141ff87c51526216c12d85d10ebe1d743b9877f0d961b4c129819f038229cc01e82c1029e0362549c7c507fe17ac42e86330c8e19242f0885f10b22154220848d01b2053c2fa82c110ae09dc2a289e51523259c2ff4a8f8bd61932546c00f013209d42fa81de951711042f04a898ee61dc42ff4a6f812a29ba543c85b10aa12343974a8590a20c4c53b85110a16216c0cf857104b629e62e8875d0efe1b4c12980bd083217c453c885e95070b0c164828b02a605ea540c19f04a5269e18982c1134e054c20c4a7f862610ac01e81c1068a069c20a841101a20e4c03a4a7d8fe61e6413b828d05160a24121885d00aa064c17c85ff114b150c28143b390be1fc43e1864d0996185430b86f90766053415088a500c929ee243872e94f312043974a778852178253ac25b0ba21d7c3ae87730efe1b2c3698253033e07040df82bf032622dc07e4a7384ee0aec1218193037529c601e8179087a03ea35cc1990d7129be14580b894db0f5c4294a6b8fe61e6416482c10c8209dc145828910ba17fc02a8543078617023a4c9210e9129a617c84fe94cf0194516866c92cb15944b246f58ed61bd2532c29b04dd298e188851094c31dd439686010246133a52fc2a30942186252ec0c50811296e18d8391073e170252cc2750bea087c0ef4a578ba622ec121447588ee11d402a4a5588e211cc02a4a538bde17dc41e4a5190f217c441848c39186293e0128504949b0dd41e447538ea6172a525c1990a01088601982209493107c1fc4a3782b61062501c5cb140627ba516c76b0cf5289616f835693db172c501840492c7021c042858312c527ae21a88da88ff28dc23f49b38bfa25641f1470b8ec61c2a23fc9b30bb6191c40189b313d626fc073847f0fe6117c31987ff101e201c2a28813091a25a44f2447f900626cc4f5804d00920f84324847e93d726fc07380870102118c23387ff0fe6176c1e7862b0c76204c4038573091a18543c1877d0ec61dfc38a8729080a284418089ec936726cc3238049009a27ac4d984e508fe0fb4025856f09fd26ce4f5804b009a17744d9856f00921e3c0268a2508fe10ec27f850105fe0b740d68510944b0fb427f49b3901e26fc0738087010a28942e28587102628b43ff845f087e1fcc3f383cf136528b64df880f091a28b24dfc9eb137d1a5e3b18696937f29244df880b0fee0124026841f084a11fa524c0e7137e202c40785f30bee200c3f58a490bde204a524c27d134a15cc4038a478c8e176a37dc7630df526fe3fb89eb137d290e20e88a0944b021c0428a24937f))) (q (ReplayFast.packedGroup 6 0x8cc11b859b07760c4453181a5036629641a082f90d7113ae42f826109d6166c18883a10de2108c20844eb84c2088c46686f089c31b4c42d85eb0572187c326885f04b60ecc16084e109d605e445086f190321a6642d831d0fe21e5c3e18851018a174c3b087670c161d8c39984a10f061a6437887438542185a369c3b304c618cc324885f10aa1b4c2f04715807a03f2369c4290882214440c848d13c2031412c87830ec61b5c38a825311f2102a15cc3b3006e1fcc3cc82b90da620fc2f8885f124e216c28b8859047a16fc12d85c512ca0a2c1638177057a25ec52646d3876617dc2f8885310be254c285885106020f5c24b88ce857b215442d885111ea278215cc037057208f442c85f110be0af441f851710b618f43248940857b0ae411e82370bea17ac28681ab0a0a140417c856e85730ecc01b8a6710b60ae441f851710b218dc325885f10aa096c2e987610ec61e0c30a84870bee214a15cca6710b61fcc3cc874304ee0a3414582b9057a0a2442e825b00aa1b4c42c85f510ae0be42a285050bfe064c51a46cd8ec61b32369c6d310b529c642b8a6b8a8a1d323a1c5f110be0ecc3a1864b10aa17dc285885306020c4c24388510c2a0f5c4a647438be2217c53582610e86206235cc0550ade043c27f86b90a0129ae53385f10f8a1fcc16085eb0a1a142c32681a7062205cc03a4a39833a077a39dc7730e751c46281819314ad0ece1d9823d0e2221624d6c48d15090ece1d98571006e1fcc3cc89ad05160a2402a8a8710b228e441f8517124e216a51cc037076615c44d6828b0fe61e641448055150e21642cf828d10ba09dc493885b04b60be42f8885f0ae617fc42b87750aba1d8c28186cd14e126b61d98571006e1fcc3cc82c3058e098c42d89ad107e145c42c8a870b7e17144b28177079226ee1c8850a935b0ecc1618261103215c42f8885f0e8717dc286850b10a6067c180831310a2125c54243b38ae21fcc3cc871110b208f4323885b076609dc145828904b601542e989650ebe17043b983710d962a8a369c9af14d50ece38888590c6e217c320885d0c8e216c32588550fe21e5c3e1874304ae174c3af87610eba1dcc3b1877f0ee21e0c3698aab04260ecc4a4ca9b0afa019433e876d0ce619ec2fe47438e222164323885b0c96215431b885f0c82217411e87f10f2e1f0c160816304b6174c3af87610eba1dcc3b1877f0ee21cb43c186d315362aac4a4821300ca19f4341876d0e4a19cc3a185fd0b0219ee2a6854b008d14663f887c304ae174c3b087630f062aac032867b0ed61cdc28c48c99376174a456c25b0e9b174c544875e8dfb0f5c4284037953e2a0442d874d04c220644e1875f0ee61dc451c803687070f142794037806e20fc540885b154a1d3412b826110322a4c42c823d0706215437e87c50fe61e64163817702e622b43e287f3117d22b62e28a870b7e0efc02a807503f222b23a6c6fd1502216c01b87c50fe61e644d688550e9a216411e82c902f200fc12d85d10ebe1dcc3658a728e9b2a0442d8aa5006e20fc3f887970f86096c2e8875f0eca1d843b9874f0ec61dc43a687830e222a7411485ad0b4e0e9c54f861705420a8c4644a9d9502216c12d85d10ebe1dcc36589ad10aa1bf401b87c50fe61e641648179007e29ca4d6ca8110b62a9437e87f10f2e1f0c3f987990b9e1d7c3b087730ec61dc4365872d0f0626b442c823d05860b2413b828d05160a240b1885d00aa096c55682430bfe0d6c0f88aab1536185c4a48aa6945b28b403249ad9502216c01b883f0b9e1d743bf86d30ec21d8c3c1872d0eca1d3c3a6875f0ee61dc455286fd0fe21e5c3e183b104b61c442d285ad04520aec16182c9051a058c42e84d309222aac46446fd9502216c01b883f1526216431b86410c96217c42e8855153a095c1308819070726b42e7875f0ee61dc454d87610ec61e0c555875d0efe1b4c39687650e9e1bf436587f10f2e1f0c1c186170c2a0a8424880650cfa1db433986af0c020a0c023836506ce135419980e101ca094c123817d032d0e0e2e787610ec61e0c555875d0efe1b4c396875f0ee61dc4550849107061332550c21315361fc43cb87c300ca19f4341876d0e4a19cc3a186010506011c2a58580953b2a0442d8a9310b218dc42f864b10aa190442e85cf0ec21d8c3c18aab0e5a1d7c3b98771047a1fc43cb87c31542185c30a82a10922019433e876d0ce62a6c2fe86010506011c13b836515392abe0f8824295432a0442d8a9310b2192c42a864110ba173c3af87730ee208f4556816315412ab62e7875f0ee61dc42b887610ec61cb42fe85430b820e8c26a42f186620ccc16682f084270854109824e95570a8c554c4930c31029e053828504892a9e15088b0954b17c442f47118be21c4442f4aa394e2140a550ca3905812a4e5498a9f8bd6217254ec2c102c61352464c0650cfa1db433988c915370a143004a939502216c01b8a93107d2a6624b8a9787ae101254ac77512761742549c5f50e12215a547c13509dd2a1e2df83750b891df63be877f0e521332542c0c504b2094c502840a9503098c53cc5dd14cf18cc323863d0c92217c42c894190ba215447ec5f70bea214c42b88df890e1cbe4f289670bbd1c462b983b38bea215a01bc03704c6216c1308819063a095c2f8885f076603142ea875d0efe) (q (ReplayFast.packedGroup 6 0x195a166c2cd06150c7e18f84cc8f4b13e41ee86ca8f4310841fa479d8c1617421d5c3ab09991e664ce83c88eab0f3c3c187870e16251c3aa86808f1f23441f1477f92d61d723b9c3e7048e1dc617281930a091db646b86148ed70a6c1284769873e0c6a3b1c2f705c51d861c883c88eb70a7c14e88b08eb30414455475780fe01ec26940758ff60034004800b00e91d5633184050dde1332003c2ef000e1bca377c2d706fe0f8c18f83630ddd1ce63558739135214ca377c2ef0dde1bd418447538d2219fa3a8c6cb0f011d3e0b487478cbe1aa23a0c6d106a51cf61eb84068e6b1cd439e886f092e218a39ec487091a218239ac88310da120c43c4733932221fa392c4bf09820032390c393073a0d1238ec3af075222c238dc0c508151c5e0358067098905ee0a9817a8e23087c11181908e0706a428a40d982ba036237fc6f11029008e0118a4e8de30a6c30c44c780de131a376c0c510390fee1fd813507e91bae13e85fe8dd300d40198514802b1eac00a46e58f3a1baa36fc7b30dd11b6e3d286e48daf1ebc36f46d38f6e1b6a03ac7a10dad00be3c786d2803f007c017403980f200e201dc079007500e601380388077009c01d400d801a01d2005c00b00e900260048074802b1f5c00a46eb8f920052374c7df00291b963e880148dbf1f6c00a46db8fc6005236bc7cd00291b4e3dd801480db01b400a4035806a0052019c033002900c60188014808f1ba402340078dd2001a032c72500c91976392865c8cef1d0433b465f8e82197a32dc7410cb513f63ad84fc8caf1d6c32b46b18eb61ac2348c75b0d211a363ad868c8cdf1d6c33746d18eda1bfa35ec76d0d791abe3b686ae8d6b1dac35a46818ec61a0216dc76305b51b2e3b9875281271dcc04946c18ee61c7235cc7730dbd19f63bf867c8d571dfc38d469b8dd61b9234cc6eb0d3519e639986788d131ccc39046878e661c5a1b4c74f06d107d63a781f483131d3c0c445cb8eb2172a341c7570b951a063aa85ca8cfb1d442e544fd8e6a13f21b4c70306d10b6e37682da83eb1b040fa41898d560622049c687012519e6344809280cb1a0c03246778d020192023c679008d19d633a80468cbf19dc02340078cbe001a32ec65d000d196e32d80068caf195c003467b806a296a30fc00d14310f3612d890a845f00d446040cb8052032a116c07d045d05a603d816882d701ec0b540ad803202b20cbc07d0459006e00d8196834300ac0d0430b805a0c2a184c02d06110bbe00e82ee8073005c01c403b802e00ea1e5c08714990c6e01a831a8793021c1e440b9810e0f3205bc0870795008601080b6807f008405c402f805e00fa0bdc08302f50bfe01a88bc81ab00c406a40d98062036206dc03101b5009601282fe8177008405d433b80420cea15cc36d14490ade5298a50836b00f407d4037806e1f143f982a5054e01d415c81b5047a22fc4dd85c4836b00dc154885f052a187c12b826310b60adc42d8257036919ce27984ed02f2111230fca7910b6216401b82a910be1f143f982a5054e01d414a861f04b619cc3c187630dae1d8412785d1033e145c531883e8ce70a5430b461f852a096c0da44eb8e8e185a270c17505950ece1d083930b890cfe2df83950b8d0ae601b8a6710b60aa442f829504b606d415bc8f50c2d06d62b8850d033e24020d9c24f141e185a0d8c7610ec61e0c30b4037806e06c441f81b3047a216428b885b04c6177431e86490c66217435c8854836706c441f82b9006e1f143f98799036606d442d851710b2162445f825b0ba61d7c3b986cb056e09dc14582890486259402a81930b8e0dc428142b78fe61e64163816d02e625942e3899d079106d649381b3836220fc15c83b3006e1f143f887970f861fcc533885b0a2e096c42c85870b0622fc320864b10be215c09d885d10aa174c3af87610ee61d8c3b887830c2e1854150849100ca19f43b686730bfa2a6c33d41b1836206d415b8233047a0a243f987990516015413b84e10572177417c885b09d6096c0d9839f0b36157438841b385f214440d981ab067d0af63a7873c836b138449384eb10be06c414487f30f320a2c02a83b305f20af4130881910b6096c0da83130d3106d617c8511035a06d419fc50306ea0d0215ec4e1124e0af40d884eb10be216c12d82890fe61e64145805509c20ecc36d83c10de20c4c211833e857b1384164892709d6217c0d8885b04b60a2c1d987c50fe60af41898a7f02f62a0c0a7841889d706c442d825b051a217413b82b90b0e163c538885883630ae430f84eb047a08cc0d885f114c617d42cd44eb8572138416385f1124e0ecc30f825704c2206436988590da217d427546d38f8a1fcc2c388bf10be263c0a9869906261062368c8550bd617c442e86b991fa217a30fc7f309c2249c42d83b30f8a1e6416182c5046608dc12d85f110be187c36d817702e6015403a82f907820c4419f84230de1187e27082c30be208f442a85eb10be216447e885c8a3306bc1a044e189c21b4c42d825b0a321bac36889af14f914663b485d289c30c741d980370da6216c270859d0c6e192c42f88550c3e095c2e987610ec61e0c30b86150542124428c461f90b61fcc3e282b9117e08f41d982c102de053c40c89a704ba0af2270c6d310b60ae41d987c50fe61e6412d85f50c3e17ac32684eb09c2) (ReplayFast.packedGroup 6 0x174c3af80e711d6020c040848d0ffe117c3f989e3013a03dc4e4447b88ce02f430585d30eba239c034806700d611ec2ad85611006201c4f28497091a2d2c03a84630ffd11ee4d88467017a182c2e9875d11ce1d7c4a288eb07fe01ac27f850105ca064c23d87f305ee0c6c45b806900ce01ac53e8075092e24b223dc08301020f3c1f3809d015211ea305c08301022d0a233c3ff169228c423387f3079e26c43f7807700d2019c3c6806b0ebe1d7430588eb1242239c4a18497091a2d2c20480750ffe118c1f1880f05da17f4300861703e62ba41508ad69463119c3f983ff010602040338a31168e174a518c571079e1d744a187890811119e4d887ef010e021451880e708be119c50a87ff101e201c2468b4d0ebe182c49085710bfa150c2e04a31969628c42058301142e2d361ff8b499692174a518c9b10fde021c04280830e26251c34389210f061d9c2e78517100e185430c8571052a17042a18561101e174c2ff825714612856073845f0ffe123450a4b4b810e020c240848d09de1ffa5a4c0830102019c5a3c25704ba1f9c5a2c0fb01fa025406d49b1810e020c04088db068a0d1c3f9830105ca0f3c5a287130d0e23ac3b383e70ba6027412b825d13612d161e780830102102405e83e311d61d7c2e98b4384ae03ec5a0c25d0fcd2cfe0d281bc967b08f42df4ab5841a2ad259dc41f07e92ce61bd813700a90f7e1ee83de966f0f4459843a5834e1432091c3ab099a133c1d281231161261e3208986966b0f1c32584f695a3011c39f8552947b0a6c4518a3d049d008e0118ad0914f008c4534add80462b723e2c0230f8901b6011806c8063008c0184033804600ca01ac023006911d6011847492cb008c4b24a55804629522b4c0230ad123de01188f6918b008c46240558046015255dcabb0ec92cce24b86148dd3008c37441f783ee0772598c6cb0bab1d7c2ea4b2f8bca17ac1574ad587022b52596c18303412cae24684cc871310241c484068187030c203814101d12ca621d85da9137226c4654b27892e2792592c5b309e52c8e1eb8b22861f0c3c1a04b23892e101a590c3bf0b792c7e24b8618963b0f5c241840696370f3c204416b82d62c6609f81410c312c5e0be824287ab0f543654b1587a20f92589c8e103412c4624f830708092b6e2b986168947186449c84a286470f3c0548adb048a1b243678943127e0c8a386c0a90e1a271a4c2c3d113092c3e07589d593aa094a586c649124d2c2e53c85fe961315f4516414b854609440a58618960f022c0834a9d85062a72582c2a301820942581c5d313e61022452c8a50bf92c060cf81be95ff18f44934afd84a2245648a824486a3098c2f142cf859e0d42477c3d111dd2bee064840695f322a41294af793de2bd6343876713852bce319892691df02a44774af184b62962577c67d0eb92aa614f8aa895db0aec2d64aeb89062842574c12513c5233e24f88ce844f069c119822695cf09f43a64ae58542084c30b4ae382ce13524d3c9a7048d2b8633e876e95bf106c1fc4add8abe157402a4adb879e02a438683e695b30314414420f8b4a23942e841d1841e060c0e846db8ffe002c00486da95af00b44578ad691df09f412288ef07c903560aa80d495af0e2456ac14d11390846128821104a50c161ec830508112b4e04f8244868700f41a14ad1801600340184acf8b061432566c2fd09fd2b2e1e284f695930f442294ac7812a008245dc23b0b85074e05489c3117609120bfc17f03ca074a467c579060e233a562c0a901d52b0e370878304da148c30b4ac18ede1aac228477b8d361dea55fc8f30d051a160bc84f089471a142514abd89e213dc1c980b6957718b42d24ab980fe01f42d64ab7853a2ad62bd8616914f15ac4534aad8bce17a4438445984e614bc22c445b955a020c043845b09ed2ace23683f895630f4405281050cf12ab6041808709e924f60168029081109ee13d893c9143108c4504aa7953e2a9655086711547153c2fe4aa18502180254fc27f153b15442ff4a93928e1c2c3e480df13c52a1e50f84d0950719bc33a4a8189f2195a539c30514e529fe17d841d07e929f623383f89137226c51d4a7991360912539c3d908090b6616c835294e328ec50f84cc8e3b01fc38e4a67879e101216bc2d70611298e355872894b7155c27f4a598ba6248e4918a3a8e8f133c266813d02d20ebc3a34a518202114a527c1690cee1aa2093c127012e0082166c331059a0cca4e8c27b13a129361b583c8946b121c51d89670c3128960a1808d0211286600586d6935f08ec2e340e38032005c07180ea934f1b3c49f80ea93230bec1fa496b85ee0fd24a0c52d03a524f60558248926b0f5405283e49217127c49a47d789221f5a175ca2d113a19c41758652920312343e448fd90fa15cc43d48f187a60f5432948d185ca1412460c50b062e230a0c7c18f03b922fe36a878104a2186445ec0bd121d22ae1e7886c8ff71c344f147e3885624f23efc5d30ebe23ac3ef42d385a61b2a3efca2d0cfe19c417586570fb70f54052890685d70f4c17583e28ea70944109875301951f5e37c84cc8fa31d5c3a784ce8f9b0f4c27c86808f930f3c203415382a60b1a3e2c00d001200ca29cc53306c214e23ddc08b02111ede2c1850a8f6715cc45147af815223c44e047ab890202f446343df87be)))) (q (q (ReplayFast.packedGroup 6 0x1ffc0428081009601ac02681c10a1a144412b858f0b0e0c0418d88070ade0ffc1d884ff137e0b94223880b0a2e28742eb4447918e188c49440f7810a02040cc8b3e81e7204c07987eb01ee202c4d983258de21e0449086ea81ef096c57340f381ce204c4e2808501060204033832501e61fdc500880b01ee111c06d8261038603d40c98909813a096c4844a0180d611fc50083fd05ee00bc18d88989403012450084390041280602487178bc2099c01040f381ce0ffc4df85f70e2e25fc079880a864b039c19283ff137e17dc38b88c7101625fe4bf85fc918f292404a88c6864b004440980e70ffe2714034806700d61fdc18d848d0bee01d41eb83251016142c2b886150f06251c4f787e713ff10e44fbc2670bc10c9607387ff0fee12343f785fd0eea1de44a3893b0cc6173c1928404938b039c3ff89eb11b60bec50a8313101610dc28283010fee1f9c0c9825d13861d7c3ae89451286232c3f585f11026123438d49b388fe039c3ff8481091a1fdc079ca49083e178407988c6841f039c3ff804b009a15c42c785870ade201c4af89b3041d1d4621680da8c170214041804b0092182c165445b801e00fa21dca2f0c2d0c8e24683cf13fe101214ec57b0b59039e07383230fe60a743f78425885e264214ec43b0c92202c31c88130c96201c07383230fe6021c0418b490eba239c14e87f7083613bc24089e510061bc42fa87ea853b10ec32588070c72204c324880b16921d74473806900ce01ac22d849700ea0a7430b857314010a76033806900d610ec31c881308b6125c03a84a1093e1924405864b100e2d24522875f124210944078813100e1ee403b878d053a181654f84ab945a2a9222dc3230fe610ec31c88130c92202c07b84330fce192c4038b490eba250c034806700d6116c25d807488b710ec31c88130c96201c3ae88e713ca280221dc425101e021c04180e709e610ec255881306461fcc22d84311016120421987e713ee270a21dc3230fe6116c20d87f70862202c21987e7010e020c07384f3090201a4033806b00ea0f5c57b40e786461fcc22f80e6864710ec1918087010601a4033806b079e0f443fb89bf00ea109c25384ee88770c8c4e2843f101627343af88eb0875137e30c8149080d10ee3a888130646271421f880b084e1fdc212880f010a020c034806700d6137c24f84a1092e01d430288070c9610ec50385d28877021c04280830ebe1d7449088e70bfa18042a182770b8610ec16346058ea2204c191843f101610f43f784270fee1814212880f0f7201dc3c68b490ebe1d7449088e70bfa18040f98ae90ce2242c51644df884a203c1f184df0646271421e87ef084e1fdc3a88813087e202c30287b900ee1e3451888071692233c3af875d1242239c4a185fd0c02185430c840703e62ba42bd8149116128c63a88813064610fc405843d084e109440783e1010e0214041806900ce192c4fb86730ba6039c503c257059217dc15744df8ea2204c19189c5087e202c21e87ef084e1fdc212880f010e021424084df13ee173c5a48321100e171c202854313ff194438949f7810a020c3af875d1242239c30089b90c3127163a888130646109440780870106020422d86490c96202c40380f7137e13bc24089b107ca02744fb49b18e0e23ac38588e70ebe1dd430a85cf0b3e17f2302c425101e27142fe87750ede1c2c3558323010e020c034806700d618143fb89bf084e13bc24084a700ea0f44228835f07c5181619183cf137a1fbc21e89b10c0a116a4e2c425101e153c2a5880712c6200a4dec2ed07c5267e0418081009203f407d8095007d1d4631c8323084a203c22d843f087a202c3f78a07100e1c1638485ed100510ee14a85710c2d0c8e3f38751064627fc40543238ea21c1422d87e7010e020c23f843b09e61fbc24083cf010a020c06289ef04b21c641918a1b04ee267c45a490b8af61d0a459c94311ce242a382c9bd138a1c1451887ef0ea20f3c3f380870102270c405847f08762d2c1a3834505ca0c044594a318e0a2d2430247058e0a1d463fb8a31101619243a84b478f061e043858b4392420f8c5a0c5fd12f30b944bc4a318fce2d0423181d3084a203c033806900d601d413e8a4488c70f4450444258c86118c043808308b613cc2408a31084a202c2f288131686097c3f3843d0fde2d1c5a48561100d2d2628b85ce968f1d7447385610ab6201c4f288029687109440585e5102628c4043808308c613cc24085610ab6201c40188f513c929f62bd889c93af0bb41b444258bca116c21280870106118c279806700d6275a518c0870106118c279845b00ce01ac518880b084a17944eb4a318bca118c3078277010e020c279845b00ce01ac2f484c9084e106c3f381d30fe5118e23180e683a7097c0e9416582ca133a50ac08701020bec1a049b387621fba45bc54513651d46212845a8c170b24154829288f70f5c3a88b1e88cf239c49940f79362119c05e860b0ba61d7447389430ebe248423d880f01ee2d2c30a8571116e27262a185fc916f2d2c1ff806b116e13fc17b892d8636142a45bc7f3079e1e2420240f788f6203c4d887ef08ce02f430585d30eba239c3af892111d61ee4043808500ee1e342fe86010a8607cc07b86190c2a05242b882150b82201c2bc8a150a9e22743f98ae9115d03de23380bd0c16) (q (ReplayFast.packedGroup 6 0x22c24c8c2fb12cb0664282400f801e2ce2453c00f114d258e0078adc8017003c0054009801e0022006c00f001911d60078474929f003c4b24915801e29522b4c00f0ad123de00788f6845f003c11748c5801e231200fc00f003d0bfe00782fe80ab003c02a4909879e2bbc2e948db8b120c4428748d190ee2c7c44b48c78bca17a443c4725801e003450c46d7801e1b5c26084bf00111b5e00784c1097e002c39286d69183003c23a856e902713c427a8373016d203e47a8b1e901716c459247498e921692403c00f08d611bc02a480383e622ba1fdc00f05f6264427f850507f60dec100805486ab0e5c17083548e23066438845bb89e216ec27747ff8c962cf23fbc17909e91fce22b8451028e2c1a3f7c15f09e51fae00785bf0b7a08ec1e28a5511ee183a069c0d300d91f9e1c78a4c8f8b0a6c12a47b99526133a3c7c1a5037d1e3636587518f0218723a3c8e70d56186430a8451042a0e1c4d547318906133238bc3cf0e0b2b842fe4023801e002401146ef819e00fc07e46df81a2104a315c91511691836007800b001a002436f41c3807a070a23fc2230097003c02543ef8b921bba110c259116907de1e88450831f1d5c3a340f780f6293a079c9531181039e2b18acc81ab162c1d2408780fe2b52042c41b1565020e10e818e810306340fb407781320352035c98900d3003c004800d00161ba2026c00f0441012e00587c48093217444b890110d5003e025800f04b21f9a007c04b04ae003c3f780491516202a025c00f0fde012440589eb0fe6098c53b87f7079e021404081c303262a2c3d787e68093003c3f780e70ffe012c026806b0fe6236c024843700d21fdc3f3899f1212201c401856f13861d7447389cb0c1901ae12d80850102174c3af875d11d622a403581930386141413082e514521f9a035c945001e1fbc042808300d6091c12187e7013a09dc13080d7147e0b0203ac2e50a0501ae4a28a1280d3003c398406785f60ff2024c3ff137e003c53f87ee805f0a6c127400f81ee0c74034804b00d6013403b83ef00ea0094007899f121215bc2cd863d125224b2007c077010e021400786470b8d003e03b8807001e200c0178aff101d00be2a280f2801f03dc026831d00ea009403b8069009601ac280802f001e17d403381dd0be615c41aa8540805f11fc024802f140e107c38b8a4880cf039c3ff880707620fbc07b804d063a01d4012881300ee11fc033806b0be6131446387f713c2253c595407581ce1ffc07b82f70fe60fbc409807705ca01a4033806b0c56191c31e8807101e0ec40798545100617cc03a83d10f1e0d1a315c92700ed0fbe5798076868f121c2664077901601dc40785e5102618ac1f78807068e2d221f7c3ef101d0d1e3ae88e7101e179c1a3462b81ce1ffc2a1899f1212201c40183b10a2e2d242b98aba853b23ac4f440779016021c04280f30a8601dc38289de80ef039c3ff880b01e61ee403b878d102627343af87650eba24ec490862d11ce2a6c31588070762153c2a885170c4223443388493145a2ad414e462b9016204c4e6875f12422a6c3ae88e701e6150c07387ff0f72021c04280770f1a17042b889630c2e185440182a10922124c2a6854b116103de27f899f100e03dc405851701ce1ffc1d8804b009a24242b788030a862d243b2862d0b4a15cc30640f781ee1fdc4df8b3b0fe613fc4cf8909100e14140c9806900d62bcc409859b0a1a06b42f088030ae6039c3ff806900ce01ac21687e70152096412386c911ce279445184870ea21faa07bc31d07fe14144fa804b009a13fc4cf89090ade064c035862b06020c6c0088a010fe603dc1e787e70152096452e89e7048d18ae034806b0a22142c0d6859b0c561772503c06b0026062c18d851093eb039c3ff84ff133e201c1d889091006150c405851713ea204c2b98a33139527d6025804d09fe267c48485e50add277e40385870b81272e24689e49213150c2ad8908938b102c46b89548043003c010499f8a861584484c0f3101d234607387ff0f06188439687b900ee1e3453084d30c2a22bc58c8a7c8c43124449943478bca204c07387ff00d2019c035880313ca121c2f48074841f10ac1a340f38c4217f43bc86630eea1c2c468825701e61fcc07387ff0bf609643f3899f088210b410787ef0fee204c4f4848d063e0c8a468c25b10151886310870b0c471dd42fe46218c421fac31180f30fe6039c3ff87f7079e17c440985fd06461dbc3bc867d0cc61bbc59546238c421fac035806900ce03cc3f9862301522c543a8c5f700e9188e464880b01e61f9c2168267133d1886464880b01e61fcc041808104fa180c3ba870b0d9a091404e80a90fce18841e787f7085a27d2310c8cb032623441f1460b84fa2c2a223c0a904b20912107c63304c6182a07bc049007e020c040806704ce267c3a880f481e7271407980f700220bdc10789df101614140c9890907f9083e23f8b3b140103de07989c50fde17ec03580f70636142c1078af31015083e2c388070a2e096c10740f7938a03cc07b802f0fde17ec1ff89bf0c42202c12d84470a16161c1078517100d188646386211251111e4e280f3088e142418087ef0bf6039c3ff804b009a096c2e9876512fa188c40383b10a2e0cac17284ff136717b42b74623810e02144e5444781ee00bc3f785fb01ce) (ReplayFast.packedGroup 6 0x23ec0e183c302de01540668b9f061a0bcc1a085b7172a0b2c0ad813301e916de2db850a819b098405780cc878701441e182f9129e2f3c1a049f393e61f225f9c3e517e30f441e7886097df06ac28840d780e601bc11981c1009a0b02066c0cd02de035a19ec4ff067e171c19e879897db0f4443c400988260344004413f8c1620e209ec8ab091e21b200ac13f027a0942006c00d00292fae223881497d3152c2a68674978b25b41274b9582de2e52535ca6b110100260048bc497cf027406b4a6b906621ec43e827d04b629aa1bfc00d06fd2c6e12d89088d671acc00d46a18c9e195c33886a1039609e4084827095f700b40148b1b0f8d260e36589828dd323140ce8054891f123c57d437f80121ba218fc3cf0ebe1d743b3893b11d6250c3318a6113c6299c3e4893d099a133c1bf831e825f0b0c16489ab040604bc14945158602145218fc13d01be03da10dc849063e086a5bfcb7f10b12de6435882704be2de25f2c19d037506d613081b497c7223c13e883697c30d8c26642e3861a0b8a342c4330d09273e1d189ce97bf28742854bdd8dd620ca5edc28904620b024fec16f13f92f66170850a976f164c1d2499b976e1772005c99b001528be517861497af0e741d0850a8437219c59d8404842f086c10b850c843b087410f850c97ab21b4110882897932f2442c4bd38c922ca25d9c85f176621b25e8c8490ae6211a5e7c5090b812f361538bcb8736013417f850c806b08942cd4033806600d42884bc5801a002c5e246e9801600d43744a4d8a22142c111859a8dd329343744bc98ae6215a47ec8fd11050e6e288847f0a150e5e1cd83970a150e7e286839f0a212e3e1c884f48d8b1b144a74a9195221862458c231171d1f4e10084ff06de0152100c505040213fa3d3c7a70fa620044584bc786f615ba5e2c035006210625e1c827142709645094bc184c623525dfc0a901dd2ef61338726817704d405d4bbb81522c3a5dcc19d0a0129e653c8600976f09942214a818ac629a2245c051009e15ba167c48b091e19fc3308701059e14d4298818715012ed6063825282cf059c2674b4191d624845a089e88b0b192c11a85570b0a16fa1e5c5c5079616fa5d9c9c710512ec64f7882881730dd405c4baf846e06740e14bad887a05c4278495d878625725d5c0ab07c925262bf89488eaf0f4422b45e38882178a091c7570245119e24f8466940f04d45034a7f802629fa3f5c64b0fd523061e889c0881b0dec460435f873a1032167c35f059d003e101800e97532b8451d41c384c2070a5d3c5c7067e0f22546ca8d10a127661ed89d894e30ec45384ba5947625644e3462b815209643154a8b84ce2a2a5d1c649087e178e13285e29603064c5804ba1957e0f8a5cdcb9b104d005600580148e931d242fe46838d0e1a0a5cfc18b00652bf614d882c83f707ec0ff82c68e4b031c0528afc85570aac156872496d704a402a4b5f94762d7c5b5415182a2056c07d4b9d846e0b025cdc85d138e21aa5ccc2ab0c512e5e0bb84f2972b09841644b93819e00c20c7c18f0f912e4612d825083b7076c0c8415382be054a36dc00d0db52e3e4d582a5058d2e3603f807b09a92e2e13e8834971309840bc82ca970f0a9415387249317192c0bc898a8c7f18fc3074b8584fa09b24d2c27d13492e0e4b486168e4b00243924b81850618025bfc855076220fa5bec3a10b352dee42d83cf10d12de606282528a2727942b9851296ef2cfc0d4800a96eb075c0c84b73950219fa5b8c88f0ae6225a339c64b0ce52cfe59f800a898f01cc2634b6f8a8a169a5b6c6f116da20d204cc09900612c1e5838894915722ac42f4b6d93ca20da381c0b5140107b62d681ed0b491ba603487030dd1025604a803096d728ec41b4115822a01b228ac1a70a292da613e827096cf0a6c41d4b6590d60884413402382b6008a5b1ca3b10712d8642e83cf10d52d6e0388b5a96bf177c41a4b5d905e031440a47f78c721fda2e1c2250b852d6e03982ae969720e44438893169622325acc83d112e2d4437542df86da0b7c0124b579072221c4468545149d2d56137883896a7038c3c84b51911615144484b4f8c1620da5a6c371079100560048014881b103418d4b4b8a8a1baa59fc1d903212cee42c83cf10cd2ce641783cf10592c9644b886b091a2202585c89110ce123443e4b0990da27a442f4b0790d2123443f4af786e2009206dc1550132036a577c05100a60a4a56ec64b0fed0a6614b829911391b4e00586d29597192c5654ad586e20ddc27b4abb87fa0274482824493170f1c4c54aa587ae120c202442f885e0fea54fc1cb032d29fe0cc88c294fb1044209831901a2008a52ec59907491d66080875894ab130425f804a949f09f4375877b04dd293623f851094931d9c33184d2948b13dc25780b6947f041404945c38432170a369c009001a1b4a519c5930b22008a518c5870c6e18a250ec3170632286600480348dcb0034004800b0dc9285602a82fd07e9281e028812d016e13ba500c433100e0fe24fac5970b32008a07cc26102f203e24f5c95109a124762bf8b088ed310c448e46058a1a1da428844ab8ebe1d7449088e7156e12ac302857913cf126c30a4605853e1812255c75d11ce2adc3af8921153e186449c849d0955277e0d28190937f066c28049ab85160a2402a499f8696))) (q (ReplayFast.packedGroup 6 0xdfc235880703aa26ac13a41558836104418c841302aa0fd41fc82fd140e015405b819b029e2dda0aac46b100e26ac0cd81d704ea05545bb49c5907217dc43a85f5110e17c444a85eb11261eb43ec888d1012216c2ef83d10eea1dbc38588e713ca2b6c24d849d0542227434087cd09f624d4329411391020ec4447410f891a2712019c10f0065042e08580328163044c01940af815e00ca04bc0b10065022604b8032807f02240194011802200fa522c3d105da2652096c46f15be04b45224c37893203243e44c3590ee2204241886a957b2f0c42e47b9968e18520a4c14910451dc60bb8abc8dff1c2c36683eb0ee2284a192c19f064a20f442f8829174a21b2192c5fd0eea2834192848d105e206c14d8259049d0c962fe87790cc61dbc4738775186a0c943dc86fe941702a412c860a835306a45054c35905a217c57e8c34864b21b4192882e986b09f4548477f879e1dfc2e94bfd879e22ca4b7c3cf12de174a2c8c59106fd0dee1bd82c5058604c40fe805484370ffc265848304362c2a18fc75d063e239c56c4b3b83e61d3a10dc5ef10e505264ff8bbd18662e8c585887d043623ac39587070e162ff4448886701ba1f5442c8b3b029218f44474149928624044738a6112aa2b6445984cf029203da10dc265043610e42f0421b977a219c42c89e917fa18f43248859177a30cc585887d111e219c5458b410e261cac10d49ad891a1c1c475870b11ce22cc3958a6114be2b644d64c338c662ff24b0c961048530c618b840e985f057c5e54c2d97f6143a507ca0f04a50d7e5eb835f149930ae18b850a9853217c43c87af1051309e14d8a34984b01c40b984b3102520864108856948b291427849d38306274a410c821118221c252ac1a51199187e52a859b00e2187a52aca5516f9267e1a6899e8d2f1a5c0764c2388e223da610c86d07ae21e257ecafd10bd307e14d88b48137026c0194beb97d620b24bbc30112ed2fb65f6885e983b05e432582ca92972d244a58666983705e421e84f68c7f11b431f468984e61a2422b4c198c86183a594c265126d2bde3248442866f140427f85db16520cdc5f7833c8c7718ec4934a1f866a2bda371c4b5096e0dfa344c6890dc5004e00986049337225c44188790bfa287c575435193360d4260bc15f06fd04de05a813707f130561318a76898313041bf4c13890e28aa059c0b30065304642f885510a62dfc1a349598bfa256458a4ac1958217f25cbc64b172d303e18b8c0d882212bc207c415081e104250ac8071429053e2598413029e13ba1ccc39906b1302e41485731041057620a841102ba0e6e5eb839a981317f444b4c0782ba2d12602c05508f208dc5c44c038a1a0e7c2cd4af98832104c1898448946f057c51b47ef8c8605cc3f782c4959f15cc446494d87ae253253ac23d0375234644a882510ea20e4434849707ae29d437845598ebe1d7449088e70bfa2344435436b8aae08f40418c030b0622542e08acf033e142c1c883c90786254c414886d04ba03142e98af90eb9020e2c180530ab217041b580829807192c60140838bea020c2a04c038b06155c59e4c0193560a9c163408381062b3a5ffc179087a06d25fec2650bb92fee2c5858906fd111627984f1078e11125fcc64311ee0b122c8c59100d52fde4498a2f11292fd647a86f08247121c5558ad902452fce2c3895297e318d42588628917b22f43b54be1818a22d45028b2297b30f4438248d7963e235c591494d892e253458f4bcf8b92248436085fd173f14942284b59805200ac1294ad98c2a085430c493184c224c2536c54d050617fa535c54b0bf928665f083e293e70f5c24b8451080a0b541a949b18fae26b607b84ce8f5f0f443d7476d9646125c3b6499785f6080423a492d87b213e4365492586021c6a455c9f30ba50dde2118313082d033e1b8837709e500c6219896a80170344067800b0061103e207815d07350abe49285d082a31fe42f78810824b248447583d10c0217f41f181f3024a0d9c33880470e7e054415786ca82a323ac1f18367126a054432740038006022c3ab8ac90dcb0e141a940f3835a03ca36dc1cd04d91b4e44b848710ed183641e85f710f116de5ec83971259154e3c18a0d0ed5142643183cf10a913b624b8a6687e322ac2f78345868a2fc442843578dda21821a2cbf114d9085e10b8996868312c427642ff890e284217cc56112bd0b861f0843915b2264a157c4f90aa505462a980cd89f61b2a012c337004a0c6c1f88ade80db20f44178833135a2052034c2e100970e5c1ab400d807a09844c0804b086e10ac21e800c80970d140a8830d1431003600682ad179500365d7803d04c226040068069054e01b2006cbaf007a012c2f183c304c2260401a80cd06820b9403685e7054e00dc5c3860d0db61b9400686d313d212344d840cd84c200f428482ff03820a9c11b806d8096178c01e8a69078609844c082af02de056c0af815701ea027403680af00aa23ec17c834106020be427f87d312c60dec22e8735019a1d7c3c08b6d139a2252066c73511d624842db8b5914d62db45f9878310a2214c4a38aa480970f0c01e826113020ad40e081c3009605441568441087a19340ce88fb019a2e7c534c30d05e60d0247dc055114e29a22dbcbf310b50f0e01e8261130208f447d81c30096067401e823d04c2) (q (ReplayFast.packedGroup 6 0x1144001810700c20d4a138c95b0ac223dc280860f033a24520ecc5d30ebe24844b783670bf906fe2498b19099d05962498164824b23ac0928b148313029412341598d760682044c0b5114e13fc17e82f708ee0152042c085112a056413881c50112062405181bf08261b5c31283a4837f07644fa850b074a2872051c19913bd02260448085112a17b44438271039a073c0e582690bca028c0ac888d16961dbc3bb88930a8a17bc43a826904fa1b7418881bf04fd0c460a3814d16a909fe3d687d9101219fc1ef83390cf906fe15e87ad0fb22024242838d070a0e0443f85310836172427c81bf0eb20da41728201100e0fd2138c08904d2021444a85e50bda22345a5876f0dba1ddc15e8893110e15142f7887504e20bac0a68b69089e09fc1c6853484ff223444988870a8a09a43d687d910122d2c3bb876f057a1b745b4844d089e0ce429b4271831209fc138887e84ff22340ac80a302aa021444a85e5112617b444385450112243413f82eb8dd61dec5c2427f89620a5431c8c2513ea18a2138c88d02b2028c0aa884b010a22542f2889314e202220c4c88d02b2028c0aa884b010a22542f288930112106c538887e814705644468085112a179444985ed110e15142f78875011217f43bb876f0146221c42d83d10d5611441a6834b069e114c082810310121f643d689a9111a224c2a281890cae1d6433f81e304fe08ac0fa81930a0a14041bc856e831320243ec87ad10b60f4435589a909f61ce42b8850d12a630ac0cf88c303260622051c88d010a22542f288930bda221c2a285ef0bfa1dbc35586dd0eee0af43ba870b10b6056443a80890f5a1f644048311014613ec0e785330a6e15dc227827081470af444a85ef10ea22342f288930bda221c2a287ad0fb220240518757020a04041cc81cb039a0bac242838d070221fc298811909f2212c4eb8758873314d429b85770aea2dca051c8950bca224c2f688870bde21d43d687d91012113c0518273052e09c6138827f133e0a0413840a3869a0d3c0e581cd113a267c32980a316290c4604288950bca224c2f6808904d2051c0a68b5682b3223404288950bca224c2f688870a8a17bc2fe876f0d561b7443a886907ae02243d687d91012056427c84fb0622125424c833989f613e436e827d037e04140ae431187ae1eb43ec880908a611440818105069a09f40ae41d785e60b8a0dfc6ab0dba2da4297845682bb195c329867f05321b6a0acc87510d20f5c38241198626108c6064085810a216c308808904d21eb43ec880902321444285819f034e15c4451829b0f061e040d9870b141a251c49086b90f8a02f40ac8887149a2df45a587cd06fa10642f48869068a21d424b847b0192031c27d86570c9e19fc39b81cd0a3609b411f8a6706420f9a08cc08510b6022413481190bce17cc5db8191112621d414d8b6304fa309c3ba876f10fe1b344738447163e1bc441288690902109c36f8a1c8233021442d80890f5a1f6444688870ae6046418e83130a3621a439b83cf0d6a0c34188829b11461e0c50687cd0d0213ec327815d007e095c4b28199034a0ce40df4119911a221c2b9808510b6184404482690f5a1f6453f811907fe0c5c461803f03260a6c45187830f021b3450687cd12421ae43608a13169617a443a83d10d9613ec329868f0d6e075c06587c5033e06841038c0283af1274081845882bb18445e281b30b36081c0d04119911a221c2b98301011209a443488a30f061e044a3892109da1072042c1d7010a212c0448269111a0a6c08c830102ba221c2b986170f061e044a38921073221a454c8874898b2acc23680b512d6229c50a8477937e025a0aec8690be6253443a411981120a6c308886904d22234288850b1132067c2b888a30f061e043c38a0d1242198c3e28221017a20940ac8119086621fc5838a1082b3179c5b18892823302241348a4d169601c41cb85e90ec6025c1fc809b08ee0462042c88d03ae212c04484d909b6057444688870ae60224451878112421e0c506829b0c220c6418b80850a1a0e940cf81a506fe093c069841302b2026c12c8097104902162cd871100de02241348b4b0bd214fc20984c5010a02cc4538bb9142914fe05e8b9304a2096441244db81122234425841b10fe136c39986f10a3b1e1c3318a1089b72234443857304d2268c5a544d98bce17cc449887509b2106c43f848714e113660c885f310ea179c4498bb709b210542098a1d0966309c43f44d983b228cc5ef41d980e230c4069419183320694280853f0321075e0eb815510d1075e0ec88870be61844044826907fe075a0ecc61102aa21a40ec842f160d076644689e50f02248428e808904d2076420ec875073317a45a541d987fe1844134844b03af0fec21b88d0811320e42fa8887111a17dc43a85f1112a022443484970bd6224c2a285731456224a0eac43307f225ac04b4089938a02240aac41d07f5022641c85f1112a271444685eb0bea221c2fb88750112075443f40898bea17dc0eb841b03b2104418c8b8702aa02220ecc5f50bee075c25784b3170e0dfc0d4808883af106c18b896b0ec610442358398835307640d441d591be224a044c41b013212bc259837f03360fd41fc82fd016602244d5805503aa09d20cdc46b100e136426d88b08133106c20884130632026404a80d307f2) (ReplayFast.packedGroup 6 0x17ec42f8bbd105202a412c8bc1080a21e46148b1503261c2c28087750a863022214c4350852110442f83f110da20a45d28bb3107a1c1c2fb89430e6a2ec2318c94f0aca1c0a306c46f1189173e219842716f50ece0bc8c1d077e0cfc2e283b3001e202a1a0c6350b9e106c2d983408c1703541bf45cf8c6a2fc420d890d0682056c1df8bca8b431f643d6889e8aef11dc29b42f187620bc22a9cbd7185d141e12c85530de112964908a3a85a717bc3e542d185a20b4a221c053009e11f221fca950bf910162f78897059e17dc0a4420997820822170c3a9090a1332167c89705c22d4444a88ed0eea0b3c44b436992420b3e2fa82ce864b173c173c8e50b5d0b8644b897f11290b3e51d883c857b07fc0998054841b177c43d420990be21b44278883112204f457f889716821cac50881658be61cd20a4c06d04fa29e209ecaff161a222c44888970a8a04f43bc86630eee0af431687750e1603cc4418149109e0ec42d5891702ca217c49a8a11041210b441487bf11821832104c88310221ed43f0886d16121cd439885f7059e01b4104820d05d505960a480f3027a1ddc316888b1122225c2a2884f1106245c1d885ab04521dd450689ff1052007c170825904a6067c13181c08293050409e87750e162a2c60a8bb28283098c4ab413d86d2222c2ef889081e72c340798165028221b409e85e510d504f60a080f302ca21b409e85ef10c217c4319806d11b217744288a8b04ae23bc40d414195e605942b8813d02922d4444582e701e6098c4ab814110f217dc2868a8b06490b9e57988fc82930594173814886d32bfc44b42e78bde17a444b4149827a03cc0b2814918420fc41eb843513f221da0a4caff02910a76533829d0e2505262b880f3111221dc61a850b0602101438986c108a214ac4f641418906196209ec263126e03cc0a0816507e2052448985e111161f8442788fd10be21b444b84430aee15d41d885df168203743ba87130e561c2c09e84d5175603da0a0c16513fe2bcc1318829126e059444b8b5101e621b42b885070a1903ce5de89190ae20b9c286891f12a60ffc0a4816501e6244c44587e11022213c47e88971052217c2bb85750762177c3ba87790e16198c50884d5028219dc39188c109490b9e286863d126e24a4079426785ce0da20a4c88502ca224413385e5111e052412c85ef10e605242f8863300da24a4477885884cf179444785ef10e618c443e814910ce120c1eb85f117c60ed450187130a3e2a220b2c16504ce2bfc447426784ce2f240b281490152221421f85f70fc60f444ac8b150a3e2afa21fc14904b202a42fd806d17c62d3c3d7829b0d9a2b0a133c1650faa1ea44028149110a18443b488fd1232219c585857110261ad20b2c16504ce27fc5e4426782ca099c39381650ae621944fb81650ae62bfc4448611088210fc5e888fd07620d420b2c57302ca2c3443d41658ae62bfc44481650e5a1cac38586fb1242182c2fe85710a8616842cf84ff0a16257c172830106562f42305c889104217dc5af41658ae62bfc4448611181615e42bd8899179202a40b2825914f2182c14282830a9e1e9a305c9590c161c4443848998ae6098c48c895710ca2f442468a109027142c4a389248fcf123459584cf0b422a4c31147e390e615cc43847bf883e10b442f882916a2282a3d7c27d088d1dee44188fd1145068e03981a3167d1d5e24a84990cfd1ce62bc849b0f39092e482824a87371f8c215839a8e2317dc03646ff833a06f236fc1f904e91b6e2588411171e204a011c225004518c631889268daf267405b46b7903a02a442946b58eea1e0c55589488cb30f5c560852b0e0918ee2b88a2e898318ec3af44bf897e130231dc3d70d951896325823d078e171a30fc8070d0916e61eb8b308a5f05cc32585b9078a300223bc4b70a5d08d631b8477046914fe25e84b906fd14de3258bfb164208d2297c2ad146108d65fd837f046a16fa26fc41507371044068839a87930dcc1e4400b862e0c6400544db887a2cd226cc4a109bd11de31b8587137616f222cc41b06321042227c283155e17fa226c25b0295107612d8385850a0aba19bc23d167a170432587e684ff05e4325893081872fec035406d80da20b41c2881504fe20bc5ae8b390fd21efc0548259138e1c1c38788a912861a64334825304220e240618a1302fa196213fc27f15fe20ea13fc27f0a22067c285857104c6244c41e8385066e247c60a801f130220cc41b882b07622054036882d015209640d98a79052a09dc20e8501118614ec30f441d83262fbc50982c10d9e058c335427f870a0cdc60a8815106e01b441683171186064c12c8a130f5e1b34418877504fe17f21efcb410e550e161c28b2910750e1619b883700da20b45d18a8b04ca20cc41589130e4e0ec441e882f06a32d043958b2a866f291c036835108522ce42208815105a270438587750c8e18ec41d89c9066d0d460368385087e10b43238350870b20541c2877500da20b4054863b107617f42a183df0e1e19a4036882d07cf0d4c28043df80da20b41f582e509fd0e16036882d01521bfa036c9ff178220dc3b4826315e6255c48d883d105620bc419848d00da14744f0406d8c2215c4285850d0602067c0364381893e24ca1a9c19314250ce64738aaa84ff17a441d85450be620d2001c3d108a6))))) (q (q (q (ReplayFast.packedGroup 6 0x20c2047c041004e1ae445186f105361dac572814b071a1d4c032808f011a1afc3658a6504e6079c4a04351804e2b6453089b0868309b4139812114490c8e1e8890685ff18e425884f085a712bc259837e84e32c8c1268b1e847705e426d419b82ea0b0202ec16d0166042c09c402d974e183c11d84748057145c4ed4027804e1d74454802b16b1009e01387d90ba600ae013825b0fb100a652e8042804f00ac3e780271286066c01487c680571da40cd802712862bec3e14027804e1f045e98707004e1f0401585ef0c661f2c46c87c31182178c3de402b83361f1c3e787e1091a00b401587c314ce1c6450d805d126e095c5ac405d80821f0c383819b0f8e0f3c5d587e1091a1ca43b7805d0f1600b43ee89e9064627045958601099e0d8c59d402b83361f1c3e787e1091a00ac01689ff150a1ef2014c029005a102c58e848d05a5009e013827113fe1ef2138caf30fc2066c3e38271091a1f3c3b4802684e300b40cd87c700562a12013c0270f7a099446a8ba30faa1f3c1d8827085a70b4c3f042718f86066c3e3893712261f741a887e081d71cac2664027863a066c06e802704ae178457b85dc804f1f0c0cd87c7079e009c01480a901d61a544a1893c83370d043e5819b04ae2bcc3f08b590db2198c13885db0c8e1f543248c150f9e0bfc3e043418bd21f740cd825716b21b54252871084e3066c12b802b004e00a420f842d0f862eec3de419b92361c9c3de87c3015200ac013802904b22c3a0a8c0410bfa1804228845303e60d840908ad080ff114c135861880fb109c3fb407b87960e442e240798a0a0b744614043897e29f201dc04115321c4c47589210c0217f45518ae91005005e0208017150600ea020c1510fea0104404807900f6010c4ff87690fca101406282590d2e1cb2021c1510fea01f44068043008220243f8807f0ff217dc3f484a504fa0a6c3c0862b12e21f945d187fc80ff05443fa80430082202403d807f092e26143f28ba30ffa1cc44f5872d0ae2251c3c48a9882a301044048151123e1ff20a8c07d101a010440484cb04c6246c3f88151080a10b4396872b0fca1b3449085fd0a860f9a0a8c041122e202203ec041101224dc02082631011010e408804115e62022020c151100a01043f6851704b617443b2862d157215c43c4836a808301f412d807900f6257c3f8804103361f92020c041033e096c17387f5008627343fe875d1152094c05e8bfe80fb05444028041033e096c03e807f0a8609c428b87ed0ba61d943ae87670c5a22a449f85ab04a615c405e89530fea010c1b687030ff90b9e189839a84e3150c0a8880504b601f403f82e70ba10546138864b06ee20440a88587167905461388377102205443f88041033e096c2b28631100e1f941a087f506da03144ea437784e205443f8864b047a256c198880d0082067c12d83770a86253c0bb85d30e9a1d7413b88a9058e0a5412743f78ebe1d7449088e70bfe26e430b43778c9608f4020819f04b62cf419f85c70ae211fc29787e9053606ca198c56111ee18fa0a8c25b0ba609c4020819f04b601e403d875d0ece22a449f823d0c96256c0a8802f0fd226ac5c48bbf0fc90546138864b047a1d7c49088eb102205442f2880d162a180413b8b8901521f92138c7fd04b611042e940ed847a09c202dc23d12b501165f2861e808303b43f280450ffa01043f6825b00f201fc2e987650eba1444286897d11ce0c042b883310a2e20144ba805a81db096c03c807b01da1fc40cdc5930ba503b602087ed06ee1fd402287fd04b601e403d807f0836270c3b2875d0ece25f4473893f01de03b404e80bd121a1054214841310220c0418c84b305360cb41bf87e905ca066c1fb45938ece24fc5df4429921a104c21488108b230efc1bf446b88d62b2a262c6390db510a6240861886ef01043f680450ffa096c03c807f0ba61d943ae876712fa239c49f836d0fca234c1988517100a14344ba857100b7204430b8059852a09fa02bc4330989011602087ed04b601e403f85d30c6a1d943ae897d11ce144418083310a2e201428689750ae2204445184870fd217dc3fc404180821ff446687f50087181431a404180fa016c02c8057008a010403f804306ee20142868571085201c403785910f4e166c4e687650c5a16ac2a285e51019164612d85e7101a174c3af84a50bea1fa2214c50d085220042c9859088530ddc402850d0ae2096c03e807f0a222334180822f0fea204433285ab0a8615144af880d0fe217a4214877e8ccb096c332874a8f7f2fec286437792ea204412d807900f614342b887bf0fca174c3ae876711ce24fc30a836d01da12043fa80bd06ed109623684248f7f236c1e14723817a2e42381cbff0fc90db612d807900f60db2322c97907c518d612d807b00fe29242e94605890612340a84459895e1162220c7670cc62e32214c4970ff110165c687fc86db031407643558aae296c2c185f30a820db41aa87b686d701e403f833111c617420cbcab5032d0da60e0836a841308dc02a41c1961a070209ec1c1086217cc322813c8383245c0e08209178204f44488263126e10d442783e11326107c1b484ff0a020bdc0d5860486d3150c2f9899a838308245e0813d04c624dc44b84350872007c41483e1132607040cf80c504b2094c1b486d484132bfc44b84290412) (q (ReplayFast.packedGroup 6 0x26c0ad8274872f0e5c1ac474b8266003c03341df843a077a1c7c42f05f6257c53482e3071e02e2399c1990f1d04b6028841b02591cc62c185c08da724ec0df835089831d7c36089210bfa2e7c260407b8c6e161c03d408981120fe2362c8931386209a34fc94f1175083634f820c8c8b0b9445242ff884e05e417f425d903a20c412e8c1f05362c14251461b80ca1b1a2edc34b08a1138613084e0837f1d9c331875d11ce06fa284c23d171113b6325823d0d8a2cf21f4c969163d0f9e0088b9280772c3401d43e1803a00641f4418f8eea298454e818e80772bcc01d436194422842132ca6707de1cc203fc0a9102d00ee5e0803b05f217cc07985f700da26940e0403b80761e0c385878107a22d0a01dc03b00fe0f4432281c1090e2b6430a861907a217f4560876f070e1aac229814508821a7c37883e5041b022c08f810680ff070424383d10e0e1c2c35587750bfa18040f98453024211441b086190c2a2b6403f81450a420e1c03685f50f4d00ee1f0803b1516207c45c8259122e30544cc81650a12134c4a189f080770f9c10682651866070446a887d007617cc17c43e7841a099446a83e7041a30cc0e0816510f621f42a2803b13ca0be43c085f712422f721f3cbbd041b2f0443e820d10fa207c0e0803b05f217dc03684a50daa1e0412c8c1f05362c1455b84a280770f9c1e888450f462ef44318165119e2d1c5998b1f15b215c4285830109da00ec38984410d821ad21f3c3d1103e22e41f289590e1e150c33483e68b9b18cc2ed420d8bde21bc1e888b907ca1c2c2f687750419134e38386c90ee5050607b84d280932bcc30d82f9112e17344358049109a2f04586888f02821cb4394894711ce2a644978b328c37186c3b48af313fe209c2e68b2510d6225c06285070bee20ea30dcb0d0b9a2bcc59288810bee217403685cd10d62bcc44b875512e117365e0804912322bcc44b86d30bee2d9c5de801f10ba173413187330f06186c30b4733904e09643668a0d17862c0412746d3809221344478919123e2ef44138af310ba0be40a0872d0e1623020a0c8810da62842024cc1515e605044358a8b104e03145e9888100921c4c4758b9a82cb0594579873482cb059439985ef03822f0410d85f700da12943c087b282cb17b40b2421b843621f23a3c0a5015619da0acc59302b11cce43d88650e4f123424181c10bde0be203dc23d00f6142a324c2ad1729191e12d824a8bb30bf455d43df8af2110217cc9270c6618f43238649038221dc439886f05f2214c13183df151629dc40e88610e6a271c3aa861511d61cac3f343df8bb217d417c83df177a1adc40e89270c8e21cc324886f10860ec431e885310ee1e7c43880f30a8a177c3ba87770e161b34506862d07d6111c2d5825905da0a1414182bb0c5d0f7e49386330c921cd4430863d05f2214c437864710e621dc42183df1421176603689270c7a192443788770c66070425287810bb225c443045d980da249c31e887705f228ec3ba86cd10a62ef43d7881c85f3249c324886f0c8e18cc0a08917083e070443085d913fe007c40e887313020be403685f506ae21c460182591396067c50742f9924e18cc0e0864910de18f443b84a50f0225c2016c2f90059059e5288a6302cd1c76453871191ee3062016c5610c82039c47b8331005919960e681cb0cc91c0e0e7847e8dff120422e87348de71bc43d5876a8db7011c37946b5828a114a10dc21b10cd010e21080428d430c5c3b14697817a095234ac413140e2b1a0fec1fd0dfd004e0d280128d1b02f43b5461b8be61476079851c8bc7096c443451d959e221a289c25b14ad11ee3aa8618875f15342a58376875321fc4348b07090617bc43a41eb8bca2254265873303d6212c28e861483d721d439d86b911d6132c2ce80850f5a17ac2f28733107222542f183a9075e186c2a188a70a66046c27c84fb08f6144c0f5829b04d911ee32b847a8c3721d44af84ff10b60b941e883e28bc7132c39985e5112a1df430a447b8bc6186c3c086b904e510e65c9841282470f8421a8439102e207c3c8847b0e26251c490872d0f0618045c0812288f711ec1eb8a7316222c74247868d0f021e1c490866315362e041d587d08d1b031c4aa8ad906a2093421686cd0d1a12bc0c08243048e0a1405643518e5a0d4223dc3d708f61b2c34082a30e261cac3c083b506a119fe257842c8cef11fc1bb45a188520dda020c0410b4119d6020874e804f009c0208756824b009c02081248947009c02084a28ce3009c02086b482bb009c020815c8733010401383988ccb0104013899e8cc3009c4d64123804e048a32fc041004e1a8232ec04117d1196e01389d8800f009c003462f808218ba14cc041004e0a6232bc02700821d62329c02700822472255c041004e12aa327c02700821d1a043c027010d18fe0208aa68c6b010456b462b804e23c2302c02700821f7a2f1c041004e1d6a07bc02701ed1776013871c8b37009c02087528b27009c32e4565804e196a26dc0270ca512be013865688ff009c3274441804e010444e442d804e010433f44298082009c5164415804e01043304405804e010433b4065804e010403243cb8082197a023c041008d0e6e0208674871b01044574377808219c21b6c041004e25221b5c80715bd0d8e1b188a310650d8e53d81e79146) (ReplayFast.packedGroup 6 0x9dc0e985d910a5086617c8875036205e440e825f02c611b427388530d6e270c3b38907127e0d1420180e88363190c17c887502ce15c412e891504320a3c11b881d058e270c14a81b084bb0a4c3218155056a21cc17c887502ce15c4265860f0e2213cc14683a30782174c42187650eba145c31688e704ba16b430b81e78452289a0aac2b510e60be443a854306ae21dc32181e702aa097c40e8179043213c421e8b491085079e2a1835710ee1d7447381670ae217ac0f34357856a21cc17c88750f3e0a4c1c78517108622840338861068a214c1ab85d302f210f401e8bff04c22d143ae874d017a04ec4548285050608440a6435790a60d1414982f910ea1e7c1ab810a871f0a4c17c843f10e90ad60b382b5072e0e3c43b43978b6616d432585670ad223dc2398177058e13cc112815f07420dfa1c7c293056a150c17c88c910e90e0e32583830e210ad6325816705f221d411e80ed17f6171c43b852f072d0ace32580ec82cf059c159887309da0ad443b82b310e60e3c1e289ab106212943af816705f221d413f89c310390e3e15a887705260acc43982f910ea0e3c2a1894f05162b9c418438f856621cc32585bc856b0e3c159c2b310ee17ac14982b310ee0ad441882b310ee0a6c1fd42b58bca21e212ec2f910ea095c13085d104ba1d72159c2b510e20acc3af89210bbd100e05e8412871321dc15ac2b3124617d441842b385260552104c64311ee2fe416181770411059e14981668433190c2368473122a11c41478c0482cf0be443a82b510ee059c10c8873077e2f341c4421982ce0e8c17c8875056621e415a8877052a132c0aa875f0eca1d74491897d11ce22a4418861715b6186449c8bcd0af60eec0a58b911086093c21684a30806145c20089830656061416884fc82cf10d415982b510f20864439816702a910d617c8875056621e414a84cb0c9621cc0aa875f0eba239c45486170c3224e42bd814b1722093c21684a311c21004365842f830a06820b3c2f910ea21dc14a84cb0eba239c45486170c3224e42bd848102962e4425186ed02f213cc0b384f50866110a10cc2190b890fee17c887511fe239c56d85e710e10ad61598879052a0ad41c7c8730ac21faa159c295055220c42f28877094a1b545e242ad8a2e174210cc2f910ea0864159838f05520ab4418837f077e0eec43988430a2e179443b84a50ba90e3e14a8879047a21cc1c782b5856a2ab21c7c87905f221d4159823d10e60e8c10c8229052a1e7c43b838f0a2e210c1dd837f054e0e5e5788830871f17443af87650eba248431688e711522a7420e85af121624e40a582fb8a9e1682159c23d10e60a541598877155a231c15ac5730c2e1e0c2868a0d12e50ace17c887505660aa41c442b385f221d411e88730566086415a829510f208dc17d82a70713296441842fb85f221d41bf837d11ea059e17c88750f3e242c30c848109e6201c2e988530ebe1d74475892111522a7454d8b910296059a171c03303bd0ac63c1893b02a9097645488e705f221d4572825c85270be412d8874849708f460e4201962610b20ecc5650d5105ee31785ac82cf10a420283770d2607642fe87db06ce28a4065415585f2174c43a414d8ba61d7445981d90b41042e2e9875d1152239c572875f128a24842278a9b04a2282440d81d9160618d4455400580ce0c740e0889510be096c085814d07e200120a6c953062614440cf82230a7e106405e82530bd21b5452984a5112d0016414886d018a02a40e0889504b6134c454894317aa094c1088bb1071210240a6842d11c21bdc1848005034104c6062825311f21022085c06710be2fb40e088951052096c054885f0382241c44a40d984c202bc07a40c3834a066439982b10379019e4af854302aa10bc1fd8435086e2644061855b12c6059c059806702160a542f680d88217059c4af80c312c61d2c2ab855b05f60fec21a842f0a0a042c326813082cf257c061855705f60b8c29e824a826326440598067026205ea085c5ed0187264417d83fb086e10d421781550a0a064c100895f0a86030c2068067013a049c0858167016617c43e988fb0dfe0b3c14981df04ee0e3c3238892871f17fc3b788e70c2a22b428e41df83be09d2149c3fb086a0bec100895f01861034033899102ce02cc47d810b0fa610bc2f882cf02aa10dc09386ff0a860a5430c87830f02283449085fd16c9059e17d80c30a0a0c341c781af0a21042e4af82fb0402030c20680671322059c085855307f610dc17d895f0402030c2068067024e1f4c47d845d0bf2189c1d282ad00d5092e17d8505061a0e3c0d7850e8217257c17d82010186103403389910216059e028848b016617a41cb82e282170fec21b82fb12be0804061840d00ce049c04e8435085e055428281930a860c7402a87d311f60a4c1ad810b0bde131c449886b104e220441d8877186a096c12583d7018a269c0b38279002d131e3118947127606dc12d886910ea21fc1da8824836f174c09f417b858a06dc163410b8bf2193422e84c702f6300c0d682c481b311a439a85590d8a17f43ba876f141a239c30c8bd48187257c4a7874b07f60bec2b080e7132210dc0aa820103be0354061874f0a320c34059810b00ce026c23480d902b628c42fc451985f614144af850b0a2216cc28c474f8bee0e5c17180b30066))) (q (ReplayFast.packedGroup 6 0xc0e1d0850d119a15c41e481c109da0f4424387b8821f08f40878a748433150c06a8149053a086416dc3a103060ea423d4219847a150c4bd837f043215c42e089530f3108662a683970c2e10ec3c1827704fa0a1436682b50cba0a9c35889fd027a0964509821903650a7611e81c10a5e261c32084ff067a162427e82e50886103c14e41eb8a8607ac0e0823905b60bde15a81c10742019c11e84a50f020bdc4b8818285ef25ec3cc8a4085b707ac0e082390742150c07389ab098606344bd8bcd03bf2ee43748a4b05c5063626180e71356019c1b1839703062ee411e86e9149619ec01980b3031a077c04d8a0d052a0a9c05e8c2d033e09520f5c5eb03d6150c1b1802d0a3a0c2427f82fd05ee0ad427e83a1090e2ee45b6850100aa1e040cc811b007e154a0f5c54306c600b428e830909fe0bf417282b509fa0e842438067037a0e5c1ee84f9069e2ee45b680550f061e0408d82db0d8207ac29f830308aa073408184288aa70e5c0f587030a7f15242a383768a7b011c39f85548a671d544f244bd890210c21e4c641051a14bc4c3860f0b120f2225cc4bd09720dfa297c641167908e61b185450611087e43581c10efe21720f0c3b109a9023e11c89bf0b7e07840ce808e83c3087c0f04519818e136a287c4fb09f223ac36089e313d211c4564808b000d13265f9807a89830eec21e87f688fb0f5c260436587a22b84300429d8292060c24b89e9053a1c1c18088e70a1615c430e404d809a1efa132c5a706ca16b2116c48304c9065e0cb822c863f123418f444b8896132223cc44b08f90d66225847882ab112c1ac4115822a0552234c46902a904360868154822304440aa4117822e055225ec4bd02a912b62568154895312a40aa44a7894e0552232c46502a91186230815488bf117c0aa44b98972055227ec5e902a913b62fb815489cf17cc0aa41eb8bd207aa263c25b15c90ece32583b285bb01443b8402585ba009225fcb79038111c61e885da803300643a3401d890e2f3a003c01d000d068e03781a286f7003c1bd445d8b122622227c2a517b50f361e6839686d317b41b4444984b60522222c25b0525110e16e8a1e86870bcc1a1443788ba055201dc03b0d8906de01d81b6886b00ec2f143a980760ea20f5c03b03d50b3e01d82ce886300ec57c40418076010220fc03b0b9d0c4601d8310810b00ec0424415807611121fdc03b17ed04fe01d813e855700ec15543d9807619ca1eac03b16950f4e01d8b62874300ec43f439780761eb21b1c03b110d0c2601d888c84c700ec32641c18076224a0dec03b1095060e01d886882cb00ec22441498076216a09ec03b1049043e0de8261003d042601d85ef02aa21a41eb83a908a103ce20a874480db00ec3d68839110e0414080820480c317ac44b4049807627bc434403b961a2bfc57981c117820424030831d01e601b4024803b10b212943958781021e059460889e50be6215a087c0f300da0124084803b094a1cac36a88551782018418e8b7f15e607045de881909aa09643b580df0291042648c8b0d124e18f4024863303820594079835700d90186084806106c620fa084caf300c20704079806d17a62a2c1318aff14ee012401d816510322a34283406180ce0184420841f0b9a07040308841123603cc03681090c7a012425287810daa018442082570de504260308929108101860308067161a2112030c9ff01e601b43938bc104c6255c40b88490f2a03141cb81550bde17a409e80490536186408787830f0228344a389210d721f1420383db07b218fc550869d0dea196c0c1830904e60184084439781e601b458e89470f062bcc4b881c0871f17bc0aa43898a66199429842f9894a1b520c6c7830ce22782091c18d147103ce17c876915fe098c5e08af3123617840e085f70bea01240b280f30c2a1e044908155024621942ef886686c700ec57f804885f317ac17c41238eda10c4062812286970f5c341840685f3012401d8036815b02b412442b580da20e2149c1c1112908161a7834b0ced023e11c8204800324e404780010b35055617c8875056a21dc14985d30ebe129415b82f910ea0a4c2e9875d1152239c572815510de0be415a887710ea0a4c2e9875f12420d8c54d879f10e229ac536838d0eba239c5558345092211021b1c2b507110d5e25287810de10d163af875d1242239c1b686148683297425f42b58bca21e415a82f910ea0a4c5fa85eb10610ad614981550902179439a82b51486210c17c88750ba61d74473802d10e6145c2f5802d0bca21e417c887502aa0d8c2f387e2856b05542f2873510f2179c438885305f221d42e9875d1152239c3af894511d60554437849109261e7c5728441085a1a4415a85c909f613e45d5860509b602940c481ef04890ad636888530e7625140aa886f0922124c24684810f3e0f5436583d30c560ad406e80cb04a2094c30989d2856b214c0aa82f9103a2be450980bd02fa094a158cb2d06810a3e32a802e84bb0c64285421982fa006a0d8c2830ce9059e32988a282ab059c2b88155090206c443c8293056218520d8c15502ce1664371415582aa21e415a887302ce0be443a858f118e0adc438887704fa1514149874c82ab055443b835702ce0ad4439854510e215c42fa89a5106105560aa82f910ea190c0d88179103a097c10c860f0e22) (q (ReplayFast.packedGroup 6 0x86601e8baf0996150c0e082630bfa1dbc473833b0ade08641ba8379061d0cee4b1817507ba18643788295056a0a2c162414184b60964036830900a211142a1833b12c6156c0e0814107bb121c27341418762046c1be8a2b0af617f43b7877911ce198c555814086770144036825b088a147419d81c10a8601442228c1304b62e0c1ddc29b073f13b415a433b86120ec40d686170f061e1c506866301ea06be595818281eb0c641cf8bd7033e1a5c20c402b96922394015405184b60142029c03d077610f438a8721151d01461d08051088a01b44b1851d114e070412c813d02f2150c12b80f500a608dc1de8b8281eb258c21a88a7038201b412c813d02f20c24222807304ae01545e383b906de0de41ee840309de036e21383090306103c21b80db067603d428281af1805103e24b872e8807120439743dd88660fd2028c3a104b204f4036844504ae014402783dd0ade0f9c0e043ed8632137a1f3c5430bea139c29d82b50536129413e878115222c7c240839b03050f760398071165e08221e1c29109c101b62a18257047a15844a785630aae046c21a806d04ce096c1d08259076604f2133c445047a096c12b81c104b204f40ba83bd12f6099a1dec29505360b044d582b484cf132c1d489690c3101b61be854304ae0e3c31b858d04b604bc4c685c5072e070414a82a9037a0e8c15a85fd05d6293c3bb81cf03960734036810502061104020826707190e6e2138c2b0a1a069421c4391942a02d41b5428985120a2c50a4383884e303a1b3c4930922184c2d681ed156a0d6e30d8196867b1d7447384870da50cd632588f705220a342b48c23078a2d6c2e18c1707050cc6213841281f703ec60384f0865b0a4447d430b88b60f9a177c303047a0bbc2e043038b120f0a179c16f17f50bbe1de83c28503190411e89870ace15a447b84e084330d8c18481c107521cba0f9c46108ca015202dc64b00b5023e5e682c48023023c00884ec83d30efc25484f28357192c12c823d027a0cfc5e6827e82cf13e41794011811e00442f581c0808b0a842144011808a060c11c808f002203544bd837f0243192c11e817312b63002022c23902420a4c02283630022125c0b38293092e05241e88985027a06ac228852500b21e320d5c6c10f022cca0b3c04502920f441b1851f0a421144340871e824317c4047c0110a860bbc2bb8363011e07042a5854d056a01140a4839705260a6c09082190f0606ac14088a30de224e41d7857f093a10a2090c293011e070417782b500220d8c2a181e90a6e048428f89a4824304ec1cb85cb0d021a6c3c181f3053609cc136812102ce0eba0f4c01105de01140a48543079e060c25381e90c9613fc29b8173019e1ba20f4c011008a05241e78183094e0bbc2a18465172e0f1c27f853705be043421b41018832040420841e384b204f2080c427017a04f412c8250811f17ec00882ef0b3a0ad4022814906c60e5c2a185e509fa0a4c14d830b011e04f40bc81e302020d9c0f441f38d021e0c18141e987a2228c3c1870b07c5078e2a181e303e607a448a826d07061ae42408750811f0ad42f2829305360bbc2fd84fd0b3a01140a48363072e023c08081f303d209b437086cd088d023e2a1801105de192c1ad871111ee023c48a430b8ae21faa181c523114504061e8853d02020864370871f04e614a422b42ef856a08e40e085e5052601140a484fd06c60c241cb82ee85e713ec00c42ef8536151c2a482190f061eca10cc3d10f9a1a0427d85270a4a195c34441ab8dc21e0c137826d0206040429181cd06ee187424d8428808b00442a18045047207042368acd0e2101162a184ff0022150c17e83310382011420d8433030604f410c89ab056a129412c86d5183e06aa10cc433027a106c0c183ed047a0314325833f0b7e171c15c84dd09d20b1c16582ab179a089412b8293056a0dfc60f81570db210dc3438b22808b00442a1804505fa086423786e8843314dc0b9864b09e208f40a940458022150c02282fd08be0fe415e8500808b150c02281ab8aee0a4a022c2fd066207044d582b5094a1e0436a86f10902125c0c184030c961f143b5819f04ae096411e80450279047e1e8845115920d3c177811f0db5004600882930a860bcc28089750b0e13fc28581ab072208620d5c1ab0b810bce0088293047217940e04219866a1e6206cc8e70cfa147c30a4011802208e40e080d903d717ac15a40d986c60044184854303d608e40e081ad15b61e0c3668501032613fc1728bb91496151c2a48149072e09ec29f839b0dea19bc06c8a1300e60e5c1cd866f0f061bec3088309074204f401c8261130200f40de83b1065a0c0452640d986c60c2456d87830d9a064c0a483a1142600e40a4819306c60c2456d87830d9a1844509813d0f9a1bec50682e51806067c0d78255017a03640de83b1065a0c04526837d0431036617988fb02ea036210cc7830df60c241d8832d061612343aa41ad8bd60a6c15a4165852a0bcc47d829105360b8c15a40118a8607ac0a48363043200440c183a9079e150c1d084ff05ca1d545d0851f13c1004614a814907420a6c15a830309fe14042f581c100222a0417989ab03bd00460d280d512f60dfc11e8123035a06bc19e8317081e05944fe816f01a20a2c00880f4867b02c427682750f32121c13b863b0b81) (ReplayFast.packedGroup 6 0xe7a042c25b0382111418480850251051e0cc81a50375047608e81c0827306640d281da825f109c169812e8267120424b8183084e04be1c1843882531d24008811d934a17d415a40d784b6070422283a100fa035c08e8487061206f41d884e7086a177c3358778822f045c0b0411d861206f41d083b103820e5c07541038af60f7a07ec90b15560f7c30a40eb81d613444f5872b0e5215ec2bc892111ce2a742fe8aab05f503ae5438a9a81af0e840e080d7050a2a6c08e876f0dba299415a80eb07f617d428e40eb890e13b206bc3a103820c241cb80dd01ae124c24880f70af60a845c1854f0aa219d206bc3a10612037406d87870cc6035a06dc90b155618542bc80f681af0c240de8a110741030e4bd860a803305e400c40b98c862e243078237122900261698008816f0c0c59e40af88422ee423a808880a7239c5fe8a5f0881006621e8018801f014c00740ad8c2a273c2664091860e102a047c23d0ad219041e1407d84b6078a036c3ad0b5d01460e081bd06120e841d483b10ca203aa01ac3d70f920f9405e8be6801b096c0064019807a1c540da8733012a0c341a1400f885600f4035812f01fa0dfc185813301ad003600c825704b204f40288445001a08f42b0894f0ac6155c0e08175077a10d408d813d072e150c0078bcd056a129413e86eb149e0bac3c08a910eea051c0e581cf039a185c49c86cd08521104296868b0d5a1a0400d862b012202b2007c175047a150c16082c904fe09dc14585b115220ad424083a905d6040c0e2822706fd0036028844504b204f400c854304ae0c2400681c1001e0e84131803502de05d41bf8963046610d428e8c1300da1dbc47387b3073d01b60e085ff07aa09dc5e682c2806b0034028800f04c6070400c854304ae00d43c08921094a17fc15a8277011d00d60068051001e098c1d081c10612111400c854304ae2aac03682c5006a0a6c15a828b12c6147460983ba806b00d41d0406d8a860a545e68adb0c32185c49c82b506c6121c2bd8405088209f43758a4f05d6258c35186bd0eea05fc08d86cd0f76092201acadb0c320f741b1400f801a0704028844504b204f400c854304ae05e401a837f046601f43c0800f05820a54036400f84ae150c00680510382096409e8179003200d41bf823300fa1e04222800f056a0a6c036400f80a200342228543038209dc2ff87790ede1dd4007825704b204f40bc8019006a0dfc119807d0f02081c184828b1356258c1ba836f086a2b6c4f2824d054612042778433084e107c224818311661a043e6840f09f610dc02080ff014a19e203ec921094a17fc15a8277054a0b02036c6170ae20e9201ac259027a05e400681c100a20c2422280190a8604ec01a806d04ee17fc3ba876f141a239c03e855d12c626ac09482b505360bac30c8ab712721204216816111c202f4596825480fb014400684450a86070403682770bfe1dbc4738203001e01bc12c813d02f20c2412b84350ade27941ba836f06f21204277843301b501b600c8259027a01442228309001a070401a81790a86095c5ce806d12c6015421a8bc706ea25a43d989e5056a120427684ef164e109c0c1406d84b204f40288445001a07041f3848a806b04ec2a18295179a057c15a84a504fa1bac52782eb0f022a443ba8adb0c2e24e455b86cd06c615c4202844112c61a8c35e839b023605fc0c18249092e1eea006c259027a006412b88a70ad60a44036800d0c8611cc5c4823306fe1fbc0ad8bff016d00362ad8051003201b401a8295088a096409e88a702ea147414883090a860e8405c86170f0a1e1c3168663001a06f41d885ab04521384304807d18562f2c2868157034a02bc09c407d835e0e82006c259027a00f4061800c80db0144222855b086a096409e88a702ea1474148856b06120e5c00c854304ae082416083a1045208cc1bf806d076206f4033844900fa1e0c3c08785128e1f3431685a7025e060c48083cf0a36031c066847f0e6d04be068806a80fb1ecc0f5406d8a8616ac0d684ea80d710ac0da40518bca0064155825700a208f42b18637025d014600c82ab04b204f42a18257061201441d0806b0682150c18482570032096409e82ab00a20e8403581c10bfa1ddc31680b900fa08a411b89b306f201b40de808513b901f62a1830904ae006412c813d055601441d0806b00fa040c52e837e820705bc4fe80d104062dac0b0407d8032096409e82ab14ba0dfc4fe85f115dd01b601e820e80d707041c785fd0ef2198c3ba89470e16060c57583d7037a1c14033822d089101460bc863905920dec119837f0dc62eb42798375016d00662a1837d00da01441c7825b04b204f42f281c100d612d40bc8639098206f4039861f08920f440e38629052a0aa415a827d0c061dd43b7870b0dba09bc13681050206086403e818313c60f8c4de868105d2061c00c81c9008108661dc89b2838f12d42ca8395178e13ca039c23704062e22035c25b0382096409e8309072e0e3c1be8073074217f43bc866300d606f457581830282010c0a44141876217f43bc86630eea1c2c3bb83d114222eac58a83e3126a26f426a8489048208fc17480f702d219d4352822b08fe071c0fa406b80e601c42cb806a80a301b412b844500a2132c12d830904b204f40a081bd00ce112410c855b086a0b9c0c183a90a65)))) (q (q (ReplayFast.packedGroup 6 0x17ac0068057022203f4013888b10ca0a6c4074027804e0f5c436881b0f6623a44e14027801a174c3af875d11ce22a44a1867d0f4a13ec1e687b310da2f544148bb1052e031401384af013e28fa088c891106e219c411829b17c103f641e8835105e2d742b9876c81f70f441f284cb072e060c1d48aeb1432047a07bc4db019503ce06580158912005426740cb8d1e1104065821081db121c1e8875d037e193a000c75f0eba239c454876b000202f406e843081a324ac3cd40cf87a22eaa048c85903a6208a046c4a70821021625080c91155020e079858080fb02340a1839880eb0b54228405581ee19d410981ec8087175c3ae89430e72213c4368307092a2a5a01ec483090e21b201ac49f0121008e0bc843308d5007614983130a22254c1118571074200440918023038200743c188a30c2a185c0ce82b5090e0a5447d828d022209d200ec2e7003a04f2011c2e7027a17f43ba801d8d9a0d4a006c035001a01f4177803500aa160c02a8571007a096c0118043075200741c78445006a08f4006807d086a00445fd86150f02248439d8531069201d432081c1134a17fc15a8277010501d60b7823d0b8e2e9c498837302be055c21b405584b600f40118043003a0e3c2228035001a015400883a1030614bc0e087170292063417b4055803a139a01ec035001a01f41778055001a010c00e838f04b606f42e48023075211140c18035072e01f42b886150f061e044a38921080e29cc0638583086a00f427d8a6d14d62a6c33b405584b6010c1d0801d071e00d411e800d167a170432084e70a021e644ce8011033a099c02a4043803a0e3c011825b030600d4006807d04ae05e4125827f04ee0cd40e0804303e6117c0ff844900ea27a438587750c06139c0084043806a00343258b3d04b600d412b807d049605e400e838f04fe0cd40e0804313560ad4252878116b60a54325800d0c4a11142b882250c3a0dfc24081570d0a10dc16f84fe8087192c2308aef03d22f3200ec25b00fa003401a801d007b0704320823d167a13fc140833f060603b45a6401d804600d42ce825b001a01f406e803d088a010c15a80cf01a20e840c1849707ae0e5c042894704e21e0449086c1003a0542068c03504b600340d540cf84b6010c15a807d001a00d4011803d088a060c1eb823d01ba095c340808504fe0ecc5e640858f06060c24b83a115560d42021c25b0046060c03e800d006a00f4222849706ad00f611e803c804700d411e800d00fa008c01ec6370c9208d2011c03d006a003403e82570046010a041c2a713f9008e11e80230f6e020c3b087308087111401e803504b6003403e82570022008c1d080430792070404280cf0ae22fec2c58c1301a20a9c25c8116819f095c03e800d006a00f4021808500460f2412d81c107420044222823d0b820e8c12e8bcd058209dc2ff87790cc60d1c276408582de030a021c25700fa003401a802304b60044222803d056a021459e82f30085021614d83a1047a19040e089a504fa293c6138a910ae203fc24085c1066e142c21b83730ec1010e222825b056a0a6c12b807d001a00d4011803d047a171c5d382cb06e22bbc1b987a10bf60a72011c23d04fe1ffc1d98bfb004612cc198403d806a0034177807c806b01f402182e7010a095c03e804304b6033c149812f007a0e841c781c108920c241cb80dd03060ea407d8b15047e1804511892102c61c4c01a40fb8e0e23ac38589430e56063a01ec38f007a05e421e86390e2a03f407d8b45026a11e425b83c10fed03f621e81790e2a03f417f412f80ce010a07ec13500d5033e067804304b601f412b82e700320ea2067c04300fa0b9c067804300fa095c00c40cf8086019c12d83a1030602140e0830900fa037422483cf0cc20f945d5823f144618044b380da810b096c03e800d0086021403385e5089211142f582b505360b9c16d406b885600f4377806a810b190c05c8c2318360f0447b404384b6003403e8043010a03f41d081790c8602e447b85e709fe0bd4067835f15a903f602184fd010a111412d80430bd60ad418484870de21e1c3318a110379035e24383d114221cb439587290e161b0447383e308a2279430a80fd05da0ba41c38740810b1794021c0850be2021412d81c1061201f412b82b504fa035c0ba8777025e154402181790c7217b421a81cb05d6079c0fa404384b60c240e0808502ea04bc2a88a5d056a1294395838f037a0e5c03e80dd07420144021844905c205020bac3d3038104be12d82b504fa035c52e838f0c2206f4006807d0eea1c2c3668249013a05d41d085ed086a292c5dc812f14020fc42248365137a059a0bac25b056a1294395838f037a01f406e8aeb0306010c22483d107621dbc36e87750d9a1c2c15a84a50e5609f41cb827b137a0d8426a83110ce9035e00681930a01021612d800d00fa111406b80850ae2047428e4133884e002208ec11d0a8217d40c88bb9176e077208ec11d05be02d45dc8806823b140c0cc8bb7025e16da05ac43307f22ee405a8a14810f242c30a80870c2d021606b808504b6070422289a5056a0c2403e817502fe168c08e8a2b026606640d181a5180505fe12d8309088a07040bf872f023a0d8a0bfc25b088a05d408e825b03820c2403e8257086a00442ef87770c5a169c0998229028d05d612d81c1134a) (q (ReplayFast.packedGroup 6 0x2b640df87d701c60d1404140338b3a00cc2e9875f1242026c42f8a3b107a023c276409b8ba608f40564033847a039c37485d30ebe1d7449088a9039a0da4252883d135617f42a184c3149602cc0ef8033052a1c8c04d41cd8ba602b605684e709da174c1e6875f094a011441a41c982be12944164127905a049418f882e808b1d7c3ae892111ce2a6c5368a6b008a0dda07cc275024e2b7a011c23d02c6129414d86d5049e094445a819f017a04f4087843300462e2415e80f880a3014408741c78af20d6a0e2c6530e8610a2022caab06da185430b84910089070635586b50c9d01460cf802e803b007402841bb803a087a01dc01d007506d600e82ce835f00745b84113803a044a0d6c01d157906ae00e83fa834700745b04191803a2d920c7c01d097d063600e8b9a830f0074592417f803a2d9a0bac01d0add05be00e87b082cb00744444163803a07020b0c01d104d057e00e885c82af00744474153803a22020a6c01d112d04be00e884c825700744354125803a20ea056c4870159045e2c38477047a171406a8590820b153c21f40f59152239c14d88bd0c3103ce24b84ba81a700744358827097e25dc38d4059803a12fc02c824e815b1d9c331875d11ce1d7c49085fd0a8602b2060c94311ce0f5c24b8b331166136456c8082817f034c0b040bb8716020a02ec17700b902e64a188e707ae2c7c59984d91622085404140b7875227ec0c140af89ae03e2050c285015629e204fc5d30eba250c47384d90299023e2e983cd011704943af4089894e104a03ec4a711410176145805c80c3121c2e9875d11ce18542be8ad90ebe1b041e88323159211440df80cd01160d3c33f401d803a0acc00e8561130e292c32085e7047a0cfc59e84fd00c2257403e88f702aa183c4cb835901762fec0eb812b131e026a03ec641011e02da013c48d0efe174c1808a16803b009c00e85e50525007600e80270306179c28e800d0bd613f415a8497053618740978782805b125c1a5401d803a190411e8561130e0acc03080b7005901863208561067e1e62016c01d056615844c38641047a0cfc59e802d17f62ee43cc832d131e054c218405d979a0b1a015c7070e1e22a4334802f1426067c015403d87a226d2015c193021d007600e805d004e17ac15a84fd0bce17940068119005600f202ec41b014100f609e836305260e5c0a48a7f07a202a407a84d28057109c05c8104803b17942f3800d0056009c0a482930a3a00f452a88cd033e00740d985050a0215b40b2403d804e052414983a1061206f406b84fc8057179c0158421015e02242b6840c8057009c1d0800d0526179c27e8027027a0c2403381bd076214741b18011072e121c2f589e5056a1e0c3c087850536141c3668a0d0e761e94316824f017e03044e885ab04160e240c28158804f179427e805d01ba045c2f3888b001a009c448802b11061ed442f83d10646174c052875f0eba1d9c47587a5019a1b2c45489430cc6136c11682e101e500ae08b8027110622442f38067109e2d243ae89431152222c3af87a50e761b0435c8517001a1ed4030883d005621b401e804307ae2c740638a51019a123c03e402b80ba179c01580ae80c317ec030405d89fa045c4148027022e220c44885e713861d7c47588c110be019c42783b10a2e1d744a183b510da1d9c331876512fa2514006802b09fe140417281930666091c07281e08057045c033884f004e220c44885430ada229c206802b052215c428583a518560d7402e8a1c812725141ed809f15a609ac049415189f6197a0a1c2ed07d5050612f8ac4822f045c2f3800d0ba61d7447385eb16da121c27e4117804e179c00685d30eba239c2f58116826b0ec41b3412d805e1dac14d82b080030ffc3ae88e717ea228c14d84810001045e3bd88328173308c30380b8820b05e432184f709e20e4c36b40a18c8611b421283f505ba0bf438e40278bd6045c09684fd004e217c41e85e71116224408c800d109e145c59b85d109f213ec3af87650eba23ac31688a9019e1cec35c884f10be1ed453f80a10b2611fc26d86bb0d8e14fc082829900fa093c02f81a0820b018c1a68575074e14d454f85a88143028401f8383105102861e88105017e0284049412d822e21b42f5883d0bce222c448802710be1ed427e800d023e174428b884f000a00661308018823f0f443af875d0ece23ac35c86c10e7624b406688a91286033c61b811f00fa12541a681f680fb11fc29f84db095e0574216829904f208440e68273040a01f208fc0c71561045e09684fd0bd6179c0138119001a04d41e685d30ebe1d7447588e71152045c5b683d1019e126c24e86cb023e2adc21688e10245047e1e886cb128a003441a87a509f62b9408f4135801a1ea442c8885106e0f4453f80f509a602740548823084e0e0c5c980f881eb0a6c454867d005e03d427c84fb033e29346018317007e081c0ac412d89fa17ac0968867106e0a6c24b825b025e1e0c30e85710a161434180819f15322814127412f941a251c01788f9153104b627e85eb0bce04b45b6849710ca1ecc417412d91da1e0a08fc4410dce047c26d4123885e00ba08fc5fb014a062412281ef050d045e42b8afd15b504461e886fc81fb031c591402788da190c013841b07ea109417e812d0e39015e22c841b14861a52013c4fd0bce) (ReplayFast.packedGroup 6 0x30449088a901b217f401a401180020184325800b0056008c08880190a1209fc13b829500220534436885f107a222c42784a50daa093c0cf810f0326090c36486cf0dba19f44798b8503960202008c27f052a01840258163030600441f4404b803204442ce85d30ebe07240478058806704440c1881b14122142010c0210299009615a813d11de0522011c001004a0484000802b004a012c09d864b00ce039c374811b0066008c14940338056174c3af875d115200d4019802b0ba61d74454803511ce1d7c49083cd00020184325800b009a15c459e85430e9a2e2c329809a809b2ccc451882e8097192c07384330a1204dc3744035829a05fc0c8402580ce00ac000800b006a2fec32580e7047a1ba459e85c508de05dc2a183bf06fe112c02e81a70b7630b4087802503260ff404e804b0099008e15a8023030501360db803a80971d7c4a289a0806b2fec2858035073a112a01ac43302f2192c56e861f006a0efc02681fa806b140430685ba8057002c000804b0186013c0158149027a058c4778121056900ae000800b0096030c027802b029a217c41488ef024220f2015c0c30242030c01a859d0096016c0af83d1024a013c0b080a900560f9202dca590ba61e4c045882c809f01bc4bd8132809725ec305841b0c9605cc25984f10826201c306815b03f500d60b9864b078e12cc21184f4804320f441488ef10bd002e27680210526058c00082b504fa016c09d8035037a002c22f84650292253c02581830ff60f3c05280ab02c60ad413e839700c200441b186030eea1dbc38587cd0d021b744de8150809707cc0b184a50daa012c27284e3135d002e000805b095a0084149800b027a013c03180210526002c09e800100b6013c256806100bd013e2568163056a129436a827d0096106c0a480a9048a1b24325806102e61b742798a65078a0a6c07f810100d210da025c68d0111002e010800100b600d40058171009e12b4038806107b20f14025403582c60ad413e807d00ce060c0a4870d0069018e32581730829016e01082b500422fec0b184a50daa0a4c4b6802e806b018c09e402189da0082018c64b00b626ac28440218042053452c883c80430084000400b884e002a010c061004200d4092803102be01e404f81610056063204fc03500420184092803102be01e40d180588103278c4f482ed02cd0166097812500c20594095816f0c9614240bf82770e4a020436a871300b21dac588819f0192043c0c982430d921b7433e84f909f60572040c9450d7224b4066824304da164c0f286b280f3192c1e3845d042e0dfc0b984ad09e611940f9894f135d018e1e3864b131608ec256846503e62fec34f40318256192c073845f006205843748177183e07a436c868700be1204256871b17f614541bf405f88be192c07386e902ee07a4033804b8dd203541bf810d086e012c2db880b07e500c622f80670c9605e43428631006207540f484ad0a020c6c0c58c2c806b240c01a802100c223ac49084a50392034454d8835167220bc5358a6d0ba60ddc04f875d00be018c47381c4806b240c22f8021128a129446e80350ba5013e22f864b0d0a18c42568536806b1d74473882f14be250c45480671056018441a80e70c9608f4374804f023605dc40a8b5d0442094c01a819f038a0afc1d783f68043018403e84a70102049401086c911521dac01780bd033e1064286805b021e0c5c0348bfb033a066408a81f3086d008603e864b0042057c4bd823d01aa0dfc099817302c206b4223819304ee0b1c03c8a36812b174c3ae88e71152113426384a281030204481400b981a002c04440818996192c01083ff128a12942e9875d11ce22a422684c709460a54325805b047a1ba413f8177136e2faa010c4a708be1a1420d8adf181e0224278809502ee0082030c3550aae1614040850080a312943c086d5053626940a582130945013e31880b48067129441e40018002013c0a4803307420a4c02885f507a2121c0b183630022304c5ec852b158101461e88293090e058c2ce82b507a6129413e8a3517521dbc36a81ab0382147c028404f800200cc14983a1090e058c61382b5009e060c2fa8363002219646094033800200cc14981630292139c00885fd0eea28342768051847a058c15a813f113602a40c9813d03860142019c0010526058c273801100660ea41ab839e8067039c374846902c625ec06a84b906fe043421b82b909da0ff404e813e800300044418061006502b6263844d0ca6279c214409b875e17f2030c7a302a6167403088550116174a030c7a302a6167403388450ba61d7c3ae84a511ce22a44a18833098e1134027886301720f5c45980fd125a033433f404f81ce26ac374823d12f617d406a8155179a0dfc350804f02da077c2d88c00806700040a985d30ebe1294276883280031674019816f029a000404d815f0ba60184076409b8066053400084870ba61d7447388a91286244430a8571052a039c11e86e902fe26ac02780d304c2066a027c0e70dd2013c61585f506ba0b8a000c0330136174c0a680010159009e066851880031d74473815f15520004013812a813700cc0a685d30eba239c45480e70dd2139c234809b025625c4056c4ed0249026e4bd80d509720dfc086843709da01a451e812481071d9c331893f0eba239c243833d0c2a))) (q (q (ReplayFast.packedGroup 6 0x18b4490805e8007002c1738055008a00243da884f0a2e174408283850ebe248436084a5153a20f402383cb0e021a8c027885f07a226542ef890705a21fcc3728002809f11645e6804e8013002c004805880b7242c226805c80b3109c173838300c6016401b805b0a2e01b43b788e700de0e9402685711726243c30a406f884e0fb4099406d85ce177c2fa884680c31d7c3ae892111ce22a401885fd121611342cf89e70881016e1e885d10e721d7c3ae88eb1242239c45483e10062016a02cc0591056028428b806080c726941ab857109020e6a030c5d1020a1ce4157875d04fa0a0c47388a90f260e3402dc90b089a110202cc797105a20fc25582ac8013002c2138459072200241188261034e2f9202ac00b084e0234044831706322e4c004804d84c208cc0a340458002002c3d48891008a0134411846310b2106c03488370ba61d7c3ae892111ce22a4035802195360082026c0011122002c2138001008a09841f6804d011e2162026c42702f20e440348009089e20da022c0010f520ffc00584cb00fa129c0288849106e0114411803b10b202442e9809501520284141875f0eca1d743b382a1054623ac4a2897d11ce24fc509814307960e34354844102d61be407480bd08320c0402687a909960f2c354816b01de0ca41f5404d83262484322832a808b109c0468089062e0c645c981a9001100ee253800108be015c56f400b8002002c0a98157001a01141c7803b0256174c24183d70ebe1d743b386cb11d6250c331822d02be019c02c403b808a0e3c006800b0002055c0a9804d02c200ec3af87650eba1d9c475862d12fa22a433188c102be019c0978113071e23ac460815f00ce04bc28b805b002a25141ff8055090a10b447086f7059a135407080e504a6091c0be81a080ab057c033812f0a2e016c57183ab00aa199a02dc21315d901560af8067025e05bc02a85ed02ca15d40f6817a80ab10b422083b7071a0bc40f680e114dd0136022838f00160034000815702a605bc06e82e7025e2d2408985170ebe1d943ae876711d618b445486630052057c52280cf05c2135400a8054805310840144045801a002c000815702a606d402281870ba61d743b388e70672198c310890b085a1bdc0268059942204ba026c12b063a019c0af81bb05ae2c6a022c001036a002c006815702a60ffc022816100761d943ae862d12fa239c454862112162aac21684290dee1b0c02c812f0226145c166804d0ae214340cf8253049e038409a894a80b3000401d875d1152239c0da800d00dd01161ff8001036a002c0ab815301ba0b9c0978b490226145c3b2875d12fa239c310890b1556016a005c00d001600962e9875f124200042f885ed16bd002e00680590002174c3b3893f0eba22a4473875f128a24840da800b16a6009443e881f10c62a74485844d0702029c03140258002174c3b3893f16a61d7445488e70ebe24840da80610002174c3b3893f16a61d744a188a911ce208c10d886715ca1134022871b01761852005c0dd00b200042e9875f0eba22a447387650c5a251449081b500162374012887d108a218c54e890b089a145c1c0838500ca1104363838d032e153c03640258002174c3af8945036a23743ae88a911ce248403080590002174c0da80dd0049002e02c80010ba61d74473875f128a24840da8067001600dc46e807110fa218c01880539216014a038c0590002174c3af894511ba06d4033800b006e1d7445488e7124223ac012831f006218840df893501950186485844d00e10166006805880b710a4216866d0dee00e41664059800206d403085d30ebe1d943ae8921128a18b447388a911ba0164485844d00de01c4422851700b501c654e8a9b00e1016e485805a80e31884031406f80ce23344a9819f0ae2094c30a80bd097901ae2fa888480c300040da80610ba501a6252829b117d0186173875f0eca1d7449089450c5a239c45488dd00b22a740308517108a188454d8aab098e018e2208aa30719018646e805f889a131c02dc41d00b5017639c81050b41016e54e80311546008e081802280b31d7c4a288dd000221f402288850106139a007c00102f2109c00784c4809f109c1448032801f019c007404d83da065c2d6404b8932032439e4033883605e41308b9d072100c654e8aa315360e32007c26102f2003a015c4a1053e1862007c00f00d5009e14185ff03e2144a012c75d11ce000410d86d280470e3431780870b59006e141801a802317f43b786ab08a50006006800080171d7c25281271065000600086370022002c08b818302c60e3c1d485870be2142c15a8301094a1c4c54b400b8016000431b81168017004400085ed071e008c088800b0256057c0b281530906161c285830113da2a94389850f063a01ea005c011000217b41c785f10016174a011c00100ce01ea008c011000211dc061401189920002005c75f094a20cc41a882f090611f2000c00b0056008c0888011052621b442f8001000a20a45d9884f018a2bd44da870f08121a6419381408023008c015800b0b3a0004008813d029226140c14011822200cc2e983cd092e1d7c3ae86c111ce250c45980c109b22b645918a9900ea009c2204001802200c40004021815a026a008c0230056002c2ce8011004a012c0104025804a058a025c1110ba600cc3af875d092e) (ReplayFast.packedGroup 6 0x94c1088b17040100461d88a11137a13541f184890cea05a4174819503b1003e2f6800b803e004c005800100060a4c1848163001e060c1eb8497002e06f40088b330f061e044a38921009204f400c81490046177c1b1401987ae2ccc3c18681128e1c2c24b816314ce27a41f78321025100460c1849707ae09a4000830902c615c428e857b0af2006408e85430046052400883e912b2051410681028033060c24b83d7027a031402488d7005a1c641518a1b00ca094c35d842e802f019c00c8149130a04f2007c003003e004c00580010526058c01085f504720d8c00b849b093a003c0a485fd17b22e0c3ba84f909f60a843668041088202940c486af003629e2007c00305260004005801f0bea0d8c00b84810042106c22c800f00ae0a242098bcd06d601dc36f8bb8802f00040018016804315c4615850b06ba0e9418c8a1d05a62f340b980b1017d007e0018293056a058c25286d5051e269200bc1630e5e0c22009c00300020a4c009851d09da000c1498163134a0ad2009c4ed0006004c0c1800105260c240b182b5094a1b543c0802b156e0e0403284050d761a8c1ab876b024604b420086810dc1004e00584cb00060a4c0b183ff0bea014415a400f88360a240bc8261072200cc11b819d089e0a545e682d30c2e06cc3c1819f141a06e405780f1082e2dd418a80968017000c1d0816300160524000829306120e5c0078183075202dc16d80a10eaa0a8415180db01d6288c14185dc801f000c0058293001e058c0008293134a0ad41d085f50472304c276400f82920e8400083090ae214744a981bd01ae139a005c0030002019c1d08309037a0ec414981630016269415a84ed090e25441a3400b82c615c428e850d0bea067c15a82f9005d000e00680030be217b41c78001002e05bc0ab8165024a003c095800b02be047c2e9400b8002005c0ab800f0256019c0978b490eba22a400580030bda059431c8517071e16e427d84f90ebe17c4092816f14ba1b8c00981610322063c062829701260562007c0170016000c00084b1114200140af812f071e055c28b800f007a058200bc0250005004e30f800980e62ee2002c6390962106c22c8411184a0dfc1178b9880070034001814d0002055c0b7800b000a04ac004815f0ba62424042875f0eba251436088e71152250c5fe890b0882019436886bb024604940098017003213b40978517148a27ca00bc1ad031e06040d04013925a13ec26d81a117690026001812b001600040ab814d00ce04bc5a4875d11ce250c00480f3163e2c9c0b0817f00460592004c0010006055c0958067025e2d243ae814d08ce22a400588e7089a242c03286bb08821b444a1875f0e76004c0b08035031e064406285f5033e068415f830502ca06144e940058006002c0008157029a05bc08c812f0a2e17443af87650eba23ac4a2897d11ce22a4226890b000a057c0048739019e2cdc522844108520e34336801702c206b40f781d2802f057c08c812f07fe05bc06e842700de0e0c26f8039009a2edc180832f007e059417484fb01ed0026001800b023204bc0008157029a145c2e8875d11ce242c454844d07fe132c25184ed02fd0016000800302ae002c08c812f0a2e17443ae814d0836116460786d701ea04942fa8bcd0512013c0b28055035e1e744038481177207e405180988007003400480010006174c3af84a5107a001442788910a2e17d45a8843e80070024001801f002e009c2fa85d30ebe24840108517006100862e9875d11ce242c454844d0ebe248454e87650c5a0f3420e80310042153c1d685a5038e0c92010c38d004100c62ef8846804f174c3af8921153a1d744a188a911ce1d94316894514b20f344158815105e2d74572814b0442145c23380a704a60194220819f0d8e0e3415f819704c9005e005801f09960c7403383cd0ba61d7c3ae87671242239c49f8a9d004e00dc0188aa315361a9c00b816b177e014c40d402794b220b45ae8b390215007e00087a910ce208c2e98a590ebe1d7441b8921128a1cec47388a9128603142268221098e029c0138253033e0afc30a849f085a019422088e10d7e0e340d081d1030a14e403540098006002c00c8001001222443da884f10da145c5a483850ebe1d943ae89210d82129431688a912862a7441e84ed07ae041402185b9071a011c1bb87010d3a012c220821304220aec0638b6f020e0b6422b40098006002400f83cd0ba6018401d402382720754403855f1771007e004800b0032004c52c83cd0ba61d7c3b2875d124218b447388a9003e00dc54e803115362a8c010851700a62102010c44d1216008a00fc82b0a2e017a009c01908be004c0ea400980021ea443385d30ebe1d7449088e71152002401080c08013000452c84ed106d000e00680450006002400f8005109e145c2e8875f094a20f42fa87091115007e00580010232007c01d8517102e118c41f841b08b2303c03486d710560a245e685f5108e2f442a28055100e28ac5dc848103fa069404c40558016106c22c8bcd029e03e410e837e807717441c2875f0eba24844a288e711522a7446e805a8013002c001803b00fa174c3af8045094a0adc2e9875f12422a743b3893f0eba239c4a283cd0016132c0048517102e20fc03f80a700622a8c353801702d603ba004c5d30ebe1d7445488e70eca)) (q (ReplayFast.packedGroup 3 0x1b344658245032602a409e80090a0214141bc8174800b002c1c780030002001c033800503060f5c0b185f1056a129438986d504fa17b411c86030eea1b34122809d001e18e40048a00801f04c409e400780160e3c000800306120e5c0b183a1001e08e41b185fd0eea1dbc3bc870b0d9a1aac331801302920f444e088b7126a04f400881bd05ce0ea408480fb08e20d3c1418007032a2582008c93507a2270405083b1142226f400884d5091206c41214013802617c400540138006019c005838f0002058c0078239003a17f43bc86630eea28343668309056a04fc014816304fa0e840de83b1027a0b8426a801501be) (ReplayFast.packedGroup 0 0x3400181630002002c00385ed0c7208e42f882b504fa00140a486030eea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2300350 : (runProg 6 (evenMask 217) (s2300350,get4 s2300350 0) p2300350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h44 h46 h58 h59 h61 h64 h84 h89 h96 h114 h115 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u90 := (R u26 Z1269 26)
  have u91 := (R u27 Z1322 27)
  have u32 := (R u96 Z1587 96)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u116 := (R u115 (R u114 (R u84 Z2677 84) 114) 115)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1220 26) 27) 57)
  have good : Claims4 f s2300350 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4005,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1102 70),Z2183,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4145,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1491,Z2382,Z3386⟩,⟨Z590,Z1746,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3670⟩,⟨(R u1 Z802 1),(R u7 Z1967 7),(R Z2829 u51 51),Z3882⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4027,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1153 71),Z2253,(R u125 Z3240 125)⟩,⟨Z425,(R u27 Z1552 27),Z2401,Z3445⟩,⟨(R u6 Z641 6),Z1802,Z2703,Z3739⟩,⟨(R (R Z921 u20 20) u51 51),(R u71 Z2004 71),Z2862,Z3922⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4103,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u26 Z1283 26),Z2269,(R u96 Z3305 96)⟩,⟨(R u27 Z480 27),(R u96 Z1634 96),Z2427,Z3531⟩,⟨(R u7 Z695 7),(R Z1848 u116 116),(R Z2749 u113 113),Z3823⟩,⟨(R (R u84 Z1002 84) u116 116),Z2048,(R Z2908 u116 116),Z3955⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4123,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u96 (R u84 Z1418 84) 96),Z2357,Z3328⟩,⟨Z532,(R u65 Z1679 65),Z2471,Z3593⟩,⟨Z735,(R u6 Z1915 6),(R u114 Z2790 114),Z3860⟩,⟨(R Z1056 u69 69),Z2117,(R (R (R Z3102 u116 116) u122 122) u123 123),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4009,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1113 7),(R (R Z2194 u44 44) u59 59),Z3198⟩,⟨⟨Z368,Z4160,Z368,Z368⟩,(R u96 Z1509 96),Z2386,Z3408⟩,⟨(R Z602 u5 5),(R Z1769 u51 51),(R u115 Z2639 115),Z3708⟩,⟨(R Z814 u25 25),(R u7 Z1976 7),(R u115 Z2838 115),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4031,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1163,Z2257,(R Z3262 u123 123)⟩,⟨(R u26 Z437 26),(R u96 Z1564 96),Z2410,Z3472⟩,⟨(R u70 Z667 70),Z1815,Z2710,Z3758⟩,⟨(R u115 Z937 115),Z2019,Z2882,Z3931⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4109,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),Z2275,(R u96 Z3309 96)⟩,⟨(R u27 Z493 27),(R u96 Z1638 96),Z2434,Z3563⟩,⟨(R u7 Z703 7),Z1852,Z2757,Z3827⟩,⟨Z1006,Z2059,(R u57 Z2926 57),Z3960⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4129,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1428,Z2362,Z3339⟩,⟨(R Z550 u44 44),Z1695,Z2479,Z3613⟩,⟨(R Z760 u32 32),(R Z1926 u46 46),Z2794,Z3864⟩,⟨(R u6 Z1067 6),(R (R Z2142 u46 46) u58 58),(R u125 (R u121 Z3137 121) 125),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4013,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1127 7),(R (R Z2217 u105 105) u123 123),Z3211⟩,⟨⟨(R u1 Z386 1),Z4164,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u96 Z1523 96),Z2390,Z3425⟩,⟨Z616,(R u115 Z1778 115),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3716⟩,⟨(R (R Z840 u89 89) u113 113),(R u71 Z1991 71),(R u115 Z2844 115),Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4081,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u96 Z1191 96),Z2261,Z3296⟩,⟨Z451,(R u96 Z1618 96),Z2414,Z3491⟩,⟨(R u70 Z674 70),(R Z1824 u44 44),(R Z2721 u61 61),Z3762⟩,⟨(R u84 Z982 84),Z2028,Z2887,Z3935⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4113,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R Z2297 u46 46) u61 61),Z3318⟩,⟨Z507,(R u1 Z1649 1),(R (R Z2459 u46 46) u64 64),Z3570⟩,⟨(R u71 Z720 71),(R Z1874 u5 5),Z2768,Z3833⟩,⟨(R Z1025 u5 5),(R u57 Z2070 57),(R (R (R Z3074 u58 58) u59 59) u64 64),Z3964⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4135,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1453 u25 25) u61 61),Z2369,Z3372⟩,⟨Z555,(R Z1718 u50 50),Z2484,Z3635⟩,⟨Z772,(R u70 Z1944 70),Z2806,Z3874⟩,⟨(R u6 Z1076 6),Z2158,(R u125 (R u121 Z3144 121) 125),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4021,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1144 71),(R (R Z2222 u105 105) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z405 65),(R u27 Z1546 27),Z2395,Z3437⟩,⟨(R Z630 u69 69),(R u115 Z1789 115),(R (R (R Z2670 u20 20) u50 50) u51 51),Z3724⟩,⟨(R u114 (R u84 Z875 84) 114),(R u71 Z1999 71),(R u115 Z2850 115),Z3918⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4087,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1202 84),Z2265,(R u96 Z3300 96)⟩,⟨(R Z472 u90 90),(R u96 Z1626 96),Z2419,Z3501⟩,⟨Z682,Z1829,(R Z2726 u61 61),Z3801⟩,⟨(R u84 Z998 84),Z2039,Z2895,Z3940⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4119,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u27 (R u26 Z1378 26) 27),(R Z2302 u61 61),Z3322⟩,⟨(R Z525 u91 91),(R u1 Z1659 1),Z2464,Z3578⟩,⟨(R u71 Z727 71),(R Z1902 u69 69),Z2782,Z3841⟩,⟨Z1041,(R u57 Z2078 57),Z3097,Z3973⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4139,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u26 Z1486 26),Z2377,Z3380⟩,⟨Z576,(R u114 Z1731 114),(R u57 Z2505 57),Z3653⟩,⟨(R u96 Z784 96),(R u70 Z1950 70),Z2814,Z3878⟩,⟨(R u70 Z1093 70),(R (R Z2166 u105 105) u122 122),(R u125 Z3155 125),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4006,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1103 70),Z2188,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4146,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u26 Z1499 26),Z2383,Z3388⟩,⟨Z596,Z1747,(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3675⟩,⟨(R u1 Z804 1),(R u7 Z1968 7),(R u115 Z2833 115),Z3883⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4028,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1155 71),Z2254,Z3245⟩,⟨Z428,(R u27 Z1553 27),Z2404,Z3446⟩,⟨(R u6 Z647 6),Z1803,Z2704,Z3754⟩,⟨(R u84 Z925 84),Z2011,Z2871,Z3923⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4104,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),Z2271,(R u96 Z3306 96)⟩,⟨Z481,(R u96 Z1635 96),Z2430,Z3545⟩,⟨(R u7 Z697 7),(R Z1849 u116 116),Z2753,Z3824⟩,⟨(R (R u84 Z1003 84) u116 116),Z2049,Z2909,Z3957⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4124,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u96 (R u84 Z1419 84) 96),Z2358,Z3331⟩,⟨Z533,(R (R Z1687 u105 105) u113 113),Z2472,Z3595⟩,⟨Z739,(R u6 Z1918 6),(R u114 Z2791 114),Z3861⟩,⟨Z1057,(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R Z3103 u116 116) u123 123),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1116 7),(R (R Z2195 u44 44) u59 59),Z3200⟩,⟨⟨(R u1 Z373 1),Z4161,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u96 Z1510 96),Z2387,Z3412⟩,⟨Z607,(R Z1772 u51 51),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3710⟩,⟨(R u65 Z821 65),(R u7 Z1977 7),(R u115 Z2839 115),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4078,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1167,Z2258,Z3291⟩,⟨(R u26 Z440 26),(R u96 Z1569 96),Z2411,Z3483⟩,⟨(R u70 Z668 70),(R Z1820 u44 44),Z2712,Z3759⟩,⟨(R u84 Z978 84),Z2022,(R Z2883 u64 64),Z3932⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4110,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R u26 Z1295 26) u58 58),Z2276,(R u96 Z3310 96)⟩,⟨Z496,(R u96 Z1639 96),Z2435,Z3564⟩,⟨(R u7 Z704 7),Z1860,Z2761,Z3828⟩,⟨Z1013,Z2060,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4130,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1431,Z2366,Z3341⟩,⟨(R Z551 u44 44),Z1698,Z2480,Z3620⟩,⟨(R Z763 u32 32),(R u70 Z1935 70),(R u114 Z2796 114),Z3866⟩,⟨(R u6 Z1071 6),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u125 (R u121 Z3138 121) 125),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4014,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1129 7),(R (R Z2219 u105 105) u123 123),Z3231⟩,⟨⟨(R Z391 u25 25),Z4165,(R Z391 u25 25),(R Z391 u25 25)⟩,(R Z1532 u90 90),Z2392,Z3427⟩,⟨Z618,(R u115 Z1780 115),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3718⟩,⟨Z845,(R u71 Z1993 71),(R u115 Z2845 115),Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4082,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u96 (R u84 Z1194 84) 96),Z2262,(R u96 Z3297 96)⟩,⟨Z454,(R u96 Z1621 96),Z2415,Z3495⟩,⟨(R u70 Z676 70),(R Z1825 u44 44),(R Z2722 u61 61),Z3763⟩,⟨(R u84 Z983 84),Z2033,Z2888,Z3936⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4114,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R Z2299 u46 46) u61 61),Z3319⟩,⟨Z513,(R u1 Z1650 1),(R (R Z2460 u44 44) u64 64),Z3572⟩,⟨(R u71 Z721 71),(R Z1875 u5 5),(R Z2776 u50 50),Z3835⟩,⟨(R Z1027 u5 5),(R u57 Z2072 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3969⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4136,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1454 u25 25) u61 61),Z2371,Z3373⟩,⟨Z556,(R u114 Z1722 114),Z2485,Z3641⟩,⟨(R u96 Z775 96),(R u70 Z1946 70),Z2808,Z3875⟩,⟨(R u6 Z1077 6),Z2161,(R u125 (R u121 Z3148 121) 125),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4022,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1146 71),Z2250,(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R Z417 u89 89) u105 105),(R u27 Z1547 27),Z2396,Z3439⟩,⟨Z633,Z1794,(R (R (R Z2671 u20 20) u50 50) u51 51),Z3733⟩,⟨(R u114 Z878 114),(R u71 Z2000 71),Z2856,Z3919⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4088,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u96 Z1204 96),Z2266,Z3301⟩,⟨(R Z473 u90 90),(R u96 Z1628 96),Z2420,Z3505⟩,⟨Z686,Z1834,(R u125 Z2728 125),Z3803⟩,⟨(R (R u84 Z999 84) u116 116),Z2042,Z2899,Z3942⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4120,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u27 (R u26 Z1379 26) 27),(R u125 Z2305 125),Z3323⟩,⟨(R Z526 u91 91),Z1661,Z2465,Z3579⟩,⟨(R u71 Z729 71),Z1905,(R u114 Z2784 114),Z3854⟩,⟨Z1048,(R u57 Z2080 57),(R (R (R Z3099 u116 116) u122 122) u123 123),Z3974⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4142,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u26 Z1487 26),Z2379,Z3382⟩,⟨Z578,(R u114 Z1733 114),(R u57 Z2506 57),Z3654⟩,⟨Z787,(R u70 Z1951 70),Z2815,Z3879⟩,⟨(R u70 Z1095 70),(R (R Z2167 u105 105) u122 122),Z3158,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4007,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1105,(R (R Z2191 u44 44) u59 59),(R u125 Z3187 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4158,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u26 Z1500 26),Z2384,Z3390⟩,⟨Z599,Z1748,(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z3689⟩,⟨(R u1 Z808 1),(R u7 Z1973 7),Z2836,Z3884⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4029,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1156 71),Z2255,(R u125 Z3251 125)⟩,⟨(R u26 Z431 26),(R u96 Z1562 96),Z2408,Z3469⟩,⟨(R u6 Z650 6),Z1805,Z2706,Z3756⟩,⟨(R u115 (R u84 Z928 84) 115),Z2016,(R Z2880 u64 64),Z3924⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4105,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),Z2273,Z3307⟩,⟨(R u27 Z484 27),(R u96 Z1636 96),Z2432,Z3546⟩,⟨(R u7 Z700 7),(R Z1850 u116 116),Z2755,Z3825⟩,⟨Z1004,Z2051,(R Z2910 u116 116),Z3958⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4127,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u96 Z1420 96),Z2359,Z3333⟩,⟨Z538,Z1693,Z2473,Z3596⟩,⟨Z746,(R u6 Z1921 6),(R u114 Z2792 114),Z3862⟩,⟨(R u6 Z1063 6),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u125 (R u121 Z3132 121) 125),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4011,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1118 7),Z2201,Z3204⟩,⟨⟨(R u1 Z379 1),Z4162,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u96 Z1511 96),Z2388,Z3415⟩,⟨Z610,(R u115 Z1775 115),(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3713⟩,⟨(R u65 Z824 65),(R u7 Z1978 7),Z2840,Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4079,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1184 u20 20) u32 32),Z2259,Z3292⟩,⟨Z443,(R u96 Z1570 96),Z2412,Z3488⟩,⟨(R u70 Z670 70),(R Z1821 u44 44),Z2713,Z3760⟩,⟨(R u84 Z979 84),Z2023,(R Z2884 u64 64),Z3933⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4111,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u27 Z1328 27),Z2289,Z3311⟩,⟨Z501,(R u1 Z1644 1),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3566⟩,⟨(R u7 Z706 7),Z1866,Z2762,Z3829⟩,⟨Z1019,Z2061,Z3052,Z3962⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4131,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1450 u25 25) u61 61),Z2367,Z3351⟩,⟨(R Z552 u44 44),Z1704,Z2482,Z3625⟩,⟨(R u96 Z768 96),(R u70 Z1938 70),(R u114 Z2797 114),Z3868⟩,⟨(R u6 Z1073 6),Z2154,(R u125 (R u121 Z3142 121) 125),Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4018,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1130 7),(R (R Z2220 u105 105) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4166,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1534,Z2393,Z3432⟩,⟨Z619,Z1783,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3719⟩,⟨(R u26 Z850 26),(R u71 Z1994 71),Z2846,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4085,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u96 Z1198 96),Z2263,Z3298⟩,⟨Z460,(R u96 Z1622 96),Z2416,Z3498⟩,⟨(R u70 Z677 70),Z1826,(R Z2724 u61 61),Z3769⟩,⟨(R u84 Z985 84),Z2034,Z2889,Z3937⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4115,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R (R Z2300 u46 46) u61 61),Z3320⟩,⟨(R Z521 u91 91),(R u1 Z1653 1),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3574⟩,⟨(R u71 Z723 71),(R Z1900 u69 69),(R Z2779 u50 50),Z3837⟩,⟨Z1032,(R u57 Z2074 57),(R (R (R Z3076 u44 44) u58 58) u59 59),Z3971⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4137,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1475 u89 89),Z2372,Z3375⟩,⟨Z574,(R u114 Z1725 114),Z2486,Z3642⟩,⟨(R u96 Z777 96),(R u70 Z1947 70),Z2809,Z3876⟩,⟨Z1079,(R (R Z2164 u105 105) u122 122),(R u125 (R u121 Z3149 121) 125),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4023,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1148 71),Z2251,(R (R Z3237 u59 59) u61 61)⟩,⟨Z421,Z1549,Z2398,Z3441⟩,⟨(R u6 Z635 6),Z1799,Z2700,Z3735⟩,⟨(R u114 (R u84 Z884 84) 114),(R u71 Z2002 71),Z2859,Z3920⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4089,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u96 (R u84 Z1207 84) 96),Z2267,(R u96 Z3303 96)⟩,⟨Z474,(R u96 Z1629 96),Z2421,Z3519⟩,⟨(R u7 Z691 7),Z1836,Z2729,Z3806⟩,⟨(R (R u84 Z1000 84) u116 116),Z2043,(R Z2906 u116 116),Z3943⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4121,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u27 Z1385 27),(R Z2324 u105 105),Z3325⟩,⟨Z527,(R u65 Z1670 65),Z2466,Z3589⟩,⟨(R u71 Z730 71),(R u6 Z1909 6),(R u114 Z2785 114),Z3858⟩,⟨(R Z1051 u69 69),(R u57 Z2081 57),(R (R (R Z3100 u116 116) u122 122) u123 123),Z3975⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4143,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u26 Z1488 26),Z2380,Z3384⟩,⟨Z579,(R u114 Z1736 114),(R (R Z2511 u50 50) u51 51),Z3656⟩,⟨(R u1 Z795 1),Z1958,Z2820,Z3880⟩,⟨(R u70 Z1099 70),(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4008,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1110,(R (R Z2193 u44 44) u59 59),(R u125 Z3192 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4159,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1505 u32 32),Z2385,Z3403⟩,⟨(R Z601 u5 5),Z1751,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3707⟩,⟨(R u1 Z811 1),(R u7 Z1974 7),(R u115 Z2837 115),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4030,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1158,Z2256,(R u125 Z3252 125)⟩,⟨(R u26 Z433 26),(R u96 Z1563 96),Z2409,Z3470⟩,⟨(R u70 Z664 70),Z1809,Z2707,Z3757⟩,⟨(R u115 (R u84 Z931 84) 115),Z2017,(R Z2881 u64 64),Z3929⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4108,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),Z2274,(R u96 Z3308 96)⟩,⟨(R u27 Z490 27),(R u96 Z1637 96),Z2433,Z3550⟩,⟨(R u7 Z701 7),(R Z1851 u116 116),Z2756,Z3826⟩,⟨Z1005,Z2054,(R Z2911 u116 116),Z3959⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4128,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u84 Z1421 84),Z2361,Z3337⟩,⟨Z544,Z1694,Z2474,Z3599⟩,⟨Z752,(R u6 Z1924 6),Z2793,Z3863⟩,⟨(R u6 Z1065 6),(R (R Z2141 u44 44) u58 58),(R u125 (R u121 Z3136 121) 125),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1122 7),Z2214,(R Z3210 u122 122)⟩,⟨⟨(R u1 Z383 1),Z4163,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u96 Z1522 96),Z2389,Z3424⟩,⟨Z612,Z1777,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3715⟩,⟨(R u65 Z830 65),(R u71 Z1988 71),(R u115 Z2843 115),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4080,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1189 u20 20) u32 32),Z2260,(R u96 Z3294 96)⟩,⟨Z448,(R Z1586 u91 91),Z2413,Z3489⟩,⟨(R u70 Z673 70),(R Z1823 u44 44),Z2719,Z3761⟩,⟨(R u84 Z980 84),Z2025,(R Z2885 u64 64),Z3934⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4112,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2291,Z3317⟩,⟨Z504,(R u1 Z1647 1),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3569⟩,⟨(R u71 Z717 71),Z1869,Z2767,Z3830⟩,⟨Z1022,(R u57 Z2067 57),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3963⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4132,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1451 u25 25) u61 61),Z2368,Z3353⟩,⟨(R Z553 u44 44),(R Z1716 u50 50),Z2483,Z3632⟩,⟨(R u96 Z771 96),(R u70 Z1941 70),Z2803,Z3873⟩,⟨(R u6 Z1074 6),Z2156,(R u125 (R u121 Z3143 121) 125),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4020,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1142 71),(R Z2221 u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z399 65),Z4167,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u27 Z1545 27),Z2394,Z3434⟩,⟨Z622,(R u115 Z1786 115),Z2664,Z3722⟩,⟨(R (R Z868 u20 20) u50 50),(R u71 Z1997 71),(R u115 Z2849 115),Z3917⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,(R u96 (R u84 Z1200 84) 96),Z2264,(R u96 Z3299 96)⟩,⟨(R Z468 u90 90),(R u96 Z1624 96),Z2418,Z3500⟩,⟨(R u70 Z679 70),Z1827,(R Z2725 u61 61),Z3793⟩,⟨(R u84 Z988 84),Z2038,Z2893,Z3938⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4118,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1375,(R (R Z2301 u46 46) u61 61),Z3321⟩,⟨(R Z524 u91 91),(R u1 Z1656 1),Z2462,Z3575⟩,⟨(R u71 Z726 71),(R Z1901 u69 69),(R u114 Z2780 114),Z3840⟩,⟨Z1035,(R u57 Z2076 57),(R (R (R Z3078 u44 44) u58 58) u64 64),Z3972⟩⟩,⟨⟨⟨Z315,Z4138,Z315,Z315⟩,Z1481,Z2374,Z3376⟩,⟨Z575,(R u114 Z1727 114),Z2487,Z3645⟩,⟨(R u96 Z781 96),(R u70 Z1949 70),Z2810,Z3877⟩,⟨(R u70 Z1089 70),(R Z2165 u105 105),(R u125 (R u121 Z3150 121) 125),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4024,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1152 71),Z2252,(R u125 Z3239 125)⟩,⟨(R u26 Z424 26),Z1550,Z2399,Z3443⟩,⟨(R u6 Z638 6),Z1800,Z2701,Z3737⟩,⟨Z898,(R u71 Z2003 71),Z2860,Z3921⟩⟩,⟨⟨⟨Z189,Z4102,Z189,Z189⟩,(R u26 Z1281 26),Z2268,Z3304⟩,⟨(R u27 Z477 27),(R u96 Z1633 96),Z2425,Z3524⟩,⟨(R u7 Z694 7),(R Z1846 u116 116),(R u125 Z2735 125),Z3817⟩,⟨(R (R u84 Z1001 84) u116 116),Z2045,(R Z2907 u116 116),Z3951⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4122,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u26 Z1391 26),Z2356,Z3327⟩,⟨Z528,(R u65 Z1673 65),Z2467,Z3591⟩,⟨(R u71 Z732 71),(R u6 Z1912 6),(R u114 Z2786 114),Z3859⟩,⟨(R Z1053 u69 69),(R u57 Z2083 57),(R (R Z3101 u122 122) u123 123),Z3976⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4144,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1490,Z2381,Z3385⟩,⟨Z580,Z1741,(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z3663⟩,⟨(R u1 Z798 1),(R u7 Z1965 7),Z2821,Z3881⟩,⟨(R u70 Z1100 70),Z2170,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4000⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2300350 ok2300350)
