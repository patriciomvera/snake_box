import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2458822 : Store4 := (node (node (node (node (node (lf 1597587) (lf 136901614280857) (lf 53332555817037) (lf 9445881521099197104318)) (node (lf 119307817394325) (lf 140200551833775) (lf 1585320401457250336) (lf 3473719)) (node (lf 106113677893785) (lf 119310502109321) (lf 16712016103) (lf 3391869)) (node (lf 1466515) (lf 123159329751244) (lf 2039929) (lf 136352327729216))) (node (node (lf 1695903) (lf 137451705696434) (lf 105181121531399715726917660) (lf 1157564758855778496)) (node (lf 120407194820755) (lf 9445602264933595545760) (lf 9445746397716005191888) (lf 3162443)) (node (lf 126455515512999) (lf 5167996997) (lf 8389501005) (lf 105563317338136)) (node (lf 1396149973103861782) (lf 121510599237781) (lf 1153058410315186392) (lf 138552693194836))) (node (node (lf 99516071190675) (lf 12685058205) (lf 139103053717661) (lf 3293453)) (node (lf 14832378013) (lf 112713432342723) (lf 15906709669) (lf 3514795)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 139654017630382) (lf 123156577386536)) (node (lf 66524279136309) (lf 123709622395033) (lf 2056411) (lf 139653010145376))) (node (node (lf 100615582834835) (lf 69823216672799) (lf 123710025195727) (lf 3408169)) (node (lf 14966579355) (lf 113263121064130) (lf 9076870068535266394278) (lf 3506545)) (node (lf 1450033) (lf 14966972619) (lf 2023635) (lf 105565330604086)) (node (lf 66524279021593) (lf 122610379350219) (lf 1139548160517701820) (lf 66524279021593)))) (node (node (node (lf 145140367032329) (lf 136901614182553) (lf 68725718605909) (lf 141304359002337)) (node (lf 6789122479188201341064) (lf 11806208975238779568176) (lf 123710025212065) (lf 3277119)) (node (lf 1008894837821505688) (lf 8560262138234951729288) (lf 136904835915945) (lf 3506557)) (node (lf 1387141674337476628) (lf 6107603027) (lf 206716307046456) (lf 1638472))) (node (node (lf 10403094675) (lf 137451705614490) (lf 123709890977949) (lf 3416479)) (node (lf 4093878299) (lf 13356277955) (lf 9445746397715736690848) (lf 3490133)) (node (lf 1333122667527872520) (lf 7315529805) (lf 1957999) (lf 123155503644696)) (node (lf 105015642742935) (lf 8117540287063797563540) (lf 1153058409375531192) (lf 1884262))) (node (node (lf 99516339658901) (lf 106115557138605) (lf 9298167940976811278492) (lf 3244303)) (node (lf 4228128799) (lf 14295802051) (lf 129757943185572) (lf 3424615)) (node (lf 15906250925) (lf 5436465227) (lf 7449976913) (lf 139649252048936)) (node (lf 31339772715033) (lf 1008925627771322520) (lf 1711436586065690684) (lf 138555109113976))) (node (node (lf 100066162573463) (lf 12953575583) (lf 140202833862815) (lf 3178801)) (node (lf 8191210140627843104918) (lf 1646665) (lf 9076870067985174806694) (lf 3506547)) (node (lf 106114751783085) (lf 16040845519) (lf 2056371) (lf 119858981978166)) (node (lf 136901614297269) (lf 121510733439131) (lf 1720444884832075838) (lf 136901614297269)))) (node (node (node (lf 13423149193) (lf 9150449853405433495704) (lf 53332555767885) (lf 141304358772929)) (node (lf 7969822190145161576584) (lf 106115691421881) (lf 141302345490593) (lf 3440961)) (node (lf 12148088997) (lf 6107537483) (lf 15638012073) (lf 3408255)) (node (lf 103915996881045) (lf 14698569923) (lf 141303956299961) (lf 136352864600136))) (node (node (lf 12013756563) (lf 68723839311901) (lf 139103053766861) (lf 3547567)) (node (lf 6241361941) (lf 13624729795) (lf 15504007363) (lf 3342685)) (node (lf 101716168335497) (lf 14027432139) (lf 7449927759) (lf 139648178307096)) (node (lf 9076653869361651925142) (lf 990910679573102740) (lf 1040507) (lf 123159932829786))) (node (node (lf 810733705035423890) (lf 139101174472861) (lf 53332690034767) (lf 3277079)) (node (lf 6375596055) (lf 954875284611965122) (lf 1892455) (lf 3441003)) (node (lf 1062952877965025444) (lf 6375989323) (lf 1657385143260479536) (lf 116560312827956)) (node (lf 35737953542169) (lf 1794139) (lf 139105067180253) (lf 35737953542169))) (node (node (lf 10330428900450345598984) (lf 140200686117047) (lf 1144037465621381278) (lf 3391797)) (node (lf 53330676293663) (lf 12101532530700077023300) (lf 7047274537) (lf 3424633)) (node (lf 105564995961004) (lf 53331750395977) (lf 1126035161941164210) (lf 138550679928886)) (node (lf 101717107875993) (lf 9224371956933029675210) (lf 141304358953183) (lf 101717107875993)))) (node (node (node (lf 1679533) (lf 16845889725) (lf 68725987057693) (lf 141303956119745)) (node (lf 10537361555) (lf 141300197744817) (lf 141302345474257) (lf 3178821)) (node (lf 127005338443943) (lf 120410416439491) (lf 1941613) (lf 3539327)) (node (lf 846776247694688404) (lf 1531274456545771540) (lf 141303956185305) (lf 119860995244116))) (node (node (lf 29139004497941) (lf 12953559213) (lf 123709890928797) (lf 3178765)) (node (lf 12684861595) (lf 8338874188302428700867) (lf 15906660549) (lf 3408225)) (node (lf 128105521160357) (lf 14027432133) (lf 69826438291535) (lf 109962437656616)) (node (lf 1515577) (lf 136903762026697) (lf 16980599003) (lf 139652607492186))) (node (node (lf 30238650343447) (lf 1564735) (lf 69825498701855) (lf 3195163)) (node (lf 12819112095) (lf 113812943986883) (lf 196819964190790) (lf 3408241)) (node (lf 12819226791) (lf 14027448519) (lf 1007699) (lf 126455917625396)) (node (lf 66524279119897) (lf 104576584825608357357961290) (lf 139104127525053) (lf 66524279119897))) (node (node (lf 119307280507029) (lf 12819292319) (lf 53332689952801) (lf 3522869)) (node (lf 10625612834976808796184) (lf 128107668906183) (lf 8121032777) (lf 3539321)) (node (lf 1482931) (lf 114912858317001) (lf 17114783975) (lf 1572928)) (node (lf 106115288703129) (lf 9224362949183415074970) (lf 140204310257855) (lf 106115288703129))))) (node (node (node (node (lf 1589394) (lf 106115288604825) (lf 68725987057755) (lf 9445881518900173848766)) (node (lf 119307280490633) (lf 140200551833759) (lf 1585320401323032608) (lf 3522871)) (node (lf 123708011454621) (lf 8560262142083443769540) (lf 15638257865) (lf 3416479)) (node (lf 1482805) (lf 123159329751240) (lf 25233924200) (lf 138551351017536))) (node (node (lf 1695919) (lf 1126004373065187482) (lf 123709890978005) (lf 1157563659344150720)) (node (lf 14698143899) (lf 9445602264933595480224) (lf 8302034753247350751392) (lf 3375445)) (node (lf 126456052383911) (lf 6241755211) (lf 16980484301) (lf 109961363914776)) (node (lf 170428060852246) (lf 119311307415701) (lf 1153058410315186360) (lf 139652204838996))) (node (node (lf 117108257235091) (lf 16980091061) (lf 9298167940976811344076) (lf 3326221)) (node (lf 12684861589) (lf 117111478853827) (lf 15637979301) (lf 3539297)) (node (lf 8560118009301034107016) (lf 15906611405) (lf 131407076245678) (lf 126455112319016)) (node (lf 35737953558569) (lf 136904298930329) (lf 2072701) (lf 136354877866086))) (node (node (lf 100615985504407) (lf 1432179870104207390) (lf 140202833862875) (lf 3424553)) (node (lf 12819095703) (lf 126457260597442) (lf 8781695141208057757862) (lf 3359091)) (node (lf 4362477609) (lf 16040714443) (lf 2023603) (lf 109963377180726)) (node (lf 106115288719541) (lf 138003676373211) (lf 2089087) (lf 106115288719541)))) (node (node (node (lf 110512261243017) (lf 7084382990303170461848) (lf 51133398294557) (lf 141304359002305)) (node (lf 7969714099905612644488) (lf 11806208975238779568160) (lf 141302345490649) (lf 3350935)) (node (lf 1008911880453079196) (lf 8560262142083443769480) (lf 128108608430249) (lf 3539325)) (node (lf 169328549208084) (lf 14698586323) (lf 206716307046456) (lf 119860189937736))) (node (node (lf 12013707411) (lf 1548349) (lf 121510733455565) (lf 3449251)) (node (lf 4093911069) (lf 13624713411) (lf 9445746396616225063072) (lf 3539285)) (node (lf 1333122668064743432) (lf 6241755205) (lf 909415) (lf 126454038577176)) (node (lf 135802505322647) (lf 990910679573217428) (lf 8523849851) (lf 2031736))) (node (node (lf 117108525703317) (lf 106115557138589) (lf 9298154428528259072156) (lf 3260687)) (node (lf 6375612447) (lf 13758963909) (lf 127558517031076) (lf 3457383)) (node (lf 12684992677) (lf 6376005711) (lf 7449747505) (lf 100067638165556)) (node (lf 66524279136297) (lf 1117015867454554264) (lf 1711436586065559612) (lf 139654620758136))) (node (node (lf 100066162565266) (lf 17114341567) (lf 140202699612367) (lf 3211569)) (node (lf 1318945) (lf 44535120453701) (lf 1908841) (lf 3252619)) (node (lf 106114751783081) (lf 8781650092566125297862) (lf 1859795) (lf 123157516910646)) (node (lf 106115288719529) (lf 121510733373595) (lf 1720444884831944766) (lf 106115288719529)))) (node (node (node (lf 17985798172) (lf 9150449853405299277976) (lf 68725987057749) (lf 141304224751841)) (node (lf 7969822190145161560200) (lf 141300197744829) (lf 123709890961617) (lf 3473729)) (node (lf 12148121765) (lf 1486237360290627659) (lf 136904835670185) (lf 3441023)) (node (lf 846777897163571364) (lf 14698569875) (lf 136905775456473) (lf 138551887888456))) (node (node (lf 14161240211) (lf 68723570810909) (lf 139103053766813) (lf 3383707)) (node (lf 6241624093) (lf 14161600707) (lf 15906709731) (lf 3318163)) (node (lf 97318121808009) (lf 13758980293) (lf 8523735119) (lf 98967321215016)) (node (lf 9076626847213796245654) (lf 123709622493385) (lf 8523833435) (lf 126458467762266))) (node (node (lf 954848893111279762) (lf 139100905971885) (lf 69825498701915) (lf 3424537)) (node (lf 6375858207) (lf 1630279) (lf 1612349146718330950) (lf 3457387)) (node (lf 11879702695) (lf 6375989319) (lf 1657385143260282928) (lf 1474612)) (node (lf 66524816023605) (lf 52233044189259) (lf 141304224653533) (lf 66524816023605))) (node (node (lf 10330428900450345582600) (lf 140200686117039) (lf 1144036915530023070) (lf 3424565)) (node (lf 35736342732825) (lf 12101532530700077023240) (lf 66527500755017) (lf 3449251)) (node (lf 105564995961000) (lf 5436448841) (lf 17114800375) (lf 139650191573046)) (node (lf 136901614297257) (lf 8191345281055680184474) (lf 141304358887647) (lf 136901614297257)))) (node (node (node (lf 13691617436) (lf 12685041819) (lf 68725718556749) (lf 1157564759124410592)) (node (lf 120407060603027) (lf 106115557171361) (lf 123709890896033) (lf 3227975)) (node (lf 127005875314855) (lf 113263389532354) (lf 1024109) (lf 92369177608216)) (node (lf 846777897163456660) (lf 1531270608053633044) (lf 141303956185273) (lf 123159530176596))) (node (node (lf 46731190542357) (lf 12953559197) (lf 139103322218701) (lf 3195149)) (node (lf 14832345243) (lf 1613893) (lf 15906660517) (lf 3440993)) (node (lf 128104984289417) (lf 14832771277) (lf 140203773452495) (lf 116559507521576)) (node (lf 35737953558581) (lf 119311307448473) (lf 2072827) (lf 126458870415456))) (node (node (lf 152834129723415) (lf 35738356211743) (lf 69825364451407) (lf 3211553)) (node (lf 14966595743) (lf 127007083520195) (lf 131407277777095) (lf 3441009)) (node (lf 16040452263) (lf 14966989007) (lf 24831279186) (lf 136351522422836)) (node (lf 35737953443865) (lf 104576584825608357357961242) (lf 1153060609606910172) (lf 35737953443865))) (node (node (lf 119307280507017) (lf 17114325175) (lf 1585320401457348688) (lf 3359031)) (node (lf 10625756967207516225564) (lf 128106595147913) (lf 8121032745) (lf 3187075)) (node (lf 12148170899) (lf 123709085573321) (lf 17114783927) (lf 119859653066816)) (node (lf 136902151184565) (lf 9224371956382669815962) (lf 9445881521099734106334) (lf 136902151184565))))) (node (node (node (node (lf 40134926082057) (lf 136902151184553) (lf 53332555816989) (lf 9408965512754617893054)) (node (lf 119309428007061) (lf 9371810785588483047582) (lf 123710025212121) (lf 3277117)) (node (lf 123708011454617) (lf 7969930299079227113608) (lf 15638257833) (lf 3441021)) (node (lf 1387141674337476628) (lf 123159329734856) (lf 206716307046456) (lf 139650862661696))) (node (node (lf 13825851550) (lf 137451705696410) (lf 123709890977997) (lf 3219847)) (node (lf 14698111123) (lf 9445602264933327044768) (lf 9445746397716005191840) (lf 3391829)) (node (lf 126456052433063) (lf 7315497035) (lf 16980484269) (lf 1245208)) (node (lf 105015777091751) (lf 121510330671253) (lf 1153058410315055288) (lf 1785946))) (node (node (lf 117108525670547) (lf 16980091053) (lf 8265136760400524181660) (lf 3162383)) (node (lf 14832345237) (lf 13490495683) (lf 15906414757) (lf 3359079)) (node (lf 11879686309) (lf 8707854109071898132676) (lf 139654017433774) (lf 136350717116456)) (node (lf 35737953558553) (lf 136903761928345) (lf 68726792364093) (lf 138553901154406))) (node (node (lf 86871620378770) (lf 12953575607) (lf 123710025195679) (lf 3457321)) (node (lf 14966579351) (lf 126457663258823) (lf 9076843046387410583718) (lf 3391859)) (node (lf 167130062790696) (lf 14966972615) (lf 2056419) (lf 116560447045686)) (node (lf 101717107974313) (lf 122610379350171) (lf 69826438225983) (lf 101717107974313)))) (node (node (node (lf 11275534473) (lf 9150449853405433594024) (lf 68725718605901) (lf 141304358969569)) (node (lf 7969822190145161576596) (lf 11806208975238511067168) (lf 123710025179297) (lf 3375425)) (node (lf 99517413531813) (lf 8560262142083443753096) (lf 16712016073) (lf 3359103)) (node (lf 103916265447573) (lf 14295916739) (lf 141303956300009) (lf 123158724870216))) (node (node (lf 10403111059) (lf 35738221977629) (lf 139103053766869) (lf 3482023)) (node (lf 6241394717) (lf 14161584323) (lf 1892579) (lf 3391835)) (node (lf 10920940896786848227336) (lf 7315497029) (lf 1040495) (lf 136349643374616)) (node (lf 7010591510958326464662) (lf 972894631594852500) (lf 1024123) (lf 2064508))) (node (node (lf 117110136316053) (lf 139101174472885) (lf 9298167940976408625308) (lf 3326223)) (node (lf 6375596059) (lf 14295834821) (lf 129757540286628) (lf 3539303)) (node (lf 15906218149) (lf 7449747535) (lf 7047094321) (lf 105565196386356)) (node (lf 66524279136281) (lf 1117012018828214424) (lf 14020088513050138345532) (lf 139654889193596))) (node (node (lf 1253401) (lf 106115691372719) (lf 140202699612319) (lf 3309873)) (node (lf 35736342749209) (lf 40136939708425) (lf 8121032807) (lf 3375481)) (node (lf 106114751766697) (lf 1712209) (lf 1859763) (lf 126456051843126)) (node (lf 106115288719513) (lf 122610245066907) (lf 1720444884026638398) (lf 106115288719513)))) (node (node (node (lf 1417373) (lf 12819341491) (lf 53332555767837) (lf 141304224751809)) (node (lf 155033153011739) (lf 106115691389089) (lf 141302345474265) (lf 3522881)) (node (lf 98967590600869) (lf 120410416455883) (lf 1117020816129196200) (lf 3473791)) (node (lf 846777897163571348) (lf 1744981) (lf 136905775456441) (lf 139651399532616))) (node (node (lf 7748434236364146507923) (lf 1423172670715232284) (lf 123709890928845) (lf 3211529)) (node (lf 10805813403) (lf 15235342531) (lf 15638225093) (lf 3342687)) (node (lf 128104984289445) (lf 14832738507) (lf 8523735143) (lf 100066832859176)) (node (lf 9076653869361651826838) (lf 136904298930389) (lf 1007707) (lf 136354072559706))) (node (node (lf 954862087519248530) (lf 139100905971869) (lf 53332690034719) (lf 3490073)) (node (lf 10805829787) (lf 56630151028807) (lf 196819964199015) (lf 3285391)) (node (lf 12819243183) (lf 7449862223) (lf 1657385142991847472) (lf 119858847760436)) (node (lf 31339638497305) (lf 51133398278219) (lf 141304224653501) (lf 31339638497305))) (node (node (lf 88520954929301) (lf 140200686117023) (lf 1843297) (lf 3473717)) (node (lf 53330676293661) (lf 12101532530700077006856) (lf 66527500754985) (lf 3473785)) (node (lf 105564995944616) (lf 6510223437) (lf 16712130791) (lf 109964048269376)) (node (lf 136901614297241) (lf 9224371956933029675162) (lf 141304358887615) (lf 136901614297241)))) (node (node (node (lf 18120032286) (lf 12819259547) (lf 68725718556701) (lf 1157564759124410560)) (node (lf 14698127515) (lf 7121298999747529801888) (lf 141302345474209) (lf 3457353)) (node (lf 127005875364007) (lf 119860593524939) (lf 893005) (lf 98966247473176)) (node (lf 1499191) (lf 1531274456545656852) (lf 141303956054201) (lf 126458065109076))) (node (node (lf 46732801155093) (lf 16980123837) (lf 139103322218653) (lf 3244301)) (node (lf 10805813397) (lf 46734412161093) (lf 15235326117) (lf 3473761)) (node (lf 6789194545579406164104) (lf 15906513101) (lf 140203773452463) (lf 1376296)) (node (lf 31339772813353) (lf 136903762026649) (lf 17114816731) (lf 136354475212896))) (node (node (lf 152835740385303) (lf 69823350956087) (lf 69825364451359) (lf 3277089)) (node (lf 10671579287) (lf 127007486189767) (lf 128108608413863) (lf 3457393)) (node (lf 16040583343) (lf 16040730831) (lf 2056439) (lf 138550545711156)) (node (lf 66524816023593) (lf 104576584816600607743361050) (lf 1153060609606910140) (lf 66524816023593))) (node (node (lf 119309428007063) (lf 17114325167) (lf 1585320401457348640) (lf 3408183)) (node (lf 106113677910169) (lf 128107132035269) (lf 7047028777) (lf 3219847)) (node (lf 1499315) (lf 123709085556937) (lf 16577781943) (lf 123158187999296)) (node (lf 101716973658265) (lf 1810525) (lf 9445881521099734106302) (lf 101716973658265))))) (node (node (node (node (lf 145138219417609) (lf 136902151184537) (lf 51133398294605) (lf 141304359002361)) (node (lf 101715631349897) (lf 1581121) (lf 141302345490653) (lf 3211583)) (node (lf 864779649745649816) (lf 8560226109437932765320) (lf 136904835915977) (lf 3473789)) (node (lf 169328817668149) (lf 1728595) (lf 25233924152) (lf 116561655005256))) (node (node (lf 10134659219) (lf 137451571396762) (lf 139103322218715) (lf 3350935)) (node (lf 981871590655615122) (lf 9445602263833815416992) (lf 9445746397716005126304) (lf 3424597)) (node (lf 1384489) (lf 6241787981) (lf 138554371571884) (lf 119856968712216)) (node (lf 135802505339063) (lf 990910679573217476) (lf 1121531562716496056) (lf 1835104))) (node (node (lf 117110136283283) (lf 16980091037) (lf 9298167940976811344028) (lf 3211535)) (node (lf 14832607389) (lf 13758931139) (lf 129757943185604) (lf 3408231)) (node (lf 12685025453) (lf 1695823) (lf 7449976937) (lf 138549740404776)) (node (lf 66524816023607) (lf 1117015867454554312) (lf 1711436586065690716) (lf 139653412798566))) (node (node (lf 100065759912082) (lf 12953575599) (lf 140202833862863) (lf 3506473)) (node (lf 14966841503) (lf 126457663250626) (lf 9076870068535266164902) (lf 3424627)) (node (lf 97318524526761) (lf 16040714439) (lf 2056403) (lf 1490998)) (node (lf 101717107974297) (lf 121510733439179) (lf 1720444884832075870) (lf 101717107974297)))) (node (node (node (lf 13423018121) (lf 9150418326558640242840) (lf 68725718605853) (lf 141304358969537)) (node (lf 7969822186296669536392) (lf 11806208974138999439392) (lf 141302345490641) (lf 3408193)) (node (lf 11611218085) (lf 1663051) (lf 16712016041) (lf 3383707)) (node (lf 101716973625493) (lf 14295916691) (lf 141303956299993) (lf 126457259802696))) (node (node (lf 14161207443) (lf 68723839311925) (lf 121510733455517) (lf 3514795)) (node (lf 4093878293) (lf 15235326147) (lf 1859779) (lf 3277149)) (node (lf 92919941079177) (lf 7315628109) (lf 8523735143) (lf 138548666662936)) (node (lf 9076653869361651925158) (lf 990909030104334484) (lf 8389615707) (lf 2080894))) (node (node (lf 117110136348821) (lf 139101174472877) (lf 1826911) (lf 3227927)) (node (lf 4228112407) (lf 14295867589) (lf 129757942939812) (lf 3391851)) (node (lf 15906349229) (lf 5302214727) (lf 1657385143260479568) (lf 109963242962996)) (node (lf 35737953542185) (lf 1117015867454455960) (lf 1711436585126035516) (lf 35737953542185))) (node (node (lf 10330428900450345598996) (lf 106115691372703) (lf 1008928926708908190) (lf 3375413)) (node (lf 53328528793625) (lf 44535120437257) (lf 7047274569) (lf 3408249)) (node (lf 97318457409704) (lf 6510223439) (lf 1728691) (lf 136351656640566)) (node (lf 136902151184567) (lf 122610245001371) (lf 14093884496544365527102) (lf 136902151184567)))) (node (node (node (lf 1679517) (lf 12819341467) (lf 68725987057741) (lf 141304224555201)) (node (lf 10671595675) (lf 141300197744825) (lf 123709890961569) (lf 3547567)) (node (lf 100617059377319) (lf 120410282221763) (lf 1630370142700273738) (lf 3506559)) (node (lf 828761849185206420) (lf 1531274456545771588) (lf 136905775325369) (lf 1736788))) (node (node (lf 1220629) (lf 12953559221) (lf 139103322218709) (lf 3227913)) (node (lf 10537361557) (lf 14161633475) (lf 15638225061) (lf 3375457)) (node (lf 101716168319113) (lf 15906480331) (lf 8523735119) (lf 105564391079976)) (node (lf 9076653868811560468630) (lf 123709622493337) (lf 17114833147) (lf 138553095848026))) (node (node (lf 954862087519273109) (lf 9298023808193998979228) (lf 69825498701903) (lf 3522841)) (node (lf 10805829783) (lf 179225630408775) (lf 1612349146718330950) (lf 3375473)) (node (lf 16040468655) (lf 14027448523) (lf 1657384043480219696) (lf 123157382692916)) (node (lf 66524279119913) (lf 52232909905995) (lf 141304224522429) (lf 66524279119913))) (node (node (lf 101715094462613) (lf 12819292335) (lf 53332690051153) (lf 3506485)) (node (lf 53330676293657) (lf 128106595147973) (lf 57731273269289) (lf 3506553)) (node (lf 12282405043) (lf 6510223433) (lf 16712130743) (lf 116561118134336)) (node (lf 106115288703145) (lf 9224371956933029609626) (lf 140204310388927) (lf 106115288703145)))) (node (node (node (lf 1433759) (lf 104466222563482) (lf 105180088500219139439820828) (lf 1157564759124213952)) (node (lf 10671579283) (lf 9445602264933595545776) (lf 141302345375905) (lf 3490121)) (node (lf 100067236446375) (lf 1679437) (lf 8389501005) (lf 100065759117336)) (node (lf 170428463513655) (lf 121510599237829) (lf 136904835801273) (lf 136353669906516))) (node (node (lf 46732801187861) (lf 12685058221) (lf 139103053717709) (lf 3260685)) (node (lf 12684894365) (lf 178125984563269) (lf 15906709701) (lf 3490145)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 139654017630414) (lf 119858042454056)) (node (lf 31339772813337) (lf 136904298930377) (lf 2089211) (lf 138553498501216))) (node (node (lf 87421443301523) (lf 69823350956063) (lf 12913153249393756454942) (lf 3375401)) (node (lf 12819095707) (lf 127007486173379) (lf 9076870068535266394310) (lf 3482023)) (node (lf 1071961176731410598) (lf 13893198023) (lf 2023651) (lf 139650057355316)) (node (lf 66524816023577) (lf 122610379350227) (lf 1153060609606779068) (lf 66524816023577))) (node (node (lf 101715631349909) (lf 17114325151) (lf 12986944728738600452128) (lf 3424567)) (node (lf 123705863954585) (lf 128107668906181) (lf 66527500509225) (lf 3375485)) (node (lf 12282388627) (lf 114912791199944) (lf 1144050661371723958) (lf 126456722931776)) (node (lf 136901614280873) (lf 53332555817045) (lf 9445881521099733975230) (lf 136901614280873))))))
set_option maxRecDepth 524288 in
private def p2458822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x171c3f383968d4f1bcc35346538de6194a4c4c60f0b49261e2f489858c521c424c1c9450b8d26060be8265044125fe02381948d071a5c341497d8a5a25ee2d885e892f305dc2b8497781ee120a32cc6fd0cb20252387c8510bcd1b8e38786e292eb24a42f3497390da16124b8c5b70bf525be38a855512db1b7c36e48b38b0622cc1cb46cb8d9613524b5c4ad0222141426549698a0a131a324c6490039259e27c860391b22572300c6010aba180a4b2c59f0549258e2758582917f1aec24148b58c1622fa387c70f11691b0612182268d7f1b0435f496191f6161a314c6290e0225724afc3fd12bb16b4479491380020294489495b8ac6088226dc4c709b60ae24acc17d04f6255e2df822092ab0f94113462b8a3615420c3c62b0ce6061a4a9c5ad11a9254637786290e02253e2d685c6929b16b42e5494b82fa08a2372c6290dca156a4a4c52f0bcd251e49484d6928b20a437f46798e1619e40c3470d8e1a1b5e38786d6928705e41114941809a024a49fc8a70bcd24f629584d2911713e4445892e927709640cf462f8c5e1afa49cc047033124de0bc8220926b1fdc2c14933841a013410846338dda18cc38689318b62239a445c88b0b0524be1bb847a90c7156c26a88630dc924b60cf892b8e2619fe379867e92531c4c493c6f30d91249647186a291f323e41cc4923838e161a317c90b0c5e1b82352c6a50c521ae423e492182ee12b42b8488b91161bc248fc22b0b95247607b847c8b13078427f8588923713ec2c448f991f21a9248cc1630aa11a860f981b2830b061411585e08c7307fc2d1431380260c4c3508638922f16e421385de922b03dc451491386360fea34ac5b70bb519c60c288f90ce118c63188694922316fc2fe490f83d205dc0c9490d86ee153a485c3770aad24261fe82bb075d241e2dd8220920b03cc01c806e8c8f191c00e490381ee1202480c53509a923fe31c801291fb00f40c548fb8b5a23d247cc6290dde161a47bc62b0ce606223f4c7e90de123d637786290e0223ce28d85c691e313e42c148ef807a0e62476c1d90b0d23ae12c822091d3160c37686330e1a239e29685e691cb160c37688e38c661b8e371855a91bf160c01e88df0ded238638488df8d520e6246ec7050c561bc42c348db8b8e2366380862911af1bbc2c148d5845e172a469c7f70b11234601e81888d431bec35048cf87160fd2466c22b054d232e08d814090bb094442e48c9867a0ce4263482d919210ec41648c98ff2176c2ee843d10b9231e19f82d09187093c29185251185231625684ca9187201c00d88c184a2177a127c5db0bba093c403c433100d22fe13885b70bfd22f6126819491770b7426f48b98b66229245bc713110e160a34ec6df0d3922d637685849167215c37748b18296006a457c25d0bd122b610085a4915708042d148a98b8e229e42786fe914b09742f5465f8cbe04aa096c16302591a2600e82630c961b5434446b5808e029401a434d86960d32326c179046e064a313c6b5003a189c32648a386ee1202450c5390bcd227e0f485a6913b0294114489b849a177a331c6f30cc5226616684c68fcf1f9c35348978a5e134a43bc26510ed225608d84e0912714ec2fd48918bce223e42786b6911b0564012488b8c561aea1a6c34d0bcd22260fd85a48d1b1c0c33846558d82195226cc53509b119ee33d870f0d19221e31586f0910b1bc437986909107144c42a48818bd60d542f4487f8dfa196243ec17d047a088a43dc8510bd521e629985e690ef05f40d84875903a1352439c2cf003519962bb817703d206c2316c62d0cc919be2ad866f0e1e1b8a438c509040a168a437c5cb10db1bbc435c7030e0121a630c85a090cf07ec2d147f58b7e09ac3fa48658b720fd2431c6290d8d218622985ea90bf0e2c21183f48cf318c433c485d849e006a42dc6ef0e0619c40c546a98c5e1aa242cc6a90d8219da42bc7030d4921560ff85a690a714bc2c585e910a31bb4427c70f0e192136162800290971554424c6f10de61b6a423c2d509a5211634e86df0de9210e30585da8ccf1a7c33348418a02168234fc62f0d3d20fe1dc85a08d371bac34d439b87120e6a410c8210ce120f62db860b049a1772414c70f0d891a6619f801a86430cd441442bf86420c4c15f86a10df61a6241dc4cb09920d04168483586ce20d241cc53d06ce009241bc5750ae120d60ae802490670c5c0014831900a08a2417c5df048e091400d882d8a46176a32fc6c50e1e197a415c80b07e120a619b85da904f09fc412c27d0049208e27684d490431c0c377481f8a4a177240ec6df0d95206e1f58226903300dc1cc4817818e088a40ac0a507e9204e1348222902311b4407c46b0049203626684c70a1e0452405c39310130e4400148078862006a402c1810005191e32386258026189431d48038a561352400c6ef0fff18a433881868ffb1c3c33d47fb8632000a3fcc52500351fde37686330d8a13523fac179046e088a3f9c56d0ac61f8a3f8c22f0b911fbe16c87ed86320ae23f5c64700391fa62e387e78c561c123f2c4ed0b091f8e08d84e48fc301341d647df89da160a3eec11109951f4e3e987d08fab074c3b047d38fa61f5408887db8ec21f660ee87348faf13b43ce47d58fa6072c0e381110e6d1f4e0dc81930fa31f3c3b081d30e951f3e0e081c70e99) (ReplayFast.packedGroup 6 0x1340ca4acd85660d641734acb84a6095400d46998bba176c12982550d312b262ee85db0992031c4584ac7848a091c4d1801b0682176a562c38907fe23ba561c2a905cd2b062ae856304512afe5448228957b153c424c8490b092aee08884c89573058c27d8554956f08c4079828e81b7036c0834ab58c4a2ad2362c6c50aa119360fc864c956b0d4c559c0d30fd52ac608d81f3027d2abe1d583ad018e21ca556c51100160c22555c4c109860d12528c3b514a12aa622d85e687b70e241ed482190420622553c619149523460e888d08c4f0e2c21183aa88bf189c22f48418aea2102552c2b106be0b82460c619077e14342d0855d0dab1b5421e88c095470ed42d247f98a461fe2550c35305e52a4e1d98423071629fa1b8c377125e0dc42408419152525be4b785e8953f076c07b828c953b2a241d7463d8c6e18f254dc47b0196120a1bac375065a153a54cc3c50dd12a5e26484cd0a1a0b424a3c38b1479228629c82d5128e228254ac4eb09e2169c2ba85770ed91bce1e286f28e0715d43814a9381de191a548c30d098e0c2419e835907012a3e16982b8951b0ee453f465d8cba0fc2545c3730a3a153a32ec0e107f103e607c801d0cb92a2605b802900a1104620887ea950f0cbc3124a85877629fa4f4c41313d11abe45385ea80e3033c0648070883f107c31f86ae86e3105c1b84a5183de2942541c3bd0e492a0616684ce94ff0b341d34a7d85920e9a539c45714e529ee2ba84e894f314bc3ac4a77807601ca53ac5b90bbe17742928806949315dc5244a71878a29c2523c1a1148e016a539c34d08f5093e2dc824e94e314342d04a6f878a2932536c03f031129ae06d82a294d3001417a41b58b72177c2ed81b507e9269e2dc842d0bbe176c0a7838b134e148c00d80b901860fe41d78a6786c2265a208c4150822189237ec3770df91c3e3878584880310041b8c37108f5299626584c7029a0452373c1630dcd298e1bb8a60912314bc448892e94c31404286878e94bf14d452ec6e514b71c442f34a5986ce0b8252bc4ad0a0215d426f4a55871a0b2415c4a53895a131a528c5770b49293e2bb8a4e949b15d45264a4f83ea1692525c3bd1495293628385a09497081c2d24a4983ea168a523c64f0c912916372871094870c8415c8341067e176a520ca4103ba074c3994a418e6e075c3a64a3f947e072c0eb874a947f1ccc0e08734947b1ebc3d38a3b88a61e923dac7bd08061ed21adc35b06ca0c2a51cc37506de191a51bc04f0496065251aca350e6a078438f4a35839a072c38d4a3381b60422518c36506c20ae2517c0e500d128b61ad838294571f1c514c52b0a2d289e0728064944b12c426f491390fa11241d3487d875a03141d3485382f60e3c2b8482d809a0232381c3b90de7141c2d346eb87721ba628685a68dcf03dc0ed828e8cf719ec14446d58c2e20b2356c4ed10a51a5e2e089128d17099443e40138d16004a00ec6d5003918fe36a863e8c9f1bac32746378dd618da321c6f30c85195e38186ac8c971a5c32b455b8dd2156a321c6e70ab50076325801c8027190c009463f8c7e004a511c3430035136e25884da92270e4c489490583a22412510c5bb0bbd274e10489d2942f15f450b49a98afa26a237dc1ed0df524862be892090fb16ec43e4a1f8b561fc250ec5ab0bd1275630a89d4943707ec32649bb83ee26ea45ac57b1169265e19989969433143c2d34a1782fa26a250ac0f703a20a2a509c0c7089a284600c8256941f002c0484a0d8c66161a505c25912f5282629685e88e1b1c342f449d58b7627524f3c8510b0d1bf6296854e8c77004c31d86fd0cd6279a378c6f10de61c4c4bd46df840a26da369c6df0da5281e2d6851b137b26f42c34a058016024a501c10f028528062ba89b690e315d443846738de619ca4ffc84d098d27f637786cf8e061b3a4fdc579122126f64de86ee93f310644fbc2330b9500e601c8233031127d6058818893e71b2436d46b38de21bcc38289ea8c83004c359864093e315bc111409f813e000a4f7c519099927b62d689eb8a3617224f4c4030f31279e0b285508dbb1b7436f86bc93cb08ac4d849e3930a24c2380c7030e02272c2e449e18b5617224efc55d04412776201895c93b71e7429a87a293b3004c31d86fd0cd605924ebc0370311275611e85dc93a7144c4e8c3c50b51273e01480b700a927360058088939708ac11049c98e1a15424e3c5af138b100c2e3463d8c7a004a4e1c51b138324c445385c8937f08ac4dec7030e0217224ddc1110c99241e11e89069373035405a8108936f143c2d149b58e261b2629786c88daf1354362c6d70d8925d62978975120126ce29a879c936315442e489af90d61b624d6c2cb098d1b2e37a86df0a561b2a334c5ad0b9119160b2801d0c8a19a24d5c94509a926a608d81ae8d931bcc36484d4934f0e2c21685df119e06d61f8814f01720c8400d41ad836a158c0d648958afa22524d2c7050d7610642e580ab08f9200640085869347110421f801a934310ec21e801a933f04e409b830c933b0ddc29584ef1337146c2a74999832e064c06180528df709bc03181b0856f0fd41fb82b70635191637d8644932f0aac18d49958c0a17ec135862293271bec322801c9323181c2b98970931f16ac2e3498d82c6155a0c7c18f0995262e31486c68fcf)) (q (ReplayFast.packedGroup 6 0x26e406a8181084e029a617c3430ba20524616cb45003530ae102829f054205b4060801a950f07b443b488180920652125c24b0492006a056c22f0b561a4438287130516287c46a8881015a2a1a580c1df01ee2c02614c3930005309e0fa81f3001907360e68721038e1c7a0e6c1df039a1d8206dc4ab01b61282612c5dd0bb610fc5654c238b7615c254fc163153d29662708a5909c930864978788983f14f42fe4c1d844e037c0534c1b847608e400d48bb8a0622ea60cc5e1182f091c122801a982b09940d74c138e7a07743bc4c1183862b9259cc2270442037c59c4c0f85ba138a606c42f0856006a605c04d017e0304567856f075530260e987e4980f05340cc4c0588da0092601c5fd0a8206da600c9a30a4d2ffe0888abb09960d045ae492392461f7c3b9857d0f8d2ff62af85611445129625284a906760dfa5fdc14f029a066a283c507060e0c0c1e2800c97930e4400d8807062e0fc20d9c57d036613945e484e097f326bc2a74bf78b7e2c4a5fac5630ada13945128bf382b6047a5f8c4350872006a5f7cbef0f9a16bc3dc4bef8b5616cc3db4a23859a29fc26384cb10fa288a5f6c14d00352bf62ba8afc931315cc4c44beb800201925f4c53d0c092f860738be097cf10244c74be58a0613825f1c5b10bd52f8606f886497bf02741134bdd839a1d2a1eeca45178d0f6637780cd8b6a1b9204ac3dd07b2033404a493f8b5624fc4c74bdb8dca1c442f74bd988122f5e56985c697ab005422649e993d21e6c20487b097a70cd418d4bd186ae0cc41c046a581ee1a944774b2f807a07445974bcf84fe00925e6c0e50a812f2e0ae8542960b2c1446a4bc981c620d23fbc00b028515060ad80248a7f27a42e344e7816e006a271c4e709c5111e29f80230a81110e2218017088d1f9e2d687e689eb13d43fb4a5f8b62297a5e3c53512f51bce2ba86f296cf16ec5b34b2b8ae62caa5e2c5730f5d29562578a54917722ec0124b33805a2cca5e1c64b0d552f062bb81f515312efe11e8a20977b0b341d74bbb84ba17b629a85ec9773114c201847a976f0ddc55e480183a608bc4004bb58af605f413d81ae933305dc4cc812090f3115c43c48438b6e210a5d9c50314c91bf627e86fc976300f40df8188975f01345d6c1fd032d2eae382888711d92ea64a88582974f15e42df8570974b09745a44a4b8ae6183c5254ba3848617825d0c26b0bf9226e2db860b11351b360008050865f104c4c74329865e0ca4241467783a219da341c6cd0d062b925cfc593074d22e622988b8973b08c420ec41d0b952e6e20d82bd072d0fb61f6822897332ae40034139898e133409c8514972f15ec13885fe926f170449b4b958a362c8a5c9c1eb13512e461c980a50b820fd25c7c4fd000a076c096435580a606621a5c34b06aa153a3f1c5050fc52e360b1828e971713ec48c4999832e009c4cc40ef81de11f215ac2b505cd2e262d885e6970f02941134b85909e25225c1c56d0abe07ac0d84b8192e6171a5bfc86b16fb10244ae47e78a361f9a5bdc0a507f11b5e36b855496f326742098b778c521b625bac38b0ae1216e42d858696e7024c048802700d5139e2af84e696e3075c0c54b6f8afa15c25b6c04d07552b0e1858ac306192dae1328b69016e087a5b4c1e303292d9e1218936824306cc09081b096cb00040294b5d832e064c0618b5c96c705e45b0c19316bf08fc120801a96bb053c00d4b5b8a1221525acc1ff040200325abc343018e006a5aac179159d2d4e12285dc96a309d42ff4b4f8c1616dc29e82730bf92d363078870969712bc0014881910203243f5495390d6254a568c38b15a2233a5a4c1bb033d2b361868acd06112d1e061805085ff0bfc4634b45818e02ec1124b43877601420a3c14702e12d060898806967f15a40ca4b3d817a0a8a59dc0c102112ce605d80a695670d2c55946958c121a522e7c22f0b9d285e0f58265142d2cde0f581ac966b0efc5264a518c322942599c0dd00c92cc61c486e4965f03dc0374b2d84f62442595c3b50c1a1692594c25f0c8d2ac630785a28197142455840c98192032c2f54b2786c60c6a592c15502e104860ac81209647058c11789b0964321ac3474b1f8d96160a58ec24303312c6e2d686e4963310242d785ca962f0e242048398962b058c1bb8554962709f41104b118b0e2c3e37a881d161b13b44014b0b814608a2584c5b50c852c1e31e8006960b06ec33c4b03845e06ec0c3871294db08b45364b018b0e22141454aff8b76178257ec5090b4d2bee12e86ac95f321b4491455b8b6a156a33bc22f007a104c0c486770ce61aa438283990ab2235257bc5a50b42143c1054537823e13a2130c5371325068613081a101a217aa57ac26100b206824a2c94512012bce2168af187160eba33ec6e50cfa067a342c41b0b8d0a460cb8291033118fe2b985fc846b18fc342823495db104c4ae4ad9803e2b62469c4ed11a5246e2788aec8fef072c3fb891a95df08dc1104aed8a56218a575c38907310a2614680ab05112ba62b4856304d61844573c4630bfd2b9612e819e95c716ac46a4ae181ce038411248898c32222256fc13f0286054c0b846c582c61b1426a4add894e1664251488f911e24ba56dc5010b452b66010854295af09ac30785fe95ab144c2d34ad391c61bfa568c36107f1288e0a68a22959f) (q (ReplayFast.packedGroup 6 0x1cbc16685050f5632e4463472f8d6e01fc21682ff074a0cfc1fe825909d61cbc13284c3059a0a6465588c70f5632b44a9c6ed109e2822463c7950f96259c3e6472f85fe1adc03f842307160cfc46385c10e5e23ee011801f08e223d634b8002918f0e2c2e0817d096a0b342b8857d0a291cbe14286b381ce337a17fc6b700fe10b41d28423067e096413d826b09860b3414c82ff0a0a13ac3d585830dea1bb44b687fd0f5a1d4c64287d5033d0bfe13d86b705fe01fc13f82cd0022108c135842f02160e9419f84c305320834049842d07fa13ac35987810eb61f244a98c808d671eb4275826b0d6e0ff412c85ad0e5e08ac34cc8050b823084113429982f2334203fc6b705fe0cfc27588c7096a130c17e85030a2233dc14c8c29084e0ff412c807f0d3233c447d8ca68d33099434c8cff0f911a6652085850dde21ac3d787790ea62b8c3d6407f884e32ac2e0817916be2d8c3598571033233840d3861d00fe084214cc5c1067e0aec34c8299070e15bc1f485c1190e201c12282268533170468088f5100e091453a8621053233ec681c57f0ae123d612c8cf107fa32ac47a8ca699e31f2c4da87c291eb23d46564699867e05e46788b63089a1a6414b86209a03170412c817d04ca15c431081a716c63404403824514e9340665587ab14821ea435687ae99ef1adc46385110a06130c2758cf691f723ec6564cff8e8a1f0c3c0875b0b5a146c67ec52b164533ee10a815080ff01fc2544cf996be089a67bc27d04d605cc13d8cf7100e09140a84cf787fa329c30187aa85ff0e7c17f48c38c2a230a67ac7c10f461d7c3c286a50e6133a667487cb0f221ef444785ea99d3160c376884f0bd61e5444587c0994710a400d49238f121e9c5bc87a8923f33a431046b387c60f7c22783fd186209642b8857f034e328c0c987ad0456247c35986ff109e17ac3e589230f0933ce0cc819303ce014a148c2910496014c0fc819299e303140638198999307946644cef84560542674c29902a1338614a82970951328e0bb8ca2910b077c4424b0183ce3322397c5830dde21ac2e587bf0f062c043974cdf8042037c4cb83fa99a32d7c0cc4cb3838e161235bc5c10d6e178410b8245048e31cc00d82cb058e33a235bc5c10d6e32561648c731843029400146b789863344659825909d63384280850d19ae2dec66f8003072200946718461089e336464d8c950f5a1c4c35b892719a61e5c2098c2099db24a45e34ceb8b8205f42bb8cea99bf170466f4ce38b82205466583f099a3170401181551016265c5bd83f90006085c04e82c719a133866708ce304b233b21b0c02506c22dea676c44f09d61eac2c186ed192a1eba675c80b0ae133a666b8ce796f6000a672c17d0b820e441638571034e2d8a5bdc5c107262dea671c5c1102a332c40483f099c309f4408827d0b8232cc40a8ccb19bf32f40124cdd8f96331c2c2493982f624e266dc9010f8933663e687a30f2a1f1c5bc87c0999f1e7c66787c899071f343d187cb0f2a320c3e04cd786660aac1684cd58f9a1f143e4875d0e5e07643564cd390061eea668c1510035333e3c887bd16f21f0a666cbc70efd332e1558002999305dc0cb4cc78ee607043af4cb3804232ca662c2a905c1330e01680648a6f14242ba8536998316c44ba47d58faa1dbc0dd87808fab1f3c3ea4cbf8b1a15c265ec46b105532ee00f802308e132e645b8c9a996f1c4c4438cac996b146c4d84cb381ce037c4cb83f2996307342c24caf8b8215ac2f0821707f126d64da8bc6995716b46554cad947e1612655c5b10f992a7e3188a9e87ef039c06f83f387e6159c1fb4ca9811e024405e8054994f1f243a387710f8a329629584f49947092c650c1e30325327e0fc8ace993b213c64dcbc70f513266520858a992f160c3e14c95909e2f8a649c0230042064c0cc80530c9a079c1424c9183fe064a643cc870f59323e0b68150991b22dc2f54c8b8bc2176c11e86209913064c0cc81fd00a5321e3d3879708261f9a642c7630eda26743b54c838826259a640c6ef18ff160c3d548938af2224a5efcb5f17bd31f606e802d00d531ee3e284090f6531e62dd8181045120561c9881498ef04440fb819a98eb0ce419f84aa963b05e458e4c7387162b444cb83f898e330c40cc4c6f875e00dc3384c6d872e31ae1c487a49103006c125888098d30ecc62b4c678ada065a631c4ad18c5319615d896a909313e40ee81631091318e27484df0a0a047a630c10d03352c1e07a80f7160d317e30086050b6e188a424c8491215317625684e898b712b428284e0917712b445d4c598a361eb20bfc17f00052e565ca877898af12b42818a2298ab03844a54c53845a28e2628c5bf0451210e42182518bbe09443fc4c4f82120a9243ec3ad10fa0142626c3af00f20e9a243c48b090d1fce28582db0fe5121e24383a6981f14ec6074c4b845e0a2a3f1c4ad0fc529de132822281e703cc53b426d84de09b40124c4982ee07944d44c4789f61d0a622c6230bfd221627d8885153d05c60a0813f028a05c2621c01b059e0e9a620c017017a0dfc2514c3f8962000a61ec86b138d30ee0a2816e987304741408be90aca138261bc3b717e20eaa61ac11316ba1332442c8850b1530ce13d85bf0c0930c60bd8002985f054c0b745d18ba2185461782a3053e030410382250442) (ReplayFast.packedGroup 6 0x18845818afb05ee0bf422383e7058a23d257dc5c119ae0b441c283910552111c1fd836b0c9925ce2e082ab067e01fc61685c107be0aac03f897305ee0bf42238afb07cf0dac1f383eb1a492bee1558973058a0f7c19f88f492e734a4155833f002a11342e083df07fa01fc2758cd705a214540008391088e349469080a315f61eac3d687530ef225740e9897295f70aa400a833f18362e340b6802506d6126424d82a282771f243e687830f8a1dc409d8afa9a43130c5af817919e63482695c15f004934a61c583df00fe0b242e08c211a49349e60d82209a4b0fec114818119952d165a2844c9a2b306c11243df9a2a0aac1f18d2507be201c3038b5287bf0aac19f807f1a2a349457383df089a0f8c5a2424f8c2a093a692cd150a02113c27587af19821ea2691c2a30b360a7268ac2ab0c0601fc65fc80707ca0f8c12282248c070aac1fe84eb0f56180c3d64c5d811608421efc2c9055601fc1f28ac107c60f7c4028d148ab30f941f18830855730a41c882ab055e156465f8c5d19c532fe2dc85e10bb60fe410d8cbe99df1184232802498bb31746148559059233ba687c1790ae133be1628501198f1eb4491879699271dac209876499070b246144c5d985201fc2ac850f07220aac2e0865d08c20094573844f055e13ac28081ab088e1ebc09189310a5a1c540af896d02c218ac3d64c1f82f22bba5c6c4c3058e2c0e60d8b8d0035156661485590722338a319c579183d156661482ab072217041fc809d0c66156247dc7ab02761ebc2c286ed109e16c43878d190bd518ce1638d0e8ab330a415585c107220fe404e865d0c6611ac2318025055e0aa415d84c3058a0b24163801b0ab22e9c2bc853d043631740a981508ab313ac3d585830dde21ac64385150f5a15640b38cef13d518ce61482ab0b820e441fc809d0cba18cc649479f8c3623ea319c5c1055e0e4403f84eb09860b141648505058e0bfc00d8d01195618cc3e5875f0f9a320c663851b08c226f4012822b045e2e343c24633889e18cc3ad87c90f3e1dbc28d89310a5a2c0c49f8781082608e45c685f70f7918ce22786331959324e2758c929a4315fc68a4d1f8ede09743c047db8fb634760e381cb0e6d346e08f84e89a3314d46854d178ae617fa68ac4b50ae11f562bd87d49927113c6558c930f5d344e2e083f107ea0ccc04e801a9a1b32ac09d85850dde1bd4376886b103a213c686852d0bd213546854d0d99561f1c3af87cd1a1a1352614cc2919c6299c6734d118b621c3a687cd0f00352726498852d139113a61b2836909d1343e12285e09a1b14b468487849a171dfc12e876c9a1308bc4f54d0782f208dc64f4d05859e0a62680c17919c932d62968cb499f7028c23283f299ef249c40149b199561f343e387490f0a146c2958163136133a62e0882a8c9b028c012435582f208dc326835499cb2d7c110411d823a06ba66fc027024124ae4958b4899b313543d4417382e6054266ac91f0f59330e0cc81930402014a573c5730b7a18345734cb980c60092652c3b716d9324e63f86ed109e179c29a87a8908b21145344c898f961f1c3a48ca50ee52e360b48150967b05dc0f2819292df1cf45c6877881130834044495581862cf248fc7a708261e5a47dc29f0546080c4dc487b932e08542358600904320842c2481b8382076438f480f827616123eac02503e3045c0d781b703e2330a3e7c02d00051cbe0868192804f009c00146b78c3a129c06a8106892705ac14f421586c6265a09dc7cf0faa1d2a03fc4eb04b21adc19f85c100fe04ec1c882ab05520abc35984c3058a0b2428081ab042a111c24980150e5e009414289d504721134655846106d60db40a881610f5e14b44b7472f8b820ff412c887b0456085c12283fb1956113c3d685cb0dfe213c2f587ae89270e442e083fd04b2201c00d8cab013a10a41fd8cd9089e17ac3898711124e21ac4ae8cda85c707ec0ca42158722170440785730e5d04ee35b833f00fe170425a84c30a1e2a5c1c58c0d0d6604ec0d58215050a08e4402881b0716170428081ab100a30341428239084614341c282e312aa111c1b588f4842b170403f86b7067e12d4261850f152e0e2c606813b084623ea0d5c17d0aee15c209dc27d04d615cc0b98cfb0ae101fe2e086b7067e01fc1c882ab05521acc26182c50276201c213824514ea21ec0128385123e203c2fa836a827701fc16482c5098617041c886b3055e0aa415586b7067e13ac65c8429003604ec65581ab0f56124c2bf8571043a08541fd887b0bef11840124493800210a400d83910b82096427585050bee21ec012846107f60874649849290f705540a845f78b82096410b8b5f07f632b4227887b0f5d124e65689530f5d06ae19f82ab05520abc2e083910d660b141648cb9085200041fe825904ee05f413282ff19ca00942b884470ea61eac02a8461034e06ac1b587af11b2124c24d808d195633542c188d50dda213c666413b88520e4400085c107fa13ac13e827b04d6203c01283fb042e08740a8857102e604ec2fb8c8906d601ac02a84930936022c3d58cb10dde21ac668c95d0f5932e61c885c107fa0964226809d07f6113c4078cab19d132160be822699030fec05d844c96df22dc2f4480f84fa203a397c3fb043a15c217fc17d16dd01fe35b83fd04b213ac03f842d05fe)))) (q (q (ReplayFast.packedGroup 6 0x34542b780a31361054609a84eb02a2282c247c7af0a4e0cdc1a189731055106e3cf88be82a3106c3d5844f195613ac0a887cd0eba1dc429681c10e1d054665584eb0f3e054220dc1350836149c19b83431055106e3d5813b047204d43de8149002a145465584bf0a3213ac20d838b0c760ff421188c70a5a123c3c9875d0ee21efc0e08bb68c770ebc1d3805104060edc040861b054d123e1fe88da883713ac20d87c5091e1e4a20dc135027632ac28c81510a2a1e5c0938287195613ac2c1852d0dde1bd4435896d0b92171c059841b0c7504ee09a84eb0276282c293801704ae1ada407c71110d6203c3d64a0b829e1ada09dc1350a3213ac09d48bf8f9a05460a8875e8d6f05f411087af04b214b43d588bf0b0504ee65586b70276203e3a987f10ef11ade38286ff110e213c66e852d0bd2203c478461d8c3a12841e086b693d705e4113496382fa29da49ac6ef0dea21ac40e85c719b523ee0bc8cf891e3347c3e548e9981a233a3c3c78708261e323fdc7fb197920561f282288d97087418c83fa896b0914403448f8d9623c210bc89d045104d63d784eb091e15b409a8b4b014a24d41144135891e14b409a84eb042e322c40382450b061bb44278a0b096919060528b4a842f123c2b5813509d6109c2ed8ba30bc2185c123824500362a5c10b8caf17c20fd418a844f004a09dc47d44b58ada12d45a5448f8f5604d403f84cd09d6190408788070bb6322c2f082470036123c0018815089e160c37687a90b622e12247c39119020c5c2478aaa8c8304d403f8515099a19b422381150296178453a87bd084e1884001811502961ef41c887ef0c82235e1348267004922a62278974913b09dc01246838d0624023dec181170d19b65a08ba28c8304540a58145044205cc0be80a315f504d609a87cb09d6160c1efc6cb0f8d05463e3852b0a3613ac0a8886b0d9e25744f58d09145602cc19186410cda200c40e89270dea1b6c2c2855103ae05920a8c4eb11ad04d665584eb026a05441ef844f0f7a32ac22788e70e26221c4b143eb915217a21efc56b0c062d2a0a8c52d195613ac0a8844f11ce1c4c493888712c613543e14151826a01fc266811302f232ac275889d0f92146c0a8856107260e120a8c7c90c06000c6408603000605e41fe83df07d6171c15c870505a6249c0a8489d8a5a32ac27588e9113926ae60683ae8c0705e4301489d901605e444e811313560fd41f8809d1066006a4d5c4eb07fa160c65586ef10d623cc3d6413589d604d44b9856d0a5a32ac4d587c91696227440a825907fa261a4d5c56d0a5a32ac5a5889d11d309645b741358a5a32ac2758973026a096447485e892e732ac22788e711d31c4c4438c7e8f3f32ac22788e8826b25cc288807f09d626ac2b78181099a043c09a879f00062f54640479f8ade1e7c1fa83fb066a30b23cfc17d030215bc04e821b0036000c18b83f110961e7c6864c97872232061fa83f1013a0c5c00d4bd5981a212c66749ab97aa1f0c3e4852d195613ac110822b135627aa5eaccab09d632041148221014a0274115801b00060e443d6831717a932064b9807f021e13325eac3f107fa2e3646c85ca96070ff418783f092e713ac1558973152f15b444e8b4a92e713ac155807f12e6028c50ec17309990aae2968cab055624d24b9c97309d601fc28a81150a5a32ac2238019028a052c54b87c919fe24d468a8221014a15bc50e4afb824634aa54bc2ab044215bc0c08a1d82fa26c6091815f133700943f7c7ef000525ce03f84cc926b096467842ab84b20aac2f48265196d05ce0b98114910307e444048f58ade08a245fc6ed109e28743d6484b884a328a3dec9750f851b5e1d383af009a0f3a364c1790716180e05283df102916660c0889c89870c6401244b5814a088a24dc01917a90aae5208c990dda221c42782aa87bf0fec19a8cf8870b2d2c4048570855733342f48a79178e02b43e24173829608920a8c8970f8501fe127850102a20f7c03f85bd049e15e42ff86030c160aac2eb880717d2130c282817286d70e4401280a307f5054603f82ab0c06201c1f48245085a109c21985b9049e0f7c19f84eb096a130c281850514ea0bfc1c28cd705a218841fd800105522e341aa80a3004a0dac294815102c21eac65686f512da1e9c2aa83770f110bf62c9858d094902260088088849f130c25a8d2907be0aac19f807f0b82093c17e850d152e2b9c68b8cd70722181c64042fd80fe0aac1f485c107be34941f582fc87d317042b783e904510bf617e82c50b820f7c61083fa85fb180c1558807048a093c21385c109860f7c03f84eb0936158c30281510a52058417e449b848a088217ec2fd0f1e1eec64b837710950bf649a87910f7a0ddc36b42f78f360ddc3c3424f8b82130c25a8d2907be0aac19f83fd00fe13ac17b850f0a1a2a5c0088cd700020e4415481ab07f602ec051801b07ce0bf4213824f048a042c53a85990b362dcc3d487af0f4e1e243bc87250d920ddc07b88be85fb02ec22383fd09d6113417e8c1b160600941b5836d0936348c0b087ad16ee146c2ab43e796be05e466142fd888e048c17e836b004a057c0b087ad19561d4c3bc822f196a26c217ec3fd06da1eb43a9895d0e0e25b43bc822f136214b44cd42f78b82130c69483df05560cfc03f8973100e10cc213824514ea) (q (ReplayFast.packedGroup 6 0x1d4c3bc87a9045a09744958bc6845b1ea429587af0ea61de43d384110f2e1de43b3854d08ae1164324864f045a194c493805d165e1c945e0878909de2402116c4590ef21a4436d8713178e096463c873d039e13c40b1855508f228e4116896e8a9b0bd438b86bf125e11f43c480f717821c92208c7af0f4e1ea43cb8d3f0f2e1e9c6a089270ece228420880f105ea1c6431887170d7e12041bb878917821c942a6890091430bd438b86bf0f4e0dbc45087891782240c39248a18b6213bc4504d418e260bd469fc45908ae104263cc17d0aee17040f981b118f234f60308d3b901634e65a581aa98f307cc0be8577036233ac5998c7916951a4e11786e68d1f1dc45e087928b9f11b413f85fe8a9b074407b84810a9a0a3c146822d04be28e223bc22f051e1a3c349886b12da173c23b85529a6f181c53aca7517ab2f5460b435386a61892362c4f10d8912d62e085db096a177269ac5c101460fd450982269a670efc28685a89a630f0c5b94d2f8aee07a43744d2d8a1e2aea374c3bf0dd13376088851119b934ae0888d29828604fc0a981249a4b249c66c4d2398721cda690c2050a2616a268fc49116e534662d085a90aee082a686c9d30f1d249649288ee9a1308244db4d03867a0e0220ac03f082a0e62259c577096531560738c548ba317444ea4c978b82325a67fc5c10b3130e6278880296d714f461c4a2b84822daa36ac6170da923f60df88fc90cb16ac4324921871628aa259c921096519ee0dd867a991716ec6454c038af6300a4cac5bf13291a0e0e78682988316b4684481584ce08820f8c01f03e117660628c408ba317642e843e387c6205267cc267183d1fbe40587ee86d717041b54cf78032340261cc57d187121862d98860965311a4594411d8afa0472463c5c1118d1fee2de87fa86c30d845c84be5895a2f92600c34318012f262dc8bc897d315e45f44b6b82ee2daa563c5bb158d33261438cc897ab16e45ea47bd8b821ef2461c5b911851f8e2be87e2974716ec5d14b4f8af22d3a5abc14f16ad1fde10187f699e713bc278873899e304440a1813f02d6049266fc337098d2cf60888b3c99bb2ffc2658cdb858a30c2558c573156133361e18ccc999f0f0c10085a891ef00f447b4ccd841216a2664cca5038a1c7265ec201153132de1048a98996b18641e182070b5132be30685730b41329e2bb81e90b4532960dd81bf0e41328e01480b700a52c9e0008393164e0fea64cc5b914ea2f545654c8f8562000a4bcc14d17f6323c0c944b38a1e07a42598978991f00ac0294c89972a1cf233dc67b1691320629787cc811b0f0c046849d0b4926260b4815e8d6f07ec4c444b3896e12cc35b4c7f8716108c1da83a6986b05dc090458d8a1a157c2b085630aba16542c685930fc2212c1f88c3389420d5c198837e97f32fe42e34c2d8a6a1eba5efc38b085a06d25eac5230862176a5ddc27304ea00925dbc5e10ff2130405b8198970f04446644b85816a042a5b7c52b0f512d463b2874b11de1c7a032c1e700c92d061b18542965318445a84afb87fa23ca555c0d901c6024254dc16d053929de2de827f14d716640014a2b8226303436b4a0b866a0fea4f8c57b186526fe261831a86ab00541aa49b18a922a6c3f549ab99ee1c4a4cdca8918e51ac630b891685cf0c5418b82e688432fec606401380261ac421049738a42105c4c74953884a0df4250494987762db249ac0e714d523c660d826705450bd62d88948815f02bc11a4007800e0bd246dc203020a0a9a463c17917be006a45fcacb0bbd227613c889c91532b2c2f0441d84661072432cb9d16510d4e07a848285af0d4c16b482b81aa02d408341358b8204d23f0c019186907760ee81df0e351f2e0238af0826b04d43d7479f90ba323a09dc02108ca0ada09ac13b026a1fe41238433013a13ac3d585b1116e2824473844f04b227c4432470180c2000a35bc177099a065c2af84af19bd1876024819a891f0e2c3f0441b86960d4c36d8927112d0f7e4748c0d15390d561c5804f13550aae1c584231949093e25f824e8523306c4b141a782a216ac3e2877117761e0a0a8c5eb1a32179a09dc135098212cc28c84eb027605440d38017066e0d0c3d58b7b02f20a44655838b07e2160c22786ed109e239c1ef429199e608ac655858305221bba0d3c1790a4e2d7c14c8b63002a079c3de822100a6069c1c58978852321ac2e487ac82a304ec09a84c1097e12cc27582ab0a22054420d88f119e105460bc82910a4e005c19b834316f605441aa4291846e05e400c80150c761ef4148826904ce0e2c4cd441b82f232ac28c841b0a4e005c19b8343067a05446538c890a5a123c22789310e1e1c444df87d2891f322465583f30c3a160c66a8934883705e46558019186a08fc0dc822104b232244a98584855704ec09a84c1097e12cc2758515091e05e400c8015186a08fc14c81fd0f7a014c0a8c38b1a0504ee6558135097e12cc275813b02a21444155817d04ca18ec29383370686106c3e187cb115220aa20dc135097e054409d84eb09661444155817d04ca18ec2938343066e32ac20d882a8c7708e411042ab888e32ac28c8c89055618ec293833706861adc1f8844f11ce1c4c4938887195a200c3e146b7994e0e1c2b786b70f86246c3a246b7995a1c04377463b803208e40a487bd0442) (ReplayFast.packedGroup 6 0x34e410b8b7b194e335c2594217845a014c230846509220dfc40684b71956113c3d788e70f5a1de4388886b0ea6287c28c821702fa17042b888ad095e167c69c8b7b06360cc400b80da896f08b4029880d06fe122c41981e91332169c25b8cea906708b402984911956113c40687af11ce1eb43bc871110d60dfc23284610ea6287c28c82170b3622b42b58391098e20cc16848ad845a014c406817d08c217042b884af10660c6c5bd8d389067006408a8903099d085e0be85c102422ccc10b480d83e631e42458a1886ff08b4248805308ca113c1e184b500220dfc3d787ad05ea1de440688ad0402347a406c71110d61a0e6208752892317043098bd50bbd0dfe1e185c1149e07d42488d3d0121014e11680530c320cf42e0837f101a10941fe8683106522be102850f02da043c65a800f028520ce60d895a901b15842af85c107ea0fc404e8cd70dbe164c61946df87ee131c19b801a8d07096465587ad0f5e1766296898686ff08b41bf83fd00a6186436f8c91067a1eb43d7852d12ba1636692870486ff014c1bf826904ce202c5c885c107e20fae261800286ff2e4411680530c321b7c223837f10162d2c1f544a78f5210a648d873c87d72e442e0857107ea0fc4671812302f2028c04e83eb0036000c4c484c287d7006419b880c86ff2e442e084291a7103fe2d583ea80a70dfc2bb856100a608b42e080ff000202942cc8b9107f60a1421280230635125e24b877881ff08b419e837f0aee014c07f806b094e000a07fc3fd01fe1eba1f3c11307cd03fe3d68cab01fe2572253c5610abe17041fa83f119c6325c04e831907ee143c17e858d0b2a164c0088107139e023a1bfc80b045a0dfc21280530bb21a0c14280230d2e212c19e85c1000612bc2b88179043a129c1fd850f19ae0fda341c5d904b208b41bf842507fa0cf465585c10d0620cc50487ae90671c4443587790f5a23543a9468383d21c644a645d9845a0dfc42583fd067a170467f83e91a72000c257857102f2129c287810f099214643d78cab0f5a171c07fc0ff0ecd129e3628c91195614b43418c890ea51296388886b0ef21eb424bca1f0ea50dfe1bf8429972220221bfcb910b8234e42e08ce307ea02741f88b9100a608b40358003095e0c6418b8c970ae20dfc1fb81790a1e2b744e78011020e0f0c047859b0941014e11685c10042028c029855f0ac20fd41fd884b1582335c06c82fd07ef132c0a684c681ff1bfc4278779011714b44574055814617046a08cfa80a708b419e84a7014600842e0805501fe32ac214825901b21ebc3bc852d0bd21c4443587ad00a60fdc09d808b06622b72214c0a30b8233fc03380e9092e33ec419813a81ff08b419e8055014600842e08cab0f5e14b407f825901b21de42f4871110d61eb40298d4107ed014e1fe84250852212c46a85cb0d2e014c3a9822b02f2044c0cc40ff894e028c2e08cff1696019c07488f50b820fd42b8849d02f22bda045c0a30b8233ec1fa813b19ae15ac66f4055804208b41e180ff096a00442528aab01c6080404585d900aa2e442128696894b08b41e1802101fe129405185c119fe2d2c47a894a9a83128c198813a92970f0c25a80110b820fd41fd85710852335c0bc805514ca166c04944b584122862253c0a30b8209e44a5433d8b82184c2138917096a2efc1238c17067a0c8425384a119f60f0c0834d3f84d617fa679c3430a4d0dae2e08021003e028c001836b066a34521a8c61506a1045e08b81408f271d743c18ba50ee11a0e3e287830e8e1e4c27b868299db00f40394cc39992321a64cc50f03fe34aa56ac1f315a93246679874309fa1e3a643c25d0ba11a0e3ae87c50e8e1a0c3b84c7983e626da5e9c3fb17a60fd25f1cced112d2f1e0dd81c30e652de62f08345182d2a6660b87bc93a7043c26740578186015a17acbe305ea342a4e4c92f10061e3a450c76111421cd2496c317182d248e26385e1058e305a461c433100e1fe434dc10f09910b5e0a78256845b170411687970f520b5c2b9860f04d617fc2a685cf122211ac66a87ad0a86248c0ab895d0e0a249c61c873d040a274c152829f017e042216bc22d11861e5c66a82d68ba324b42f442d78f4e1ebc46187ad0f522de44ae87050dfe249c427893108b2115c324869b05ae13622a6c26b0c1e0d462e88bbe857f081c54c422d939215cc116854d0f5a16b43cb87a70ef233543d481790b820f44491851b16f2257465e87070e121c9436986bf01ee28a423e830f089e0d4415f8c87070e15c432083fa93931e5c4e48cd5178e08b2616c11119212f1e3d687af0ef2187c491895d0a1a1bfc6538a2f909e1d9c4e8c25d193527262a6822c8b9f17042e7496f8e220bd2362c6c50f8d180e00b80150a4d06360bc85c10c06029451789eb031a00d24a6c17916be0654495cca313d5240e19982c7067e339a450c16313911b163c287cd0e92146c29586c48e33080433b46918a1e07fc5ff467782f22d7c5b181950226012400d466d8a1a27422a6c1790b823264121854d0ba610cc33687bd198515365d185230a4a231a208c4cd00fe1322116c7970f4e1de43a9822d0ae634dc66a87ad045e19dc392894d0e0a249c3d48923187232dc39e422d8ea61de43d487af045a30b43d68cd515c61bfc42785ab0b8217a412c825d19fe34ec3b3422d8f5e))) (q (ReplayFast.packedGroup 6 0xade50982b7002e284219ac77d0ed62d243ab40e98b82014c074856b0962000c0528b9107f60cd424d844d889a031c3de449b8b8203a42b580530962000c05283fb17220cd454c4159840e1bca074c159004603a402985750d2e099424d836306ce0d7c29b449b81d2056440580530aea130c2e083f107f6126c04e80a50036000c16382df05711a5e07481590b82202c011802103560a12261c80b0b821ba461186cb0005056626181588cf7282c34b415981d2235c029850102b203a4029857505ce0e1440580a30b82014c2fb8d3507f60ac440242e78246223441a84e082b3014c25680e902b2014a10ec15d0a8905662ba86e9101215d4374867b0b82308c0d5821d07f6000c15882e702ba056453d46e987260604611467b8b8215d40018391184608741fd82b107090f9e2e083f107ea028c647812281d3170402980e906a2130c33d83e68a0f0b74283468185be1fb233dc49b0a0233cc263833f1689136624d8cf309b117de0bc883689b315d428084c7070a0aa4001449f8c2a21c21f3c5c11722130c24f83e70005130e2568052893f2e444048b910b82014c1f880030aea0ac42808384892318545df43e7804600841c884c307e10e1627284df02b61512173c5450a6d085e643876a834f14b43e0412389ca150426f40e980a6140425685750246187c67f81a70046063407480530a0215d442083c91a12292408f41a780a614042ba81230c3e168c67f84ad0b8208b453881a7042e082c0bc8809106d069e091861f00a6170467f822d0a0212b40d3849b19e627fa0d3ccff00a6140425685c10aea069c0518025101604641f88c8f09c908b602985010aea168c42084ad079208046848a4900060e445328571058e08b2091c0530a0212b42ba8123031a0d9c01184ad02ea0b9c674436786c60d7c26f42e78b820fa417f811e831b13841b384e48247014c0918501095a15d40c6880707ee0fa41628805184506362e081a7013a1fe426385e10596305a091c0530a02063409180530a0212b42e085750862201c1f482ff18460fdc116c2d1198a2fd2091c4ad0b82048a0d3c3f3056e0ccc66f418d80a614040bac4ad0b82230c091cb910006325c292892280a708b4029846315ce15cc2de860d0bf6209c1b1880b00cf0fec052821d00ab2d2c2b84053845a0154029806704ce09a430c83bf1a6617dc133826919c20dec0124067845a015430c8053077e34842e0850d196a1684006856300ce1184561837d1a4d019e1df86190a1a16842b185c112a6349a02ac055034e014c116849102ea180c0338b5f0a4e1ef41f34067845a014c02a8067034e048c0ba851909221b14655850d04b217041df842506fa0b2c19b830316f60b4c173856107e2113c1c241758a1a05d42af856b169632f40c686e8888f08fc113438594121c4c33f8927093e136433d4123834e019c02a85c1045a014c1df850d088e34041be82cb061a048c00641758992131c08982cb118d048e1c285610abe14342e0822d0e32005c00c8425059605d436f812307e2057c677467b8efe30443a145d989e2246224fc76d0e6a13c44504385845a32f437482e707260632173c1790b820e1216bccab0f8a1f343c187470ee2022e04589291871069e02a822d1a5e014a033c05502f208b402983bf1106157c348405585ae019c12c822d00a61434248805500ae069c2d58a090e2221ac28d85c904561ef445641a78f0a1dcc3af8749045e058c33d40578f8a1f343c9874719021a04278887480ab08b424880530a1a0b5c0338259077e0b9c3d68cab0f5e17641fe805500d2202c0d38181014a1ef402b803480ab119406c805485cf0efc005820915560a1401182e685af08b4029849f05ae0efc47a800d00ce09dc13c82590a1a32ac406882b0f8e1e143af87490a3614ac252482b801a2824388886b0a36263c1fe802508c20dec18584a306be20ac1f9480d8f8a1f34012874706f613c418582d317c512962788b22893f2f0402942e7877e144c0058ccd04122b0c24f8b7285af17041df8613084e177c1238c1706fa036a033c06711e2014a033c80d045a1244029850d0b820efc47a8067003e01a40d383930302029401a8057044d069e5a58003058a131c1fb85191096325c22787af094a069a033c053045a0efc47a880d00ce009467f8b4b01d104ee30182d681d321343f740678a1a17041df8465014633fc03380e91582168424e849f027633ec16582e7060523d62bb8ad4901b014c40688f18a1a23c2248c427092123c667f88ad9696213453248338a5e1742406cbc10a1a08b41df800b0412203400f8cff00d632a2406c12502e112de6518226896716ac2f588a713c11226001884b192d0dfe47a83f4842f170467f8d3a80a708b4029846108ca085c30c837f09121094425802502d223c21bfc22d042e18645df8053089e33bc13387af0a5a32ac30c87ad06fe124c24bcc91126234943894493840a124a1bfc22b13861eba198c207020a34c210bc22d042e109c029842507ca113c2e087af11f60cc210bc053089e08b424882170abe158c2bb87af0a5a069c19887130d22249c25943318f5a32ac1984217845a1244029844f06fe003c10b8cab0f5e14b44738713124e125c64c84b39922336224bccab0f5e1eb4198c51b11ce0c6e388886b092d085e2e084b71016) (q (ReplayFast.packedGroup 6 0xac23183a7079e010c041804b010a057c23582e508da09f40018b4b07da0ae418b86df0c46006c28a8911021e059c2a0813c87db2bc41c583a7079e010c0018b4b07d9155e2318a2d005616f42ab855994ce0b24673455787162bc41d383cf0096010c26ec71b00050fb61c583ec814302845e94367895a0d9c4cb84c70c061b7a25fc1cd0b0d0f9e3a389190f0501fe25f807e831718245ef416984fa15620afc579005616f40af8385095a05a4215842d0846265429d85bd005600942e7827f01461ba20b4c5bd0af20e2c2b88181070a0fd43fd864c82bf20442de8579095a0e2c2b88179030200ac17f85f70a0a118c516853d04fa18cc001871905922bc41d38037079e021402580810e36188c0b08115099a057c3d54161847205a414e415f8a320f9c0bc84eb195a28fc377868d0dea25b41c582b909ba057c0b0818b0ee6155a0c5c18b0e9d1dce1bb87a68e371fe42f0892d16f11c66215842d07ca1ba668a86228bef15e41c585bd0bee1b2e25682c9100a15c22fbc5f70af216f433d46b593e209ec0be853b1616009234bc9fd0b0519ee1c584ad098e0fdc2b88c01192e20122fbc46308da11ac2bc802b095a0fdc26581231242045440888390232316a028c2db060500ae2de8573071600ac25685710a0234dc2fb818100060b241fb84c714ca303425a83af0c060142223c179088d19e61c580010302029453b806917220e8401a40bd817a2dca0b8c11b02e10f8e0be83e28a8b0a0430244e9839e1c6a1efc38b07bd00ae015838b0b7a09ec67f8d3880cf26743c4402b80ce181c01587ac87df14ac5fc402b87de1d4c01587790ece12e60dd822f0cf2310225ac3bd0969123e2d68cfc87df0e2c2b985bd02f20fbc2b884af14ee2d2c03486b4817b042c05e80c10755108602183ac87df0ef41c58b6d009a080421083bd0402123c03f85a6849f0ee444140678ae60e2c2de824f08d6345c2fd836300cd093e2b985bd049e150c60285fa84eb12e403f424f8ae616f4127827d0bf9093e2b985bd02ba17fc1f783bd04ea010c2d08a7107160b9412783a707c2295400143ef8ae602fc274815d19fe0b942de8573071615c42ff838b02f2000c52a82c907de0f841d78537968e0892274c15d09bf33fc5a542758716168412783ac8057183c015827509b316f4235889284eb16f4307802b054a09d401242a584e618ca015c5730b7a13640158275004a09cc67f40bf8a1a20fa015c003095e00aa018c95500a100ae2de8573071615c430782a5006200ac2358ad10bf610ac593402b871615cc3078275054a16f42b880310056214c0008a4b004a2f4c13984630bfa02fc0ab84df0b4229941cf8c7289bf0e2c12783af075a2cec4b242a58ae616f415284d988d62b5a249c35500350a9613a8a4b0b7a13641028b2b004a02fe102860f0ae609cc249816b0bfe0a9405f8a3289b316f42b9838b04ea292c307802504e6000c57385ff0bfa055c26c82e509be219c1648a6489bf0e2c52a824f07c20ebc1d389550b3e313a26cca4b05860ee435b887c84eb183c2de846d04ea345a261c17b106d0b86170812285a320ec532811500320b42226c11b03e606cc4d442b78c2616820d5c0530aea170404681ab08da09fc2e78ad715ce181c051827f08da00842e0822902f20adc11241ab80a6140404681ab08d61134012827d19fd123610086f2889b02340d5846b0b82014c2ba84ad0006202c09185f7004a20e415484c309c10c5613e8632856314f400182db144906ae0d5831505621404029431580a617040468385072602945c8802507f614ec18a899108990e1613e8be8856302342e080530aea12b4158433d86760e02158c00305620b9c5f48024856314ec16f84de8357023457385c100a6118c30688931049023602984ad011a0cf407380a30b8208a42b780530a02023419e85c100a6039c0518229100a06040d58351004211942ba83850562136432e433d80a6140419e43ed85720f9e1f783171a290cf604685c100a615d411682e7067a15bc1f6433d80a615d4046822d05ce009467f83e7024606ac00184710562186419e82a3091a168219ec0530aea06ac2e08c1b084a0fe410d857086371e0c12e8770845b0d941b484de8357014c2ba822d0dd220240298575045a1ba419e808d0b8206ac18d801f0006151433d84e90a6d19ee2e0822d011a0cf418d80530aea1ba4001838509d30ac432e8431182e2b8218dc053011a15d43748c23000611c42e08613084e245c60b821b062e0fe2116c80b00a6140419e85c100a615d418d861f0ae20604001822d05b60e1218dc0530b8217dc19e808d0aea119409182e719fe000c15484c70a321eb4227831a87cf055c0a984e086371ebc18d8930867b02342e080530aea008c274836506d2137c284880b0cf5023602984ad011903a6043800c811b014c07483e7011a140440580230b82014c2ba818d06ce0fc41fd884b014a000c16f84df06ba0cf4457867a867b32d430c83bf06163484006408d80a61404074833d00a617041f3880b0bee008c0108575031a0d9c1f883fb014a273c00182df011a19ee0d5811e811b15d426f85291956046c035808d0f5e1d9c661877887cf014c28080e900a615d440583850936000c1f382a907ee212a046c2090119130e08c8a6489371704052867b1721) (ReplayFast.packedGroup 6 0x4419a873d02c62214146828901d603c45b987eb0e46189428e884882eb14140ba43a9806e2c721afc35f072216f4535435f8af216f404286050a7617fc17d802501460fd42eb822485f700ac0d582fb0f550c164368aec8437086c3d442fb87520bec015821b8fbe21b410d42fb84fa021417d817d027233fc18242fb810a0bec1af87d10b7a0e141d485870dea20745b784ed19b10f8637a881d19a50ea604285bd070a1ea21a4c7bb15da1f12189c79b0f4216b43ce87d70fbe146c29586ef0dea21ac367896d12ba28a42a7841708320d241894383838e1f621afc27d0b7a182c11e85ff0ac604e2032c177035e01940db430f9516191a182c247048a2f2400142fb82f2090c09c42f98a0212b40914085902200ac2de808505f2014c30782a485f31eac158802b010a113c2bc853d169e1eac3d3821b19aa1c1444588870f12160c27d8be502321cf2042c08505cb00ac0d542b18f520aae58787de8437335466840858f56021410d84ed0f51086e2c186f5103a021440187a8810b021440585790a060ac40c08212810b00ac13e80850be614f46638cbf17aa2882042c5bd04fa00ac04285790be2331c65f882e810b09f467f827d1222188c65f880b1696188c2de808507f209f42de8003062e305c11240858c4616f404e85710436021211fccc514c9083e08d8c0e8317028c13f8ac10c0905a6520858682cf2d5c603403190362f7438e402b80622a4c01541618a0612b41fb415f95b2037c30240bd8406283a015c0bd0b7a00ac364816102f216f4606823f02be2c4c172802482c302f401585bd0d9205e41c583f107ea028c0b38019047e2c4c17289be827316f4589402b817a00c4015838b0b7a0b3409c83fd181a10b40b4818b02c21f243e185ad0a36257429587050e0e249c3698c390a2e1d14187851107f619041fb418b871616f41554161817a16f401882cd071605841d6818b05ca029402183fb17a20d7c18183050a2200320c5c031059a02f42de81390316146c1c580bd093616f401882cd0272062c60683fd000612bc1fb84eb0a2225446564161817a05a42de8031059a04e42168c0d085e00ac1dd82f905ca083c0b085190abe158c266814b104e088217cc031077619e2172c031059a2d2c3f7420f80620eec05e85bd059a04e4015842d031605a4606842f07fa0e2c24d81610abe0fdc2758ba882c3265456c854317962d2c08485ff07ee188c288820f02c1062e0b4842d181a00c4166838b0b7a1f14295818b0e8e13d43b882ab8af605f413d8215952e15c20c5c10f0a220fdc26784af16ae1a620b4c031059a16f42bc85030cf504e61c583f51722027409c415f8b7a09fc58540bd80561eac0af80bd07ca30342de8446817b057c1f2842b0b7a02f41358d14817b057c01882cd08da11ac1c580bd004a09f467f887d07c2303401882cd169605a41fb82f914a902f60af80bd04f60f8a05ec15f08da11ac0128031059a0e2c1dd83ad00860f84236802b169605a45118a550a220bec49980bc82bf057c2de8179031609ac577418b8716057c0c5803114fe0eec16687cb144e11b4235802b0b7a188c012817904fa300c25f86ef10d61eb413e89cb13d9084e2568ba6831700c416683550ff22e8a0afc81100620b342de827d19fe0e2c1d38af107762a2429b413d85b60ae209cc38b074e2d0c578410b8af6151203bc38b07ea2a24578405583ce06c2018c055027a01dc0af86110b7a0e2c21183f110be09ac0528ae90c0221ec1b18543074e0ebc0ab83b7044208dc018407780561eac0af813d00aa062c03b82ab0f5a05e42de838b08460fc4187810b047e04e44f88bf7168104e625f86ef10d61b3c3d489ed0b5a25742e28a28821704f402a85bd10be02942444077871600ac09e8055084616f442f83f1014601dc3e8810b02be04e410987750e9e30244368c4084270e2c015813d00aa108c2de885f07e2028c03b810b02be0b9203bc57b02fa27c413d8363042a15040d787d5036e084c03b83b707510b963e8813909e61614377886b0d061de209cc5ad0efe1d6428d822f1379042e09e805503161eb202ac05500561eaa040c16d140501560408c0d0b7a01541358cf70102303402a842d04720ff44ac876705ca1eb202ac08108563034217802b0b7a01541cf83a5027205e45af8cf7088e0a640ca827f04f631f4086810b0022317209cc13904b209ec1c1413980aa16f42cc82c9000501560158081181a10b421583fd027a057c1c585bd0c461de41f5825904f60e0c0bc8b5f0fa604e4364855f00a904e63f083f7027213ac28c858b0dde21ac4a787ac87071de43e8838287d704f42de85ff0ac633943d688010ea50e0e3b385870dda1ff45a48752816f13b41f64081827a02041c585bd07ea0fc45c880a307d502163fc85e0810304f405b85bd07160fc4011899700561b5c1fa849b04e62bc41d38a89010a02040b08167992e000a05bc02b016e188c2de838b027a0fc401189970dae09f42ff857b02cd02de01183830b7a0e2c09e83f1132e0fd457980b700521372172c75312ba070446e413d82be11ac172813d07c2295423681690049155e0fe8bfe87db13e43c7413d80561eac2ac802b0aae057c231838b0dae04f42bd85f908d60b942de83ed02cf1f443d687530ef208bc637413d8aae20441c585bd15e2))))) (q (q (q (ReplayFast.packedGroup 6 0x181c30a86130b76065458e81e90b36164426284bb000615c41598a3d09ba0c2464887a90f5e26ac17a41878b8a2e8c2cc82430ff2148c0278187163a167426283b08b9f1cac3dd89150f1d139e1d383ab0682139a2e2c5990c0e05e412185bb167216f6216808c808305e4121820116aa06540d58049008205e412185bb183a2d9a2ccc2430b7617742ef87f9017627aa2c5ca59056613922acc52b0bb1045600c81148a8b160c5bf86ee8a8715e428284ad09c9150653980f908f914de13881ac8a2f0c4c375450b886e0eaa112c3b714f9087e1128569043d13d60bb8bfe89bb15d42568a5717e6139217ec577196a0414198802105f9041e561802106b6030625084a90182041a26cc577113d12962bb81f31431127630c83bf1a41126e4378584892b0e3416483af16ae1332244c5bf1a7d11be1a0885c88db01fc63f409181ca0242235c3b50c4d118e00a8448884306ac51e441983561eda20bc7a70f5a100c3d243eb99261dc21f4c7af00560f96635879687c71da412e877a878f1c943d3891d0ef10dfe3c184090eed0ce65e180728617067408f42d98b82233a160c5bb182e2014111426f8e5e006a0d4c3bd071e10820b5c2cd0772275c1d8414193d21edc3df83ff0f4104d62dd85dd0bb609144d041258b761b0208cc4ad112a1f8c137883482030b6c162830680eb006c3fc89ac80bf017c03a801b07ca040208bc04100050406101800b022e080c1f1405f80be080c02481011399045e020851119e22d2c0bb855680f311bc015847080eb04340b685110fed017e288805e80c700ac09a405f840601d402f8063001633c203ac05f0406002c0d4805f00f2080c0058041009201d4013811906120b64012806b02d6045a08cc0270582092c00d816d0249017e03c82030016142c08c805f004a0b741bf8309058a009a02fc50b0406002c03c805f01c603f40018a0505b6012418583090672092c54d801a823304640b5814086f30b741bc830680f30f1c03c82030222066c12583e5859625aa1f1c00b03510f1e005820300f206a65c3851119e104961e38141053a06a409243c78046007c0b58141111a0a721bfc20300162814185830902020ce41258c6100350dae000806a836715a42b289a9023606ca1b0c35d06d212a21a4c38d071e000a189c50d07722ff2049c04f04020ef4605809285cb14ac3e342ab8c2617742ed843b1595061e0bc819516c6013c5f640ad845e09740c380ac8437030c3fc41f184ba1bc46594139845631ba015c2e50055042e0e2872c80cb141455d402b8f56019409c810b0b7a00ac23182ab004a086c0f88778843700ac23182ab004a16f419a821b06250cd62bd827b0bfd0c4e2c381c70ecd086e155831283c31cdc0f0872083171484342410b827216b40c587a90fbe1bbc405810a831704e40c5802b08c614ec4f880210c22086c1fe849d092a25840dc81cd16e60cd43b089671a3a002c3ba4335838e0e0c00589670ec5086e032818b0042086a189c6ef10d625741fe821b86c21fea0c5c02b00ca118c2de821b0a86062c012421b82720194012827f01460c4c38288870b0613ac10d4313814600ac23185bd13da257411583fd066a15bc1fa41f184d62ba42ff83130c0104e6032813914ea07c2155c27f01462b042e741f183e20aaa189c56106c60fc42128d2683e300ac23185bd0af213645e785fe827300ac30482ab00ca04e401584630b7a1ad209cc02b0c1218443c180650ee2071c2c386f512da04e429485f50a76009405181f1043700ac23185790c1216f41bf836707d20fea0f8c4eb0056118c3048025014616f42cc8c3f0af21844282807f06fe0f9c1f485191a1e287209cc02b0c1218443c18771038e161c37687fd0af2118c2de893b0c09042e28d802b08c616f443586cf12ba2c0c51440658f560194015846304fa16f42ff85630442166408582390911042e032810b0056118c13e85bd0bfe158c110857b02b604e4276822b036b23644f641398eda1dfc2d6851b038e04e20adc5790a7a17ea085c0650056118c2de827d0bfe042c3e4802b08c616f41c282aa821715840158463084e06d2032c5bd0056118c189810b02b614a4140857b04361824308801f02fa16645da822900ca06e40f883490f861f243c0875b0e8a16b428d84a486930d243d487530e7a13b42d68b948693234c3e243138f56086c01586090c221de43d687670f5213b465986ef10d60c4c62081790ea504e609c89bc862727b409cc22b0271086e01584630b7a0e12015c2e5005503ae0518bd2810b13543bf878f162a1d0a015c7ab010a03ac015821a85570aac3e242fb8ece07043a9408581d60c4c2de80850af20bec13589950b3214ec01280a306d60dfa189c7ab062615ec07580850b7a09ec62243358b7a028c13f8222862700ac0758335062613b43eb877f0eda2be41a44313805603ac2c186ef10d60cd41e88313163e0d221afcc650fcd0cd62de80eb0c4602142bc889305f6173c01240eb81d61eaa144c11103fa064a075c2b1010a16f42bc80eb0c1634fa02ac17700a905d608d8c5a80ab018c02a40eb810a0bec2de86b5010a15e417d802b06be096413f8a75095a17d401288bb068e05d414480eb0f550a262de880b1a1d03ae1e3820d01d61de20b4c4f909f61ce2075c7d102d21be431886ed0ffa) (q (ReplayFast.packedGroup 6 0x1eec3df89010a36260a033c053071601fc1d3852d07fa0234360806709d61f14531851b17f1019e275808d1202249c36d80670f5900a601480028d9315b44bf8c3e8c7b18f438f874b03a21d82361cc7f0846266a050c38b01420fec665887c81d717040754393877a082457e40a18726000401080a088e30a9c14f80d9167506062ba8b5a814b07cc57e408d835616e43618613011a10b41c5802b0d920ef40c08af300ee2a24568847117c202945a3821e814b10b42dc80a4830316e421681808d9316e421686c88d831b0401585b10f5d1b261c583a7030331cc04e82cf0ff23062052c38b005602940c08b9115a211c45f082288d87269c0d546b5841228020adcd171126056c5e745ad8b5a1ad2360c5b50f491ae634c89a30a4a2d4a123c38f019a1a62016c17d04f60cd42fe836915b2300c4ac8229048e00b405344e98c260e3a268c4d10e9a1d7c53c8c86815b073c05641d583aa1c84274871c83ab1ae40ea81d10e6d1ae63a681db0e651ad62da87b6876316bc1d846ab92361d02354c73b12361e7231eccc9194a1d32004c63d00111a662dd882e8d2b1cfc1c4873a8cbf197c26a4035806a000a349c5fd01ce25c2342c5bf0ae6183c5d0460186862d5c300468389ca17f2030c17d053a1a0c00a821f044215742e086fb150e0184053468382fa30bc4ef81ae8c5f18bc326467b895a07fc08880650286052433d418f83b600140c7467b82222b7a30ec4ad022201943fc85d50c390aae30982ab0c8209543fc46798a1e18e2329c67904a609543fc86528cf316dc30486408c970124325465393421a52325c1e7032919062ee85df0a4a2682233c11f03190bde23382f689bb12b453285750b46082c53784dd05a20b7c662463b89fa2c522f6c5b70da9144e2298cc085db16dc30382ec89cb0da403c44698abe158c348444385420a9c0aa816e85ef11a4012423f8d9629920c6c18d047e1392160c3bf0c3d04960108124811f0ef4100804d011d0a1612c82c082630bdc3cd40cd8356110c06686070bda01041fe83e5050a1d4c3cb8a3d0f4e04c43bc42858412192c14286f30356110c0668607147a17b41fe87a70ece1e9431d833d911e1e22142c64b0356110c06685d70c0e17b42dd83fd0c8232dc2b1833c81bf089c11080df05090cf6104851300160f1419e802100460a145b98b8504450cf619e8ac28c9706ac22180cd0c0e0ff42bb8cb70c8328f43d287a70f5e1e242da888f11cd18ee3bc88b90f5d156e3a981318d4a1c92066c0cd068e1d9a066c797019a17b40d5844300820ff4098855b07ca08240ce89b70ae619043e38d0b0c75190652f87ae8ab71e5c06685ed0356110c02083fd07ca1e9c392839d8ea61a943bc4131833a1e5c06685ed0356110c02085bb07fa15d42848a010b4208241e4839d0ab627ec68b853b00f2038422185bb106208a425882db0ade13945218131070204022adc27f04fa009429d889306ca318a1cec1ab07ca33d41ce85b30ef2229420ac7170d7e0f1a1cec7550ef61ec43528726868f15dc63c430f8ae60bb668b891102bb0da456c807881e71b7423d40cd8f2e113c2f681ab088601042dd83fd084215cc4b883350bfe14a40ae825904fe00941a3853b0f4e0f943a980cd1a121c92066c06d019a144c2d181b9007a23bc17686ab10ae03dc32586310d720c3c03740cd819a1aac42b86a90c9618c435c80f3082a0e743d344158ab61c9a1cec2ed165e03dc187c0d1142a314c24142ed8ef616d449240f38e3a1d5c3a6864d0e9d03365a880cd0eb21c743ab87550e9a1d3c277837708aa33244bb86bb0d7a194c493896d127a0c3c079803b05da0e72066c64111de105439387230e56115427780cd0db20c3a326c37712ed19061cc803d1a121ca22f6c1ab0f4a1e5c0d583fd0886010430a887113aa0d0c11e8c2b04b209ac31d8a3d0c821c4c2f687ae8c830e24584463b8f761ecc3ac87c708a616cc2f587130e2e1a9c35f8ac5125e3434395463388a624fa300c2230c7602ec00d45f9876a17cc1d58a7d008b011400145f79956239a2f9cbf11885011e02380028be31324263811310e5171668d80248b3714142cd42f785ee11ea2dec269044103160628c768b3712b45ff426f8b3609bc1a0896a84df07dc51b824b04dd166e0bd8003059225aa2c8c7a308121ee2261c327131912de3d687a5082e1c943a9873d0b5e235459086928933000443e4283981a2522107c2810506083c012443d83fa002c28881110aae34ac66d88c487630ddc2018bf8871f16ec09a87f9087a091c2ef418f89fa18b409641878a1a145c1668313017e2d641868499151a0ec42b5818e824b008c1424041824a02341c785990c26010430384b709a228f41218179185a00340c38615013200a43fc8195174607a42cd859d07fa111419d833f061a1ebc64882f50e261c5c49386bf13921e9a092c179024912de25b87a8897707a40ca44b780821c942cc86150ef202343d286130f4e181c51e818702f2090c2dd8c2d071e12b439e879709860ffc01983c712861b0c12c8a9e871f061c2cc817904860e3c0238939032a044c2ce89a3075502360c385990c0e02342de8b9116f6299c3e541878b3205e41218187032a167425d4187848605e40c380410b7612da25dc041048605e4616800d0b8a2e8c0c381ab0b32) (ReplayFast.packedGroup 6 0x183429481a50a5218345b78559025a032c29683e90c0a00ac0a081450f7e1df43c6879b0e82146c4ae87e702c613f438287070cc625b426782ef025105160a28778819715d405287cd0236032c1e4856d00f61a820a2c78902821cf40b184fd0f5a146c2d2412d8f121564294860d16de18140d28575028a003c065812d0f7e1df43948741095a063c3838c41069216343ab412d8ab218345b78575028a0a040968724850315643bc41a58aea264431f86070502039c2d18025034a0d94271412d8a5218345b78575028a003c065812d0e7906be28d89c4825b0ddc5b78529000a076c096407383b6001427e80f706ee195434f86bf00e629a43268037121104b627e8a5705a604b20a2c1f50e4d032e2ba80cb0f9a046c0f988cb0ada06bc0a28b248c0b14b43d745598a5a15643d7412d85e6199c096454b8c0e168223fcab714710a3e0e88529045e03dc625828f04b2152c302844f08fd1b160fd8ab08d4709941a8460d8a022dba238c9a316ae052423845cd876a22222d2c71912b916362df8d0e8ab314a434244d18a02294a049c24d0126064a25dc1f910590a962bc8611054a1c72130c773132609845544361832e044c55783ad032a0b246184197832e0d840cd4115859a14341dc8114892b17040d5857516e9101e2d9853308b61c3a1eac80504250dfe0bb84ba86c315b424a8c3084ab0954129c9a304a60d8212ac34917461fe40278255075e13141648c7086c311044d187f902260d840cc856d18620b2426643619346044c22087f9074a1cbc266427d8bc609f217cc003044d0a86362852d0546101c1bf82a102c627cc31542a385461d8439a876d0a362ddc2ac42a38546342c12e898b1a450a8e296829b8a3603fa14ac25d12f909f63a687590e962f1c26841038b7e040a0abc6cf07aa28a2081c6a30c1a15cc17c85a500562ca414a82f704fa055c081829b044219d410f41578d460a5417b868502ae14a413e82f90c1a210465785ed0f5a1b0427582a30456163430686a3052a0bdc342815704fa0a8c11c85ed0f5a00ac1fe84f10f2e10243d242958c1a15cc17c85a5108217ec68b8bcb052a0d822c6c51b0b1a1732351c77905f232bc287873d05f232bc275860d10822dbc0b183150c56349436d448f8a36123a33ac001100919be3bc8b230e7912162df89110bf609f417b44298a36156217cc2f9062b13a43d642f98bc60ed41f482f916361b1a17cc3bf062a10a413e860d0b7e15cc17b85fb0a520be43c444678a362f6217cc7a909de3362154c4670046007c17082f905522992214c5e3076a0fa41df87890f2e121418a87a907861c94360860d0ae613bc33787530cf210a2337c7a90a5600ac3d2803d162e1a8c4148cd8890b0c541e18725076a1e5c1df87890d82178c1f4860d0f5a16dc68b8b6f05ee12143ea85df0ea608ac33787670daa0d1c3bc873d11a2063c33a47d5862a1ea43ea87ad0b6e0aaa3eac3bf0f1213bc360860d0ae6146c33c873d02f216fc67c87790442058c4f243158c1a16fc0ad831505ed1f460d5875117ce1d523e6c50911291f2e2e08c728f87079c56747c1881e27da337c66f17611ef6610803481bb1f3c06e80008f7315d402983e5163514c62ba87a886a714c42a48353136103ee06480fa8f6f141403147938b0621b420e41c18382068229cc539108d1e460e0823313ea126a3b9c45d04be17aa379c1f50de50ade1e182b68ee30ed4434406b891a01aa3afc34907591d3e25880468e670ef436644cf89fa26321c0c3b914990456186830906b20b346818381022a133a05fc313017d1cbe257804688df184c21b83b50ac215741d385df08de176a393c3bd0b4d06de08d857d013206da23ec459019211f2077c45901dd1c7e282811917251c7617b85fe836707ac0d946f1876e0eac05380428d03146c29683b0872f28a41e985c685d70bac1cb463f8c0e16dc31f464b869215c219cc339073117e61f286f0805b00ac01642ad86920ab22fbc5e30bed06a627681a889e30d242fc415f81c2057a247c4f1091d10e61a48438813f027c418439182ee192a141c38b050505fe1c88680814f0e3453e40998fe605fa001c0990005010e0218002806700cc001402f805e000a000c001014d101e39f84090e750dfe1bf877a857b0e2420382bd11651c6e41987b286370c6c3e642d18f5213c439e42ad85a20ab45324719935e242a37dc90d12321dd221cc4390bf11bc63d687a50f2e23844e345d98ece09743bc43e797de1ebc3d4852f0bd21c4438a886b12da1bc427885d907ce1dec5f387768de31d1c39d8be70e7d0a8663d879c81270a9c04982a0866313c439f42fd94de056430f41a989e213bc3a28cdd0f21026e04d800280a30b14028417b820a0f0425141558b6e226c1a185dc81af157c2b681208127055461d40918b6e013444d81f9184a2fec4d1408f840e0414198809105f901ae0268201077a00440498941011e035c0d4806b02f60b3c56788b1032d06a60478201077a250406b81a900d51ba60268b008c67100c31944dd845e2c12236c501149215d44208d090a020ef445584dc87df15d456d42e781ce0b9a033c0530b4e13ac1c5808d00561b0423686eb00fe0e9c1fe80670f9a1f1c3ca87c10a360ddc1f7406780a6169c23686eb00a60e2c03f83a707fa13ac04686c100ce))) (q (ReplayFast.packedGroup 6 0x142057ca81021e268a04ac45b08ba1614377886b17ce2c6420485af0fd60254118841d015d025643f83890cae0252057c389116623e419680ae8183007c01080c101bd0d86276852b15790d7e2b5858a84a7094c1d782cf05922b2c638435b847a15742b18bbf0c021772086c3490219026604c871e821b01345d7810d186d0cc60be8c14864b0d2454642c385860eb218dc17716d10c2e606821685fb00f447c42f9898e1324167810f0872006a152c8450b1109ce2bc8611054a09cc29d8bba84e717f42fd827305ed0bbe02283ae85cf08b417342c1840a286204ac625064a025215bc3e90dc90aae2e080a310250a8e1b7845108f50a861dd84ba84fb05dc65042178cba01e41f84209895e045a0eac57d023a32e40d841bb8b82108c0518465119d05062ec85e8825b06ac5f741078356015c08387af025a1eb40dd8a3d0282278a0ddc619166904d64c285e6825b0f9436084a6820f041c09681d500ae06ac3d687530f2e1de43d28725045e2c6447b8704825b06ac02b87ad00ae143409687af0a5a1b043cb85d90bd21c444358b7d0f4904b665382c109b1041e02b812c81d3305c11040578f5e06ac29686c100ae03a409a81070f4e1e5c1ff87a4826b015c074804103562f0451e87af12621c4c33f82e9037604d43a082170ead06ee5e081ab00ae28f407480410f5e24c4389867f026a0bbc3d241358eee1d945d28750820f28f420a85e681d3015c0d587af06a21244360825904ce09a41fe852d147a17bc01287130e2e1a9c49386bf0f4e11ec1b6879718da0aec28382be80af143430988c100ad036e0268360810f0b24023404380860eaa02bc087026a2cd402b80bf00a5015e08187af0f5a040c5f783bf0b4215dc59a808700ae0df406d827d0aba158c2af8b5f0992131c08982c505f2006a06dc3bf0b4215dc056c0ad0ecd021e043810309d204b2043c51900ae0df41df8103010e2cd42d08d190ac6157445f80bf00a6149c1f3814f11d5030644e8220810f015c1df85a11a32157459a82ab06fa02fc02986030895015e1df8057001a0a8406080210375015e081812d077e16a402b84a1095603a4104405782060efc2d482b70aba158c0fa805716ae109c06f8023003e06ec23980870951015e1df85a90206036c17e84a109520ff40748b350b42157c2ae8107199e2b242bb82a300ad0bf61df85a9054200345ac80870956309c59a813502060efc02b83fd0b420a8e1518bc485430efc10440db877e16a408180db061a00345ac8c27010e12ac1fe843b166a015c1518bc514e1036e00b83bf0b520cfc63a84a101b6021c104c35b03770efc59a8ac282b3008c00f8472825b04b41ca81bb083204b41ca81bb0f5e2f040ac820903561da20acc3950a1a056465a805313d21ec451d89e284131ebc0968395037605145e082fd054212340d582088543014c15083310f650bf665b857508d2014c104c75506ca1dea096cbc1078a143417e830b196a0c6c3d081870a2e082409680568637143417e830b196a1ebc18d851704120f142868cb517821d9c3d7814506be1de41b2c25d1882229c4bd435f830e1ebc360812d04f90c6e0a28bc10d821d943bb851b04ba25ec388886b0fe21f443dc8cbc8617083c3cd42fd8f5e051423a820f03561e843cc851b0c6506ee3d78389037611d422983ff05fa278c52f87c483770e24360846703750a3e569895c815b1cf4056877883770a3c3d781451782143417486c10d1e1efc3ae8cb50f060c6c0dd85d0851f1ebc5e0850d197a123410084690cda0a3c3df8cb505ad0a3e204895d0a620a8c3828619124e30e43a04217811a1ebc0a286c1051e185410b878b0ef62f040e7876907c6174210bc28f0c2a085c177c7af08a60e240a286c114b9085e3d781450d821e343be8bc1039e085a147c127011a1b0414787b10f1a0e2453786ab0f750a3e04687af051e13ac2868a610a261e2a147c7af024e02343608a49051e1e2c3b4866d14de06f410383e30e350a3e3d781450d82114c147884105a7179c168c713124e0afe1688cd8851f0f143c4420f862602fc08a82bf0c3d06960ff8a18822b02fc28b861f03f608140068114828b14b409481030f5d04a65b785750a5a183429481290f5e1e9c01587a5028a1eb44c885b70a96181c0d28a6f089e1a4c1dc872500f20fa43cb8023181e0ffc08f8b4d0c720e720a2c52d0f5e00ac3d287a702522dbc30685290d82170c28d84030d0a1de40a287670de6063c25b87250e7a07a4381853f0bf21c2c01b863106fe08ac37341458a5a1ebc0948b6f0aea1834294820f0b7e051418584e1181e12c4012827f013d083e296812916de15d465b87790f4e1ebc01587a5080615d4392820f049e0fa4169420f8f4e00ac3d284030aea1d4c62087090e161afc31885bf051d063e10781f3013226a20a2c5bf0046007c03c8384825b0ee41a48c5682531564294860d16de1814094812d0056063c3c487a70ece1eb420b87790a360ddc1778753028a003c392864d0d7a25b4267867b0e790bbe3bc84170f5a1b0426e4145882e1eb43d3857504021c9c0a282d386be1e5a140c86b13b9063e2ac852916de1814096802b0a5a0fa43c487a70f5a105c3bc83770a362574383870912da1afc267864d0e7a0e4c392412d932218fc073807906ca295a094c60516de) (q (ReplayFast.packedGroup 6 0x1dd2083c78d09fa1d02075c2cd06860cec4cf8a8081cf04440c081ff12d60e8c0cb40e38222144454040d98f2a1cc45c7874881470d241d740a189da02842d8852f0836179c3898711124e1b3c269834f1451028627680a312621a5c27680a101a61fac2d88a29128a27842e380b306461892051c4ed116d028627689b4811315f40ba406386922ef2029c0b3083d00462e080530022027c16484af00a6004405185c1045205e4031808911d1018e2e083f70f6e018a044c38b0b82303432e83af15c20c5c60b80c31836095a029c0a3071617040298c0d11d2197407387cb075e027c18b801b01862b82029c0a30716170402982c9100a1acc11440538b82028c02982290ada05e41fb850f00c705cc266814f043d014e01587af00a6028c010838b0b820964073827904d20b6409583fd085a140428780eb05ae327425786ff1a1e1d4c57187788023170405180e711d20e2c0a5812b00c60e2c07385c1014623a4008814b02561edc1d6827904d20b6408380e301b206ec0b080890141052e2e0838b0d6502861cf8161079d0046051827904d2039c16c85c111d2041c1c583a1074a04ac031850301421edc008820d155502862e080a305b20e84050412b80420fdc25780ea820f170422340938a3e23fa028c60b04d60d6a01dc05300a200ec20b87ad0c5215cc3d78053007615d43d48a3d12dd023e35d809280a31b04020857700a215cc029803b147a1ebc2ba816f02a21c4c33f8753174a1de2028c0530c2a023c02883e4811f041c01d8129011d041e30a825906b5023e2b98053007628f45ed87ae80a301442ae808b887e268c42e881e80a3157412885da807704ac2ae86d50a6200ec2b9805317de022c1f2891a8077022c3cb80530f4a00ec3a9812b02de1eb439e850f196a1c9401e8b1710b223f201dc573011604ac08384690022023c0a5818300a62fbc14383e502de1ebc2ba8c910e7a05643d487ad0f4a1e2439284090a5e072400280510d4e19fc4938b171736067c26b803b156901460e487050b960144055803b067105662ba85730f5e014c234808b0256041c6488bef12ea1ea2047c12b0aee023a0a5c08b0f2d023e1e1808e820f1274083412b8aea1ea4029808b02de15cc3d7877904ba1e942d983e507b9026e0e1819e81170ed42ae85610116142c30984370c82086c2ed408b8136014c2b987af0aee158c2af8bef0116143c34882f90a32051440781408117026c2b9805317de05bc3d785750f521de4045873c813715d4237809b037207ec10282070f5215cc3d7852f0aea15cc3d7805306261cf40b78c9117de15742b187890e4a1d4c00285d104b204ac4e587ff0cc1026e1da86190b5215d428787a90e7a0ed430c85a90626143c2bb8011011e0c4c2d484eb02de15cc3d787890e4a14bc0e480050cbd014e2ba80530aba026c63f815918e60ed40bd846a813715d402985630abe023404d814b0a32053c0a681490f5a068c0c981990b2a021c1fb41a38aba158c11385730aea1d4c09486c10f5e15742b185610442096464e80ff0dfe0ff43f8877903462a244dc83ab0b1e165c15341a38ae61ebc09480ff07fa15841de83ab02f7029c014414b813602342b987af0aba158c2af8411029605ec1fe852d0f5a088412c829a82f715d4029855d192a05ea04dc57500a630342ae81a318e60b3c164809b0035068e0d1857500a630342b9855d0ac6158457883a7077a01dc5448cbb15a200940738228834715d40298c0d0aba15840d181a907f231cc19b8492835315d40298c0d0aba15842af84e70b26165c0d4835515e21b7c014821714620fc20d4c563059e13145ae41a38aea014c2ae855f02f601fc63982c9013617c20bdc5610abe2e7c263416f8aee1d9a0acc42300a5037e07084e4812b2d94013405f9862017a017c05b005d017e08b819480b708dc0bc826b12ad01462e5818b046900be02f802f07760a0c12481a8805f00bc3b3805100da1ebc04a8cd519561e9c2c386ed109e1ff40d086f70d7e29cc324864f00b6068a04ac05100be161c376884f049a1ebc4be8259126d024e4d2854080bf00bc51e82c2805f014402f81050782072c049824b00320c7c1be826702f6113c0ac816f012a037c017409597de07e40c182870b0e1bb442782370f5a0a7404a82590bd6164204ac5870dde195c04a42678126092c0e58051086a099a04ac095015313ec39e409597de1ebc3cb849b0f4a08d4054809507b5024e30b809284970f0412581a903960144133c5870dda2fbc1f288e28397041418183c104ce01440e5824b0d620aac012837b0946161c377886b19562bec3d642ab849605e41554267860604141e081cb0496099a181c44f0587014450687ae84cf099c49b41a981be327a049c24d00be07e408280930ad206a2150c38907fe23e20e5c37d084a128a028c05103961d9a017c105009a327c150824901ca0dac0178c3680a305e402841a98bba0a9c0a4844281bf30c42b7804d0585024e082805f03f2185c049405180be08dc683873b03f216040c98195022600dc0248117110212bc02886ef0dea215c40e80df0e8606a4181806309821cfc34a8b1707321d1c1fe8ba286070b1425780750dbe1d1c58b873f127a202c54740df858a12bc28182db11920c0c041830680a312bc2c187df09d61d0c46481010106) (ReplayFast.packedGroup 6 0xbfa06dc3b703ce036a09ec3b312be29fa09bcca3163904ce0f6817d03a904be2dd86d4824b0d2c22f41099946258a080c511022206f427a843c80a72af41938052818716ec304857b090a00b42ff853d05ed022662a84e480eb00ac3d24047825a1eb2010c047059a25ac28184ad0692288c1dd83b918d2058444c85191802018c01b8a890186011401383d50dbe01d465581bb0f5e00840db821f045627043e4815f0eb9008628184ad0692288c1dc82cd008e25ac0b088991802018c061804500ea1b7c6738c6907aa1ebc1dd8a89037632ac28c82590bd61c4c388888710d6008410e80890f5a171c0b987b48043140c256834914460ee406183d518d20b340b0804711323004031804500ea1ebc36f83bb12d62a240dd82590c36006c462851900420b741bc81090fc604dc09987ad024a233425940c38a0612b41a48a2307760b34023896b1132058460080631512231416d813d0d9a04040e480c3025e0d8c10f8543043907260238503059a231416d8101025e138a0b9c0310b0d030e0618b5700c5011e28184ad0692288c1dd800d059a058444c810102e6011c0e44101869231a41668503095a2264080813d06ae340a023c503059a0d240b084ad1132300430183af0dbe04f402342078dee1afc0c78a730d11023e443818f011d05fe365817f100908065f884f083ff15ec3418b9683c306e40e684f503bb07740f041db8dde21ac33441cf8a42130a0e5c10503ce08dc1328060837b082463341ad8b6e181c35c4185875e00dc0c2419b8f8a1eec5d589c6831f1bdc35f86ed109e11f20b5cabf07560eb419f84490176205a039c5c3103a249c38a80730bed02b63bc81030f5e06041da80ad094a14b40b583650ed905ae08187af0b56060405683b5094a146c62087070dfe1b4c427818f14520bd43d283d707a62f5a056c0ad091e1cf2056c0ad033a060408187af076a16ac3a1816302d60ff4571852d0e0e146c4b68b230aa613ac6488a9506da0b34613830c82d7040c3d781810e86073c11785ab0a5a146c6208b230e0a3244339816a831f0ed42118c7f0f96029c61040ad820602b43d74181825a1e5a09fc4ad0a0200ec154412d827e0e540d587a508120e242e18103025a0a3a07ac0f50c8d04fe0c0802b0f4a1e9c209895d0b5e04fa0c6cbc10f1106063d387af0b860e54096841303561e942298134827f04fc3824135828a04d20bac6850c1e00ec0f780bf066221dc1b48bcc82e31c943c4873d09fa05d209fc3890c85047e3b987ea803f063453282c9003e047a090cb870241032e16f857918c5020e3ed858680f716fc13f822880ef01dc21080390076113c03d407780ee00e40418a3d128e00ec2e08179046e343c39782e2810701dc01c802b0d6e1b141dc84eb0f4a051428d87a707621e2203bc0390076113c03b8a3d00f7183c24440778b8200e403b82050076143c37584b5001e0204606838b089e344c1ef40778716170403b803b095a140411f40778e7a1d4c015807b0ece06f401c838b0b821ebc360803b0f5214d42e8825909be192c40282c914ca01dc103859f093101de01587af089e1cf42e087a90a6a01ec3b387530d8206f42e882590076137c325880505921bac0338789077a13dc26a86c710d6257c03b407b8b8200e4227826502fa08a41108c210472303464b4039830200e42e184168073146c3bc80390e7a058c0c081450f4a00ec4ae87070e1625b431885530c561e9c22a8479029601ec3a98cbd0e4a076c23f407b82c6073c23b40738a3616bc3688705072d00e60c087a50f4e114422a85c3082e01cc3d485af0ef200ec28d89c70e0a1c1c353867312da1b4c4ce8a290f120c441eb8cb70e4a00e43a9811100f500e60e880390c8d01ee287803b03fe0694127813f0f2e0c0440c8c67099501ce2e180730222142401d88550cf62314180808280e7113c0398181147a01ec3b3877909721d4a03dc50903e62dac08d80a5031e05c400783bd00f6032c2fa81ac830300ac03985c30c3d02fe2df833480e7146c0cd8779017e00ac3d781ab007616841dc87890b4606e41c5852d0f4e2a0c07b80730ece329c0f987530e7a058c23b407380761684541852d0b5609741b285e90ea61c5c31c80730e7902fe2278a3d02b61e9c3d285af0076100c3d485a1017e0f945eb40bf817e2a0c0c0878883371e9c0e5851b147a06ac3d7852d147a0e2c3d785ab09d61de42e1820f0a1e1e240cd873d0cde1b843a98073033e1c920e5c7a700561e9401d844f0b7e17ec294851b039614343c441cb89d60ec20adc5bf02b5066e37d890d0e71057e018867082a72b4403c40df8c1e040c01d87f50912037c34241478a661faa041c03b0a1e07fc08881a5027e003c0418bad18ce066c6188d2d0996053c16385268287309c0d1413f8222143c0ff813f0286054c33d8147121e34a2028c5b70056014468a822102be19d20e4c4ad059a2eca079c51b01e506ee22783f3147906a60f4811316c1068e1668309061a0d6415a8acd1445067e1de820101b502be28884410ff202ba0cbc01908c506064ce86dd0c9905ee0bb87c281b70d2406d401f8046007c170417582c618ba079c37701e624320b9c7f913460bba0b7c5bb0ff217540018c8482b3268c1cf89d2825704ac39b4151809a07f40888196829713f43c4412b89fa)))) (q (q (ReplayFast.packedGroup 6 0x26743c4850f07720c9428b82cd069203ac489402d80ae1ebc3cb812d0f5a0104016802b0206007c01d82ed04b2181c1f28767048e2f1c01686c10cfa1d9a02bc01f00ae00b43b3825d0f5a326c389867f169201a6020875280af146c0968797005a1d9c12e897d0e221b0443587f10e26015c3a983b50cfe00b43b3825d0076069404d873c80af0a1c016876704ba25f438886c110d61fc4296871512da170c2f1803b0ea6067c08a861f0f4e19e40c04039835e1e6a00fc0570a0200842568069007200b401d801e80d72a240a9406980821eb428d806900ae0ed4035871512da061c01d805700d217340a280390ef21cf40a5891880d700b403481030f5e00ec02b85cd028a1b040a0406980821eb402b81790d8201a406f823703f61ebc3648145092a1e9428d87a708a630f452d406980821eb4016803900ae01ac0bc86c10ece01ec3d781450c3e0e0404f807f0f4a0e2c00884950e9e12c403487bc813f1df43a081070a360974386891880ff015c020807b0f5a00b430f8381007201ac03f407b807200b402b806b00821eb401587a50f4e01ec03fc403028a01dc03f851b080605c203fc12b01e61dd203dc02100ad00e602b80e70a12015c1c9803b00721dc424f8205169a1c0c3d7800f069212b41b3808100f2170424a817f061501e636087ad00ee05142f3871110d6105c4ae4039813e1eb402b8509007601ec2d083b500720d241c9802d0ece01e403f87ae80f312b402b803b0b420ed42df815b0d960b9c116807909a2038409d407f8c7a01fc498407b805a029408187af00ae051436081410e2619fc1c9863d00f61d9a033ca2500ce048a052c09f014a00ac30f40a580ae0e4c04f86c10f5a1e9428d81290e121afc01c87a70f4a100c1e3409f80ae0e4c016863d0d821d9c0a2809f0c0e1ebc03f8140813f015c044c5bb0d71015e3cb812d0f5a0c5402b854d0c0e056c22780890d6a1e9c09687ad008206ac3bc87a507fe0e242ad408980ae1e5c09687ad0c0e1534020802d0111015e3cb812d0f5a010404f802d00ae04fa04fc02d0f5e1e5c09687ad028a06ac3d283890d82127c5228140811311b410583ee80ff1c4c33f807b95ca1de2033c36906ba128a016c07b0b8205f403f822900f602343d6817d0b8200b403381f503d201fc55f846b00ee00ac36087af013a30840ff83fd026901fe03381e900f602343d681f50d8205f42e0802d00561ebc008825904ee009403f809d151211ac03b80a503fe308203fc08d0f5a1b0401587af15a20ff42118077013d019e016807b02fa170401d838b0ae202e404484ad095e035c033802700fe168c063839f1851031e03d817d0b8200b401d838b0ae212bc610808d00560ebc21582910c3d01fe25784ad01ae009c015808d0f5a02e403b87af071601fc1d783fd13c502e601d83b518fe09d42d340a587fa027e35788f2811301ec046802b005a00ec0f9808904ca143c2d385a3076a187a044c03b00f605f42e0802d07160852042c0dd0172256203dc08504f616fc016817d0112027c31f821b13460da403d82451626009204fc089010a09ec0ba810302fa065c4ac80c7013e199406e8c50813f031c12b4089810a16fc13d802d02fa00ec3258089069231443e78b33055e3132044c0850b7e00b401d817d0c960d24044827b020619940d881f5157e05ac1d7859d055e0cd42fe809f09c9022613d81030b7e18fc044821a810b02943d685bb005a00ec0be864b095a021428b83b90a1a050a042c0a50f5a00ec0be802d069216ec32584af095a1ae43518041062a1e943d785b3147a1d4c04288e703e612d450c850f0e261c5c0b781590ce6249c35f85e10ef2305c2e782cf120206140e884ef0e45021605287ad0b7600b401d817d0c9612b40a286a3062a1e943d785b3147a239c3898715124e25b404287a683031cf431d8788810b324404240a5831a07bc0168181014a145c2e187a50f5e16cc03b87a70f52105c4488788831b170c05287af03021e94016820f0c3e0d1c64887a7031a1a043c7418d8b861ebc3d287a708a617dc38a896d0e7a10a43bc4181814a1e940be802d00421404256844d0f5e1e9c39e878902961a02094c9c70b921d5c117877c814b1e94094802d14a20ed405287af0042140426c81450e7a052c0c0413b8276087a0c0c73d0ef2146c2d98b230ea504a60168a51015a1d4c016820102fa00640d4402d8302170c18a87a70f2e170c18a81290d821a8c02081ab0f4a0ffc10b802d0f5e28f42f3820d1122063438b86bf07fe0f1a10bc5c3062a05f410b860704f627ec10d807b09c9086e30380be830306043d64217825a1eb41ca817d0b76010401d84ad0a0215c42268057055908360968145062a0e242d987bb0efe1d6422983ff0d4a1cac5e0833d0bcd07fe01d838d0c960abc1d38733075d00b62dd803b0c0e00b20e4c72f039107561bb836083930ebc12982cf098a22a202ec05d1209048639784bd1a0903d6256855f04121c040f3812081e303c407a41bb8486256209cc1390bc106de0e98b10832309940be890682e716dc30585791a7d014611e860b04d62efc21f844100a1022e2db860b011616dc305884280f7038403d40e58b6e09c4305853701ca07fa0b0c1d30b0a1bbc3468a6c80b303b402c806e81472d7c16784cd0322028a0afc4ad0692) (q (ReplayFast.packedGroup 6 0x29c02583ae828b2bfc60b82cf027103a600881a281bb1df4452876a818701e454480dd074d017604e80dd075e0e9c025c04b00f1007e296816c8023061c0618010803b0b343af401180ee0d2421b86f1030e16ec0d8817d033a09540a2801d0e26221c3a980110b0d00763a987af0b66239c0d5845b08ba096400f87790e4a161c09486f7003a195432880e900ba23fa0d8c4ad05fd06be04e87f883571c940ec85b30d5a1ea20c3c187086e182434c418780ee095406f817f8b0e1bb442781670f5d05160a28133086e177c2f087f9013a04d40bf80dd090d051609a8133086e305c0a28321158e2a740c3419b880e1eba0c2c9e7013d05c64f3816d8bce114c3d3416782ae1de2057c171015d055e14a8766813f21843d3409b813e1f6c04d4145826a0514544818702fe0ccc2434145826a0eac1d7848b0666061209ec13d034a0b3c4d1885d0bc1021e043896a827b12b44b440f38bce2acc2f440bd820a0f0405e40dd82fe299c0c340bd940a02f401382db01b9038e0b6814f11b5010e1db834901e6010a057c1450309023e1a48081847208ec2f9406b88b2115c2f286450aa901a6376884f08a6100c04740638a5a1542022c5870dea207458687a88077002c03b80210f522c44018c1d70e79002e03b800b007602bc0318045059a14443ee803710b61d4a005c00b007602bc0318511059a01143ee8a8900d200c434580d680d3002c01d80af00c6144416680450fba2a24035806903a206fc04d868b0101011601d80af00c60d24005855f0aca15b425781c9008a009c3fc85db0bc2038c09e806b00d207440df809b01020a4c5c1413d837200c406b82930361038e01d8565015e018c25780450ff217841158349039200dc03b86710ea500ee01080e3007601dc3d787ad01421ea2071c51106920b3407187dd0ada1cbc1d7816719e500ee03a803b0ea61eb40d58077027a06bc62c87e509da1bbc0ab8b80827b008400583490e56161c28d86ef033621ac09e41af80ee06ac0d6c0f700e906ae3a9800b035601a40df802b0ecd06ae3a9802b1035007e03b81d90e49002e28880210016007a0c6c3fd15d6050a0bac12d02ea05fa014c00100510466111856f02fd03860a18ba2814b06540cc8111014902e6044808b0af201d4220843f0bae0d241ea80230592209c0c6821f09b6000407080b8821f043c08c41a9825a1a642ee8153182d069625685050d3503a62dd831f01d1068e0468088833f04d417f416182b6058201ac175006905860a9801a81ef0f642c340f18b0610243f4400786ee2ae42a781a305aa058422a86490c6e067c07880f706ea001a0cfc4830652067a0d1c37715720bcc1788375160e228c241845508a2067e202864682c30ddc240840101e1027e1c180810386027a030c26500c1048e27c8160819710dc0914015802a032a011c53b004503d625780f4818709ec06141018c1604020cbc3d1088900061e88000831b0f4418e418787f21e920c2c3f10f4905fe1fa87a482eb30843d2417186321e920b7c42b0f4905ae21787a482b710cc3d2409d813a1e920acc42d0f49055618b87a482a710c43d2414b88ca1e920a2c4610f49050e21387a4828310943d2413f88461e9209dc80b0f4904d61c587a4826716e43d2412d8b821e92095c5c3007627e208fc5b3023d04a62d8826080c307b403041238ba611c2065c14f12f101660e280588047008c065411980321e7a08ac4ff054903062de80c0821707f430e40f5986203d2083c26d0265040e2b0835e820309340aa40918c160242079c38d044903ae282811881cf07f408040a9815201da032c4ad00c9037e17d807681bb0b1455640d78ea603360e98778818f0fec3d240a18a360282007c00f0dad02e60078c5e815b003c64540a5801e084204fc00f0e89026e0078780811b003c3104085801e0f2a040c00f0edd01fe007861a80f7003c3114079801e0f3a03bc00f0f5501ce00783cc80d7003c3ad4069801e1cb202bc00f0afd011e00785148083003c0e6876f02161e02015c95902fa09ec115857b005606c40dc87ad001e281c3d5402b84f605f42df82290056021201dc5ad005632aa01cc57b165900b60ef8730803f0eec0d1401183a623b4390400f80ae00b43d680770022003c00f86c1028a010416987ae805b00440078057003e1b04046854d06a205143d78a3d04b20b442f74011805a1de2007c02d0ef2015c00780cd0f2e1244023400f80ae00e40c1802d00760ef41dc800f00d21de410280410f5e01e42e080110a1e02046068c83181a2bc403583de80d300ec1de8057005a1de41028615092211c44ea403b805a00ec160877880af00e400f803b062a02b4096861900ae1e5c1028aa280af015c01c818300d20ed403985c10d86189a039c01f0f521e9401d801f062a00e405680690ee213ac08187af00e62402034c315025a007c36081ab07ca1aa202bc039062a04b400f80ad02061b0401d8aa7196a06ac1f289db0f3a13ac4314039805a1de401c8753062a04b401d85cd0f2d00e6016877900d21d4c50d81110f5a1b0403b80410f5e239c388886b00ae04b436081ab00721e6202bc7ad00ee01043d781fb0a2e051400f84968083007c2df860f04d60c3a016c01f0f5200b402b87af020600ac3d2801f028a06b43d687a70a3630f436386d9057e) (ReplayFast.packedGroup 6 0x396201879a8017001c005858681c7001c03b80330ea61c943cb840905f9038609f81350de1037609682cb01b9024e04988ff081a253a060c6ed109e100c060886081bb306c4c040d78d8203ca034c6c100d1032e36087c081931b04078400380063162062c6c11919030e360818e81831b0410340bd8d822e0205dc6c10f2502e636081c0816b1b045c640b18d821e42056c6c1093502ae00183ea813b1b040c5409b8006180a048c6c108390236360887881171b045ce40898d82068203fc6c1019101ee36086e280f31b04539406b8d820d3202ec00300fd0146001807a8097000c3d0403f80061d1a01dc6c10a4210345c0403380061eb2018c6c102da027c2f28bb901b900ae2df827280531b0407d4017942e00c200ac003005500463608233093602c4410400b8dde1b04372400380ee000c00585ed0006002c0088101113601d400a819701761fd200ac0150006002c00880510006005c0f1883d1136268c0a68149049a182c5a781730af224d42e2856d0e9e066200ac00300160044080883d1136182c03a81f7002e00a40cb801b01c60052014c0030016004444d824d0189005e001883d11360244065401180161d4c00180110062161c377808b0065004600580030bda004404585e307d2037c0d64011800622d42db857b0c1609c42fe815d000607ac45a811b01c9002e3d7800b0022022400b800303f219dc29181530159005e00181f9049a16ec0bc867713d622f406080170051007e2d986ef16621e6a008c01101be279c025803b003e002c001828700ba0ff406f87970ea6161c2d8818f10f21bbc346806d007e1cf202ec08900b900fe0358a39007e2dc2035c6f70d7e1bbc346848301f200fc0558188809702243d3401f8006007c025806b02c2174c087406b81be02242c386ed109e017600f80ad009624c44be844f04b201aa01dc00b003e04d40ac8a850112056409a8133015a01743fc401f8022037c00f80df0b6602240d3817080170044005401f88a62832005c089001628d401d85870dda213c03c801f0266000c1268599011a05e414b8223013a33dc3fc8161015901e601d800b146a026a01dc255001628d401d858710a201e201dc03b0ea501e62dd808900f2007c09a815901860eaa00fc5b3003d029e2d9816c8017000c4dd80df0016026e2c386ef0d1a1d9c3a98725012f23f43cb406b8ba602e2005c08901be049c0018287001601e42c386f50dda25b4427878909f2025c64e87a700d624c204bc5bb00160224001813d069214943fc85231802139c02e80a7050a027a035c37700d50236001824d0b7605e449588bc811304bc0014067840602f2008c1910005001e1c48796800701dc00180110ea6001c06685870dde00ce03a85e30111004603b80670021008e0bb81e50b3500460198023011a000c03a824302f21f4c1508587006e1bd458e881d02220042019c0030ca61e9a011c003095a16dc1218179174e27ac019802316cd023600180750bc6001c3bb8765038e161c37780898b6a0ada011c023104d019e0dd800280bf09fc014400380ee000c04687af01d2017c2d983890d3216641fe80d70b0e23e437786ed0dee195c42786bf02da1d4c04f8779034e179401f825f14e6047c32c83da80bf000c046804b8d3206a40ad87f8809306e406f8bff0135000e03b800301c2035c0be85bb0372090c025819503ba01244f580c100be0004033400380ee001c00180e107d203dc2c386f5103a025c05a400381d2000c1c480f68097090c59e40038006161c376884f0b62050c1c788e71412113c12c80b90112305c1be82cb00960d12074c0070f2d038600180e101be0104073809a81c305fc03b40b585ca208c3e340898266050c2f0404b82aa012a001c0770f5e000c009c4f90f11000e00380030b061bd4376896d103a213c05a80130f2e1d4c3bc852d0f121ea45458539011102d62c186ed109e1d4c3cb80cd03361de43c482bd0111004e2d880070b76000c2c180b502861bb442786f50d3a25b41c784750b8624c4296897d089e096405c8aff182e0c7c3a987790f12055c091808903622ad43128013069a0e1c179863511be2e62044c93112fa034c04440b98b761fe42ea809d023102d6296877703e201cc3b240978b7601ce09d81b0800701dc1c7800700e6000c05c85b5000e0fa44724073848616ec0b480b70216044409b89ea8007000c2d8852d000e160c37a881d0ef21e5c376884f12da1bbc42b82430b762824473825901a6250c03381670712116c59e87890f521cf43f582bd112e2ae4312840b05d5019e0d780e08007160c376884f0dde215c00381670f2e000c4d0818d02260ea2001c5bb036215f4256817904862e8c3fc89eb0006025c05a8391176e0acc03980668173090c2dd80e10ff202744f540898246191a025c13b02e9001e03b8779000e095406b85870dea2074005802100231cf461c87a8800f0d243c48011000e13cc1f6400784aa035c0748753002204e4044858701720ff437a896d0dee1afc34e807500961ea428e8353000d02e62db814481131d4c04481b70f1d022628c804b83aa1ea2008c0e904aa004406b80b901d20224008804a8273004412a80d701d204e43c684f907c2161209cc18701730d243a985b703620f5416480b90271061e044804b8ba61fe41a483d50592))) (q (ReplayFast.packedGroup 6 0x22404f80a7006e096429485e5162e047445d813080af043c017405584f20152023c02f00c20214072400f805e034411580b1008e00440af82cf02d2159c02d800e808f034425680b90692086417f402f803200bc023805701de1f6c28d801280af011c017801900ea1ebc02b80830dda022c3bc884f13a1015e03a804700ae04b402e806901d604ec06240478f4e00640288039008e01143d7802f0e7a000c00c85830dde1bd4435896d065e1ddc4d98918807309ec2bd80bf00720154272404780ce03da017c019008e018c3ed85870dda00bc3d380110032161c377886b138e100c0b486f70d7e1bd44b687790f52060401d8352805f01d401787ae808f02ac0688081045600440788169008e032c28c8042815701a4066408b8dda213c377886b00321d843b587650156030c04580fa81df0214077806781ce019a036c06d038e097452340059256001207bcb3d0009021e0438004814b029400240f5986a0012079c121000903c607a800481df0a2400240eb837a0012051c0a30009039e073800481d3078400240e58b36001206dc0db0009038e18d800481bf043400240dd84fa001206bc72f000903460bd8004819f163400240cd8dd20012065c5f1000901960328004818f2e1c002405580aa0012062cd0f000903062ab8004801f003c00240bb8532001205ccc49000902c65af8004815f28ac002409b959e001204ccb630009025e4f5800481272aec002409193760012047c96b000902360f18004809f013c002404d809a0012044c195000902160bc8004810309040024071846e0012037c113000901a6088800480c3079c002405d83fa001202dc3fd016900be5178778803f0064201877d0ed609740c24019800a016c019800503f205e411b8195006e0a246838019003e072c01781690b061bbc42b8025962e1e5a00fc005003208dc0bc82891a0e0a1c03687af00c200bc0b4858300d2007a00cc00503f205e411b8195022e19dc096813b00320504057806e803300140fc8179046e065408b867702aa0a2400c819304120b1c09d82b9025a1ebc02e80610886205401780fd187605a42c18025053e1bb416f8259193901be46b8c1e80d7016c0024061800a07e411b82651456018407e8981043e04b459f8001022d019e11580b70369002e00585828047008c002406382a20012022c4ed188d010e0ed8582805b00b43c2403d8e56077c3bf402b800a07dc2cd4029800a01941378005004601944b5815101360d04164801b1862021c0a780a4803b04a4049401788120392009c00b0b0d0046002804d07760072006c005076e0d245b683fd0179002e377886b0109002611a8183000b01dc3a98033001208bc00280cd140d00263bc800580ee0014006802b008900160198753002e1ebc3a9800b008a0044002802101c500160088009001605a42c386ef0dee21ac32a80cb033600ec31287250e7a1e2400280710fd50046004800b0022004c2c386ef0d1a1c9404b87668027003423a8287033a161c37b86550dda213c377886b0e4a02a43cb80f7007a02ec32d808d005203cc037897b01a2051a008c00b00120114010816901ba161c37786ed0ffa1a3439287670f121cf457a80b100d5002e3a987af00160024009876701520042009c0090016003408280130b0e1bbc435806104562c643cb4013801a04141db808e80171d4c3d7800900161d9c00980e10019004e2c386ed109e1ff405c86f512da1bbc43580a90f2e03dc0a380d70006153a005c009008a00340f6857d020a21dc0838061025a306c0a08701027602ba004c7530f5e010c0228009142e002c01080130181002e0058009824e0a1c00480630026161c376884f0dde21ac37a896d0d1a02c4296851b12ba03a41938abc80c7011400680630ecd0026022800d024e11d414382e90042161c37786ed0dee21ac42786550f2e03dc04e80910cb600240148ced0e49018e28284ad0afa046c04c80eb0fc606cc52c8b3702062a945998beb0296031a021c7530f5e01140068067142e018c02187970b0e030427c80890ec5010e022800d040604141db83490102010c1fe8bf1034a2a6c28c82590a5a03fa060c0110ecd018e022800d00ce049c14380e10b0e1bbc37a886b12da1e5c07b80130cd6059428d806280d7001403586250a420dcc05e832b022901ae2c386ed109e1bd434e81470fd601ac68840898dde1bb4435884f0ffa03dc5f380b90a8e1fac22d8b888023161400886ed01f2213c3fe808880e3117403880c4811b196c2c286f70caa1bb442780291a22031403780cf028d00360068032810b271c4a784090f350036006808d01be02143d3408d802a0032042c0f100e900363a9800d002f037c00b8044801b1d4c00687a70b0e1bb43fe884f0dde21ac08587ae801b1e9c08c80450f5e161c3778a17001a067437b86bf0dda213c435828701820214046872501ba040422c80ef06e21e1a06ec12d095a067a042c4ad0042140c04280dd152104663d781190f4e161c37687fd109e1bbc435810b82161d9a08cc7a70f5e161c143806d00d20114087c12d00e5042e05c8101825603ee04687eb12e6189207cc4070076191a022c0330f52011406f80a1002a1eba07bc09d01221892079c0d30d0e098a035c06b1541023e047806081e3161c14086ee81d318944ec80d70aa9) (q (ReplayFast.packedGroup 5 0x882004c00100ea160c37b86bf000e010401d87790016195400488ff0df218c43b387a7001e100c15189928013001c392400380d600060198007010a000c0dc80010012039451a801103b900260008003000e002401680a1007900260dc8007010a01c40488089146a02bc0068b650aba009c07a4001800606e400380850012004c0728a3500020772004c0090372001c0ee804100d2031c07b809901ae08ac16789ef00850026096800700e202444c08a3480071614377886b000600640048b7d0f45002600b80088033000c003858500261bd431680210052002406c801780161614376884f0dde21ac00e400980761614377886b0011004603880070afa023405780e3012a21da004c9ed00122572000c085005601c42be808d04ca02bc07180dd10ee047461d8027053a087c06a800080071ebc00185850dda213c0b3810f0025000e3d785850dda213c37a896d0022005c23a8003126225f40698124802f16143cb83050f4d004600980850056161437a896d0dde21ac1ca8021002211d44f6895d0a3614b402940118f121e9c00186fd0e79003e003808501da096c02c828b045600dc052400d80e2001c08480e28017103c11880ac801302cc00440078066001c275800f010a12b406080a8800f004400c851b001603243bb80170eca001c0e3807a8017005c28d800b0032021406f800c802f003c00b80230a36004400c87971826102405e401781b6002a008c011015201d43d7800b0032004400d87db0a3602f407080830dde21ac33484750dea25b400f809d01661be431886ed109e0024312873d1716058c2998017028d007e05987770e76073c20f401b825a01cc007401790ca01fc14640118072003e0088797002e003c2a2401780ea004e3d480a10f5d0046077800f0a36002c00c80db001b1f6c006400f816e039c022400b80320214017800f0022005c256851b0016004c2758048802f003c0178019010a007c00d894f0e0a221c00b80828037007c017801900ea1ebc007851900ca020c3d380c30035007e008891e8037003c00c86ed0dee1de442787fd0d7e01e403687668023003c0178019008e1f6c00d8011095a05a42c286ef10d600c44a7801f0f5e0d242bc80ce8063006400780470fb600440b485850dee1afc376884f003600bc042834904261ebc05385490061006e026802f026a12b400d83af006a0b3c26280ba803705bc0b580bb00de006a01ac135009a02141d583af01460b2404d807d0069011e0178039810a005e02e80e4801f011c39e84fb001e015c00b802f0afa015400c805100721ebc03080850b0602d437786ed0dee08ac42b884f0d7e) (ReplayFast.packedGroup 3 0xee001c00084eb0562002427d84ad007e024c0488069011e000c1a080e901760aec02580b1006e161c377800510ae0e6c0964009801202a40004009800601a41588065011e0d0405d8037000e024401184bf0dde215c0588005004a04b2001c069056201940478341010e02ea000c033000216fc0048003002a001c65886ef10d627b41158085000a0292004c0030002001c04280150012002c2b580f301ae02941d784350161002e0018001002a001c65886ef10d60024005822b016219a421a851901450026000801500060022005c001002a001c2df8075010a0294027800b00be025a005c5bf010a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458822 : (runProg 6 (evenMask 217) (s2458822,get4 s2458822 0) p2458822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h43 h44 h53 h56 h58 h59 h64 h107 h114 h120 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u50 := (R u114 Z2541 114)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u93 := (R (R (R Z4080 u29 29) u43 43) u107 107)
  have good : Claims4 f s2458822 := ⟨⟨⟨⟨⟨(R u65 Z32 65),Z1417,Z2331,Z3261⟩,⟨Z566,Z1578,(R (R Z2460 u44 44) u64 64),Z3577⟩,⟨Z777,Z1840,(R u114 Z2675 114),Z3874⟩,⟨(R u121 (R u93 Z1261 93) 121),(R (R Z2061 u72 72) u120 120),Z3052,Z4099⟩⟩,⟨⟨(R u71 Z312 71),(R u93 (R Z1476 u85 85) 93),Z2353,(R Z3315 u120 120)⟩,⟨Z619,Z1636,Z2482,Z3661⟩,⟨(R (R Z947 u67 67) u81 81),(R u6 Z1912 6),(R u56 Z2767 56),Z4019⟩,⟨(R (R Z1345 u25 25) u59 59),Z2156,(R Z3099 u122 122),Z4121⟩⟩,⟨⟨Z450,(R u93 Z1513 93),Z2374,Z3378⟩,⟨(R u70 Z674 70),Z1720,(R u114 Z2580 114),Z3763⟩,⟨Z1002,(R u70 Z1950 70),(R (R Z2854 u117 117) u120 120),Z4040⟩,⟨Z1379,Z2267,(R u121 (R u93 Z3150 93) 121),Z4146⟩⟩,⟨⟨Z503,Z1553,Z2410,Z3509⟩,⟨(R u71 Z727 71),(R (R Z1794 u67 67) u107 107),Z2642,Z3831⟩,⟨Z1163,(R u71 Z1999 71),(R u121 Z2937 121),Z4064⟩,⟨Z1395,Z2304,(R Z3209 u122 122),Z1395⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1421,Z2335,Z3293⟩,⟨Z574,(R Z1609 u64 64),Z2465,Z3610⟩,⟨(R Z787 u72 72),Z1849,Z2682,Z3878⟩,⟨(R (R Z1292 u25 25) u58 58),(R u57 Z2070 57),(R (R (R Z3076 u44 44) u58 58) u59 59),(R (R Z4103 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z399 65),(R u93 (R Z1480 u85 85) 93),Z2359,Z3331⟩,⟨(R u6 Z641 6),(R u65 Z1670 65),Z2486,Z3713⟩,⟨(R (R Z974 u18 18) u19 19),(R u6 Z1921 6),Z2806,Z4024⟩,⟨Z1365,Z2165,(R Z3104 u122 122),(R (R Z4126 u43 43) u107 107)⟩⟩,⟨⟨Z459,Z1518,Z2379,Z3385⟩,⟨(R u7 Z694 7),(R u114 Z1727 114),(R (R u114 Z2589 114) u122 122),Z3787⟩,⟨(R u70 Z1099 70),(R u7 Z1962 7),(R u56 Z2862 56),Z4047⟩,⟨Z1383,(R Z2271 u107 107),(R (R Z3180 u58 58) u64 64),Z4165⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R u93 Z1563 93),Z2418,Z3545⟩,⟨Z735,Z1799,Z2646,Z3840⟩,⟨Z1191,(R u71 Z2004 71),(R u121 Z2941 121),Z4068⟩,⟨Z1405,Z2309,(R (R Z3233 u59 59) u64 64),Z1405⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1426,Z2340,Z3300⟩,⟨Z578,Z1614,Z2471,Z3616⟩,⟨(R u114 Z886 114),(R u53 Z1860 53),(R u114 Z2689 114),Z3882⟩,⟨Z1312,(R u121 Z2107 121),Z3085,Z4110⟩⟩,⟨⟨(R u65 Z411 65),Z1497,Z2363,Z3339⟩,⟨(R u6 Z651 6),(R u65 Z1679 65),(R u121 Z2528 121),Z3749⟩,⟨Z985,(R u70 Z1935 70),(R u56 Z2812 56),Z4031⟩,⟨Z1371,(R Z2169 u122 122),(R u57 (R u53 Z3116 53) 57),Z4132⟩⟩,⟨⟨(R Z468 u66 66),Z1523,Z2384,Z3427⟩,⟨(R u7 Z704 7),(R Z1741 u66 66),Z2594,Z3805⟩,⟨(R Z1105 u85 85),(R u7 Z1973 7),(R (R u56 Z2881 56) u64 64),Z4052⟩,⟨Z1387,Z2276,Z3192,Z1387⟩⟩,⟨⟨(R Z552 u44 44),Z1567,(R Z2433 u107 107),Z3564⟩,⟨Z749,(R Z1820 u44 44),(R u56 Z2654 56),Z3860⟩,⟨(R (R Z1213 u72 72) u120 120),Z2022,(R (R u121 Z2945 121) u122 122),Z4075⟩,⟨Z1409,Z2323,Z3243,Z1409⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u93 Z1458 93),Z2345,Z3309⟩,⟨(R u93 Z612 93),Z1622,Z2475,Z3632⟩,⟨Z931,Z1889,Z2753,Z3886⟩,⟨(R Z1320 u122 122),(R (R Z2140 u44 44) u58 58),Z3095,Z4114⟩⟩,⟨⟨Z433,(R u93 Z1509 93),Z2368,Z3372⟩,⟨(R u70 Z667 70),Z1687,(R u114 Z2573 114),Z3759⟩,⟨Z992,(R u70 Z1944 70),Z2823,Z4036⟩,⟨Z1375,Z2263,(R u121 Z3137 121),Z4139⟩⟩,⟨⟨Z480,Z1534,Z2392,Z3443⟩,⟨(R u71 Z720 71),Z1773,(R (R (R Z2620 u19 19) u49 49) u59 59),Z3827⟩,⟨(R u71 Z1153 71),(R u71 Z1991 71),(R u57 Z2924 57),Z4057⟩,⟨Z1391,Z2297,Z3204,Z1391⟩⟩,⟨⟨Z557,(R u93 Z1572 93),Z2444,Z3570⟩,⟨(R Z760 u8 8),Z1833,(R u56 Z2664 56),Z3864⟩,⟨(R u121 (R u93 Z1249 93) 121),Z2038,(R u121 Z3036 121),(R (R Z4092 u43 43) u107 107)⟩,⟨Z1413,Z2327,Z3256,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),Z1418,Z2332,Z3262⟩,⟨Z568,Z1579,(R (R Z2461 u44 44) u64 64),Z3579⟩,⟨Z781,Z1846,(R u114 Z2676 114),Z3875⟩,⟨Z1269,(R (R Z2062 u72 72) u120 120),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4100⟩⟩,⟨⟨(R u71 Z313 71),(R u93 Z1477 93),Z2356,(R Z3316 u120 120)⟩,⟨(R u93 Z622 93),Z1637,Z2483,Z3707⟩,⟨(R (R Z948 u67 67) u81 81),(R u6 Z1914 6),(R u114 Z2796 114),Z4020⟩,⟨(R (R (R Z1346 u19 19) u25 25) u59 59),Z2158,(R Z3100 u122 122),Z4122⟩⟩,⟨⟨Z451,(R u93 Z1514 93),Z2376,Z3380⟩,⟨(R u70 Z676 70),Z1721,(R u114 Z2583 114),Z3764⟩,⟨Z1003,(R u70 Z1951 70),(R (R Z2855 u117 117) u120 120),Z4042⟩,⟨Z1380,Z2268,Z3158,Z4155⟩⟩,⟨⟨Z506,(R (R Z1555 u23 23) u29 29),Z2411,Z3510⟩,⟨(R u71 Z729 71),(R (R Z1796 u67 67) u107 107),Z2643,Z3833⟩,⟨(R u56 Z1181 56),(R u71 Z2000 71),(R u121 Z2938 121),Z4065⟩,⟨Z1402,Z2305,Z3211,Z1402⟩⟩⟩,⟨⟨⟨Z187,Z1422,Z2336,Z3294⟩,⟨Z575,(R Z1610 u64 64),Z2467,Z3613⟩,⟨(R Z789 u72 72),Z1850,Z2683,Z3879⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),(R u121 Z2096 121),(R (R (R Z3078 u44 44) u58 58) u64 64),Z4104⟩⟩,⟨⟨(R u65 Z402 65),Z1481,Z2360,Z3333⟩,⟨(R u6 Z647 6),(R u65 Z1673 65),Z2487,Z3715⟩,⟨(R (R Z975 u18 18) u19 19),(R u6 Z1923 6),(R u56 (R u53 Z2807 53) 56),Z4026⟩,⟨Z1367,(R Z2166 u122 122),(R u57 Z3106 57),(R (R Z4129 u43 43) u107 107)⟩⟩,⟨⟨Z460,Z1519,Z2380,Z3386⟩,⟨(R u7 Z695 7),(R u114 Z1731 114),(R (R u114 Z2591 114) u122 122),Z3789⟩,⟨(R u70 Z1100 70),(R u7 Z1967 7),(R u56 Z2869 56),Z4048⟩,⟨Z1384,(R Z2272 u107 107),(R (R Z3181 u58 58) u64 64),Z4166⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R u93 Z1564 93),Z2422,Z3546⟩,⟨Z739,Z1800,Z2647,Z3854⟩,⟨Z1194,Z2005,(R u121 Z2942 121),Z4069⟩,⟨Z1406,Z2311,(R (R Z3234 u59 59) u64 64),Z1406⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8) u22 22),Z1427,Z2341,Z3302⟩,⟨Z579,Z1617,Z2472,Z3617⟩,⟨(R u114 Z889 114),(R (R Z1874 u5 5) u33 33),Z2693,Z3883⟩,⟨(R Z1317 u122 122),(R u121 Z2109 121),Z3086,Z4111⟩⟩,⟨⟨(R u65 Z412 65),Z1500,Z2365,Z3341⟩,⟨(R u6 Z653 6),(R u65 Z1681 65),(R u114 Z2568 114),Z3756⟩,⟨Z989,(R u70 Z1938 70),(R u56 Z2814 56),Z4032⟩,⟨Z1372,Z2260,(R u57 Z3117 57),Z4134⟩⟩,⟨⟨(R Z469 u66 66),Z1525,Z2385,Z3434⟩,⟨(R u7 Z706 7),Z1746,(R (R Z2615 u49 49) u59 59),Z3806⟩,⟨(R u71 Z1142 71),(R u7 Z1976 7),(R (R u56 Z2883 56) u64 64),(R (R Z4053 u43 43) u107 107)⟩,⟨Z1388,Z2278,Z3198,Z1388⟩⟩,⟨⟨(R Z553 u44 44),Z1569,(R Z2434 u107 107),Z3566⟩,⟨Z751,(R Z1824 u44 44),Z2655,Z3861⟩,⟨(R (R Z1214 u72 72) u120 120),(R u56 Z2023 56),(R u121 Z3026 121),Z4076⟩,⟨Z1410,Z2324,Z3245,Z1410⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u93 Z1460 93),Z2346,(R Z3311 u120 120)⟩,⟨Z613,Z1625,Z2476,Z3645⟩,⟨Z933,(R (R Z1901 u69 69) u117 117),(R u56 (R u53 Z2755 53) 56),Z4015⟩,⟨(R Z1321 u122 122),(R (R Z2141 u44 44) u58 58),Z3096,Z4115⟩⟩,⟨⟨Z434,(R u93 Z1510 93),Z2369,Z3373⟩,⟨(R u70 Z668 70),Z1693,(R u114 Z2574 114),Z3760⟩,⟨Z996,(R u70 Z1946 70),Z2849,Z4037⟩,⟨Z1376,Z2264,(R u121 (R u93 Z3138 93) 121),Z4141⟩⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u43 43),Z1540,Z2396,Z3470⟩,⟨(R u71 Z721 71),Z1775,Z2626,Z3828⟩,⟨(R u71 Z1155 71),(R u71 Z1993 71),(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59),Z4060⟩,⟨Z1392,Z2299,(R Z3205 u122 122),Z1392⟩⟩,⟨⟨Z562,(R u93 Z1573 93),(R (R Z2456 u44 44) u64 64),Z3572⟩,⟨(R Z763 u8 8),Z1835,(R u56 Z2665 56),Z3866⟩,⟨(R u121 Z1252 121),Z2042,(R u121 Z3038 121),Z4093⟩,⟨Z1414,Z2328,Z3258,Z1414⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z1419,Z2333,Z3263⟩,⟨Z569,Z1585,Z2462,Z3602⟩,⟨Z784,Z1847,(R u114 Z2677 114),Z3876⟩,⟨(R (R Z1290 u18 18) u25 25),(R (R Z2063 u72 72) u120 120),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4101⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u93 (R Z1478 u85 85) 93),Z2357,Z3320⟩,⟨(R u93 Z625 93),Z1638,Z2484,Z3708⟩,⟨(R (R Z950 u67 67) u81 81),(R u6 Z1915 6),(R u114 Z2797 114),(R (R Z4022 u43 43) u107 107)⟩,⟨Z1353,Z2161,(R Z3101 u122 122),(R (R Z4123 u43 43) u107 107)⟩⟩,⟨⟨Z454,(R u93 Z1516 93),Z2377,Z3382⟩,⟨(R u70 Z677 70),(R u114 Z1722 114),(R u114 Z2586 114),Z3784⟩,⟨(R u70 Z1095 70),Z1952,(R (R Z2856 u117 117) u120 120),Z4045⟩,⟨Z1381,Z2269,Z3178,Z4156⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R u93 Z1561 93),Z2412,Z3512⟩,⟨(R u71 Z730 71),(R (R Z1797 u67 67) u107 107),Z2644,Z3835⟩,⟨(R (R (R Z1184 u8 8) u22 22) u23 23),(R u71 Z2002 71),(R u121 Z2939 121),Z4066⟩,⟨Z1403,Z2306,Z3231,Z1403⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1423,Z2337,Z3296⟩,⟨Z576,(R Z1612 u64 64),Z2468,Z3614⟩,⟨Z882,Z1851,(R u114 Z2687 114),Z3880⟩,⟨Z1307,(R u121 Z2098 121),Z3083,Z4105⟩⟩,⟨⟨(R u65 Z405 65),Z1493,Z2361,Z3335⟩,⟨(R u6 Z648 6),(R u65 Z1675 65),(R u121 (R u114 Z2516 114) 121),Z3735⟩,⟨(R Z977 u18 18),(R u6 Z1924 6),(R u56 (R u53 Z2808 53) 56),Z4029⟩,⟨Z1369,(R Z2167 u122 122),(R u57 (R u53 Z3110 53) 57),(R (R Z4130 u43 43) u107 107)⟩⟩,⟨⟨Z463,Z1520,Z2381,Z3390⟩,⟨(R u7 Z701 7),(R u114 Z1733 114),(R (R u114 Z2592 114) u122 122),Z3792⟩,⟨(R u70 Z1102 70),(R u7 Z1968 7),(R u56 Z2878 56),Z4050⟩,⟨Z1385,(R Z2273 u107 107),(R Z3183 u58 58),Z4167⟩⟩,⟨⟨Z527,Z1565,Z2424,Z3550⟩,⟨Z745,Z1803,(R u56 Z2652 56),Z3858⟩,⟨Z1200,Z2011,(R u121 Z2943 121),Z4071⟩,⟨Z1407,Z2315,(R (R Z3236 u59 59) u64 64),Z1407⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u93 Z1455 93),Z2342,Z3303⟩,⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z1619,Z2473,Z3619⟩,⟨(R (R Z892 u66 66) u81 81),Z1880,(R Z2698 u120 120),Z3884⟩,⟨(R Z1318 u122 122),Z2117,Z3087,Z4112⟩⟩,⟨⟨Z417,(R (R Z1502 u22 22) u29 29),Z2366,Z3352⟩,⟨(R u70 Z661 70),(R u65 Z1682 65),(R u114 Z2570 114),Z3757⟩,⟨Z990,(R u70 Z1940 70),(R u53 Z2817 53),Z4033⟩,⟨Z1373,Z2261,(R u57 (R u53 Z3122 53) 57),Z4137⟩⟩,⟨⟨(R Z472 u66 66),Z1526,Z2386,Z3437⟩,⟨(R u71 Z714 71),Z1752,(R (R (R Z2616 u19 19) u49 49) u59 59),Z3823⟩,⟨(R u71 Z1144 71),(R u7 Z1978 7),(R (R u56 Z2884 56) u64 64),Z4054⟩,⟨Z1389,Z2281,Z3199,Z1389⟩⟩,⟨⟨Z554,Z1570,Z2435,Z3568⟩,⟨Z755,(R Z1825 u44 44),Z2656,Z3862⟩,⟨(R (R Z1215 u72 72) u120 120),(R u56 Z2025 56),(R u121 Z3027 121),Z4090⟩,⟨Z1411,Z2325,Z3246,Z1411⟩⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23),(R u93 Z1466 93),Z2348,(R Z3312 u120 120)⟩,⟨(R u93 Z616 93),Z1634,Z2477,Z3656⟩,⟨Z942,(R (R Z1902 u69 69) u117 117),(R u56 (R u53 Z2756 53) 56),Z4016⟩,⟨Z1322,(R (R Z2143 u44 44) u58 58),Z3097,Z4117⟩⟩,⟨⟨Z437,(R u93 Z1511 93),Z2371,Z3375⟩,⟨(R u70 Z670 70),Z1704,(R u114 Z2577 114),Z3761⟩,⟨Z998,(R u70 Z1947 70),Z2850,(R (R Z4038 u43 43) u107 107)⟩,⟨Z1377,Z2265,(R u121 Z3143 121),Z4144⟩⟩,⟨⟨(R (R (R Z500 u3 3) u9 9) u43 43),Z1541,Z2398,Z3472⟩,⟨(R u71 Z723 71),Z1778,Z2630,Z3829⟩,⟨(R u71 Z1156 71),(R u71 Z1994 71),(R u121 Z2935 121),Z4061⟩,⟨Z1393,Z2301,(R Z3206 u122 122),Z1393⟩⟩,⟨⟨Z563,(R u93 Z1575 93),(R (R Z2458 u44 44) u64 64),Z3574⟩,⟨Z771,Z1837,(R u56 Z2666 56),Z3868⟩,⟨(R u121 (R u93 Z1255 93) 121),Z2048,(R u121 Z3040 121),Z4094⟩,⟨Z1415,Z2329,Z3259,Z1415⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1420,Z2334,Z3291⟩,⟨Z570,Z1587,Z2464,Z3608⟩,⟨(R Z786 u72 72),Z1848,Z2681,Z3877⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z2064,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4102⟩⟩,⟨⟨(R u65 Z396 65),(R u93 (R Z1479 u85 85) 93),Z2358,Z3328⟩,⟨(R Z628 u69 69),Z1639,Z2485,Z3710⟩,⟨Z951,(R u6 Z1920 6),(R (R Z2803 u117 117) u120 120),Z4023⟩,⟨Z1355,(R Z2164 u122 122),(R Z3102 u122 122),(R (R Z4124 u43 43) u107 107)⟩⟩,⟨⟨Z457,(R u93 Z1517 93),Z2378,Z3384⟩,⟨(R u70 Z679 70),(R u114 Z1725 114),(R (R u114 Z2588 114) u122 122),Z3786⟩,⟨(R u70 Z1097 70),Z1958,(R u56 Z2860 56),Z4046⟩,⟨Z1382,(R Z2270 u107 107),(R (R Z3179 u58 58) u64 64),Z4157⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),(R u93 Z1562 93),Z2416,Z3514⟩,⟨(R u71 Z732 71),(R (R Z1798 u67 67) u107 107),Z2645,Z3837⟩,⟨Z1190,(R u71 Z2003 71),(R u121 Z2940 121),(R (R Z4067 u43 43) u107 107)⟩,⟨Z1404,Z2307,(R (R Z3232 u59 59) u64 64),Z1404⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1425,Z2339,Z3297⟩,⟨Z577,(R Z1613 u64 64),Z2469,Z3615⟩,⟨(R u114 Z884 114),Z1852,(R u114 Z2688 114),Z3881⟩,⟨Z1309,(R u121 Z2100 121),Z3084,Z4107⟩⟩,⟨⟨(R u65 Z409 65),Z1494,Z2362,Z3337⟩,⟨(R u6 Z650 6),(R u65 Z1676 65),(R u121 (R u114 Z2522 114) 121),Z3746⟩,⟨Z980,(R u6 Z1925 6),(R u56 Z2811 56),Z4030⟩,⟨Z1370,(R Z2168 u122 122),(R u57 Z3111 57),(R (R Z4131 u43 43) u107 107)⟩⟩,⟨⟨Z466,Z1522,Z2382,Z3425⟩,⟨(R u7 Z703 7),(R u114 Z1736 114),(R (R u114 Z2593 114) u122 122),Z3803⟩,⟨(R u70 Z1103 70),(R u7 Z1971 7),(R (R u56 Z2880 56) u64 64),Z4051⟩,⟨Z1386,(R Z2274 u107 107),(R (R Z3184 u58 58) u64 64),Z1386⟩⟩,⟨⟨(R Z550 u44 44),Z1566,(R Z2430 u107 107),Z3563⟩,⟨Z746,Z1812,(R u56 Z2653 56),Z3859⟩,⟨(R (R Z1212 u72 72) u120 120),(R u56 Z2019 56),(R u121 Z2944 121),Z4074⟩,⟨Z1408,Z2317,(R Z3237 u59 59),Z1408⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u93 Z1457 93),Z2343,Z3306⟩,⟨(R u93 Z609 93),Z1620,Z2474,Z3620⟩,⟨Z929,Z1883,(R u53 (R Z2721 u49 49) 53),Z3885⟩,⟨(R Z1319 u122 122),(R (R Z2138 u44 44) u58 58),Z3088,(R (R Z4113 u43 43) u107 107)⟩⟩,⟨⟨Z421,(R u93 Z1508 93),Z2367,Z3353⟩,⟨(R u70 Z664 70),(R u65 Z1684 65),(R u114 Z2571 114),Z3758⟩,⟨Z991,(R u70 Z1941 70),(R u53 Z2820 53),Z4035⟩,⟨Z1374,Z2262,(R u121 Z3132 121),Z4138⟩⟩,⟨⟨(R Z473 u66 66),Z1533,Z2390,Z3439⟩,⟨(R u71 Z717 71),(R (R (R Z1768 u3 3) u33 33) u43 43),(R (R Z2619 u19 19) u59 59),Z3826⟩,⟨(R u71 Z1146 71),(R u71 Z1988 71),(R (R u56 Z2885 56) u64 64),Z4055⟩,⟨Z1390,Z2287,Z3200,Z1390⟩⟩,⟨⟨Z556,(R u93 Z1571 93),Z2437,Z3569⟩,⟨Z758,Z1828,Z2657,Z3863⟩,⟨(R u121 Z1246 121),(R u56 Z2028 56),(R u121 Z3029 121),Z4091⟩,⟨Z1412,Z2326,Z3255,Z1412⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u93 (R Z1475 u85 85) 93),Z2351,(R Z3314 u120 120)⟩,⟨(R u93 Z618 93),Z1635,Z2481,Z3658⟩,⟨(R (R Z945 u67 67) u81 81),Z1905,(R u53 Z2761 53),Z4017⟩,⟨(R (R (R Z1344 u19 19) u25 25) u59 59),Z2154,Z3098,Z4120⟩⟩,⟨⟨Z440,(R u93 Z1512 93),Z2372,Z3376⟩,⟨(R u70 Z673 70),(R (R (R Z1716 u2 2) u33 33) u50 50),(R u114 Z2579 114),Z3762⟩,⟨Z1001,(R u70 Z1949 70),(R (R Z2853 u117 117) u120 120),Z4039⟩,⟨Z1378,Z2266,(R u121 (R u93 Z3144 93) 121),Z4145⟩⟩,⟨⟨Z501,Z1544,(R Z2404 u43 43),Z3508⟩,⟨(R u71 Z726 71),Z1784,Z2641,Z3830⟩,⟨(R Z1158 u85 85),(R u71 Z1997 71),(R u121 Z2936 121),Z4062⟩,⟨Z1394,Z2303,(R Z3207 u122 122),Z1394⟩⟩,⟨⟨Z565,(R u93 Z1576 93),(R Z2459 u64 64),Z3575⟩,⟨Z772,Z1839,Z2667,Z3873⟩,⟨(R u121 Z1258 121),(R (R Z2060 u72 72) u120 120),(R Z3050 u107 107),Z4096⟩,⟨Z1416,Z2330,Z3260,Z1416⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458822 ok2458822)
