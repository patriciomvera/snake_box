import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162395) (lf 155653) (lf 155653)) (node (lf 57727649128457) (lf 119858981978166) (lf 57727649128457) (lf 57727649128457)) (lf 125908377215173) (lf 1144036915261587614)) (node (node (lf 663569) (lf 3440993) (lf 663569) (lf 663569)) (node (lf 11879686313) (lf 128658296356966) (lf 11879686313) (lf 11879686313)) (lf 120410282221763) (lf 57731273498697)) (node (node (lf 7896026205551422750854) (lf 13422362629) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339772813353) (lf 14698586323) (lf 16980484301)) (node (node (lf 3422855203) (lf 14228267092) (lf 3422855203) (lf 3422855203)) (lf 851282596235411612) (lf 51133398212635) (lf 8255266875))) (node (node (node (lf 565253) (lf 3424565) (lf 565253) (lf 565253)) (node (lf 8560118009301034107016) (lf 136351925076026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007083520195) (lf 106993846205060452603936802)) (node (node (lf 12013723795) (lf 3359083) (lf 12013723795) (lf 12013723795)) (lf 12550856883) (lf 13758980293) (lf 136904835915977)) (node (node (lf 50031738724379) (lf 16644087928) (lf 50031738724379) (lf 50031738724379)) (lf 101717107974313) (lf 121510599237843) (lf 17114718439)) (node (node (lf 29139809902627) (lf 17046683665) (lf 29139809902627) (lf 29139809902627)) (lf 69823216672815) (lf 1810525) (lf 17114710206))) (node (node (node (lf 79791760605864921497911300) (lf 3440961) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90673421238059478307651620) (lf 125358553464916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 57729259970569) (lf 13134568226422340206628)) (node (node (lf 117108525670547) (lf 3408249) (lf 117108525670547) (lf 117108525670547)) (lf 99517816152213) (lf 6375989319) (lf 109412288176133265261609034)) (node (node (lf 1946378261) (lf 13422878792) (lf 1946378261) (lf 1946378261)) (lf 94905178124558541550665754) (lf 1540282755446358086) (lf 130857723297968)) (node (node (lf 125906229502117) (lf 139648178307096) (lf 125906229502117) (lf 125906229502117)) (lf 4228259873) (lf 139103053766813) (lf 3195139))) (node (node (node (lf 918828892453732484) (lf 3473749) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879702699) (lf 126458467762266) (lf 11879702699) (lf 11879702699)) (lf 128106595131529) (lf 108202919607636519910162470)) (node (node (lf 47832446984211) (lf 1105925) (lf 47832446984211) (lf 47832446984211)) (lf 101717107957927) (lf 12396576851988690042896) (lf 68726792478821)) (node (node (lf 6375858207) (lf 16912449543) (lf 6375858207) (lf 6375858207)) (lf 4094124085) (lf 119311441764553) (lf 2039929)) (node (node (lf 127004935774371) (lf 102266661453876) (lf 127004935774371) (lf 127004935774371)) (lf 14161633475) (lf 69825364451415) (lf 3195149)))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678565896) (lf 128655075131446) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8412670170696942895236) (lf 6510321745)) (node (node (lf 1712273) (lf 3375461) (lf 1712273) (lf 1712273)) (node (lf 3959857203) (lf 136355146301546) (lf 3959857203) (lf 3959857203)) (lf 129206509461699) (lf 57731273269289)) (node (node (lf 10330428900450345598984) (lf 14362001413) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 8120639543) (lf 14430134467) (lf 9298226494919463764140)) (node (node (lf 6644097059) (lf 14630920282) (lf 6644097059) (lf 6644097059)) (lf 1135011022027194524) (lf 104576584825608357357961242) (lf 14020088513050138345532))) (node (node (node (lf 1613957) (lf 3359031) (lf 1613957) (lf 1613957)) (node (lf 58827831861283) (lf 117661166649416) (lf 58827831861283) (lf 58827831861283)) (lf 118211393151171) (lf 15369789603)) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 14832771277) (lf 15638241481)) (node (node (lf 10404368998033204142098) (lf 17046741118) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297241) (lf 121510599237781) (lf 17114718383)) (node (node (lf 29140078370853) (lf 100065759117336) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866551) (lf 51133398294605) (lf 140203706269886))) (node (node (node (lf 7379454313395251101828) (lf 3375433) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906218155) (lf 138552693194836) (lf 15906218155) (lf 15906218155)) (lf 12101532526851584983048) (lf 128108474425541)) (node (node (lf 117110136348821) (lf 3187075) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163571364) (lf 14966989007) (lf 130307900334283)) (node (node (lf 12684861595) (lf 14362402902) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 122610110882003) (lf 129757943038128)) (node (node (lf 8412526040113757855876) (lf 109962437656616) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11806195463340117327904) (lf 995415378645057692) (lf 3326211))) (node (node (node (lf 1695889) (lf 3408215) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 139652607492186) (lf 12819226795) (lf 12819226795)) (lf 7969930299079227113608) (lf 131407277777095)) (node (node (lf 100615582834835) (lf 1089553) (lf 100615582834835) (lf 100615582834835)) (lf 101717107859607) (lf 941365585509941392) (lf 68726792429613)) (node (node (lf 14966595743) (lf 10200743953) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 119311441666201) (lf 16712007864)) (node (node (lf 127005338427555) (lf 119858847760436) (lf 127005338427555) (lf 127005338427555)) (lf 46734143692867) (lf 69825364418591) (lf 3162383)))) (node (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (node (lf 101716705222823) (lf 109963645616186) (lf 101716705222823) (lf 101716705222823)) (lf 47833655337027) (lf 6913040483)) (node (node (lf 3422724115) (lf 3506533) (lf 3422724115) (lf 3422724115)) (node (lf 3691405347) (lf 139654620758136) (lf 3691405347) (lf 3691405347)) (lf 1053955576194228418) (lf 66527500509225)) (node (node (lf 119309428007063) (lf 786437) (lf 119309428007063) (lf 119309428007063)) (lf 3825639449) (lf 8043744303020015894674) (lf 61030076833839)) (node (node (lf 15235063971) (lf 15302008932) (lf 15235063971) (lf 15235063971)) (lf 4228341791) (lf 122610245066955) (lf 16980345020))) (node (node (node (lf 319495) (lf 3506487) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 126457259802696) (lf 102816082649251) (lf 102816082649251)) (lf 7896134315035445444742) (lf 15772442819)) (node (node (lf 46732801122323) (lf 3359091) (lf 46732801122323) (lf 46732801122323)) (lf 11363464596172608782356) (lf 15906611405) (lf 128108474212521)) (node (node (lf 120409073885339) (lf 10201653272) (lf 120409073885339) (lf 120409073885339)) (lf 136901614182553) (lf 990910679573217428) (lf 140203773452495)) (node (node (lf 88253503491431971867082756) (lf 117657945423896) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551833759) (lf 68725718605853) (lf 1040505))) (node (node (node (lf 1417361) (lf 3244363) (lf 1417361) (lf 1417361)) (node (lf 12684992677) (lf 125358687682646) (lf 12684992677) (lf 12684992677)) (lf 119310502125765) (lf 1062977070778040516)) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 846777897163456660) (lf 16040714443) (lf 131407411765419)) (node (node (lf 14832378013) (lf 1106016) (lf 14832378013) (lf 14832378013)) (lf 105015911276699) (lf 122609976631495) (lf 811091)) (node (node (lf 56628003282983) (lf 11275075624) (lf 56628003282983) (lf 56628003282983)) (lf 6644392003) (lf 1826911) (lf 3482023))) (node (node (node (lf 1433759) (lf 3539287) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 16643981408) (lf 16040583343) (lf 16040583343)) (lf 1663051) (lf 131407143297191)) (node (node (lf 100615985488019) (lf 11274616837) (lf 100615985488019) (lf 100615985488019)) (lf 105015642742935) (lf 5704933443) (lf 15906726093)) (node (node (lf 12819095703) (lf 12080021521) (lf 12819095703) (lf 12819095703)) (lf 8389107765) (lf 136903762026649) (lf 8523849851)) (node (node (lf 8486285992611741450374) (lf 128654940913716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 46734412161093) (lf 140202699612367) (lf 3490067)))) (node (node (node (node (lf 1089541) (lf 3522861) (lf 1089541) (lf 1089541)) (node (lf 6789194545579406164104) (lf 12483035194) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687899719) (lf 7181492323)) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 6241755211) (lf 128108608659625)) (node (node (lf 7969822186296669536392) (lf 15435874309) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825541145) (lf 1531274456545771588) (lf 16040943847)) (node (node (lf 12013887651) (lf 16643981329) (lf 12013887651) (lf 12013887651)) (lf 8523341879) (lf 999920078253867162) (lf 8523735135))) (node (node (node (lf 1368199) (lf 3440955) (lf 1368199) (lf 1368199)) (node (lf 1053937981860438178) (lf 139651399532616) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1646665) (lf 59930430971973)) (node (node (lf 46732801187861) (lf 3506547) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447603) (lf 5436465223) (lf 136904835670185)) (node (node (lf 120409073868947) (lf 12214919222) (lf 120409073868947) (lf 120409073868947)) (lf 1116994424628641944) (lf 1761367) (lf 16040960209)) (node (node (lf 125905692565667) (lf 126454038577176) (lf 125905692565667) (lf 125905692565667)) (lf 1144019321196232862) (lf 121510733455565) (lf 1024097))) (node (node (node (lf 1679493) (lf 3342673) (lf 1679493) (lf 1679493)) (node (lf 3154468903) (lf 138552827412566) (lf 3154468903) (lf 3154468903)) (lf 119311039013061) (lf 1062977070777794724)) (node (node (lf 47830433718291) (lf 3383707) (lf 47830433718291) (lf 47830433718291)) (lf 11437260579666835947542) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 8117414157133615939732) (lf 15436144742) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 999917878962176150) (lf 1859795)) (node (node (lf 88859811084653856798556166) (lf 136350717116456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15235326147) (lf 53332690001999) (lf 3178761))) (node (node (node (lf 1187857) (lf 3490139) (lf 1187857) (lf 1187857)) (node (lf 3288703017) (lf 128658162139236) (lf 3288703017) (lf 3288703017)) (lf 12175256455500821782594) (lf 1071984270166769830)) (node (node (lf 6715326495144419672198) (lf 12214255621) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855785096552431766) (lf 5839151123) (lf 139104127639725)) (node (node (lf 2214846489) (lf 12483436602) (lf 2214846489) (lf 2214846489)) (lf 139100906021037) (lf 1117012018962432152) (lf 8523833451)) (node (node (lf 26940786663461) (lf 102266795671606) (lf 26940786663461) (lf 26940786663461)) (lf 117111478853827) (lf 1144036915530088654) (lf 3408153))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678582308) (lf 12214599734) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125908377247941) (lf 6510338141)) (node (node (lf 1187977) (lf 3490145) (lf 1187977) (lf 1187977)) (node (lf 797232803100295312) (lf 136354877866086) (lf 797232803100295312) (lf 797232803100295312)) (lf 129206375243971) (lf 57731273498665)) (node (node (lf 1253401) (lf 13422862408) (lf 1253401) (lf 1253401)) (lf 31339772813337) (lf 14295916739) (lf 16980484269)) (node (node (lf 6644080675) (lf 14362001425) (lf 6644080675) (lf 6644080675)) (lf 1135011022429913260) (lf 52232909840411) (lf 8255135803))) (node (node (node (lf 1122437) (lf 3473717) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 138550948364346) (lf 1400875) (lf 1400875)) (lf 118211393167559) (lf 15504023779)) (node (node (lf 14161207443) (lf 3391851) (lf 14161207443) (lf 14161207443)) (lf 12282388643) (lf 14832738507) (lf 136904835915945)) (node (node (lf 50031738740763) (lf 16912449541) (lf 50031738740763) (lf 50031738740763)) (lf 101717107974297) (lf 119311307530437) (lf 16040911055)) (node (node (lf 55528088969251) (lf 17046839422) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672799) (lf 53332555817045) (lf 17114579134))) (node (node (node (lf 110512261243017) (lf 3522881) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686315) (lf 126458065109076) (lf 11879686315) (lf 11879686315)) (lf 57729796874249) (lf 13134550210374361710628)) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447589) (lf 7449862223) (lf 109412288176133265261609002)) (node (node (lf 6241361941) (lf 14227767303) (lf 6241361941) (lf 6241361941)) (lf 94905178115550791936065562) (lf 1540282755446358038) (lf 1071986469257216176)) (node (node (lf 6641602578041397330052) (lf 98967321215016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 516145) (lf 139103053717709) (lf 3219847))) (node (node (node (lf 9961593105864873607174) (lf 3490133) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879702695) (lf 128657491050586) (lf 11879702695) (lf 11879702695)) (lf 128107668971721) (lf 13208337187768711561254)) (node (node (lf 47832447049751) (lf 1089543) (lf 47832447049751) (lf 47832447049751)) (lf 101717107957911) (lf 12396644407632502292496) (lf 59930565189709)) (node (node (lf 86441664369572614550798358) (lf 16912539772) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124077) (lf 136903762043093) (lf 206716307046456)) (node (node (lf 127005338443943) (lf 109963242962996) (lf 127005338443943) (lf 127005338443943)) (lf 15235375299) (lf 52232909938719) (lf 3244301)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 136351656640566) (lf 97318121824421) (lf 97318121824421)) (lf 8412670172895966150788) (lf 53332555735073)) (node (node (lf 1204243) (lf 3391845) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 138554169589866) (lf 3557187619) (lf 3557187619)) (lf 129207314800843) (lf 66527500738633)) (node (node (lf 10330428900450345582600) (lf 14362386518) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 31339772715033) (lf 14430134419) (lf 1957999)) (node (node (lf 11208532131) (lf 786449) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 122610379350227) (lf 139104127525053))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (node (lf 129204361732267) (lf 119860189937736) (lf 129204361732267) (lf 129204361732267)) (lf 127007486173379) (lf 15772475619)) (node (node (lf 1220629) (lf 3162479) (lf 1220629) (lf 1220629)) (lf 6863008549520194945170) (lf 15906513101) (lf 15638241449)) (node (node (lf 87421711769747) (lf 1187847) (lf 87421711769747) (lf 87421711769747)) (lf 101716973658265) (lf 119311307415701) (lf 140203773485287)) (node (node (lf 55528357437477) (lf 102264782405656) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866543) (lf 68725718605909) (lf 8523849849))) (node (node (node (lf 237573) (lf 3408201) (lf 237573) (lf 237573)) (node (lf 11879686309) (lf 139652204838996) (lf 11879686309) (lf 11879686309)) (lf 12101532530700077023240) (lf 130307497681093)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846777897163571348) (lf 16040730831) (lf 130307900334251)) (node (node (lf 14832345243) (lf 14630469639) (lf 14832345243) (lf 14832345243)) (lf 103916399648923) (lf 119311441748119) (lf 1007715)) (node (node (lf 1368103) (lf 116559507521576) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 1135028616763703452) (lf 3350935))) (node (node (node (lf 1302663) (lf 3424599) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 15301640288) (lf 16040452267) (lf 16040452267)) (lf 8560226109437932765320) (lf 131407277777063)) (node (node (lf 100615985504407) (lf 1187973) (lf 100615985504407) (lf 100615985504407)) (lf 105015642841255) (lf 1728595) (lf 13429788191944845393964)) (node (node (lf 10671579287) (lf 10201735192) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 136903762043033) (lf 16711876792)) (node (node (lf 127005875298467) (lf 12080382004) (lf 127005875298467) (lf 127005875298467)) (lf 55530236715075) (lf 122610245099727) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3408169) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 116560715481146) (lf 128104984289447) (lf 128104984289447)) (lf 56629748359235) (lf 7181475939)) (node (node (lf 1812127763) (lf 3539301) (lf 1812127763) (lf 1812127763)) (node (lf 3691405331) (lf 139654889193596) (lf 3691405331) (lf 3691405331)) (lf 1053962173398221003) (lf 15638257893)) (node (node (lf 119309428007061) (lf 1089632) (lf 119309428007061) (lf 119309428007061)) (lf 8120639541) (lf 1744981) (lf 69826438291535)) (node (node (lf 11476983971) (lf 15435874321) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 122610245066907) (lf 139104060407996))) (node (node (node (lf 581639) (lf 3522871) (lf 581639) (lf 581639)) (node (lf 129205167055019) (lf 128656283091016) (lf 129205167055019) (lf 129205167055019)) (lf 8486430125394151096454) (lf 15772442787)) (node (node (lf 29139004497941) (lf 3391859) (lf 29139004497941) (lf 29139004497941)) (lf 11363446580124630417428) (lf 8707854109071898132676) (lf 16712016073)) (node (node (lf 102815008776339) (lf 11275395112) (lf 102815008776339) (lf 102815008776339)) (lf 833265998702641304) (lf 972894631594852500) (lf 140203773452463)) (node (node (lf 99517145063587) (lf 119856968712216) (lf 99517145063587) (lf 99517145063587)) (lf 860289795624386718) (lf 53332555767885) (lf 1040481))) (node (node (node (lf 1679505) (lf 3342667) (lf 1679505) (lf 1679505)) (node (lf 15906218149) (lf 126458199326806) (lf 15906218149) (lf 15906218149)) (lf 128106595147973) (lf 1062977070778040484)) (node (node (lf 7822230220957885309060) (lf 3441021) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1499191) (lf 14966972615) (lf 129207851638955)) (node (node (lf 12684861589) (lf 15301640199) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 122609976631447) (lf 811059)) (node (node (lf 56628540153895) (lf 125355600674856) (lf 56628540153895) (lf 56628540153895)) (lf 13356277955) (lf 53332690034775) (lf 3514795))) (node (node (node (lf 1695903) (lf 3359067) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 16912449632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979623499) (lf 1071984270166999238)) (node (node (lf 118208171532435) (lf 11275378728) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552530086) (lf 5704933395) (lf 15906726061)) (node (node (lf 14966579351) (lf 12080783412) (lf 14966579351) (lf 14966579351)) (lf 103916399665325) (lf 136903761928345) (lf 8389615723)) (node (node (lf 8486322024707362447494) (lf 136351522422836) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55530505183301) (lf 140202699612319) (lf 3211543)))) (node (node (node (node (lf 73733) (lf 3211569) (lf 73733) (lf 73733)) (node (lf 8560118009301034123428) (lf 125356808634426) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687883331) (lf 6913024067)) (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 5436448837) (lf 16712016103)) (node (node (lf 7969822190145161576584) (lf 15436128358) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8120639529) (lf 1531274456545771540) (lf 17114718443)) (node (node (lf 15235113123) (lf 16644186232) (lf 15235113123) (lf 15235113123)) (lf 34638576148527) (lf 999920078253801626) (lf 14093884496544365527102))) (node (node (node (lf 1630343) (lf 3522875) (lf 1630343) (lf 1630343)) (node (lf 1053944579064430763) (lf 117661971955796) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 44535120453701) (lf 57731139018789)) (node (node (lf 99516071190675) (lf 3539315) (lf 99516071190675) (lf 99516071190675)) (lf 101716973740197) (lf 5302214727) (lf 9150634525732254580904)) (node (node (lf 837756402579759250) (lf 12482723847) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116994424494424216) (lf 52232641470535) (lf 16040960177)) (node (node (lf 125906229436579) (lf 128653061865496) (lf 125906229436579) (lf 125906229436579)) (lf 1144019320927797406) (lf 139103053766869) (lf 991329))) (node (node (node (lf 1417373) (lf 3375445) (lf 1417373) (lf 1417373)) (node (lf 4228243495) (lf 139652339056726) (lf 4228243495) (lf 4228243495)) (lf 128107132035269) (lf 1892455)) (node (node (lf 30238650343447) (lf 3408255) (lf 30238650343447) (lf 30238650343447)) (lf 11437233557518980268054) (lf 1712209) (lf 1062978719843958954)) (node (node (lf 1302559) (lf 15704580202) (lf 1302559) (lf 1302559)) (lf 846779546229620890) (lf 972895731106496662) (lf 1859763)) (node (node (lf 88859811120685952352403462) (lf 138549740404776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 13624729795) (lf 69825498701911) (lf 3211529))) (node (node (node (lf 139273) (lf 3318163) (lf 139273) (lf 139273)) (node (lf 11215841098488869093392) (lf 136354743648356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 12175328513094859710530) (lf 1071983720075411622)) (node (node (lf 7895918115861830975622) (lf 12214902838) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855784546461073558) (lf 6107586627) (lf 16980484325)) (node (node (lf 2214830105) (lf 13422362641) (lf 2214830105) (lf 2214830105)) (lf 139100906021021) (lf 1117012018828214424) (lf 8523833435)) (node (node (lf 22542605918217) (lf 109963377180726) (lf 22542605918217) (lf 22542605918217)) (lf 125907571876035) (lf 1004422578034032798) (lf 3473689))))) (node (node (node (node (node (lf 1204357) (lf 3244315) (lf 1204357) (lf 1204357)) (node (lf 89464347826474012186542088) (lf 125356540198966) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 7822338331541218279556) (lf 6510338129)) (node (node (lf 1319057) (lf 3514795) (lf 1319057) (lf 1319057)) (node (lf 1466419) (lf 138553901154406) (lf 1466419) (lf 1466419)) (lf 129207314784459) (lf 66527500755017)) (node (node (lf 10330428900450345598996) (lf 14227767301) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3825655849) (lf 14295916691) (lf 139104127590605)) (node (node (lf 2886000675) (lf 14362484822) (lf 2886000675) (lf 2886000675)) (lf 1135011022429913244) (lf 104576584825608357357961290) (lf 2072701))) (node (node (node (lf 1220741) (lf 3506485) (lf 1220741) (lf 1220741)) (node (lf 58827831877675) (lf 139650460008506) (lf 58827831877675) (lf 58827831877675)) (lf 127007486189767) (lf 15772459235)) (node (node (lf 12013756563) (lf 3441003) (lf 12013756563) (lf 12013756563)) (lf 12282388627) (lf 15906480331) (lf 128108608430249)) (node (node (lf 50031738707987) (lf 16912523388) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297269) (lf 119311307530389) (lf 16040911023)) (node (node (lf 29140078338083) (lf 92369177608216) (lf 29140078338083) (lf 29140078338083)) (lf 105015911309487) (lf 68725987057755) (lf 140203706269886))) (node (node (node (lf 6198790635083801870468) (lf 3547567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11611234469) (lf 128657088397396) (lf 11611234469) (lf 11611234469)) (lf 12101532530700077023300) (lf 13134568224772871192612)) (node (node (lf 99516339658901) (lf 3473785) (lf 99516339658901) (lf 99516339658901)) (lf 103916265447573) (lf 14027448523) (lf 109412288167125515646877738)) (node (node (lf 10805813403) (lf 14228185172) (lf 10805813403) (lf 10805813403)) (lf 105016045559987) (lf 1540278906820018198) (lf 130857723101360)) (node (node (lf 8412490009117514285188) (lf 100066832859176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 516129) (lf 139103053717661) (lf 3227907))) (node (node (node (lf 1302673) (lf 3539285) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 136354072559706) (lf 12819243183) (lf 12819243183)) (lf 119311039013001) (lf 13208364209916567142438)) (node (node (lf 84023517438318590189256710) (lf 1106053) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015777091751) (lf 14027448521) (lf 59930565189677)) (node (node (lf 10805829783) (lf 17046683655) (lf 10805829783) (lf 10805829783)) (lf 8389107771) (lf 119311441764505) (lf 136904835801273)) (node (node (lf 127005875314855) (lf 116560312827956) (lf 127005875314855) (lf 127005875314855)) (lf 8338874188302428700867) (lf 69825364451407) (lf 3260685)))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (node (lf 101716168335525) (lf 138550679928886) (lf 101716168335525) (lf 101716168335525)) (lf 8412670172896167501956) (lf 12986944728738600452128)) (node (node (lf 1543675923) (lf 3424613) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 139653681234026) (lf 3557187603) (lf 3557187603)) (lf 129207314768067) (lf 66527500738601)) (node (node (lf 101715094462613) (lf 14630469637) (lf 101715094462613) (lf 101715094462613)) (lf 66524279136297) (lf 14698569923) (lf 69826438324327)) (node (node (lf 11476967587) (lf 1187936) (lf 11476967587) (lf 11476967587)) (lf 4228341815) (lf 122610379350219) (lf 16980476124))) (node (node (node (lf 73735) (lf 3424567) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 13422559304) (lf 102815948431523) (lf 102815948431523)) (lf 127008023044291) (lf 15504007363)) (node (node (lf 29138736029715) (lf 3285391) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 14832738501) (lf 136904835899593)) (node (node (lf 102815008792731) (lf 1187975) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280873) (lf 121510330671253) (lf 140203773485263)) (node (node (lf 55528894308389) (lf 109961363914776) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866527) (lf 51133398294557) (lf 8523849825))) (node (node (node (lf 9887797121271134814212) (lf 3457353) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12685025453) (lf 119861129461846) (lf 12685025453) (lf 12685025453)) (lf 12101532530700077006856) (lf 130307766132933)) (node (node (lf 7822122132367603810436) (lf 3375485) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 828761849185206420) (lf 13893198023) (lf 130307900137643)) (node (node (lf 10805813397) (lf 14630838362) (lf 10805813397) (lf 10805813397)) (lf 103916399583387) (lf 122610110881991) (lf 1007699)) (node (node (lf 56627600613411) (lf 117659019165736) (lf 56627600613411) (lf 56627600613411)) (lf 5033730115) (lf 1135028616763637916) (lf 3416479))) (node (node (node (lf 1433735) (lf 3473751) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 15435874400) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443769480) (lf 128108608413863)) (node (node (lf 118208171548823) (lf 10200743941) (lf 118208171548823) (lf 118208171548823)) (lf 105015642841239) (lf 5839167571) (lf 15906726117)) (node (node (lf 12819095707) (lf 11274616849) (lf 12819095707) (lf 12819095707)) (lf 4094074925) (lf 136903762026697) (lf 136904768684216)) (node (node (lf 127005875364007) (lf 125356405981236) (lf 127005875364007) (lf 127005875364007)) (lf 46734412128323) (lf 140202699612375) (lf 3244303)))) (node (node (node (node (lf 1597603) (lf 3457321) (lf 1597603) (lf 1597603)) (node (lf 101716705222821) (lf 117660227125306) (lf 101716705222821) (lf 101716705222821)) (lf 47834058006599) (lf 6778806339)) (node (node (lf 5570224147) (lf 3359079) (lf 5570224147) (lf 5570224147)) (lf 3959840803) (lf 1679437) (lf 136904835916005)) (node (node (lf 6789122479188201341064) (lf 15301640197) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638497305) (lf 46734814781461) (lf 69826438291503)) (node (node (lf 12013854883) (lf 15436226662) (lf 12013854883) (lf 12013854883)) (lf 4228309039) (lf 122610245001371) (lf 139104060407996))) (node (node (node (lf 1122439) (lf 3359035) (lf 1122439) (lf 1122439)) (node (lf 129205167022243) (lf 136352864600136) (lf 129205167022243) (lf 129205167022243)) (lf 8486466154191170060422) (lf 8634112179769926238370)) (node (node (lf 46731190542357) (lf 3424627) (lf 46731190542357) (lf 46731190542357)) (lf 11363464594523139899412) (lf 1695823) (lf 16712016041)) (node (node (lf 120407194820755) (lf 12080021511) (lf 120407194820755) (lf 120407194820755)) (lf 1116994424628740264) (lf 990909030104334484) (lf 9372022478413690945710)) (node (node (lf 125905424130211) (lf 10201333784) (lf 125905424130211) (lf 125905424130211)) (lf 1144019321196298414) (lf 68725987057749) (lf 8389599329))) (node (node (node (lf 1286277) (lf 3178833) (lf 1286277) (lf 1286277)) (node (lf 15906349229) (lf 128657222615126) (lf 15906349229) (lf 15906349229)) (lf 119311039013063) (lf 1044961022799544484)) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (lf 30239992635415) (lf 16040714439) (lf 1071986469458690250)) (node (node (lf 14832345237) (lf 15301927012) (lf 14832345237) (lf 14832345237)) (lf 855787295844221098) (lf 122609976533143) (lf 679987)) (node (node (lf 56628540137507) (lf 126455112319016) (lf 56628540137507) (lf 56628540137507)) (lf 13624713411) (lf 53332690034767) (lf 3547567))) (node (node (node (lf 1695919) (lf 3391835) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 17046683744) (lf 1450033) (lf 1450033)) (lf 58829979639883) (lf 1071984270166999206)) (node (node (lf 118209782145171) (lf 12080021509) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552530070) (lf 6107619411) (lf 139104127639781)) (node (node (lf 14966841503) (lf 12215001142) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 1117012018962530504) (lf 8389615707)) (node (node (lf 8486322024707295297670) (lf 138550545711156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55531042054213) (lf 140202699579599) (lf 3293463)))) (node (node (node (node (lf 172037) (lf 3375413) (lf 172037) (lf 172037)) (node (lf 8560081976655523119240) (lf 126456320278586) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687948871) (lf 6913024035)) (node (node (lf 14161191059) (lf 3506535) (lf 14161191059) (lf 14161191059)) (lf 12148170915) (lf 6241787981) (lf 15638257865)) (node (node (lf 7969822190145161560200) (lf 15704563818) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639513) (lf 1531270608053633044) (lf 16040943823)) (node (node (lf 8338730055520019054755) (lf 16912449553) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 34638576148511) (lf 990912328639266970) (lf 140203773386943))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 119860995244116) (lf 1417261) (lf 1417261)) (lf 40136939708425) (lf 59930162274341)) (node (node (lf 117108257235091) (lf 3252619) (lf 117108257235091) (lf 117108257235091)) (lf 103915996995749) (lf 6375989323) (lf 1925227)) (node (node (lf 981871590655615122) (lf 12483354682) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 47834326425623) (lf 15906709713)) (node (node (lf 99517413531813) (lf 136349643374616) (lf 99517413531813) (lf 99517413531813)) (lf 4228358193) (lf 121510733455517) (lf 3162371))) (node (node (node (lf 1679517) (lf 3391829) (lf 1679517) (lf 1679517)) (node (lf 7449468967) (lf 14630518874) (lf 7449468967) (lf 7449468967)) (lf 128107668906181) (lf 13208364209916567371846)) (node (node (lf 47830836387863) (lf 3441023) (lf 47830836387863) (lf 47830836387863)) (lf 11437260579666835849238) (lf 53331750412361) (lf 1071985919098699946)) (node (node (lf 2080595991) (lf 16643981319) (lf 2080595991) (lf 2080595991)) (lf 855786745484361882) (lf 999917878962077846) (lf 1728691)) (node (node (lf 96218610196643) (lf 139649252048936) (lf 96218610196643) (lf 96218610196643)) (lf 14161600707) (lf 53332690001951) (lf 3227913))) (node (node (node (lf 270353) (lf 3375457) (lf 270353) (lf 270353)) (node (lf 11879702701) (lf 138553766936676) (lf 11879702701) (lf 11879702701)) (lf 120410416455883) (lf 1908841)) (node (node (lf 7896026202252887867526) (lf 12482723845) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1515577) (lf 6107586579) (lf 15906676941)) (node (node (lf 6509830169) (lf 13422960712) (lf 6509830169) (lf 6509830169)) (lf 139100905971885) (lf 1794139) (lf 8523833403)) (node (node (lf 57727112241189) (lf 116560447045686) (lf 57727112241189) (lf 57727112241189)) (lf 125908377182403) (lf 1144036915530088606) (lf 3490073))))) (node (node (node (node (node (lf 1335429) (lf 3277083) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582280) (lf 126456051843126) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8412634141899923931268) (lf 53332689952801)) (node (node (lf 1450129) (lf 3342691) (lf 1450129) (lf 1450129)) (node (lf 3691421747) (lf 139653412798566) (lf 3691421747) (lf 3691421747)) (lf 120410416439491) (lf 66527500754985)) (node (node (lf 10330428896601853558792) (lf 14228168788) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3825655833) (lf 14698602707) (lf 139104127590573)) (node (node (lf 3422871587) (lf 14630469649) (lf 3422871587) (lf 3422871587)) (lf 1135011022429847708) (lf 104575551798932480008470554) (lf 8389501021))) (node (node (node (lf 1351813) (lf 3522869) (lf 1351813) (lf 1351813)) (node (lf 58827831894059) (lf 116561655005256) (lf 58827831894059) (lf 58827831894059)) (lf 127008023060679) (lf 15369789635)) (node (node (lf 14161240211) (lf 3457387) (lf 14161240211) (lf 14161240211)) (lf 12550824099) (lf 14027432133) (lf 16712016101)) (node (node (lf 10404224882845128286226) (lf 17046683653) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297257) (lf 121510599237829) (lf 17114718415)) (node (node (lf 55528894275619) (lf 98966247473176) (lf 55528894275619) (lf 55528894275619)) (lf 105015911309471) (lf 53332555816989) (lf 140203706269886))) (node (node (node (lf 7379382255801213173892) (lf 3342663) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12684992683) (lf 136353669906516) (lf 12684992683) (lf 12684992683)) (lf 12101424440460528091144) (lf 13134568226422339960868)) (node (node (lf 117110136316053) (lf 3506553) (lf 117110136316053) (lf 117110136316053)) (lf 103915996881045) (lf 14027448519) (lf 131407546245291)) (node (node (lf 10537361557) (lf 14362001415) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 1540282755446259734) (lf 130857454665904)) (node (node (lf 8412526040113556504708) (lf 102265856147496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 401441) (lf 1135028616763703500) (lf 3260675))) (node (node (node (lf 1433745) (lf 3359063) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 138553095848026) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443769540) (lf 128108608643271)) (node (node (lf 84023517546408279781031942) (lf 1187845) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015777091735) (lf 14027432137) (lf 68726792429645)) (node (node (lf 12819112095) (lf 17046757502) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 136903762043081) (lf 16712007896)) (node (node (lf 100617059360931) (lf 117659824472116) (lf 100617059360931) (lf 100617059360931)) (lf 1613893) (lf 69825364451359) (lf 3326221)))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 139650191573046) (lf 92919941079177) (lf 92919941079177)) (lf 1630279) (lf 1859683)) (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 138555109113976) (lf 3959873587) (lf 3959873587)) (lf 981897982156300482) (lf 57731139051561)) (node (node (lf 119307280507029) (lf 14630821978) (lf 119307280507029) (lf 119307280507029)) (lf 3825639465) (lf 14698569875) (lf 61030076833871)) (node (node (lf 12013838499) (lf 15301640209) (lf 12013838499) (lf 12013838499)) (lf 4228341807) (lf 122610379350171) (lf 16980476092))) (node (node (node (lf 188423) (lf 3473719) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 125357748158536) (lf 129205167038635) (lf 129205167038635)) (lf 127008023109831) (lf 15504007331)) (node (node (lf 46730922074131) (lf 3482023) (lf 46730922074131) (lf 46730922074131)) (lf 11363464596172608782372) (lf 15906480325) (lf 136904835899561)) (node (node (lf 102814874558611) (lf 10200743943) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280857) (lf 990910679573217476) (lf 140203773485231)) (node (node (lf 55528894341157) (lf 116558433779736) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833775) (lf 68725718605901) (lf 1040509))) (node (node (node (lf 1286289) (lf 3490121) (lf 1286289) (lf 1286289)) (node (lf 15906250925) (lf 14362083414) (lf 15906250925) (lf 15906250925)) (lf 114912455614661) (lf 128108474179749)) (node (node (lf 7822230218758660702340) (lf 3391869) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 846776247694688404) (lf 14966972619) (lf 131407411962059)) (node (node (lf 12684894365) (lf 786439) (lf 12684894365) (lf 12684894365)) (lf 105015911276715) (lf 122610110881943) (lf 1007667)) (node (node (lf 30239724216359) (lf 119858042454056) (lf 30239724216359) (lf 30239724216359)) (lf 5033746499) (lf 1135028616360984732) (lf 3449251))) (node (node (node (lf 1695879) (lf 3490135) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 15704342624) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443753096) (lf 131407143526599)) (node (node (lf 118209782161559) (lf 10201636888) (lf 118209782161559) (lf 118209782161559)) (lf 100617327796375) (lf 6107603027) (lf 16980484331)) (node (node (lf 14966579355) (lf 11275477032) (lf 14966579355) (lf 14966579355)) (lf 4094074909) (lf 119311307448473) (lf 136904768684216)) (node (node (lf 6715398561535624495238) (lf 126455917625396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55531042021443) (lf 122610245099679) (lf 3326223)))) (node (node (node (node (lf 873787397950718084) (lf 3522857) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222793) (lf 119859250413626) (lf 101716705222793) (lf 101716705222793)) (lf 56630151028807) (lf 6778806307)) (node (node (lf 82814444134824463330082835) (lf 3408231) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840787) (lf 5436448843) (lf 128108608659657)) (node (node (lf 7969714099905612644488) (lf 15301910628) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119897) (lf 51132995510293) (lf 13503584176538449985582)) (node (node (lf 15235080355) (lf 15704662122) (lf 15235080355) (lf 15235080355)) (lf 4228309023) (lf 999920078253867210) (lf 2089087))) (node (node (node (lf 1237127) (lf 3391803) (lf 1237127) (lf 1237127)) (node (lf 837765199746654370) (lf 138551887888456) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486466157489704943750) (lf 1876069)) (node (node (lf 46732801155093) (lf 3473779) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608667668) (lf 5436465227) (lf 15638012073)) (node (node (lf 120409073901723) (lf 12080701492) (lf 120409073901723) (lf 120409073901723)) (lf 1116994424628740248) (lf 990910679573102740) (lf 16040960233)) (node (node (lf 99517413499043) (lf 125354526933016) (lf 99517413499043) (lf 99517413499043)) (lf 1144019321196298398) (lf 53332555767837) (lf 1024121))) (node (node (node (lf 1417349) (lf 3244369) (lf 1417349) (lf 1417349)) (node (lf 1433647) (lf 136353804124246) (lf 1433647) (lf 1433647)) (lf 128107668906183) (lf 1062975421309026468)) (node (node (lf 30238247673875) (lf 3359103) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579666835947558) (lf 16040845519) (lf 1071986469458690218)) (node (node (lf 14832607389) (lf 15435874311) (lf 14832607389) (lf 14832607389)) (lf 855787295844221082) (lf 999917878962176198) (lf 1666398938913718322)) (node (node (lf 56628540203047) (lf 128654135607336) (lf 56628540203047) (lf 56628540203047)) (lf 14161584323) (lf 69825498701915) (lf 3383707))) (node (node (node (lf 927837191354318982) (lf 3440987) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719401) (lf 126459138850916) (lf 3288719401) (lf 3288719401)) (lf 58829979607107) (lf 1044962122311188646)) (node (node (lf 118209782210711) (lf 12080685108) (lf 118209782210711) (lf 118209782210711)) (lf 828762948696850582) (lf 5839151171) (lf 139104127639757)) (node (node (lf 8191210140627843104918) (lf 12482723857) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021045) (lf 977398781112287384) (lf 8389615675)) (node (node (lf 1384489) (lf 139650057355316) (lf 1384489) (lf 1384489)) (lf 55531042086981) (lf 140202699579551) (lf 3375385)))) (node (node (node (node (lf 303109) (lf 3391797) (lf 303109) (lf 303109)) (node (lf 8560118005452542083208) (lf 128655343566906) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 98531217785703672605851654) (lf 7181459523)) (node (node (lf 10403111059) (lf 3539303) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 14027432139) (lf 15638257833)) (node (node (lf 1269787) (lf 16643981317) (lf 1269787) (lf 1269787)) (lf 66524279021593) (lf 1531274456545656852) (lf 16040943791)) (node (node (lf 1351717) (lf 16912621692) (lf 1351717) (lf 1351717)) (lf 69823216705591) (lf 999919527894007962) (lf 17114710238))) (node (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3020251173) (lf 14227865684) (lf 3020251173) (lf 3020251173)) (lf 44535120437257) (lf 13134568226422340206660)) (node (node (lf 99516339626131) (lf 3375481) (lf 99516339626131) (lf 99516339626131)) (lf 103915996995733) (lf 7449731147) (lf 67627415085163)) (node (node (lf 1286173) (lf 13422362631) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665770) (lf 52232641372183) (lf 130857723298000)) (node (node (lf 125906229469349) (lf 138548666662936) (lf 125906229469349) (lf 125906229469349)) (lf 516157) (lf 139103053766861) (lf 3187075))) (node (node (node (lf 1679533) (lf 3424597) (lf 1679533) (lf 1679533)) (node (lf 7449600047) (lf 125358956118106) (lf 7449600047) (lf 7449600047)) (lf 119310502109321) (lf 13208364209916567371814)) (node (node (lf 47832447000599) (lf 57349) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091763) (lf 53331750395977) (lf 1941613)) (node (node (lf 4228112411) (lf 16644104312) (lf 4228112411) (lf 4228112411)) (lf 1548349) (lf 999917328870719638) (lf 15168323762)) (node (node (lf 100616656707747) (lf 100067638165556) (lf 100616656707747) (lf 100616656707747)) (lf 15235342531) (lf 52232909938767) (lf 3178765))) (node (node (node (lf 401425) (lf 3408225) (lf 401425) (lf 401425)) (node (lf 11879702697) (lf 139653278580836) (lf 11879702697) (lf 11879702697)) (lf 129206509478091) (lf 66527500755045)) (node (node (lf 7896026205551489900678) (lf 12483338298) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3825655861) (lf 14430150867) (lf 15906676909)) (node (node (lf 88521290514576) (lf 14227767313) (lf 88521290514576) (lf 88521290514576)) (lf 139100905971869) (lf 52233044189267) (lf 8255266907)) (node (node (lf 26940786647049) (lf 117659958689846) (lf 26940786647049) (lf 26940786647049)) (lf 125907840344261) (lf 1144036915530023070) (lf 3522841))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da5afc6fb0e912d7614c832105ed2d6e3e9886296b314745abc88f115e21825aac2b316a7218c5a8c88510492d3e4258b4d91a221725a5caeb10452d260be891091af236446b4af195e21d8a5a3c5ed0abd2d16308864296870a94151801696831a9c3b448358fae20d259fc6fb0f1d2cf61448b3b803e00741594b39880211ba59bc2b311e92cd634a876696671124427c7d3109d2cc62b68766965f159c3b344c3883a1504261865c965b15043cd886b11862372595c6190ead177e27a85df083a1502594c4ef0a392c9e27f85610ab52c9642687d1118a1d8a591c69d16431c843a34b1f85320c9417b4b1d8d361d9a58dc28906d60aba58cc81d162f236444a4b15895a0182589c3f50c852c463088640961f1dfc277875695ff128c57f4b0d89fe158c2ac4b0b8caa194c25786ff00c12c2632a8653095e101257cc4d515f12c160f086a30ced2bf630986e10d81228646c88a095f309c403b47a58c5e005a096c12d14de1dcc5398af90f222c1457e8af9025a29bc3bc8a750ee629cc3bf8a5d131a2544489837b06f201843d2859b08fa2bec3d447a5825a29bc5828afd0ef229d41a487a4960f08c41ae4b05825a29bc3bc8a75131a1dfc52e8afd12a22b6c581c3ab0f412c0646c881095fb04b4537877914ea2bf44a8898d0efe29743948ada95fb2be40968a6f0ef229d43b98a730efe29744c6895115fa2bec268859b06921e4257fc4a50f192bf60968a6f0ef21e8c53a4afb875a0eac03b4af9825a29bc3b98a730efe29742df898d122617040308af786f21c0c3c74af58c521d7a579c7270f3d2bc64458aef91a22302576c0e301c211fa570c9b5016e27aa56fc2d70cbe2a9e41786cd915e226a23fc1d503ae08ce553800282670eb42fb87a8825b04cc539812d08fe1b34117898d122608cc1bd806109461e32119c12d08fe1b3456f813388fe04b41198235045e26344a889130ee21dd453a8a5d091a122c2428133002e01dc0308ae102720aa41d6815706ad2b8623f812d046608d44c6895112261dc43ba8a7514ba123456d8017090704e42cc447f825a08d44a8891308fe1d640998a5d0eea29cc2418ae095d71f444474ae981be0b62573c3f50a312b960e982d695c7150c28d8add9586219a241c91312a204b411a847f02662b7223fc12d046608bc4c68951122611fc2418a750ee21dec5398a5d026e04e4098807715761bdc03086d50b7e135c2cb448388fe04b41a98ad488ff11fc2cf8a5d0eea29cc377848308fe167c52e877515bf1e3c5394add94ba1dec38d8a7488ff120c0968233046a08bc23f8a5d0eea29cc56e8adf15c31bbc36a4adf8d8e1e3a56ec6cb0f1d11fe4c689511226167456d8a750ee229cc23f85c100c12b6e2f985f100ed120e2418a75025a0d1c56a4ad98f9a207c1584ad78c561d7a56ac71b0f412b4e3e6885d0a352b3e28c8ac38fae216a55bc003035e2ada241c12d069a08d4117898d12a2244c3b8877b14e629741bd806108ff16fc2ce81338a1e143400b412d931a244c09681330eb21d6c1ad847f090629d43b8877b14e629741bd83790b3a2b062df8060890711fc09681330eb60d6c1ae8759131a254448983ad07562b0c03b86d915a229cc3ba8a5d0be2167a23fc12d02661d6c1ad835d131a25444898ac114ea0eb41d5807708fe122c5674133825a26344a88913026629d456a8ac30dba120c1ad8359054e0aa45698016890725444c6813314ea2b5456186dd0dae04b44898ad1090629cc3ba8a5d091601dc1d58ac706b92b560998a75025a26344a88913075a0d641ae875d054e0aa400b84830db62b44539877514ba17cc2cf4ad186f61bda241c98d122612342418acf94ba1dd4539837b06f20182099c12d131a254448987710ef629cc52e8133091a2b041ad8ac7854e0aa400b4ac18ee229cc1bd8ac682671b6c37b837b0b820d6c3ae859c825b26344a88913025a0524560813702722aec5648ac314ea1dc45638a730dee04ca564c6d70dba09542528060958304b40a4898d122629745648775158104b64c68913025a04e40978a5d0eea29cc55ec6f70f1d04b64c6895112262aec096813702622af400b82a706aa2b3c36b86dd0dee122c53980770ee22b42562c6ef0dad04b6096813d029629743ba8a730dde1e4a096ca5d0eea29cc3bd8a751226254455d898d025a1bdc5664abd931a2544489813702622af424686f70dba29cc3b88ac495a726344a8848d0912297403b877b15a30eac53a4acf82da26344a8891304e201dc39684d114ea04cc3b8877b14e6297409886f6959329743ba8a7302662634489814906f201842518ac8959b1c6c36b4acb833e0672564ca5d0eea1e345394ac7931a244c3b8877b14e629741bc848500c104ce4c6895112261b6c36c86310c66005c09c813314ba1dec562ca7515871cbc39680768fd71fac3f0c04d0f861f82560c6f714e52afe3de8002957b18c424686da957718c431980169573000c55bc04d0f7a23243ef4ab591b220a2559c70300c12ac63808060955f225432e46f78df21bdc0304aad891617c42cb4aab8eb62a6a554c3f514592a9e03187c111961faa552c7eb00c51f3e3e788d2954722c446c88be95430f641ea86d4953f14242858016953b03bc2ad4a9b83ca19da54cc31b13892a5e184831313bd2a5609d800500c1) (ReplayFast.packedGroup 6 0x18fa603c3e708d52afe3df8abe980b10642a04c038dbe1d22600c08717bd2ffe05b82b097fb0fd45fdc63f16ae14625fcc225045216242c28121024a11dc2398ab897ef2d2c320438587aa12842054383870a016c1c14bf58a0216625f9c7910f1e17145594bf1814203e25f7c4ab094e19425f6c72503d219d25f5caff091d2f1e2178bc697d312b42024be7945a159c5274be5895a102a5f1c7250e8d2f8601b803b0abe25225efc05100a60224384874897bb28e43478a7e97b719f4013802912061a24347891b122e2f66311865497af0c5401e810a97ab2f4c518868f13a92f4e340868313912f46283859f0b2e157c04f85c102752b062e08ac0979f13442628746979b1c9c2728746979710943394aef95de1d8a5e4c69d0ce92136457884c978f1c8c3394bc58d3e19d25e1c1eb05ed2ef63908674976f072c16b4b9984a201825c5c8630c8a1f4c44848f1865e1daa16ac32f0ed1000648f800105a91f3e3e7865c8003000447688f117160bf43b54b9583960bda5c5c5710ad624145db890891f31f5c433854091e30bf43b442d5923e000447682d511ea2ef448488f10ed21dac5ca8b9891e3007c00e8329066223e447882870566207c41287cd0fa6204c4318b8b0ece2e662b88b9897831c6c3cf4bbd800223b42b5876b000223b42b582d511ea007c00e8329066223e447882870566207c3e688130ece2e2e00f801b0cfa2e2a5dcc8d9111121ae461886a966f2b742a0492791b2219a16acb37000223b419780d50ed21dac2b88905171a217443087cd0fa2249c16a88f8976f2e345cac8610fa2223c5a44b8b972a081259bc909000223b4197856b0eda035459b8b8a97672c5c4444b8b91f22c7c0e5867d003e006c35a8b8b11e12d2633e869b0d4e2d2448c4b378d6a23c433e801f00362cdc5c5c69b0d4e081448c8bb712292d265d889149667072c3324ab18e0620561be878e8ff70dfc1be8ab08fdf106432e400180022eca223c0630f961fba000c0d5088e037c47c80010ff623d418888f90ff623d43a7801f003a006c159881f0f9a1fe45df47fb9666007400d891105aa1f443fd8b9285ab20544268b8a8003111c06f88f901aa2ccc06a844701be23e40008b490042007400d810b0fee1fe43fd87d70f9a1f44439885d102a21345c588f505aa2ee41af89230f22168428f89050b76244448684f50ba616225dcc37105a92ea64088204972705f408544479752242406a84471779249e409801f003619f459b8b92888f24442b189050ace2404010801d003605f408587b30ff21fec49387cd0fa22174426851f0b46182448684470a0e17b45dc4bbd81aa24245de89050042007400d891102fa042c3fc87fb0f9a1f4442e884d0ece147c33e86b30c1211344804bbd803a006c5de87d10ff62efe5a4810a977b1d9c33e84ff0ab6103c010801b109a11245b0890097770f4c2194bb9881e157a5dbcb3d17612ed637e8060902f1f5440b400180022ece5cf891e9763008400f8b44975f10043284ab38e022aca599c2fd0042006c188831911ea23c458f81e50ed2246433e86b912022ebc20c87cf9666227208fc7cf10bd000606a8b490002037c47c8ba9023d2ebe33e81cb03ca1ae435789191202245420c8bad8c22198a5cccb8d1209047e081801d0036042c3fd87d1102a21345c588f505aa2e6408f8926971f079433a4b8b8042007c00d8b1f064a072c3b4867d171e08145c58900823f14e408f835f16c623f41b28361124623d414c8b1f064a2dd43c881cb0ed20b2c2948b8f0aed2d8e15083a906ad2cf65ce881280032e7c00048df89aa1d1a401c5f50fe71cc43cf47c3884e19ca16ac01f003a006c08582b701cf2e9c3fc404b8f422d8c3d14001923e012c0ae800111be0b5416980e70fe61f0c4018129024e24245a48ba916792eae136807697530bf418c8ba511e12cf6010801d0036042c3fc87cd103e217459e88f516ea158c48889050b46147a5c7c01f003619f435c8b8e974f234440f4ba58d6a1da25d1c84b173b23444454b9b956a20423fec8850ff90b5616a890896c31acc3b348019192200259bc69b0d6a24640e988f085ab23e41838b4901aa007400d810b0fee1fe43eb87cd105221745b082d51736248c3db891f173a0e2c16b88e711c2008400e8755051e2cda5cdc38b11f2047c010801d1736249c3d882d7123e0a143aa8287051e147447a88fd120a0ddc1ad8b0d04d205d41dd4b9b8716239c4708021003a0b5c5cf8755051e247c59bc51d11fa241457d85f516190b5616a811f17361fe43e6885d004200745cf891f166e158c48889050a3e16842d1890d1743141c2f68598973f1eec4884b9d8f5e249a5b0cb611737249c5ccc7b312212e5e4658802966f1fe43e6881f003e00743b58767172a23c41968b36972b074c34d891896c3239c47087a10f4617dc2fa8b609727081435a88f097230ddc1ab4b8f840a23c25c6c021003a2e1a5c5c44911e210640f2891897131a9c3b34b8789da14725c2c299064a0bd25c1c7d110292e063ab8b7f903a23644584b7d8e0e01825bdc7210f41233e46888ce96f3235c40e4b778ac61daa5bac3250ed52ca6010801d16512dce2b184ff0ab52dc655a881c96df1f3444b4b6d8df62dae1bb878e96d30c9c3b44b678faa209a5b2c7210f3d2d8e2fb8b618e52)) (q (ReplayFast.packedGroup 6 0x147c27785a11805210e31b8089010e1b7c3a4869b0fa90ad608186370112021c02788eb021e0ad436f87490f1a1a6c29480d3019a0afc0088013013a1f5631a875e856b0ad44c6466b8faa210a15ac10306be02ac03c89970c2619ac33e86411112223c3eb87d110ce225441186b312fa0ad4621c69b13290ad633e84190cc619740e5870b0e1a268c3cf86b50ba225bc2a0854703a61d5406a8975056a2c7c4b9466b809e23ac335897d0ada034c16287688cd701e44cb861303f2190444787d1104607f43b441ff88321c3432e41fd86be02ac17e82c5056e25ca0fcc681132a2c8408fc7b31345043e4cf808b8f72263203cc997033e01e43e687f9105620fc44b8c1f1336022c629896f035a25cc087829b059a0b24055835f06ee07f44cf89850ee61b8408f896b0632311406a80df12ea0bd41d487af1345047e2b88573130226344be84ed07ea16d428e811f0f11043e309819f18a625bc0d689730112021c4bc81f9015607f44c281ff12d615c42b9810f130225f427683f50d1e147442d88610fae1f44458888f186a18fc4ba86df163e072c3a287690e1619ac62641ff92de25e40fc80ab03fa26140cf8319188a310406a80df059225d41af82f50716310c18c810b03fe0f220fec5670ad626344be896b02fa00f418c810a83f3067c0428083059a0b44142829906be25d4182838d05b20b5c06a81f9022a0f24621896a8117307c4cd80790f9a212c41f882b0ff2067c4cb82fd0eca315c4b9832d064a0cbc4b7897512d6022c4bc838d051e0b6416b80df039607f40fc81fb03a626144ca8567186626344be844902fa103c1e4810b0cee0d7c055875b059d022e60f899b132e01e43e6882b18ae25cc197896b064a25d43b282fd0ff2067c14d8c59130a037c62280ab059e18dc043808a98b3265c03c87cd1056307c4cd8c5712e60a6c197896b065a25bc3b282fd0ff2067c31b80870ace26344be817d007a042c055808b059d315e3b282fd033e184c0438083035a25bc1938331043a25d44b581cb050e0b6c16b80df07160e644c289a30ac630cc4c087a3016e17b44c484ef161e1474561cac31161315614782d898a7021c04186b504413146629876305fa0c2418d8c5112e9314e33e8c2898a325bc043808303ca0862627c70d0cbd313632f899498970fcc31f4c4987d610442244c4789ee2afa622c105188705f44c64c41850a0a644ba8c3b81be30e61c682d8980716744c4492b8dbe1e323dec7bb13351b8e0e986628c7b1ed44c6407980f2308231dc29d053e005a23cc6130dc60fdc31f40798c7625bc0d68973034606ac459888b10ba067c4cb861300f211e431e89850ace15ac2b1897d12d62604347863f0dbe1b84371899f0f1a168428f851909e212f231ec9970c7a26042b6897d0d1e1ef2473c69b0ed11f7e41487bf91b21fda3dec9970c2618fc36f86e1133e1e342dd852913120b3427a8c2a8c7b184c2768c2b0a3a02ac1664479932e184c3b2832512ea149431f868f12fa15b42b38981130a13b423c45258112021c6014479932e184c31b80870a3a30ac05582cf186a25e4045c37717bd01e631d896f035a25cc0d181ab116621740cf89970c2624ac4738079009e23ac619898508f225f42b68573130226344b583f707de13b425e851b0b6a16dc4cf804d0fbe1efc3de80030116033461582cd059e0c941bb897512f20a4c3c08756897b24ac4738079015e02d455c44799866261431e83e70c7625bc0d68973034622cc451819f132e184c49588e70112021c1fa83f307d626042b8898d12d600f429282fd0eca0c943a389750e16037c0be81090fee1f5c414886718721d3c3aa82930d82150c00184bd0ba611e43e44c3985b60b640e98399132a2c844d14525931a261431b806900ca014c028804f0a4a13ac27a8c3b13121c242dd87910a6a0ddc15f80c30276167424883e30ebd149631b8571132e184c0338065125a014c0288c3918561c2416682c90a4a030c1bb80fb12f21e043ab828f12ea0bdc3b4875f0d3630fe0cb81f0987b1a6c5904c3b89ea26243dc899f0b761e3261cc98d132e30ac16685290f1a30de3dc899e986b1e04147875698570a1414d87570f0225e231dc63b132a30ac4cd86a3186130ce2b3856312fa0fd44c04c31964230be4d18c2d8f662632615c63b132a1a7c614cb21184d214e0bd80b302091f0646587c08fd71fac03147cb81be151223cc4790f96214a613c7b11345309606f82da8cc30a1c16c463b90ba0224043863b0cc21b7c3a486b51841308e1428287051225d44bc83a905f6153c3d14c1b81660ac231dc19f010e020c33e867f0d0218ec110899b12fa0cb42b685670ae625cc4c0898512d62e1e05b8b868cc3222c4cb86130c7e265c309819f07ce306c4be83f513021984610c99b183f1eec4c64c1d815a11fa330c089010e020c2b185710d6a26144b58747043a088420c870b03960bf4193832d0cc225d44b9889b050e037c3e8882f05b5306e32d8089010e020c0348067125a1adc3a3821d08d6088438581cb081e0bf433088950fae22fc3b1899b064e159c0fa8015086d306638587a0964302240438b20982f1cd43a24c158fbe0132609c6130112021c36f87490e4219f432e89949823159c2b9898512d6303e2768c0d816e146a605c6a5063e25ba604c68b07ea) (ReplayFast.packedGroup 6 0x19f42078089010610644be86ad08d226441f381ad1689302e2768b75065e0cb44ba896b12de037c2a1886710da1f5c3e8885b11361d9c605897d0d4e2b9c4c84c0b8cfa022404186ad0d4226444ca861103a6146433183e7081e11a2571c0d51302261427685d10b42022404380850106302c4b98ae31336150c62c8867015602dc3eb896b10b622fc08e851905fa0f9c3b1867d08de25f434289950e8e1c846134ae3930216842e88c0b12e603544c284ed18a625ac05b8ae298a725cc0428083009e23ac62980e90652034408e4c5381aa26044c284ed010a020c032892d12ea040414380110132027c050811d05fa0cc44b78c5310621f4c437854298a7019c02882db05b2074c1c58399071a26544d189790f420d743958238981702140418065125a316c605899b16ea03fc197811c981703544c284ed011202140418065125a150c43387d710b622fc28c83e7181603fc08e82fd0656317a605c3e718ba0a7c00980e912d63184605897d07ea264416681bf12de0c7c6294c0b8112020c034892d08de11a433e843718161d8a630c08901060bf41908c5f8ec625bc33e869108de25f262ec0850106019449680fb02020c8c08e4c5b81aa26140558c5989da2b8a62bc053009e162c2e44c538d221d8a615c36112f1305e032804f014e04f2609c0df0a852c8602788eb013a034240fc85b01be1f5c433854288831104158452580ce01941bb8b750765148604480870e361bbc3a2434b932e184c03c81ff0a4a190444487d71162225461781f90c6e0224043808300a623ac5908747132a1c2c32e840f083225f42b6857308d626044b5840b07ae13b405b83d912e630ac3af42c786be0aba0ffc079132e184c16389a30d66305c4be864111121f5c44a81fe858f01e44cb8613058e267c370864111121f5c44a86b3103e25f2163c079132e184c60986410dbe1e34359897d162626041638521069613d44c44c1391121f5c359869b12fa26545ef84eb09da13d44c0834b13111f36276851883f307e43598c2f0f9a07e42b6898109da01e44cb86130112021c04185250c82222444787d70fa22254430851d07ce11ac2078b210e8e2654385865c8f9b07e42b9896b00f219f461787cd0ba22c843b487a3132a0bf41c5868312de0c9c196897512e6037c14382b316e20b623e6c67d185e07e42b6898109da15cc4b5807916421da44ca82fd0d0625bc193832d12ea25cc06f82870566150c220c927103907e64be898d088219f40fc444192fa110427a898909d6265c03c87cd13020d2e2b8896b12fa0ad403c8637132e01940298051009e23ac60987090b7614d43c8840707aa0f64009859d0ebe0d2c09d4c138c26022404387490e8a1ad434d870b12de265401e84190cba22543eb88491112112432083e70dc214d42dd899e8883265c03c87cd13021104163c98d00f2265c30982c71826268c60b864111121f5c44a81ff0ed1305e044808700d2019c36f85250d36305a609c98d058e01e44cb8089010e1da434d899508322f7c3eb888916221b7c3708745133e1c2c3c68c130b76226c4c487d10ba621b42a04bdf8832265c3098867112a150432e85d10e161e7a163c079132e184c04480870eca14943a386410e1622243eb88950f66268c59082c68883265c03c87cd130226342b8896b0c2619f4340868f132a25bc59089a30ef2176c2928bdf0fae1fdc444864508821da417e8b9297bf219c45885430eae035406f828512ea079419382f68f9b184c5ef42b580f2265c30980ab056a25ac3e68981184215ac2b9898512fa2f7e27683f50a3a21843e8888f0c8a2c4c33e85249717236440e47cd81562e2c4cf86130ae2031c2b78529133625cc4be868b17be23043e6888b125619025efc3130ec52e2e30986e1171626042b8863c97172e2c31ec63d13352e2e5ef8573131a26144be85b507ea2e2c62642b5856a043a628c32d0ed13136276851a97bf26342b18c33130219142da8842903f014c02886370e12265c3098089010e2f7c3a2869b0e160b1e3f78994856b18dc08182b5058e207c02788eb0f2214a406980cd0022004c04e829f189a1d7a551c75715461d8a626c63516421a742bd481f809e23ac3c8852901a603340088013013a0a7c3af8c3d0c6907fe33e869b03fe2652163c2b5058e207c3c84c4583d619ea614c1eb0ced207e029804f103d0b1e4cb861300f2040c15a82c7015601a40328053009e23ac3c885a10a5226040668013013a026c248859f0c02309c4cd8c330c8a210e5ab851e903f14a42e443178922167a163c2b50dbe265c370878f133d0ad608180ab132e184c0448087009e23ac15a899b18521b7c370899f062e0b1c1628843180622fc46087d70f9a225442e87b113461e343a285a10a521c2c3908981019a265428d809d0132197427684ef081e26145a38988862f0ad44cd835f020602ac03c863700a2013c475897301960c5c00882b7038e207c3e688c10ec619fc628899498530ad44cd835f015601e44cb8613188a25cc18b82b710461f4444786410cfa19fc6148994988b265c30982c7058a210c320888b0f9a2304601c31d0ec5210e04380830cfa1a34110896e856b040c0558079132e184c0348053009e23ac15a89850ac630cc4c080d3019a0afc0088013013a026c24888430c8a223c3e888610a3a))) (q (q (ReplayFast.packedGroup 6 0x2d0a332c6651345323e1ed859e8ccb25d4074811f130a141c60f899b021e15642ab83990ed61d9c333867d05fa25d420780d500ca24b44ca8ca901f20cbc198897312de0a1c0e982d9105e22bc44d8c8f0cc932a649680690026329e359843298c318443418c6098bb18643868b6e906721144194667823e141c074806700a223ac496806900a610b4333875f158e32742cf84910dde1c6436b8199046d199e333866f18b93296475892d002e2d0c57a4ca38026027c18b4b398cfe1a144c8897d0ac22ce2650cca10732268a650c38b193f03a43d14c9d80ca013c64dc0a502752d0e475892d16853266032804f05420a9409d4c978a0e157c07a82a105462f442468016992b0a643af4c93883232462a0865d191b1b34436446d8112020c496806908da11bc1fc8436971710cc009801507be1736155875e83fb0ddc1d9411f984217346468991023e03a4028804f185a268c3d1876b0ece1e7c17e867d0e4207f435a8737132a25bc3c7835f0a4a0e044b983a9035a25d414381d3055e2e2c19c47d38112021c033806918ba1f4c3a44c8f8112021c385874518b61bbc4ca870d132d173602780530b99323602780530f7a1732645c1d3007a081259cc67d0d0a2ce2644c29b190f18943af4b3992fa02240418b38975f1aa45d74c858df6022404386a70e911ef63de898c990713fc2ab47bd8df6022404387490d4e1ef25a8c86315df2d44158485d95de2172640c0df060e304c1cc8c5905b131fe00880150a2131f655a885a98f70c945a04c7986be1e3a63bc6130c812bb616c8aed05ad1fb63f68062831f1a4c328411f9312013c02985c90b9a26340748c1f1336158c4c284f50ba6047c2b189850ada25f43cf870b0112021c39081fd132a10642a0886d115e226c32e867d0d02063a63ac4f50ba6304a639c70b0e89220e4428882968b0214041832f0ae231b2580c9970e361d120fec7210e36265430c899681d3043c0fe80e900d201942dd85fa8bff1d5c1028b01116107f60fe89a30bfe2d12638c6110dc531be14d835698db031c08e4c6b810a020c0778c698652046a2ffc0e900d201942dd85fe98c7186432e4c19850e0aba3ebc38b0f411f460558c62867320a444a82d70cbe0e2c60c42c5866a031c19c41fd809e014c2f685cd0a42265c074898d09fe019c03280510f76266c2b1876b0ece19f435986b50d361a9c4b78995132218643e8870b0f3a1cdc3c782c512e60e040d681fd0fae225432f865d03a6103c4ba855b054203d43af813d06ba066c11c41fd903a222432181fd18c70f9c29942c580a623ac15c82c50ebe14cc1ec84068fa3265c3b3869b132a186435389910d6a25bc359867d0ed60bf4044808700ce019449687450f421b7c1c58c6312ea0ecc0e987d10ab6035416e88290fae2224632897311e20a6c07c8c67984e1d7a632c1ad16211f464ca8069125a103c219866307be226c3af87d1050a20bc16b4c6380d224b417382df0ab61d7c1ef843297732ee441440e980a6013c0748c2f0bda1722630c1ad0c85317e2b588f098bb0224043874698b70224043869b0e8d315e36f863e9883159c3b64c2b816e0aca608c61116df074c32f4b5f8d6a25ba571c65f11f32dbc459489991ba20b6461882c90cf230c44c481f835a0abc5a58b128fa71bbc39a418f96be2642074c06900ca1804029804f0b9e019403485fb0b1a26345718c570ba203a43de8981130a13b42d0808501060194496804f11d6063c3e98011053a0a8c068897312ea040408a896b103e15da3e9c7690eb626142d0892d11d61a9c4c881ff0fa61cac4ca8c4312fa115c2b9845d07ca25ac62d80168fa71d6c03380510f421b741a78236831f1d6c4c0898500ce24b43b287d30ae60b54194833112fa063c43381ef11f2264437d865291f313b462183f5132a146433b885b081e23e2433c97d0eb626144c08069125a23ac00a819508622c2433b8991188626520c7c05111d6063c0e147d385fa26044c284ed12d615dc3e9897305320a6c4ba89791826316462047d385fa0a142768c11016e216c43187d70fa6219c4128c13056225d41508c2a98b713b414f82a512e625d440fc81f182131664378885106103a662b806500d217ec2c78ae30ba216840744113822604440544c5385ae22cc468882a984f0044009863483f321a446888b281d31d7c4c2898100ca24b460f899b01d22b5c31187a513220ad40fc80a903fe1da4088896b01fe02dc192897283ff19f40ff40e98c1e26044c284ed00d224b44758995184e189c3148437002e314c4be857708321504433886d0fae1f4442d889b189a02ac054811101d21da44ba867d0d5e198c0e9896e98a7022404380830d5a11ac3258748984f26544c089851322310c4be86b3184d310e276841907ea150456e8518984f02240418c2707be0f642354c278112020c034892d00a623ac21b840b08d5302e33e86830ed225bc2908331065a07e44b580b712e51e9649688eb0c5a1e92571cc2115c61daa5a2c7af133d2b8e5718985130217442d0808501060bf46058973168a25ac08b8329066202ac4ba896f050e1d9c4c08985184e26440d682b3104a1f4c4318c4c984f13b4356869512fa265420c8b37966e31325a2cc0b12e613b405b8c4d10b621843eb87d110ce223c6098975064e25bc3b385411886) (ReplayFast.packedGroup 6 0x2d0c38087370dbe1c8438d88ab06be1ca439384eb0eaa14c429a802915660dec6178563183a30c64af8076985f00a41f382ad14ae1da42b684071452004c00a83d90d021d7c31f82ab111e0c9c45789cd104606b417e82ae983b01ac2b085f717762e2e3d18b3d82e2157a56dc7210e3622ac1af82ad0e521c9c3858a3b148e29144a2890712fe250c4828a4300ee1e340ad85f70dbe1cdc55987a30ed21d9c1bd83b102e20bf42b58567142627f44d78a270512148c61a84eb15972e2c2af48c9802600542e645238d0222dc45888af11b2223c44d881d0c7e197432f82b107d6105c60e41df8e421c6c56388ab0e521c9c38581df148a2514483897f1286241452180770f1a056c36f8701156604fc1bd814914260a243c087e9147a13d429147e995b60f862cc859b07c212420efc7210e3622ac39381df0fd21e32455c6110c262a023f4cb430e02140429a802918162acc3eac1490b39077e38587210e361c9c3c68c3116861cdc12a86df0e52077c29a85370eb21d7428185050faa2a0c4ac891b150229843b485710ada005c55982fd137228c4536837b0ba608ec50e81f9140e0c9c5ea87e883f330d40fc8c128fd3246c15681c913aa06740d6803d0396190459e82048fab1f543b4856d0fd2240c48988ab121d1fa62b6857104aa1b7c559837b04761fa45318a1717be1e0414484190d021d5c47c865c8fd31fa464b84190d0232442e98a6f191e28623f4c8b7116622bc468888f113621a43f4865f0cba072c20c8941002e2b2c58847e98d022f544d68a2d064e174c60989fa8fab1b7c4af89211332257448f8a8914ca01dc559877f02b604fc1bd8a210512148e3ab88b7116622bc46888a710d21b0436185df08e6089429141df8e161c8438d87270f1a30c439d87010e6e1b7c1af872907ce00a4559813f06f631f461781df0ece257c4cc895d123e2a245328a2100ee1dfc144815b0eae22dc457888f114e191436086c3035e11d42398523844e1faa22fc8c90fd1077e01483e7055a2f7c2918c99116e22bc447863f0c8a1a0c0cf81df146a101c5ea8769002600541ec83270b99077e291856d0ade117c1fc89d90442087419b81df05c21f5264ccc970ada2a246478a20992f28cc5088c8f8efe0a243ab4c7d80520f9c1568a83143a1d9c3b4856d0512148c17e8407002600541ec875f05560c9c4ea8bd5035a18fc635cb4b055d30c65a187010dbe13ac27a853507ce00a45598c0b0a6205242ce8bdf14c230be20c868117a1302e1ea849097bf29942b68a2a97a319745d9cbb30c7d2d0e012815315652b1e394871b0e4229ec4aa891714ee29e452086190f1a1cdc559876706f605242b1856d143629445178a6b0f020a2420c8ac7159e13ac27a8a5f15b61662567c75703f21502563c5d10ba62fd452f47fb922e1fec4f648ab88321a042e98c90912b1e343c88895115613fc5578ab3157700940148534955f13fc0a9837f0a62158c4f948ab92161fec4f3489593ca241c3fd488d919222aa42fc11f1841210e14482ae8fa714645ab86428f7f0ea417d41ff954e0b5a08fc11f021e16ec4c081ff132a03a464289910fa614843df882998160d2a3e9c11f021e16ec4c08c85132203a44c681ff132a16844d187d30bb61acc621897c8f7f047c08785bb130232144c880e909da07fc4ca85a10ece19f4359897d07ea2b3c5ef47a591b22aba31dc8eb125a18ea38cc7190ce507fe0ff869b0112021c38c87468d93230c42f46678e561e7a0ffc69b03fe1d9a332c2a10ebd0bbe461888c83ff03a4618869503fe2642074c11f01d2019449689850a0e307c4cd86650ad6199c2af86c90ebe2fc417787a5132a1a6c33b47a5823e043c2dd8981130a307c4cd86650ad625ac28386c90ebe24b407486670abe01945f8829912e602dc4758c97132e168430c87bf132201e43d247bf8f7a043a3d2c56712fa30cc34088430c851b264c280e9183e266c08f85070cce157c332856712fa15ac4b5810f0b762604032804f11d624b403480530b42183c3ad87a5132a1b24651889501f2033431383e313221efc5e846c981d2047c4c28507021e307c4cd86670abe1e944ca875b0c1e0354332856712fa15ac4b585bb130223ac49685a11576189407a809f013226444ba859f18661a0465086c910522c4c0cf8ac712e60a1c05b830305b231f428f4ac7983e266c3328089010e0b343b287489053222444788d9115e20a443085190eaa0c1c16c48958a0e157c3d289950eb6183c2b3897d0ad625ac4c08065009e23ac496806900a6328c24880f9019a2f4465289910f7f30cc34080790c86223c45788610a3e02dc4b9832506ee0b2a3d2c06900a61e943158ca28ccf261460f899b0cca159c087892d00d21efc1ef86668f7f047c4c2850701d21d7c3df859f193a0d4464f8c2e8f7f26140878c1f133619942b3892d00d20f6c333c6670865199660f899b023e261428380e900ce0194475892d0ab2155c33287a30ed60b9c1d987bf0ebe0d446478ac68f7f307c4cd8665023e2614074850700d224b43cf85570ece19a41ef8ca68ccb047c4c2850701d2307c4cd8557081e156406a810f0b7626044c688eb125a268c3328c6b01ea25ac5a1875f0c1e2aec4cb87a5132a1dac3b38b750e1a0bf433e89730cba02dc44a817d0f7e04125a1cc99191e)) (q (ReplayFast.packedGroup 6 0xf431f8ba30891218e5ea8c328a47281453b8a2f14f2274c30c868903ff074c0ff865c83bf223c07485390bda141c3d1879f17822f84394807702da05c42cc859f0abe16fc5e940e7958e223c41380e90a720ab407385ed0a0e1e8c3cf8be115f61ca403b83b102e22b2a073c2ad158e209c073852310c6003400788e512aa1a9c37d87690ece1e343c7856302ae2fa40ef83790b922a5425481c3042a1d22431c88f01d2012c56380e70a46223c41380e915f632740ef85630ad61e443c785a10df629dc52f8a79143629044db84ef0c320a2405b88630a352b1e44780e90e422d9458e869b0f4217dc2a686790fd300e45d540e7911e03a4377871b0f1e1e84073834715f61b640078bea8a47223c41380e91156148c2b187671932327433e86b506be2dfc3f48b73158d148e455888f104e03a429186df0f1a1e3c2d081df16fe1fa45638941129a256c4a283f509de1464431c863161e221445c4523911e209c074852315de2dfe3948b0295df1fa464f8ac68a47223c41380e9193a077c61f856b0f221e3c35a85a109621da427482fd064e314c291488f8bea2bca291cc5b193e22ac156807702b617dc3d1879f02e21c2c56584eb0a46223c5bf83f50d02146450e89b910c602dc1b08aee8a47316c5098a3d144e25fc4a18905148627f44d783610f06148c3ab488f9156316c44783f516ff284451589ad09de0d8405b8b7f192d223e31f888f115e218428c851f09de02dc4d94c9f915625644a0894d12b625143408bb298a709fc3948746987f32742b1882703be1e3c37d86ef0dbe1e442d080e9187e1c845b2869b0f4215343b486730cf218bc01c826d05ca07ba61fcbd518a6327c57987e917aa30fa629c72918a61e8264fc5f70bea2f5445587e900ee25044a6895b1766251264ec82703be1e3c37d86ef0dbe1e442d080e9163a1d9c33e86b50e6e1e7c3d085ed0bea17dc64c8c5300ee25644a0894d1266256c4aa8945035a18642778c2e98a70e2c1d78c5b18a630fe4558c3e993313fc5f98c8f804a00a42994c3f986630fc0d68641111e22bc43083611426284450b8c8b89de2b9a629ca1b06c20a2462948278ace2d820efc0e70e521c9c38d80e90a72077c41385ed0a0e16fc3d18be100ee05b40b8859f0abe2f4e1ed8490904f077c3c58157104e03a407387270e521fa438d872106be322c02f805704a2323c007895912b618645e989550d4e2a543b3852717d12f4e5e98b72991f01dc2fb87a302e22c342e44b73806e00ec4a08b731265322e0ef8157055a0e0263ec1ad185f0fd43e94a958d4e19620efc0e901ce1c9c39487e90a721e3412a86fb0e021cdc3b4876705fa15ac54a81de97430ec43d14a958bda141c3d1859902da052454a482781d2039c39387290fd20ab429c86b50ed21d9c17e83310ace149463e82550f161bec1c081491742077a3f4c28505120a1c61741df8ec2077c38d872106be1fa44138a7714be26dc53c80b70c322c3c5bfcb7f0561209e390835f07ea209c5308a6d137213bc2d180b716a2146263ec78d0e92055c12683808a4b1ce429240e786be03a43cf87a10bea17dc63e87690ece158c2b5856701ce0c9c1d98265183b1d043a3870109d1039e17e82ad06660b4c1d78c1d00ee0a244a0895112662514498803d02fa02dc08580e7056131f607487a10f3e17d42fb85ed06be19f434d86a70d661ad439e8c7d05a60ebc60e8077051200dc01d895912822554499861116e70c3c40f8b73128931f61c5835f076609943a286df0f161bbc5a18c2318a6316e144828713f1314e61f8a7714f229045028a5f13a6074c30c8b0f05fe314a61fc8ab18660c3c6358a43103e28c2619c8ab1392273c4eb8bb31395308e27f85630a612ece1fa8b0f0c7e2bac45b473d8e7a149627484a90f1903a629c804f00a2021c04480e9190a14843c6879113220d7c5d9897918461e7c3d08c5b0e8e1ad41c0853901d21e440338065125a14941d987650a9e152414c82f7187e1d7a611c6df132e184c3908737132a1da43b382fd0ad6159c619807912d625f434086451116223c46888af1026208c4218973065a0c944b78c8b12e92ece29c80e90f220d7c3c686df190a264429089970c260ddc4b98c230e6e1da43b382fd0ac615ac2b38c3300f226044b5897d0c8a02dc5d9889316ce0ac2611cc851322022404387a118b61d1c1d489950cfa1ad44ba896f050e0bfc6354bb3850e0a243a982850e161c843938729185e03a43c68c851846265436f899103960fd43408bb30cbd30be60e8ac7006e00e43df8938958f01dc57d8ac6983b24f44fc807715b70ec4563c5f70f45209e3c687370ed20bf43b3873b0dbe1c8438d88ab06be1fa434083f5103e18fc444888f11b222bc41182b1055e02dc0cf893111de26940238327043a26a40e583388fd31e34380835f0e521c9c38d890317ce25044d68ab3016e052415887e9104e28ac42284ef0b46219428d41df8e521c9c3908ac703be2b6c3c68737168630743b3856314a61c84393872903be2b1c56d878d1686307439b87670ac6242c559837b142a0a244a4807702b615b4514857113621c6c52a8909128e260c3b482fd0dbe22ac1af870b185e1a0463589cd064e27fc2918c3498d706b46358c64983b257c52b807709fe14c460e8534985f077c5638adb0f1a) (q (ReplayFast.packedGroup 6 0xdc07e41f3807207ca0f7c03903dd040601b8100880b00a420240d3804a034a0e4c027039105fe042817e83eb00e40fa41f1807207c2205c0290815101e0148406881b00a420641c7804e071a0e2c0270389070e01381c297c31284605438580520e125e9c05f07112cae2458596916723444598b2a976b1bbc3c74bab89ae13243a34ba98e82132c3a448af86062ba2453c8af114d2e8e021811c9043230c41048a391a2228a378c16f06ad117e37886f300c1018e22f806296e7092411c425f8832318a12ec25f04ba0b5a0a1c14305612d3e27a8540961f1d4431f4b098b4a28f257dc28701be0c0c16d8c590a8d2bbe3ed87c18f82000a571c0ab05612b2e35c8768958f1ae454f4ac380860452557c0df135d2a7e2b9876c91f309141aa489b8d72310244ac23506a9222e2f687a890fb141c3af48638d5e1da23fdc4f514790ffe1ff86508dff1bfc5da40a7814e319a3e7c1e505e51cf6147839f068115760f582fa8a4b14042dd879117ea0ede2cb825502922bfc03043b5876e01c41da45238c5e30a2255c5c50b8601821b1c05d00be0e0215ec2cd0592054c06641fd9612077e014865481d312ac27440e78c222ff2025c0e9104e2b1c07381df009600dc01c806b00da239449b8b1f03fe0af40fe87910f1e2fcc36f86ef0e062acc0aa86fb11ca00344aa81c5059e0a1464f42bd958e012c4ac80370072039c49b8b1f127207fc49981d3104e250434487a10e161c6c4ad86190cbe226c457882f057a1cdc3c78377127a0ce6182828f071a0b5a15ec7a10e162b1c0258959006e00e40738937163e24e4413894103fe24cc344871b12b618640e9865f112e2344459888b01d2223c3d1852500da003c00681df0ece158c2a488f9128a1b7c37d89550c6a0d8c142875e83ff1ad4628404b911e03a4025888f104e03a40ff872904ca307435a81ff04ca1ca4074879f111e209c60e873d0e8a1bbc36f867d0ba20ebc12b8afb0716077c0738ac7057a22ac19c891b13de29845188ab306fe1e445f985a114860fd41e3c4ef17f50ce60748827111e2b1c07381df07162bec0ff82570e5209941d7879f0ba2307415e873d0e8a1bbc45586df0cfa0ce44ef88fb13f628245008ab306fe1e445f985a113fa13bc5d982850f9d0ce60748827111e2b1c07381df07162bec0ff82570e5209941d7879f0ba2307415e873d0e8a1bbc33e83c711fe287c4f089c715660ce41bf82850eaa1e445f985a10f9e284a1e3c0e9104e223c56380e703be0e2c57d81ff04ae1ca413283af0f3e174460e82bd0e7a1d1437788ab0ec20a3c1e381d3067224744f88a6315660c143c1837f05ae2fcc4158a4511a213bc21dc8b30ead0f1e37786df11e6218c5598bf302ae2aba19cc30503a62b1c0ff82650e5203a43cf888f104e307439e87450dde22ac36f867d0ba20ebc038838b03be039c3b0853905ae0ce4415882f11b22344457888910fa2044459889b0cc60d8c44a878b0876241c1e3443b8ac632621e3c6df1566055c207867d104e1e445f985a102aa27945138a3f078e191c0cf82d1059e1d94197875d17e2156a1e3c43b087a18341e3820686c72c3c31f83f514550af633e86a70e7a245c52f8a05122a254c4c78a771436274c3a28ab3051e0c140e987830dde1fec09f82d714f21e445f9882b105e18642d08a4111a222bc277883710ea226c2c48bf90b0a197c091833f097e11cc1b187ea83ff03a44478afb0716039c563882700ee17dc1d881710f3e2f04385852503fe1424219855d0ad60af42918a9f0cfa1a9c5028a7714f2286c4db89d306320a3c0e9861915bd2a7e56380e70a4607cc3ae8759111e03a403b85f71782209c3b482fd066623e437d8703122e281453b8a2f14f2286c4db89d304762a7c14781d3007a1864344819d0672067c46c8ba88a471d6435a8769065a23dc4f68a9f0df606d432942bd911e03a403b81710bee209c56381ff09d62c345e083b115f6077c07388ab057a1ad43b4832d13e2278c4f089df13d227ac4f283f50b4614645618c34857b223c07480770bee2f0456388ab02e2209c0ff8509086615742b5879f0e162c341d88afb07162f5415e8a13148627f44d789cb06320a3c0e98ade857b14e40748827158e039c0ef888f00ee17dc3cf8bc10a460af45ea81f311561d7427587590a4a1c2c56587370f1e055c2e4805900be2a7c11d819d033e1f4c1fa8a31146628444e489fb03a62b8c61a4acb97aa1da419987cf11f31e3c3a4837d05051f3e45586df0f161c042e48155059e067c3e9864107ea22245198a1113f623644588c348a472f5445587610f1a1e4444a86df0e6e1da4199837f1566247448188ff11f6243c1478bb2857b1d842d0878d0f22225439b876906660dfc55989130b46243a0ffc5f70f3e1c2c0b88b0d17820ec4074888f15f60e2c0ef8ac7104e2b2c2ac855f0ad6103c5dd843307be1d7c1428aef0f1e0af415c8a950ed219f435a85230f1a16840ff4523936e274c18c852283ff22ac5a781ff139e275c4e5865d11f22c3a0ffcb7317461f3c0ff89fc974727ec0ffc31903fd1f3e1fa803d0f9d2dce4d4830503fd2d3e5218a61146226e44ea84ef07ea00f428c8b4f08912bbe38586df0df61cdc3b482fd065a148c4558bd510c62dcc0ff8a4314622bbc4dc4b7393fa27ec4d48aef87ea) (ReplayFast.packedGroup 6 0x2d446264d2f8ad6335a696c1eb085e346203fc07b00fe0822695c3f50d1e14643a88b1287db13c41f685189a53159c6684d278c262952692c6ad0ecd348e2b98cd08c3f13c430f87f09a4313b42a14d1f89da1fc268ec28906d2346e05c82b09a33003c00580389a2f137c68ac03d0899344e31186930ca531de0d68646876f1e443c683b70b311f5663b8a448a4b16ec3c8878d04aa140455d85250faa1bd438280610292054c2ce85351a23133c5f047d58b761e443c682550a022aec29287d502a6018457f859d0136325a3eac2550a0216ec55d85310a6a15b4257840700c20f543ea4d0f87ea278a42ac85509c1343630d861d046521462d488509a1716dc2d987e086cf0a241b34d0985661d4428a864296ab2dc44994ae7816e2d5460648a989de168c57344fd89fa1f12375c6eb009a22a2683c5630ecd34160d687d08d231a4451747d1973a2e9c32187d10565340e07785589a03187c67fc4fb087533f60e881cd046533ee26d874899f3136c3a24cf78caa194412981c299eb1bec39f4bef97de13a21b3c36719e706a41574cf18ac62e22677c78f15fe33aa676c83910ee2fe419f4ceb82ae1722674c015031607f2673c0b70b46146a672c6191925338e353865299c313542184cdf8c461a543394cdd8df6194266dc6930ce533662b88cd786521daa66ac1251571334e1c68a0e99a31a843b34ccf8dde1e32423c8730b12211c2c24ccd94d629442e98a5e93132624007800b001a21d2665c81d12653326144843a998f21144508bf90d85211e2a08543108e057421d812705161f144024cc586521da2423c6110c2e107a25dc77d0f0629a220fc0330976107c001884690a30fdc28c447b88f61f144284cc393d2174c4f34cc186360c4c4e1493386c224ca65fc77d0ef6285a65eccbd197e29742f08a4e997f175c2ed8a4c997b29d452d85d314d132ee14782d6997308ac36c4cb78bea17dc0074cb581be151a659ca090dc22812658c16f027932be135826f033907a60f4867a995b117c36a4cab80ea133c492c6dd124a08da654c69d0ce5329e3bb8773143d3296035806f0bf5328e01d80370ab532862698436993f1dd43b98a62989f18646274c9d94de16945314c9998e22a343708a7e992f05bc09d4c71951a319453f4c6b856a2642633c8ab0dc218fa632c6130c7d077e01381de98c729fc4ee8a8718e2283a629c027004a0b32620c6330bfb0a743af45f98bfa01cc2fc4c3f80de01ac3004c358eee1dc45124c338a0618c43af4c2982e603ea60ec74d0e9e150c62c82da981705cc0804bfd8c5a19ca4b3c29d0ebe064416440478106011a4b1c95f138a0c1c4d2495f86320c144d4495b800a001c15549599366037c50049558a6605542974951853e14143af494d81ea0bd24a4c7750eee285a49ec011053e24f24a2c05d02750b46013802505a1250601d80390cf514f621d86630a7a0b6a487c18d121d24f60618939859a0b2c12881c4926f1a843b6493385120c3c498c1ad055d24b62b686ad0ed9249636a82490db9243e12281c291cb06ac58848e18d0631aa46cc11f0f19005e485801691a3241c46c48cb91f62342461c925119522f648988c29177248445e48b9925222ea45bc91d117122d648188b6916323dc45a48ad91de22c2443c91b1159221648b888690f723cc442487991fe21ea43ac90f10f101de4758076907b23ac43a4035804600d2015c8e30055012600c883c808f008c024404580460112020c023008d00b603d802c807f01ec020402d805a00fa020c02d008101de4728076801f003c03b400d801a01da005c00b00ed005e4a4801691b3251400b48d19272005a465c963002d230e4a88016917b257c00b48bb92ce005a45cc95b002d22de4a08016916b24dc00b48b19262005a456c959002d221e4aa8016910b24cc00b487b927a005a43cc94d002d21d6496801680db01b400b406b80d6005a01dc03b002d00e601c8016806b00d400b402b8056005a41ec8e1002d01be0378016806f00dc00b404d907a0132001c83d00051fd643d87f48f9322b43e447c7915a1f1a3e2c8bd0f891f7645e87dc9017232c40547f191861fc221dc8d1087521ce4688874906f234441b47e791b21f9a422c8d910e5090642282409077211441d47ff908a1ffa04bc885012d21be442887890332214437475791761d5a404c8b90ead1fc645a87568fcf22c43ab47e5916e1d5a310c8870c41090640c824082c720240b140978fe2025a026c7e700991f8e3f1804c8f931f9402640038f92000a3e3c7c700051f163e2800297f31e045fc4bb38c262eca40fc68f103d2f463088bd081cf1a04073447f806211fa053c0a5014d214e1888852958f0cc4563455d854615725c8c29b17212fee3418c6497db18bc5f640e5805e039213dc07f04f506c600f81b083b300c40ec41db8062076a20fc033083d2c163178b04807f006c01f44e38102138a270c08109c1010600d804095fb1dcc57e40e9811203a25ddc03b17752fa60148be897cb00a45f24bf1806e2fc221bc03b086d10c601d8430886b00ec21a4433807610ca204c0290811012601a804889d3022427440cb804a032a067c025019d033601280cc81a300940684283810e0a0a022c0350089011e01a804695f300ec57c40f9806e03e207dc03701f503fe01b80fe81fb))))) (q (q (q (ReplayFast.packedGroup 6 0x23ec003800500120a6c45885a100aa00940118059120e17246e785f31b8623ba15cc2b90f421c8416846698eb60b843b2867685a3001400380091baa230c15c87a10e16242c1a28ddb12263784142875d00aa016444382d10be605cc43a85c909ea323c2b68571120622b4602887110662ccc47d895b0cd2037c17e832d05b6074c43d4b339206301443686cd083237143b482f90cfa2cca6e2c90308321d6c0048007000a0c9c3b2887b03be2f6c48b861119210b4648583451bb60ae43d084d70e5201da15cc90b068a001400380091baa230c6ed89131bc20a1402b838b0f3a05d46f288871bce01dc2fd83af11f6256c15c8dc505a222b417e88ea9bcf05d43ce838b11fe1684142875d0eb623a447180550012001c00c8059000a01d42f88cab076621d42e4891d053213d43c18c8f0ada22c44818361180a21ac6764de582ea1d6c6f2807509a60ecc175c2eb0cf537963ad800900ee09b433a867b0d4210c26edc79f0e42379447f879f12263784142875d00aa00240038059000a221c6ed88750b9213d43c18c8f0ada240c20c871b123a18645674de58f461e7c13883ad1bc71c9c03b4de18012001c00285d10bb6174c4948ddb10e9377e3eb82d89bbb198c06e8cfc9bb71d7400480590f3e2f043d187290e4e124403b8dd982da167a1a2c005000e00241a28dd7918637563dc89129ba7002400380050d361ad4359888710f634ec4814dd187ee0fbc55c4dcf89da37366098add1819372e4948dc98f66244a1a2c913068a33963d989289577339448e4647899e16721a2c05700aa1e441a2829905420e021a2c79106be1e3436f890b12261d7455d890709da01540048007000a23ec6e582b905360d1445887a305fe302c0b48647115a037c0be8c131b9221c2323c2850eb600940118009000e001408b81150eca15cc19881df120621ec48b81ad17b60fd41578b4b0c8d0ae602a8009000e00144ad82b91b8219a44564dcb8f221d740048007000a17442e9879f0f4621d41a282710b3205b41d94dc9860e0a140048007000a1ffc419810505b202dc1c688f7053621e26c1c75d0ac6323a334c8ff11f60a140048007000a0e3418386690ba223ac025801691d723ac0048007000a037c16c88311032304c69084f511a2149443a466991f623fc1c687690ed60a143ae8009000e00143cf87a304e20ecc03981711b06005c2b3855f0cd210ca6c1c79f0e160c1c33e8009000e001406f82d9105e1b345b28bc10d66221c6c1891c9b8f059c3d14dc18ed6009401180051b8215ac605811502d305a40bf4dc5865e0b441bf83770b7e047c030800500460094629891305321dac2b587b31252370460585f31b8705fc08a4dc18f3e1e8c13883b302e2059c08a42d185a21e4408f8ac09b7f074c30d82db01c21f126dec0c705951c2602e805b0e11323664686628783074c06f84190d1200f43e5886d10e22e0c3ff8833040e04241e082dc9b77106c20e82329b730df41bf8060962b1e3c3c6837d06fe2c525ccc78f0f1a194c0ab8b989b670de41bd8db29b6f0b646dac8330ead36ce2558061095e1e32673c4ef19cd36c60a5835a9b5f0b6456ccad9105536b61b882b09b570d5c123835c96e731bc1ad826916e536a60df8652825b04b43c18a189b4f0fd42778d7f9afe18fa6d2c7771b4704b450c4da1931a003400588bc956f069c55b4d9f8a72198c0e582f305ee0ec407d47198c561c623f0c32505e5058601987e102c111fe55a87e705b20b5c30d80d701b611fa6cec36b0b56366e1588b530a3536662fa87310f51365e0b580f882c313040b08aa484b70b6412d82da882313dc20885449b2b0794193821e9b2702b414682b0924b1d6c4924d91801a003c01b4d8f8ab6134c5dd47d58806063a083c6df0dde1f5200ec4ef0b11006e00e801b00022cec08388ec9b1b04246c5c7ff10e136265ad880897ff0c445ff4d8789da272a6c2c45307a6101a6c1c25f120536065a9851c9aff2bac3f24b7d8e0a2df203fc07f035a263a310c3f10889000e00186208f87188c3e14d7d816e147232ec65d0ea215026bdc1d3197535e61ea8d778942101a6bacd550a6935ce27f85610a5d35c62b285309adf12842ce46ad8ca6195c35684049adb13dc2a04d6b8232046c0a6817e9ad315ac3b64d6789da150249bc573126d31a6077856b18d135666ac85969acb1bb43284d5f8a1e0a943af45a78b4e357a6b1ca890c2629ea6b0c6330ebd357e09085889abb00f42244d5b82de02a26acc16f0b39355e0f6867a9aab051c04d80ca82870a240a147c38d2e1f0a1b4c6f50f25050e1b481429aa70d841a04c1b85120da460d441589ba10542254d51893e13a26a7c9730016003c00688b0961316d45844d4d89fe14ca25fc0ef05e90f4625f83d10465352e0ae80930251352630886830c85351e006887a9a8b003445d4bbf803a006c5df4d43880219626a0c0ef0231041e41287fd020d0d9e42183670343068455c4d3f8a0e15ac68144f389e602c428d4d3d8d9a1f9269dc611103d0fb603183ed154934e630989f09a6f02d40854d358f221e3c3838ac087db30541f687c09a57185c30a87c09a17342c6068bd789e213cc3e0460b904a1ff45ad8823109a2bac05b803d07ea34ac5eb860b089900b63ee81cd005a0812692c5731a4934ce2768a5a9a63) (ReplayFast.packedGroup 6 0x1e8c1ab835509ae05bc6fa4019850e23a447180290032009c0e7491b80aa016455d879107160eac1d685c905ae01dc2f881d30f3e1cc448d4c8f855a00140048007034221e42a48c73004a0584477802307d2045408b8573066221ec5ed89030ae2241c3b288fb01da242c071828705fe23a4471805700aa00a400c802706be0e2455d81cf87160eac1d682d905ae01dc07081d3039e12d448d8aa517b2245c695881e9577241c2768009000e00143d087a30e16135c2e886c71ba601dc443872f15751b1e0ef805700aa001c02c80710be605bc2e4835d0f1a1b1c11c43e9800a03b41f44c7380aa323a220c36d19e50686489816111de00240038005034223441f885710a3d0fc6076816111de01540128023000a323c08b83e98202302c0b887a2834306846c1892106c211020d0c91301da242c156805700aa0cf41c0836102c223bc47d828705fe002400380050f7624842b9890318e620ac5a68ba71a36210c15880b10f72230c6e083310f2221ec2d087cd07e20fa40d04c7382c223bc48987bb124215cc481836111f60e3419e828705fe01540148009000e00140138cbb039637043b2833110f6074c48d8bd9122e207c6ed860f0ce915264898009000e001428f40ed922605844778009000e0014639816111de15240768055004a008c08b816902ce37243d18928996315946a645499b96058447780050012001c489854918e715ac28f454983be0584477805502fe31cc2a4875f0052009401181170a66035448380050012001c63985ed10ea244c6ea860f0bea01dc02a8cb111f60ab40ef80571b6e21e41d583571bf60e226dbc28705fe0e343c18db68a93009401185490aa6045a6fdc7bb009624826fcc7b91185374e3988dd29bef09c41dd4df584d601da0d4c23906b5038e14382ff072e038c16c41a191d2238c00c81a9034106961b681a5055d346e1b78d1a98c30594080416182c2244a3fbc38906ad05860048007000a147c00280070012375c0048007000a0584630801682c3244c47d828705fe077c02b80550012001c002853901be05844688ded10ea13d42e98c810a8624a4438883305b20e2c1c687a30f4221e426b8cb10bf60d74038871b0471058647d80df02fa0a1c17f88e9003202dc27681050ff21fdc5a68ba7156a249c60782b105b2096c69085450b6616dc1b681609be71dac3b386b506652d4605b8b51181d110647d828705fe11026f8c6df18f1182e05b860a966706b43478b3287470e8c06d82d89bdf1aac32c4ded805200942dd8deb8a0214d21e8c0d707a137a63088ace95bf186456f4de790660b6a6f2c679123536762778d9c9bc730144434de181c6150a6cec0b71b3937560048007000a13bc2768dd495bf074c56f81df05fa0c0462988f6893b126c24e87cc9bb7002400380050c26184445b872b1235375600b85ed10e9374e39980769b8f1edc4614dc587320b5a6e1c7230ce936b645d8d838f76244a647c1691b8e05fa639c2b90f3d077e4898009000e00140ef851f8f7622ea15cc7291bc5077e15c851f11ee0a6c14c88ff11f6077c1c5839f12521e843d187290e4e17dc03b41df83be147c47b829911f60a6c47f82b91b06241c0048007000a1da43b5882703fe19f4353869b0ad6240c43d8917110e22b41858c7283bf0ae464785671206360c483875b0eca077c48b83f50012001c002851f11ee0cb443d832f115a00f44898bdb053223ec14d88ff071a0bf402b8059040e246c5e384e91b5a1d1c33a8263050536b63908ce49b0319cc6a0c6770e4a07ba647c51f11ee0a6447d829b11fe0e340048007000a0cb443d832f115a0bf415c8d83120e1d9c33e88270d4e1a6c4818917110e31ce01e83f5040f18440e98cbb105620bc5ce8b83109a1b3431f8207089a197c36f827509b631ca305c1ad0c160aca28fc2b900120014003851f11863186489804b19c92cce1fa8b1305661d446c0495b8012001c002869b0d6a221c630887a91e70cc43b5451f86e20ae46c1890712b6245c479851f050a374a4adc6a70a3d23ce47982fd05720c44477895b05fe23ea4adc02500463502479c51f0572002400380050ad622b418a86b511e5147e15c8009000e001428f82fd0eda15ac18888ac8a3f0ae4597875b03be245c15c8d83120e240c1fa895b104a2d6c599851f0b6a244a599c2b91b06241c05b88ef0ad61d9a57dc6150c2e2ae24adc75b03be245c15c8d83120e0a140048007000a256c05b88ef0ad61db4198887b06e224c24adc2851b5911063b386a71ba6245a1a2c4ed016e110460942d1823a04640b2817e8573372c4858913000a001c0048de1068a16843ad8055004a008c02c8ddb05720a6c15088b111f6302c168895b120e17246e785f10be623bc03b83ab02d21e8408b87330eca15cc44381df1206310c48b495b85a20bf448582b9054223ec1a28005000e00246ea88c31bb6244c6f082850eba1d6c2dd8c8f0ada15c443a8765120622b427a81df01be304c48b887110660b6c16c81cb07161e8438584d7086219dc44384190c221a0464842d192160ae415088fb068a001400380091baa230c6ed8c0b053622c44898de1050a1da43b5867d11ce221c16885bb0ada15c443a8903115a13d420c8c050606037c57d887103a620cc47982d910c60e2c48b87a10c221c2c64842d18542)) (q (ReplayFast.packedGroup 6 0x14d2414cc3d132a012c4c28c85105226426cac08b133e307c4cd8c2d134630f44ca8c85009626144c8811f0f1a1b7c3ac860f0112021c3cf87470ba219f4359897d083236546cf852f130213b41fa85410c7e2e744344d9f87b213026cacc1f1336022c4cf8c2d1346012c4c2808701121d1c33e8c85069626426c8c43b10562ba2051c0a30201360e20787189af7047408d8099020135de063853097ef1a3c0d68bf7126535b61bb829b06a91b8e3a586e29abb2a846bb420185ee080417a4d4d846a1b6a389c2cd0592054c3894d3585360b241b9c37306ea0182696c29d0c520b3416486530caa054c257871384aa018232ec2a70552232a2a3cb17124e19742a085470e261d4427b84f91bb9197658b89270cb9342e27f8d0a9a3318a432b4d0b8ac614ba27ec4b102ae018227dc4fb09f933ce1bc878e99cb1e443c6837b1205331e37b837f0f2132b634f81e30ce9312e3738c4a994b239c5034ca38efe331a650c975001a002c00788ca8c8f14043238bf49853028c6144c8f92d60034007800b1159314e1438de8819f0a1c17f82d6813b02740674c3f97e60b5c16c81d301be26e25f9ca531af628525ccc45d17d12df6028804f07520e021e5c3cb1ad92c56033806500d213ac28085410ba62622002c00516292d660028db2961700146dc4ad1800a3642564c00516f92af60028abc958300145cc43b7800a0eda55cc0051a692ade0028d2c9567001468c406d800a01b24adc005194925060028c3e92530014656406b800a01aa01bc005006d01be002806e8073001401c4921800a328a01dc0050075245e00289408957001425546ff800a1bfa22fc00508bd0af600282bc922700145f94903800a2aca47fc005158123be0028b0a80c3001403048b1800a2b2237bc0050ded1f6e0028ad08a3f02dc0be800915be042c68587db007d14460ab814b06b101663ad8058898312bc20343e98ade045a15cc4a1091d077e122823680ef052c09e40598e5619ea02bc62b0cf5015616582cf065a0712014c4ed1901009e1fb83ef156d00962a284c10a85008e0d581a3157100660028039006e0a14143828911961efc43c4009834e0a2c159400781be0412002cdcb0012001c00289130a3e008c00c88b100ae009c35087210f4201dc1d782831799008e0048007000a244c28f8023003222c45ac853907d2077c0048007000a1acc38d82b90ece18d41d8856d0ebe1e8c2f985108047314c012801911622d6429c805700aa00a4011800900b21e7c3d08ca100ee0ea426485f1070211a43c8856d0b9122c66298b5907d2245c00c81df0012001c002890311de23446f6887509ea360c4908cd9004a244c45885d30f6624a44ad88870c2210643408c05192221a4436870b174e1b343d08d9f07520c9c47f893310f5256e48987b3125201645b2895b099213a24adcd831242244c3d989290032015c34d80270e421e843a383af050523be4818009000e00146d683e9122e0fd45ac84ed003200240038005004a22c464788ef198a19f4489895b0d3622244488887124e213c20c8c050c0a1112647c007000a002401288b107d2245c5ac84ed016e323c43d831511ed323e00c8c73864e2e92629c009000e00146eb4bdb816e23da5acc009000e00144898df9000a0024003801712261ecc6fd892896671cac3d048f78d1e0fd45ac88f695bf0db40d782b69577106427a85d30a812476219855e923709e40d5820292171a0c20c83f51ab9241e1b0828911c123ee07b82fa91ef06b45998753162523ae1f586150c8501de03b801891d305f408248e387521e82420c72d0f3d1fde27a85d30a851b1e3098b12804f006401180270d4636522a4c4ed0a8912e62cb84d70da90fc6338855e87d30024003800507d236b203bc3af076201da1f4c0290012001c0028027152a1bec6eb420184da07c2012c01903be00940138325059900660048007000a00646d641cf8972138a00cc0191b9503b606f8d208033077c47d80570012001c002801907160e3443c87a116fe1e8c15c871b047205bc1ae401980120014003801907d2005a00cc9130012001400383f1110e23ec00c88f703be009401382cd065a21ec0e980ed065e22b406f82dd039e20b442088310ffa0b3c1af817d079204243dc820111860ddc47585d117821e7c48e870b15bd073e0048005000e006447b81cf11f50fc648988fb01da077c0128027003223dc16683f1121600240028007065e22b42a482cf0f72230c1bb8b6511fe174414788ea8a930e2c5bd43f18012001400383e98096375a0e7c28f10f2375c0ef8025004e0ddc16741a18ee622ca0b0c43b0c1e1d7a076c01911ee077c17e8c528033244c67280ed121605844778025004600240038005034221e42a48c73003220c440c83e9120e073c27683ab075a01dc0808117022a15cc1988765120607bc15c879f0ba2134c6028de487d315240b088ef0ae20fc20e7c1cf055a00140048007034221e40ef805700aa1e843d186c702de1fda0e7c019106220640028009000e152463980ed1216058447780250046040408b85710ae6241c48187a10f4613b46e985d11bc500660028009000e068443c854918e603b4485816111de23ec14382ff03be009401180e307d2045c08a85710ae61d941988907120621ec5ed8c8f1236230c1b880190f42) (ReplayFast.packedGroup 6 0x8a1a2c28706891af635e8c668b970a944a645c78b8e01742e5460b89ea211a011c68f0c15007e00f8022804f007c01343c1860a0f0242fc0331b7520f60188cfc90530a246ce434586060d1240dc30f120d110618784408fab1bf43ea45a78f06169a20fc3cf083d1fa63bf8d008f7b135c655473d8e4a32b20f4c62f03d1192e3be873c8c7b18cc6a640578e56015a31dc4cd1bb518563258d9e83bf06340ef4607813e365a2b7c04f001a002c00788868a432f2c23c44bd884a32a223cc04f0016003c006891688df013c3f4446d801a2aca1a5c7ff10c90b061928768857f00440dd82bc809f26340278c36856b0bfc60c404f809e1ef44c84209854e1d7a08fc4ff0ebd043e5a687cc814700f418c820881170b542bb408785420ea41794085853203bc19182f681070a6415e8d730022080203ccc7f0ebd01a605b83030561019e349867480cb06540f740539bce227a027c10f185a268c610805312d614840278b4511e220a44c0404f984230b44d1804b130a30f44ca8521009e022c3af805312d60214041806500d2019c4b786830696335c051811680d3308461689a30096148408f878d009e022c3af806500d20ad459087670a021cdc4ad40679842014c4b5805986622e92027cc21023e013c23782bf00b21b7c3c98079133d01660278c2100a625ac478804f053a019c236846f0582021c0f7896f0156014c4b58c21168a260431d829b185a268c2b58573056a26144be84ed0d1e0fd428e886115d618fc30889950e5601641ed892488df014c4b58c21009e0cbc14f846d010a020c0328115023a15ac0804051860206b463b8b4b1085013e0878c21023e30b44d1879106be1e3436f806900ce01946a7846d12ea0a1431b8051009e0bfc1c082a7038e021c4b788e11ba5021e610805312d6021c04180670662375c110446d9842047c4c68051009e0a6415083810f2230da234c18d038910de1bb879287f315bc298431f8a0e2d1a13dcb4d173a0fe20d5c38d18a9014e4c68053186d02262e88bc080f330b458089a280a7022457588c500a6265403c899b0cfe300a03ccc2d1346217c044889316ce014c4ca806700ca014402780690f1a1e4436f835f0c0e148413d8d4f070206ac4ba8287055e238403c896f0d6a1d9a0d5c06900ce01946a7835f185a268c044889316ce31cc5be896f035a06aa13dcc2d1346012c4c2852110be1e44303808911122ad4029899502060ddc0ff897912de1a0c1a58b7512ea0e341478c3e8357022c15782b7050a0a1c05b875f12ea260427f883c8113022408741a3903609ea044c1a300a626543088c2d134618dc4c6806700ca01a442f85210f1a1b7c044897d0d0218fc1f381ab09d613fc2808985131217ec2e9879f0e16324a044cc2d1346217c3c686df0a42265404480790ada266c33f8b1081130c7c42f878d0dbe2654308808901061d9c237846d13360f9c59c863e863f18dc42f8c2d1346148418f878d0dbe26543088089010601a433e8b110c7e01e41f3843708d1068e42f898d130230b44d1861500a62654308863d13360c7433f8763118e1ff446286cd0a42265c23c8089010623644be892b162218fc03c83e707de11bc23486b7081e25bc33188e5034607ec25e8b9291b3260430a8053132a184431e899b1256302231ecc2d1346148446c88290dbe25cc3b346159302014c4ca8611185a268c4cf863d160218544b9c67d0d6636e431f4615985a268c31b8089010e1d1c38d8c008c0f0bf43b4831916bd0fe6587851880a7014c4be8c2d134602240438b22863f140c1fc81aa83d70a1c16d41ab8a5e31ac29a4053985a268c61e899b0e4237744c68439183e18dc0458089010e019c02987470e8a1a7c36f896f063e00f4303867b15e207ac0f78015032a1d8c20388c1118a2d345c1884d040a06ac4b9898118120fd468b861492e730b44d1806500d2378c27f850112b717ec3cf41eb810e022461689a30e421d1c34f896f0e8a1b7c61e899b1bba07ac58a86410c7e30240d683e7130225cc14c8de309fe1404282850312b61e7a58acc2d134630f44cd898d0c26265c29087b5133d181e01e831f1bba307c207860712ea2c545928448962b103c6ee83f5162a26026f1c85f1bc614ba58ac08b0ec6231445f8b83124e081458a81ad192a25ca303c40f007a0c7c6ee898d183e217c3b188c5117e231c5c1884d124e1ff4102844b089206b430383e707ea25cc4c2898109fe10b4297863b1bc72b5c03c4ddd985a268c3458c3d1335181e06f8cb50c0e042258ac98d09fe2c544c24c1f985a268c3908c1f1336072c045869b0ce92f263908bc897370b6c5cd8204915f0a1c45741db901a076a60bc6110cbd20f615080650a0214142818c17107a0d740c982f305f60ca407d47e185321f826edc3db0865375e35181f50431375627a85e11809374e61e89949b97064c1ae45e981ba17a42a144838a1e120a30ac7510c2a185c25e851c9b9312342cb4a9b8d322a6a6b9c2cd01320af21efc3df086510de6b984369b831b843204db987ea25f26dbc4ed1925034e2b9856d01a536ce1ec840a9b5b04e42ce4d95924e3012580c089010e1b7c3708b00990b0f64203408b8116267c60f899b023e1e34377808b133e307c4cd811f0f1a1d646428c2d1346365439b876718d620a44c0856d1b3e))) (q (q (ReplayFast.packedGroup 6 0x5471f86a90d56101402f84a71c7638fc6ad86a90be21c9c71784349c7f0054205840900be129c35b8e3b002a0e146868d5b9ab638967128e3d951e1eec5394d0d8be21c9c6864e3b89ae38e603a8e3785061d1271aca7d150a276c50689f504070a1c1014e338c5e1d7a718c8ab14f2186453b47738ee21dcc5464e2f8c520a9c43e4e2d94ae176c5384d5b8cda11f46ad466d8b360d243c944358c9e18a41538015080a1284253859b09b20d4c21a866d033934362cb850108161024253845309b111fe22c84a708090e8623f87e707423432715c6131afd111620c84ed088a213c4044dc9835a0c3c102439d8a1a37221cdc39b073a2a92714c1d10e22197a703c00d1c0d2b26280864717c216720a9c5bb0a022ae43c686f5159205240a986470b3a2f8429a4e278e8a1cfc13082430d560a0a712c7b70f5e2a42711c7cd0a3213bc5264e218a1603cc2af4cb1818e32c270fc6230d3219d266ac12119a937e613681ee8a4317dc2fa846c89bb188c29041ed82de0a841ae84dd048e08e20f4c5f70bea38740f681e90eb60a8c709867a83d307b417d8df90aaa07a270ec2a5001607b459c4e1b854601aa70cc7290f41385e1d783b1001d3856299895501952aae3528421155532de0078429196d10963988424978b1c845e24e13885a00ea708c0f71bd137e647d82fb167237a46fc8e0f006d23ee1d888fa9c1334dc7044a9b8c462a6a707c42d0cf5383613287449c1711c42c24e0982ea135c1388e078016003c45c4d3789ae05d4138800c82f705ec69b4e0581ea142c2af4e038e6e1e32700c50b0a1222e2127c7470e7e093c1414dff8bee03dc1d880710aba19c465b855f0a1601aa6fec6ff0e8537ee216842f001600ea568c00f0016003400b4ab783da2adc2af444d8e521c9c56841cf8892073c2264df98c5e18b401b4df5857a033402d81c49bdb131c2184de98e621ccc4ba4de7808e15d408c4cb7996e14242af4de589da2b3a310c6d90daa066c11b449d893a18826f1cb7f0f421c9c4ba478b8f160b2c06289029bbb14045fa8597026212140304ddb8ac6320a6e9c7810efe285a6dcc9131b72374a6ebc56d16c1374e3c7878d0b862c2a6e0c2230dad36ee3c8878d1b731c045854d9f926618445c04ce18cea338433b4d9d89fe365e3dd8a4e8d2f1ccc3d045218d2e14826adc7931a9b0dec1bc80609a8f1e443c6837b1591351623987ea9a6b33944898d2d86f212aa68bc419159d340668086310c6621ea680c6d50db609ac38e8c1e87f302f41fc46879a02274c3438a769a0319fc34689d489fb29c42d18a64809f013c27e4cfd809e34d2672c04f19c9335e0278d2c800b013c0024b59809e2d62585c04f16152b460278ad09593013c5644abd809e2af2560c04f15810ede02783b69573013c55c4525809e149255bc04f156d0036027800c8017013c005400f809e003a65bc04f196d12ae02784aa8dff013c37f445f809e117a5a1c04f1685244e02789129207013c48148ff809e23fa477c04f11dd011602780448083013c0204af9809e2be2030c04f00c122c602788b08def013c37b47db809e1f6a03bc35b06aa05b403b4425884a19e2663c04f08da002c007800d007619e2657c721179219cc212846e995b1bbc36c4cab809e16f42dc806098d7031c0a781511b7a1d742984c678c26370262ac3111b25094e0278b0b0f1e094c1674c3f809e003c6a24c31809e17c42f98c309873013c61c85f70bea002a61ec5d10f4530e602785f70bea003465b88ba986f1e8446382fa895f1d6425784b10a691c4e02781bf1b5219542578712985b280c0e98a6c86e7013c1b94467809e1a8423584670ae60112610c04f0dee1b5a60fc04f001e351a4bcc14b12f11bc604c80f889bb05d437843bd882e137422542038602074c3418611035a190c4448893156a205c5b382d704060ef41574c198b7216725dac5db19010df6377837c974b1b6c36a826b046d0df60278bb50f1e0ddc5c98ba5197e28941be8b0b0946055c4944c03809e0034005800f10f12ed60278b93174a0cf425d8bb506fa2c2c0ab878b094624a2600c6d518021b62494c04f0e3624a436c87a1180318cc5e5c269046d2e9602785bf0b822c2c55e4b93809e331c3c643ff809e1bec1ff8ac096fb074c344866296bf1d6c3ac81731ab52d1e26683db091d2d163518674967303d417d4b25836a32ba591c01301f52c8639987a892f305ac4bc4b158e1a27c2587c3b1075e353a13ec27d0e892c263098aa296031b7c26d873e842f013c10b804495e313146a84aed89da13bc4f385ed13d12b6621d88db0f35268e1fa84ed0c2230144d188689567123421849a3973a2d3431f87870a31267e1fa84190d022f424cdc4ed01cd265e4f0828f13bd2656251849093230bfc61c498d943606b44e3498585fe0c3c4e2498182e20eca4bec59f0b2e052c09d4979813e04ea46cc04f0f4623643cf4975809e002c56849738f7229b24b7cb09147e16ac52e496b87de2bb2474c0b7062223a20c9c32706ba064c0f8495b89da2b3c3ab841d083620cc576494d875e2532420c5f51081253639787a0820b0bfc14380df016e05f457487df020924ae4ed8a37158e26fa483cad915d12396027800d001e002c46148d982e22be2463c26f08db013c23648478dc21c6c52a4023862a) (ReplayFast.packedGroup 6 0x18425086da873b06dc35881b70c922514052839d0f3a2e9436b8591069e321a1cec945014a06dc5df8aac86930dcc16741b7928a38dc28081b70f260de41bd83491ade01820dbc4531c6e25141ce83f9014a06dc33e87731c9639642e88501071635e45d2859d0e16135c7048353001e23943b886db116a3894307862b0ade1e6c46e88670fde39a456844539c6e392c4a2839d07f2396405281b70f3a17c45508ba51af21e347398e7687f30e7471b8e4b0a02251405281b700ea09c41d583a516562e946bc845d08a60fe429886f1164e18021cece371c9614044a280a5036e0e742418bf50b2e01b403783491af21e4c47286cf11721acc3d58c3e8d9f02944a28ddd045e14042cb8acd0d9e1e7a5d2c6d50db21d641a9859c965709c4550806c955b165c2cd875906a61b6a4a2c78d128a1ac45568e4b014a25143248e47036e2cac3de879d0dae397c11b82430e892cae7238bf5165604ec02d8bcb0dae1c6c1dc4aad814a25143248e47036e2e940ba87bd001e2ab25d2c0a5128a19240db839d155b1aa45564b2b8a1e2cac0054aad9aa62e9420249458f1a38fc0db80a5128a392c1dc8e3f036e02944a28e4b0a022ab447281b7014a25147258e3f0a022ab4007800b1c761e746ae8e571cef1acc45d4e57801e1ed46d04d5d9aba39dc2034e3b8a02165c2cc8d79086a38ea71fc0a504e2393c7248d5c928b0e1471f8e4f128a395c2cb87bd09ae36cc73bc05f180125161c28945001e16742058759174b017c5d24e4f84e232e460040a58f1a0292358c6a71c49029672786a7036e1ac40524e678906399c2cb46b18d62389272cc00b099e36b62878dac8d631ac41d58e590be239d66188e738f6e239272cc3ab0d62120c7338e5911ca1edc61f4e6f8abe155c2b586069cd728945468a4b147227dc5438a5b051218642224d5389420f542024bbf89420f546aa48ed93fe2fcc4e640a58f1a393c35380a51c4902fe05f80a886770a646b982f682a72efc47640a59c9e19240db833b07fa140456481530ebe029473688c28677393c353833b1c9e19243ce86b10be2397c5f0878d036e354c3af859d014a39ac15583af1c2e23946d087b5186139ae3248c951c1a0eca729cd5b142a304c4d54d538a1a143c45ec8c3117a1ed445d46b180e62f8471f46ad8512354a19dc1b706761ab4286850f1ca601ac1d946ad8b32165c0b68be10c9f01d41d9433b9c9e193c32481b7076239ac3ae850d0a1e00e401a80371cce0bdc2cd8435027601740a48145080a1ab4167845d0d62045c19d4e6b8ebe16642cb80a51ccd393e71b85011c9e06dc56481391cce165c1a4879306a2392c7358e6f1cbb0eec6fb807504ca3972738c70d0f3539be1d58e59001e2394736c7b9117939ae1d485011c4a1d7c1ec89411cd3158c4904e6797c20f540374e6585320b324c6c98d13c12c5658a89ee913322643cd4e6188322f42727ce371c96393c73083b89cc70f4c2184e6184ca09c403a8e5d9cbe1d12727ce370a022b240b684351cba17c43ce8e5f1c1a003c005813b00ba393a72fc45b094e13a272ece37159205b421a85010b2e12841ea8e4f9c76101a71bc78d036e393c72e83851c7e391435986b508121034286800f00be165c26b8e369cbb38941c28e3f1cb2003c00588e508121edc3598c3e9cb70c4c17f8a0a9cb317c42cb8e578a1a143c0374945801e002c4a2840a9bcb10646f24e559caa1df43bc8a1e9cab28943c08a8c886b026c21a4ca7994e288c3c08a8a9ca71434287806c9c9f09c413287451c8b116c253840c870f017402f838699fb114c1e984088cdb1acc72241b7836e19b4725800d19fa10042018e4f001939462a684309c9f09941388e4d89d21d12725c17502da2fd267eccfd1c93116c7204e45880e129c3a24cfd802a101c2538e408cdb06dc00a8cfd0cda18a43278e45001a04dc0ba859b17c212146aa4e45854e09b4118819c9c870eac1d6800c8cdb33f40db801508160e14204805f0cda1acc0ba800d075608c423782a71c4a10dc7218e450339390e3ac879306921672336c66d0b3604dc00683ab0ee71acc71244618ee6118267ec1b719fa1aa47214e4784e209a436b4e43836e33f422d83851c7e390a230c4611525391635b81c89c870034720c26504e21d1267ec01508121014314864f00ba128467e8e3f82ea05b42cd4cfd80220034237813b04d216743ae819c99330ec41d7800c95eb01d41dc4435828e04ea0dbc073036e01d421a83b88c8f016c11d447d993233f43d68a6a886b10d428081b700ea01cc00885f10b2e191c23e813b028e2bd471dc45d0a612bd62808015080e18a43af82a3076510d600a843515ea11f46aa411b8232046c0a680d08cbf186432f4e39948a18645214c2d985a2742717c5070aad356e50a84ed14252bd603981b700ea0ee421a81b700e600540088af5027601746aac6a9080910d60db801508692bd62f8859a886b0e1403a80731a1a0ee20dbc2a7086a140457a8435002a06dc359840700be128425385010b2e135c35a8e3899fb38c432186bd13e206b44eb44618ee21de454541b7886a191c1a481b70f263892162ca790e1a29da0dbc6470262140403980150be2343423e84cd080e117423086b70aae0ea4030817f0a620b146bd8d55036e33f221ac015086a1acc3538408886b)) (q (ReplayFast.packedGroup 6 0xd72176c23701420a6c17683d9095a14b4655837311f20d221ecc2ed0a0208dc14d8771192e0f6422e852b0eca101c166875f00be064435a81c487b31dc434d82ed0a0214c40618d77046e1dc464b829b01421acc6bc84070f6a30641ec85eb08662514303855a87b31dc411b82ed0a02325c05086b30f6a35e41ec840700be3564300807509ae1ad4141866c87b317442808d590a62030c6bb829b111617c43af89450c1e0f6445a8887115a005c31a88cb083232d443686cd16fa1ad468043d98c7a0f6264bc29b0c921d7a5f2c29b0ebd0bb61768be508121acc3b84be58d4e1dc24a2cb85064a39745f24771846e10dc57a471d9436271c50e820313f108de3b8869b0ee2396428089451ce61acc2e78d7900ba017c2568e770ac6165c2ce8d59192e180400880a700ea1c7411b4e778a02354c2984237846e1b62739c0a10ee239644a28e729ceb29dc4ea893313dd39ce28086b30b9e1e8c6bc805d18321e842f985f10e52132a734c38d140d39663b889451c5f1acc20449458d4e1dc23b9ce2f14b10b2616782c9065e03323b8c7711cb22bd42dd87728673074c19c425f84be2a2a445c9451116135421942f988da25d417c4e6589a610ca04fc09f006d334e6698a248b6b288c50c85b5142539760b98e5c9c5b38b45484e5d82d6166a699cd33149512e671386d68917122c25c4e598f1a2bd25f0c5990b3a17c45f04e5794da1fbc5164e5380820cdc10c4e4b94a6304c4dc4e4994aa304c4dd4b87947e293c4f58b871369391620c8b7c9c7f28544ff838d11d938f64fd8c05140d079e3ae81e705f538ee1478ace9c6f290c51d8c05144d38be52785b51475386e1478a0a9c1b394c4fc4e09813200da135c6d504d61b6a115c72f04561b5a6eec2a51c3535be3d48d6f0b2d06f60de82c8964f13b46bf440d881a2b2459385309adf13445f04d5d873227e26a9c597164e1672630ca59150a301451b499798b6265a5f2c2f505e600dc0f38974977f0e7c4fe4b2782de10d2550c3091cb6277a49ec11d127a318408c47b59af2101c25685968ee32bd43c686cf8b762f9226cc5f10be639d2265c00b027510362cb8e3b00e62f821ecc6351c320032052c7b913d5028605080a50a1a0f6433287b506d20f4c1ea8e5d075613645df879f0996003a1d2c6b3081902961d280a5095a173e3538770874b028459380a5036e2c9c05284ad01421b3c1ea83d30a1a1ed41b483fd154200542e7805b0262055c72e81a9874a0a840d44aa18a1a0eac26c800f0992167c0a585ce8f6b0f641ea850d0db6391c55083530b3e05d43da4bbf875617c40074b27814a2c9c5df4d27845e1b6a5dfcbbf0142029467988fe977f028436783d507a6391471284d987560eb400785f10e4e13621b4c17506d12e966938a5097331d6c3198bbe8d9f02943678b278b762bd63db8e3c955b29644fa8a0d115e26fa3dbc7b70f7229c24a2c5ed1c5d0d2614d83488d9f0294176c77317c90b7e0b88974836f23fc1bc8ab88143029417686490142391c0db86a705bd06de00a81b70f7a05d400744018a4e2e6216fc2df05da02944a2877285bf02841768649014a0b7c1fcc58d0f3a1b5216fc0a5014206dc1768aad080232ac05082ed0c920294256871b0daa1b5c24582431c9906de2868013091a06da050c6cf07f205d457a80a107f205d42f582de8d9f02841fc81750be20b7e367800e814302841fc817515ea02841fc85eb1cbe05d45d240a1814a2ab4293852d0b7a0bb420083f90b1619242f685f11cbe2c9c357876b008e1d7c16f817502d202841d94b2782ea39040058da10f7630fa1fcc3f90a1a0f5459380a499fb291c5108a8914ae2a0c4f984ed0f9a18641448d88990f05540ab82ce97970c8473243f987f2029455682ed0d4e2512595ca1501be26aa1fcc0a505da1924556850107f20da4595864f1cbd2cae28083691c820eca1fcc3af07f12ab617680a50ee71aa45f4459190ba1f32229c3231cc90fe61fc84530ebd0bb605282ed0b2205d42c68e4f0ee62a843dac4d7001d1dce17680a50b22163472781750ee616ec256840702ea1acc1dc81750be21ed41d94773895a2f946d980150f7a003a2c8c0a50b222cac55685bb0ee52efe054806a96570e145f280130a1a06da556cbc105d91ed61d883af11ca002c6d087b5187d16462568b2b08190bb62c88aad02ea0bb457acaf50c010bb655685eb02ea02942568d8505da1404293855b0d9e25d25d2ce4107712ab655686b3014a12b41768b2b8a0235e42038b27802606da566c7af0f6629ca556c591014a0bb44a2c5bb1c491b3e72f8e408b23029417685bb095a16440ba879d0be2397c3678e0d001e1dc6359840681431d7c3b889510142045a3b8c06d02020a7408bc11706651b3e2f8879d02ea383473a46b18c1e19ec718459185da1404052859100260f540db459185da140405284ad080e392457983f888a70a8c152806e87f30da45f0800b036f06dc2cf436980e605b45f0859e85db0294256838519fa39145f28db3081a004c286845d036e167c1b481750a1a0ee40ba80750c020ed443e82ed0ab50e7658585cc86f70a3c6bf436982ea1e742f88e0d001d06de0a5816d027502960528945036e19241b4839d0d6214041bd879d0dae0d3c3af437b8a022fd41a88c8686d30da41bc837b068e) (q (ReplayFast.packedGroup 6 0x1eec72b453d851e230429e8d8708752c9e53b8a4314a628c450386e107ea0a3c59349798b2e25e42cf4941817225026d7c0e1016236ba68fcd1f14ad36fe4ea89d70c32272c4e689d7138613b44454dab9432284c4f088e91355368e26884909aef2a04504833913ad35d602e84909adf295457489ba9ab329bc0be89ba9aab06fc5e545cd802a189c2e6464f80e6193a243c0730026121c09d859e9aa327f44ef8c0d1351349e4f6861113dd34461c68ca089ab135426883e500dd34365118a4914b22834276828f0fcd34265248a59181e27d2680c8ff0b7e09347264cfd992e1e8265accb51505332620c84b895330ebc3d144b986722a9c5be44858c4a1c6c3768485153212e265cc317092237625faca13074a32ec4fe42ed94860e9417646498eee192221acbf51bd605b421a496b84d232b42c68cce898708c464b8a0b07160b7c3d8867d1782307c2d088ff156227cc72d8a830c22295c52384ed14420a3c54487810876225c434882b1332257448f8cfd098625aa65ac3391415325e1d883af0b2a14b2445c781111530de1508c368a7b22fc55a88c50d9a230418681d3051e14f203dc99300f625ea61bc3a91bc630da637c00d001e221257bc3a90f452b266728af711fd0b7e2f682df1591318e6318a2e960f004c248445794e6283452c8b07137d0b7e283892908ae16543d1872905bd318e53b8a41026e29424a2c8ff0e062512627c70b0e5215bc006800b001e2b4445a8237110930fe03980750e4e0ecc3d34c25802600541f185cc862f132c0078316983f380c3cf4ac98a0e17b449485950f461ca4564847c97a316543cf8b598f461ca41d888e4959317b40b8816d1592167a588c9d306722812583c17d000d2b2622b848295332f042f884e8890b017402f8484928b23fc2df82811c99126e02d849a925317b43cf448580c2121449449418162009a47cc61111f124763ed879091f32c44013863e91971d5461548bd8efa332245dc14d029e0b2a45cc7451aa21b62456c2a706b51e5614387790c2206b41808c5d0f2a225a44ac26906ad222e14487e6910f2d5c5fd47b18b76244c667878d12062d0c0a48ac91bd51eb627689fc8f57003c6d0471f88be1c7c65c4795973a2e9c684843a8e2b309c154875e86f30de41178d270eb60d6a368ca150512279a367ca19051227aa03dc08100f6260c20c844a8cbb002c60f464d8efa368a31ac1d10e2a305a234c24508d1115e2af84570ab1162e31a8cab1ae9126e28080c90b15111e2238859093519261b58289067d138e30e8dbe89371124225849b09c518f632680168c6b32ac5fa45cf850e278c72289c28b2b17c4579458f946e106452c458b995614d2296c00b187d1366150865c89170a1c6e244838c76157a23ec00f12ea2472116ce05045909f63868c90845b02842af41b798de0d6c13482388143189c3148036802f005c0db80a10f4608c200bc017095a08b413e445b8726334a204c9cd14a629544ff81d30cbd1006699852c874b272c0e989fc845b06dc05087a3045908de30887ee836f005c25681b7046e09f635383a4846f005c0db84ad014208b420485ce845b005c2dd838483bb28444e48a31067227ea0dbc231002e2bd447f81b70be217cc72f800f0e5209f20dbc017014208dc0ee81b70d9d077625681dd1aaa102a0eec58f0802162c655822d1b560aa40ee422d854e08b41ae41dd80da13640ee4017802e116c1ea850d0b2d117622e8c6513e111766328c7713ad116e3c6801701420e14204c5f10be61e84394800e870b2b3454987b914e90d666498a76869b28bc5208a511bca29da176c9fd184a26ba139c38d143508c61188a910f6629c2118c7b10f7629d2104c9e5035a272a09bc4ed180904c61848a98802f117409b8273046e04dc3c6845d01420f9c1048d111b5a356409885f10bda0d3400b4131846e117409b83e705da1e341048d111b5a0d641538e330b3a04c46ac80a10cfa1a9c35986b50b9e017c118838906a908c6118819b001a19942f58e3508fa222458b8385150e28e452d841918c50e163d68a6f185a313c536420981422b540508237041204dc35386b31af236b41acc8c30f5e22e21a6cb7f00190d265048a55068a26ea00bc8b71186005c33e86a70d661a6c44288b5110e1e8437084190e162f42139c5970942173a0eec921128104de050823708ba04dc0ee8273069216741a686d90f1a1c6c7124349870a2d6457a4273826e1e341398e2483bb0d243ca8359090622ec46187ab03ba22e21acc34906b236b445e43598b2a0d6436887a11c49082631e859504110d26153889484e71174324848b0e36397c25c4209854e0d220eec71b0f5104de3c68e250c6a082422e823701422f8409b84090d6e35e4686800d0e5208c40ee827f04e5102611b845d0c6a082420482ed01421aec22d888b0f1a2f8409882a709b21ca4118835504fa0e22445c45d014235ba104c649041218d23b8c4c909ae1d12104c23708ba082231ac45d046e399c6888dad117633946e34409846e0284349869d08122dec31a466d854e38ca31ace2516b21e522c9c4d309ae19ea22ec50108ba164c717460794fe27744fb8203141d164e353845c8a5b2a1c4ee8a3914b6283c1e089c088bb1e3405082371c4a143c3ae87a3117a164c58384d887b338f44ff4349846a) (ReplayFast.packedGroup 6 0x22c3b3409d813a06e63dc8a18813b07cc0a3809d06ca1ddc4cb80d117821e7c39487270f461da41d9833102da17343ac84eb0a1e14345f7806b03fa06e414187490dbe1bf41f085a10f12234c41687f10c3235da0efc26b03be1b6a0f9c1f307090da61c689a883e7051c068879f0ece1ca439385730f460e2c04e8a131432285460189ab076205644fc810513c102763d1879f0e4e1ca42da87a3028e03443b4879f0e4e1ca45e083b302ce05b45c3809d02b31e8c06887690f3e1c9c3948bc103fe07cc0ac87590eba143c286806b037623bc323819c82b305b41b485990b3e128c24886270ebe0aec32a409d994e0e0c1b283330b9a1d64287850d013a01ac0da88ef0ca619540ac86df07ce16843c488d516b613ac28c45cd8b32167c251849110f617325c3c7b9147d2c061478307187524ae52989ef13aa26e451884ed119b0c545ed463f833e2c4a241ca310ae626e20a3c3850f4616543cf872901a21d9c23e876905fa0e2c5e08e31194e120c5118a85149229f45ac8a59141a13b414787e50eae1b34419814715d20ce44954483870a1e8c2ca879f0e5203443b3847d0ed22f047188ca709060c9419687b9147e28645368a4f140627442768517851e36d419c4483870a1e8c2ca879f0e5203443b3847d0ed20bf45e08e31194e1ee45358a3f143229b453786cf149e27ac1b286e109da206c3f389d110b6233440e8331170e1e2428b82b088fb141c2b3847d02da05c4241859e888b0944030414789da18443f28aeb07ea1a0411b84450c7e1c2c58040cd8136051c0664c1f8d06319a5dfc61116330fd472f495f941e27ec4ff8bbf140916ee5098a41147618442dd479594d628fc53a89eb13a229bc50187738d061e52292c4b109521d22261c68913a50346261827b0a4a130c35384c30d6a034239bc9ef13ca27b44f3899b13c518265278b511369045e58c82b4814f029c43d40d19c1209ec26186090f3e1e8c13886b300962f0439b8af3008e307c3c785bf0b820d7c3b983b31302059c0b6887b01a2257c3b2811692bf1dac08a857690f7004c2878da30b3d1dce7188b0f0762385c64c831712ea300c00588d10eba08041448885116a21ec17e881e8c13130c35386088c7703d4100460989861ad426186b30986182461f8e0904f618ec3b985c10ad6240c3c7835f1c9a38f44cb86111c5e257c3d9802393ee28e44ee80231381257e4e88a2d13d6257c40f460989861ad426186b30c12393261fc4c30d6a30fc726ca871a7f1ecc5364c3f8986393435984c31a7e141c704827b0ee60edc2e089030f1e0d7c71e86111c5e397472b89f7147227744e08289187d395e29c8e571cc21ecc5f34e618f6627444f58c3f1369397e6c485189caf1ecc3674e4d89861acc304c27b1c1219f471e8e4d1cae1e441db878d06be13ac36f87990c1239765128b158f662862304ce551c5e39641fa8b151cd6182453a4e599392206c4f14b158c220fd465c8e611afe0a2458a4e579c7a16842e08799120631e2726ce3d0dde333c3c785a106be1e6271eca7f185f1ecc53547998c2238bc71a87991ab628444c68c2e9c6b27dc51c89dd1a6631f23ccc7990f4b1ecc51647998c220fd465c87cd1886106442d87990f4938be5258e258f6628fa704c27b1c072ac447f8dba9a7b102455388ec8fdf34f43f74de587ea35fa31dc5070b32165c31d8e6e9bb334244df4dc79496296c5a889c08c7b219c31e84088bfb18a42fe42bf853a0afa6d0ce091271361e1fa8a3899830ec44638975163d0dee1fa837a98df002c637427b84f62f041c2493d818e0cbc2b8893c8fa31f4444b4cb9939a279c1878289103d30fe18a881e97a30fd45e847738a0e1dcc2ac427b84f60e125e8c03d073e0c2c1034bbf8bb6310a593c28915fb0d8440f4979802603e2423cbbf14251dce2ab863b12f116f6519870d14710b161628a7e886b29143868a4a84f7130c35a86a70d6619f43d182df0b2a1e7c38587290e6e005c13d8501086a16e42de8317076205b42cf84711542211c50a8a590ee61022550ca6d15331ee454248479c62211c4a2463d905a219c31e4945944628dc4ed8cc91419211e7188847112e1dcc4518a1f15fa286a423c7b91cad1dce44b889f114620cc6bb8afd162109ee261879f0e521e8c2ca82df0d6a1a9c359867d04f62f442dac3b11932385c0058e6c84f71c2c2da877304f516d64238e31194e25143aa8a99143e284c5118a11143616d437080e6953316ec1478a0d140a27ec65983f51cc1211e7188ca7143a2a045938a8484f71c2c5148a5914762944204884707ea09ec44b494590ba13b42dd8d5a90bb1f943ab86cd106618f63f781dc8b77289c4fe8cc91395130e2618bc1046114f642e8c4c89872bd4118863d0d52130c57a85bb0c7a1aa4718823105be251433e8a99183e365c47f8ab11982265c3b188c1174e1eb429e8e748f5b1eec50c453d917e2ad44608d770f0214f43d6843a8c7b08c457a89450d7618f455c86fb0e0a1e3457985c111fe13a412682510e8a195c39487590c4e32e43d145bb8a0216ec1db49458d6e2512382c7050b7e1e324a2caf504621aac4a284c394f6130c3d149458462251454cca9915e61e8c3dd83b11c2e36824a2c23105be365c1188af50d5638c433e8c1f187e23fc4a28ab10e162a843b188c50d9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e84567886904ca09a46538b9d18ae22e261fcc63136e21a45d38bfe98770ab43c68ccf0dbe206c6df4aef86c20a245ff89331349241666786ef0e3623fc1408740834f0ac42e88a49042e290471785f10be6069c3ca8059144e272c5ea893317ee208c36f86cd0f1a1e3c6278d00834f085c5208a3f14760ab44d781a70aee289c3b384190d021ad44e5820912662fdc01e88230dbe2e0c42686cd0146112c627827584ea33e20d3c9af02fa0c4410b8a4106c2250c4828a3b051210e43598883139631cc4fe826b0b9a20ac4188ba70ffa20646c982af0212304c0d3803f09ee2bba441c9331036209436f88830f1a1e3c2d088ff0c1a093467d42178d4e085c3b347958d661e5247cc4f311f130a600980150555079e00682a31932079c3af42b1856206e260cc7b914592e66692848485630d943bb82890ba22e64353876905fa2e1c5da84ed0fce1d5c567881d1066106415880b717b63494662833103b92f6e3dc89b4979f13dc20d8ace97331ddc1448b87176a13b43f3843b103a2e6443487b9026e29ac5168933158e27425dac7b9149d2e661b28289103a1ee45ff89b48b6f02e42db851a934702e428d40e1855a0274510823114e2291c5e080e0881b140420646f98d02268a31dc0110c7507a61d781e883db05d40f643ff8d520ffa1bcc6f906f108de340823695d318c45744b39854a2ce25a3c72b125218ac59988030f3e17dc237867b08f209a436e8e47094a2d1a28fc3110a3d081e340820696e71dfc676440d881a14ba2e7c7530b9d18ee152863a836f0a6c0db41e98e6607a20f6c07103d9094e02f8252964b0a6c5b94b0f84e2330231ac6830c692ba63ac8b98957318647144aaf8d3a32ba38fc05b0e3d08b63ac822c932318bc62247d58cfe1d8a314c62916491dbe2808c1888b70cf422d473589a63942304c6230fa90f562a98c2885730f5415c404f84aa013a301c0b90b6e34c22cdc7ad144113161d8831681c302744f98a83151218643c0828914ae13b43f88839087620ac445881d10b60d844cc895d123e131472d8a0b1a360e3407180cf1322256c070833f03ae07542ec8603044a0fb2262cc970f4511fe37d878c88cb1eec51f43e187161e8a1c9ce4b140d09ae51d89af160227f2053c3f503b9008e0118a7e813b09ac04e80d11c06029c3778ccf0f1e1684483835f104e0884662876905fa0e4c72e43b78f6628921c9c85d05120f82110cccf120e1e5466786ef0f1e23fc7018997120e209c126825106be1684110885d130a0f82110c74904420bf41f042218ede119411040a7813a03443b38217014e141c4138907076d085e55c86fb11da1e3431388ff04a2093454a847f0e91029e135809d01a20e4c3b482fd198a380c10b85a10b7e170447f89030f1e0d7c126874117521cd4053807104e209bc07d82fb050a0f86717885d1b8e1ecc3044393813a03441c983e10f2a241a1f0c78d076e1e4448187010a1a05243b4859b07c20cc46d18075098a093a483c5bf0b8223fc481878f10f709341ce47958ae61d9a2ddc79514d90e4e04e8e0301a20e4c28388270ed20edc19985bf0b8223fc1408903073b1d245d484e887270274701899704d603442dd845b07262ae437d878d11fe1d9c12682510aee1d2422c8a948727380c3b082170b42170447f89030f1e0d7c126825107261d045d4873504de086c17e8e2f073a2172205c7b3149d085e3c683b70f22240c380850d02921da43b3840b0b360f842bb8bcf099a131410b846a8b77286450a8d5b144a26ac5da89f8872721744c285bb0726371a42ec9eb0f6627da2ddce2f130a0e766e380270f6613b4527426b813a1e7c3d1827101a2012c5e08e030b2a09ac3b482fd198a2c3c70b83b119322b44647800b180615bc00c88d109da02dc45b83610c320ac4445881c84d702747018bc1009603443b3876905fa1e7c3d1827107161c2c3b08997076605b41ce875909d623b42dd8907004f38c401389fd13be26a4504836111a9009e718885d004e279c4d389f110f62ba2013ce3100360d84557826b004e26e2557c36114aa26c446ac88b103a2ffa013c26b1b5e26d44b4892f137626dc3c0888b12b6216c40e86031a3a210c01387cc90bb28ec4f289af11aa29122ddc2fd066215cc2dd885d143a286c4f089f9138e080c1fa8a1091db1c1437d8ac090bb265c71885bb10ba28144ef89c515fa27ea42ece31132e23b44f789e713e21e0442e48ed9c62265c1b08a330f02222c3ab881d106623b442e8e74946729e4519881f13ad217642e875717aa20cc19c89d28b7716ec52149079426286450a89e1135604144fc48d5915e21ee3c08db48b9b2abc51d439d8b2a2f041db859f0b9a16fc2e080a70922240c00a83e3073a1e3a23ec47d0ecd0276068809d0ece0e1423ec79f0f461654394847c8dfb283419c89da8c8f280c19c89d08b6b13e462343838376335a135c0b70606241a10fc1bf065a335c110821f04fe07d20f9c19f0569051e17f8307134d02761c281f3013a051c3cf87290e4e2d640ac88e483e70e1404e8a8514e6051c0688a2313ea0d8452c8a4917821e7c3b38ca715161ca43938b590f461da430c88e5141a34341c582fd02da207408288430b9a26fc0cf87590a1a15cc0fe409d92e60e140f980d1013a1d9c6628576813b07cc068809d0117) (ReplayFast.packedGroup 6 0x263c3f545bb807600dc2af458d860630aa1dcc0ef06522f5c25f42f987720be2110c6471431085e37e8a22813b223453c8cc1013a17ac1108997070a085c2c688271c621c7c2e0890712061ad43c78e3d0b7630c41af856b0ed60bf4717885d0f66277440f8a388e3f141c3c8878d06c6240c0a4859d0922004c00a83e3055621f22f7c6b518cd163653c8cc1013a17bc2f58ccf11fe163438f8cc98f561ecc70342218442330453c8c73104e34bc618ce2f10ba33245128c3114e9332642e8e2f1c7a1ecc50c8a6d136a274451686cf06c20c6469d4895912a0d6a660cac9070932e63a4873f04ce0a0a657c0f712e9325e1538d6098cf0cc46b44c57865e35a2623ca19147e26d44f5836117fd3116357821e987f28945258a7513ee30c6144802297e70c9c43149958b3e26542cc466185fe0c144e1438985fe198212ac25507112f5e23782f6976300dc01c82f6966f362460648ef89da2cda0e0c05b038223ba3dfc6af065a1c4a26cc46d001e25d465084d90f7d2e661998768971b1e141c2483f8d4e20fa5b8cb7f0b2a353c5b4c5f315db0eb43d1448b93960c3c4fe83a509152b2e5c38a48953f2e345ab8bb0953323a46c58d2094f31d840138ac914f20e120c9c2a105ea064c17d4a938d662a7a547c941055d29e63b0802716fe1654482c90512d717cc3d2490596fe1e8c1d6890511c925163d98a4a920b2dfc3d183ad116b1ee43d544db8eee1df4549408b89b61832013c08b004e27cc45a8e03151d23560be830716021f7c00348b581161eda41fc6251ac91e6644b8b7c869315cc4db408b804e22d401387990116009c1a4883f111b380c1c2483f870a085c69343498c3202742e885f10be60d2446a888d0e9b1864307883f120a29543a68ad0907f184441f49058d4e0b543a8860f120a1d3450481f91375241665081f9191d23563078d2713e21d346a7408b804e022c45ac9ef14da380c54c408b804e022c3ccc9e11432380c070c7b91445022e013808b01c11be61968aca845726dc50281f998263164580408b81160e14701885c811702742e885f10be6022c70188f512e224d44f38aed1a9e38643948603071625ac4cb89df13e21e040fc895b134e0c1402c89c2811702742f985f10ba208ac0ff888d0df21e640ff808b0d4e29444e98a05199228ba446c60312ea11b458f46f98f32220c5da86f918311e663ca86b30ed20bf44468a59124626744b089db141a26fc147838d0f3122363bb8bb509da1ee44e885171405220e4a28a588f33074c06f8c1d12b508ae4f587b913e9038601389e5170e380c5244027804e2a0c3cc86191512184453d860f01c208c46188af50dea08ac47f8cce8f33009c5238a7114ae28840708a8304621ee45478c31051225744cc891f0ba21ca467e8a0b1cb60e344ad878115120fe64b58e18868b2ffc4e041b997fe26da013c0e1004e06e4536834506921e621a2c1b91541088610b8384837306e43088385042e38f20dcc2210be617c42e88349068a06e451143458c321844307834507f21ca470c8265110620fe41f8a7c91071a9c69280e98e8e03a43a043f98016003c00688b7173222121a4c60f042e38c438d8ccf0dde0fe43d043458f4a38641d78349068a29621a4ce19075e0d941a4874d107f1ee45354345937e28341b083448f4b1eac3dc88e4844317cc2f886110c1e38e452082210e9b315c70c402781c2009c536874d0f331ecc543474d94a617cc2f8856f143a0d841448a6d0f722a145218e1907160ebc503810505fe26e410b80590f2a29dc4ea881f14611c7660789c08e2f27046098a0e8443002c00782208c070ebc70c45bf92662dc419c44158016003c00688b485630c444d442578662218a110c00d11a1069e35c8b68804f03841588027142a288c5098a19042e397450d85f10be6300c70c838b075e27e408289ab0f2a016450883f50e39009e07085d1034e009c1c2840b04ae1e5427682170512105435a8c7304423954567841908bb1e9451c441586c20ab471e845d17aa16843cc425784ae102e2058a5a84af0e14276828906c207441888bff16a220742d0888b0fce333c3be8a8c83a326d40d1c7b31381009e07081a705120ac42e882ad0be217cc6228217004e1e5402c8c470be617c42e884ed042e1e5c14483610b7e29ac48a898f18c628bc4e9886910da1064344830f169a2e9c21d884d0d9a324424e86630c0611041578781182a07440fd888d082a1c5a013c0e10ba20ac414481a70be217cc6228217055a220c4848947149e2b444d8836104ae1ca470c831102fa2ffc1c583af12d620745d389ff004e295455a8835107e2fcc3a680cf067e0f240ea822517ae068a441c5f30be2174410b828906c2220c35a86b30b7e30fa441c36109da0a24156876905fa24141998883199e25342d08b51191d220e1b082170512220c4db88d514f1220e1568aef103a222c6df8d59110629ba482c76905fa085c6398905004e0e2c70c8d10988b29cc491899d14b2258447287290f420e2c1d78a0d020a0bfc4df895b0f2a329c622862518af1bb47234c4794a230ee5148361197116fe5ea845d0b4216fc2e088ff188613a448189c90f1e24cc12688230e8a1b34627445d97aa0ab43c68ccf18761b7c4448e5907ea1172622ca5911ca29f451b84ed0e5210641fa8681026e)) (q (ReplayFast.packedGroup 6 0x1cd2082ca71020a291a441c62f03c2370a082ca57141627cc08289bc8fa328d41fa8a7a8f6b28fc5548a6a8f3b1b345d640678c46019a2eec5dd1bc11a863c08613159d1a2e34a86231255015e00b847d0c561cbc2f985f10bda09b41348c2b00ae1b743508ab287f31cbc1fc417f8d3609b41328b1d0cf203a422a8be2829b1a2c53b41459876279a02ec0470bda005c2ba85f30be235ec0bf8145029a01740a88de70b3a2c1c605476f934a07e44e24765976e19e239ac61311150ad61af82b483c71a940f1459f94da28fc5168137149d0fa651f8c4d149d04d60098134862f010c1f44135826a0c5a212c1e508490f6e1ed859e8e13010c10e46f38e421a7433c407f92e201fc4b6427384e627b2266c3370435120672d8a9713e50f6e26683db132904ee02e848100d604ea342c1bb1a31001e0be8307000d1996545861314f916e621083e484e728141398cec8b1718b4317806c8a5f186c5e744d986460bd2265c67f0d0a28ba09ac13513291316316862f00d5005e00b87b115e911e62f885f308f1121e345868d13910db61b687c8802f375c00b85ed161a23646ed4017890e005c262869b0e4212343b341e383c619e2246cd5b0f3e1e842f983b304da123461544c5802e165434d872116d22c0c663448d8cf218b439a4487802e140438484870c561cac56b8d5f0cca245c24686031249121e28080170e121bcc1948327064a121c31186951abe359401c44878de6005c28084c51af2136424385f10be6398c297805d0ede1c54265452f880e321429787331aad121e6bc87b5090e385c3d144d99af2140400b870905a619943168c850f6a16e42f885f31b5a01b426c44c5864a0ca400b87651ab61c5426285f31a39131600b87151ab614042c587a300be016c262476585a6005c6ad8b6909b21c561d786968de71bcc3b44709854638ca379c69b002d18563098bf68b1714042c5452f8be217cc007449b8c220a1c5be81ad0fa112166888c0285df02f429942df9af209ec36c4017802e1ec42ca8dd70e362f042f982df0d6a03a413f87a485bf005c5e085f30b2a1ec416f8b7f0f490b7e00b871b0f422f042f985950f620b7c1d787a485bf005c6eb84850e361e8416f85950f621404206826904ca22e436f86f308be32ac13d849b0a5e14d4055857105de1d9430a86111105185617787650c2218540528e588c2b28544fc89c714221d344d5427b9af2185436e40178b2a005a0acc57111e5005e00b85010f620b7c0ac857111e623c43b3876b0d4e0bf413d8b6916e21c542b7800f001a239432e8c6f00320dc445b86e111c109ee16f81590ae21d9c3538e3111e633646eb87b1002e09ec44185f311690b7e16f8d0682b31ec400b81590e120ec43d241598f62005c48281588e9b014c3aa83c082b31ec400b8501081a05640ff863d0e1325ac3d1463d87661e740b6859f184a26520acc017081a375c3d8863d0d4e1da419981590f4617442f9856f18061d34384415987661e740ac463d802e103438587b1194e375c2808e310986220c38485f30f4603441c5816d0ed2167c4ca82fd08e20f8c69e8aa10ebe18f414288a511a632cc60c8bdb0f72014c4e848d38d821ee453747098ade323c20a8ad11942300c32e828f00a510363cf87a10be60eca00bc7b11bae2dfc39486031c3224a413280e90d4e1ad47188883002e15c4478840d0b7213a472086df019738c460c80a58f7229ac4e88a1917ee27aa00bc7b11bae2dfc30187291252386413280e90d6a1a9c718888300e21404052875f0196005c3848c9b17c202ac1778c19176a1ee420c8a0313a212e450c476594d626dc5028a1b11aa2942177c9b914da294c50e88d5140d005e07485010e8a005c2748535093e354a065c7b11c62220c65382ee814b1ec435a86a71c62220c33e8ca7184e35a405280cb05df16842dc84e91c821b7c4b98d7511a61e243dc83651431032e280852f0a6a354c3b283e300da12441c38966814b309c3d88e311106329c06585a10b7213a472086df014a0bbc410886710fa19044c68d751ce9029646980a506e21e226bac82d0f720882441c8831509032e28085351aa6032c1f18d749aef39d450e4d698c2a005a6b2c3fd19ee1d9470a4d618ada1ae43b34be18a022f846f54d5b8be21fca6acc05308321d443e540538832074c18580df00a62df268ec69b1a39349e218892a838707f467b81c300be101249ccdf51271165e5098d5b1422286c50f83f51c55121e2cf85970296121a690ccc116d2330423e869b16fe165468ec721198d314e62989ec9a1b0cbc49b48bb917605fa680c46906b533f6434854099f7134c26b867299f3099c131867499db294450288af136d335e52d89f7141e22bc4e0471d94961c7452d4c5394822f540dc4bd380ba2f4a618c50d0a1e00e2615c92b08de2be433a4039807200ec33b45bb801e00342dd4bd78c5a18bc2dd4bd593da0a1c5024a79949628e44fb89dd1382233453f46478e96191a519c6131c6924ae33b88c70ce50ac60a382b0920f106462945bd8b7a28c2261cbd5098628ba43eca51145e29dc5028e4513a5130e2618a768fd7005467b474f8d4e2e6238fcdb70dfb24ac53b46478e9e1de45228a3313e101a614380688bd729645428a37137e276c1e08a0c88fb29e404e85ed05be11f22e0c91512a6) (ReplayFast.packedGroup 6 0xede0748965049d068e47383b7064a068a0b3c32f053231a425f8167117518a63118d4119bd00e654d842d03ca1a643118dc309b22ce401c82a30aba18a465742bb941e0aec52d496b9b3a14c2387c4750e1e1b024b3c5db0ba6283c00b8a0092cb13a402f8282922f089c19f410f821e21a242cca03136a2c0450c484f8c5e13142c5806f198d0ede34d82c1076d1b1e5278a590b4a29321dbc1ff0b421a6c1db8dbb0d8e005c47387211bae0bf41978d07109e1ee450189b514ba293c27a885910e220cc5808a1916fe2dec3cf824f075a13242f64859982617445b2484f937e276c5398a0d14ce28dc52c817d18ea00f406f8d8c8d8f16846dd83848c9b18b41e98d80876f0edc1e783851c0625142d186058f6629a21e7c5a1002e36ec34b43b78b4202fc51f83b7002e239c34b8a5d065e012c3fd8ccf09de245c50c43b7817e29ac51f8a0313a2262c48885a10d360edc1c28a750a72315c7018b1d0ff6333c65f89b514ba159c5f38a1914de13bc2d485ad0f6a00f4347828f0c262ecc40486e5109e01340e7c859039d068e1db8385163a159c47382fd017e1fec701869b18ae14e40d18a7513a226d45018a3f14d6193452e8be714321ed4277803d0d1e0a3c4468e5f10c2184c4268a6f1b0611220d1c1a31c5e05f43d989651342277453f8a69144a2f7451c831f09de12ec01e851910b62184432884515d621343ff8d150892042c0bd860509be103c05785850e320f3c546801f0d8d223651f87b50a310ede05f83b7070a1fee14d8ce506ee1e3c4818c87029634021dbc88d0ff634341c28e03197a07441db8a4f140607e450c43b783a20edc65e840b03f224ae3d98a0e911b223409548f7949e13b451f47fb8d360b5434d87c38aee1d9a1bdca51139a27fc5148ba50d1e0dea2cacd33002e04ae09585951475116e669845b1ab91efe65d8b2b05b91bfe4ac8a4c8d1728dc1fa8a7c857727040fc8a24817f0aec1ed8721017e06ec68986fb07090aee311869b017e06ec32a829d0f7e2fb400a876708a207f46838ded08621c8c127412b8b2a1fea05fc623017e1a6c62882c102560f743b483d317b20aec3af40bf8c461a6c01c829f0f7e02fc160876702561a2c2b6845119ba1bfa345cded08621a2c0f78dc28dff1a6c3118039053e1efc160812b0ece0b5405f857708aa1a2c0f78bc907091a2e67c8be28257188c6a083da81e70f6c391868a817f1a6c3118039178e04ac05f892b0016231c2138cf901d102fe285869b0c462f1c14f87bf038201c4079828311ee02fc3e18bef1bf904ae34d86230072142c33a86770e4a37ec07980bf0dfe259a05fc29f025602fa4b3c6230d36109c5e3829f0f7e07045f78cb886970d2c08548f781e619c40f78e2102ea2e12469ca030bae280245bc7330de122be3d98a028e2b158c04c87150fa11f7e4f58a0307320e223bcc7790ef6298a0dec1bd00c11f462b184ff1b1e2c3238ac56309fe1c54399c07302e62eec6ed47158de203e429880130b86101a382c6b51a0d026627f85331c2a02640098b0d1cca156a177c5710a0a0bba28ec51d016e01644e046a189fa291a34bc96f14ce29cc2d18a488c0322bc3ef80068bf71a8c3b445f382e617b22f8c6a115190f963ad875d07c917b62fd80170c01176625885c8823b165408e851a8b2b13bc2768a4c823b25bc2d18a6681930324197857118d604721aac28304c209941aa42678b76194403a82670b2a1cfa2ddc65117521d242cac45917dd12362778a6888f306b43e988f7016202e457d440d91ce11f21fcc31106e216ac5a8431f9496361c53f417f8fa2291a082c6991b5103464d5806913c1015e007800b001a22da013c7330f3d005e00b802701a211f4599872b0c561e7c02b847881a303440138bc10be217cc29640d195ea009c1fc8bc0804f009c28385ed0f3e1e8c138831f0b2a16ea013c017004e11f46ad80d11a3a17cc5b240d18d2e1ccc0bf402795ea005c01380d1020a11f46ad87151a39041601380d10b2a180c29640d18be62e82013c017004e11f46ad8ac90d362c745b28721091a17cc20687a108de09945f1805d88aa19e2013c0171592380c02e8b65004e034454b81050bb2166e394879e80bb380c00b8ac90be217cc296872900ba386401382650b361c1437d8e410e821aa4274459b952e04163dd8a6d147e29bc53589eb11a622fc3ea405d802e17c42f9852d0e521a5c13680670ba2265c02e860f020a1eec5238a8914ae282c53d89f314421e0427687571c762d9c20789330cf2143634f89d8820b265c51f8a71149e28645018a6f14d627ac469830909da22fc3508763081e19f433c405d8be217cc29687290d2e09b4033838b002e19ec5578bc508620cd42cd850d00ba04143dd8d97147e13b448b452d8a5a1eec3d549298d463142492cddd1556108423342c9990e0b2209dc00b132a25f4005813b0921245e5278a0314de26d4535828f0f022c043098db4920b20642a248ed906e1ab2470cdff11f50f6e3118cda84430884536431f8a0e05c40b683db063d16ee00585ba91ab2d345d38a8f0a3102ee05d8d548c7b0ec470b800b1761091612282388bb32bcc70188ed0eb21e8c31e879e8a9310742ec40eb853203aa26cc1e51c3d03ae07584d8806700cc0178549128d17662ec8d6691a7293c50c8a6b09da))) (q (q (ReplayFast.packedGroup 6 0x21844328b4d15d61ffc5b3887f021601a4306843f08860d7c3c786df0dde1bec63844d9969a136462686df18f2235226ccb9d169a23e21f8c9eb149e37344da4271875a0eac02440cf9a42171c0678a3f147a175c2e98a4b009628ea067c5d1019e1e7c3d18271075a2bcc02440cf8ba234842e38077197a033c5348a7513ee13bc2f789c119ce07864328b670ffe29d429b85a11382010447480d518e6283c26c8069033e0d7c3c7890302aa052c36f853714721ad437d876914fe039c54383a1178e163410881e101d238041f8458d843a1cec33a43a18eb21d6c0548bd6819f34842e38cbd0a6e01dc2d0856f09de175c2f385e50ef6253c488898b13d631cc469839905fe0a1c2bc885b10ca2ad43f38b670712033c30781cb00b21ad44da804109b201a406b819f06be0e8410e878f14da1cec5a245798a36146405b87b504ae26d22b7c7b314b914de35c8b2e8a5b278c09b89e68183030403544d9850e1632266ca87141e277419c8a24897f272c5208a430c221a0c32044b1846a22b2253c61b19fd121653f8a6b0bae297a037ce130cf611bc036c175167901ae035806f00da012223dc5370a6a13fc2bc446d949627744e089f714f20c5446544378b2a296c38e8add0e2d109639287230091105e3be878314b6005c52640298f2e316c65e840b1c5e22bc3cb802903a1105650e8a07160226e2209c9b1139a28a451d88cd14a1078e2fa85f7084e078c02444058e1213321f0ca15051e27fa1ddc323097d0b262778e5e85870ebc1d88425009100e626c803903ca2a6c57c817105ee10b46ee42938bee17d4024428189ea1fba13ec5e104f9094e31286f50f1a1944124c4ad158108ae1d88048843f16543f3881d036f0ab41b082af036e2bbc10441b9939e24cc52f41b7837229020c0ca510456286a0bcc64f0f42135c3d1416380ea0eea09dc3f51359016e14d837706b606dc02d805f0492172421b4077827601dc00b8cc082770ddc3c7879109622db414d8011022e2af40308b250136094a08bc05b02aa015203bc3770f1e1e442588b6d053601dc12484ab00c20b240aa818d00a9025e5088a29135a07e44fd40578efe22ca024c00b0a5900ee37b87928057168c2778ae680331e0c09181790722178c06e88ed02c5003e14484f5024a03640568d93012e2092006c2891b3d002e006801919422b4401584150bda002c32e83050f56003c2b98c8f01be1ecc70380171a3a26242b78c7503a621c441983e105b9003e0158b610829002e0158415001a2b440058ac7191d003601588270829002e006800f001600ec46887ab003232843d98e07002e07fc4c489651a9d00ee0158dd7082900d63a68751078100ae664802b08720064650800f001a002c00b8d1d131222ec2b78ad109ea106445a88c3122636e41af8d4f05fe0a1c01a88850d02184401d8c8f02b219745be81ad022d00ee21c87cb01be21b443886cd1066313c6ef40359b721a9c37d87670ed21e342b884ab0b860ccc140839c80570064650800f001a002c024802b11a200d444283f5007619f434d86b50ade11f432e8611131213bc664813b0eea16ac07387d30a322efc37086e70302216c1498057162e21145e08b7d0ba2105c209847b0b0904ee664800f001a002c01a888500761a6c2b786110d6a197446883f500323284461804b15a2106425c887904061fec6a7403b801a003c00588d1006a22141fa80191942087c09d898909de00ec2b786110586381c0ff8d4f050e1014568804b11ca1dd42d58e5e880b10e429c80590f850b0e10f82c303fe353a161c21f027626243bd800f001a002c01a888511a20fd401d856f0c22006465084ef050e248472f403b89de0064650800d001e002c01d846d1a3a19dc70381ff0c1e1dec6a78769050e0cc43f38c8f10b635f209dc00d001e002c4688019194200ec236801708fa330470386790e3219dc43c84851caa07fc3858759051e353c3b4813b06c20cc42e88c8f0f362de45ff421f801e00340058035110a234400c8ca100761974182821f10ea005c23e8cc10346360443c8d4f132e183c57e421f801e00340058035110a197434788d107ea10e400c8ca109de1eac1db85a30e16146442d8b170f66381c68e8c110add00d6006800f001610e400c803b006a03cc35387131a9e087c3d286a70df60b0c20284a700be32e2161c6590ed20b0c3c74713801a003c005803b01e611f44c488d1107e16842d58712907f0034007800b11a200ec079847d131213bc00c8ca10ade1a9c45a88c30df625b415a877f0f1a015c5f4883e856b0a1c3ab8e5f16ce0f9c32c819f056a1e3a4b6c6fb001e183c30c865100ae2fa466749658b46174c6e742f983a60c0414380df1ab231640f540198016003400782f911762b444ba846d163e353c3d585ed19922f0400b8d1d186e00646eb8057131215bc6e984150c3213d42e98d169177158c45d42f9801a003c00588d105f23322490c5a30f550be64ba846d163e353c17c8c8f0622003c006800b002e347461b8019131215bc43c84ef0f0620a41b088c317fe012c40e8ad116a21f9c2d08619199e015a17cc00f001a002c19482f9002e34743ca89890ade1da466c8d2f082a1eac35388d115a2168c2e98c4311090be6007800d00162ec415082f8917713fc490471388fe230a34cc2990e25) (ReplayFast.packedGroup 6 0x1d1a011c7030956085437786df0096008a0cdc2a106ae0e9c1ad81a905ca10940cd86748047159c01183dd8f66159c53789eb13a228b453582a98c2a2862032c0790ed2034c481815102961c0c25588ff042a1bbc2d080650665045e08b89d7134a184c59b4117835a2b9c4d989bb135a184c3478da6804729d40118a4a8223184c6b740658ece1da42b58d23022204ac08b875b0eba0a14032866d05523604035840f085603a43858721084a32f42fc8177071609bc176877915b10bb63a58b2d174909be4ee8a7f14962a345ee8a32822f045c00a862d0ebe0f746c041178862045c3ac862f022601aa08bc75f18fe3602032c75b185210c4670867304de019203cc7670ed20bf40698703095623fc10a86ef009e168448187010dbe0c9403b81ff05aa045c3cb804b02f216542bb807909261d6c3ae829d053e01ac176864d0b710bb61f28e3105d90f966e98a1f0f06298a176c2850eae20244198b5b1032088471f82ed1c4604641f3840f07c9045e2d081a31caa38c408b8567091a0b141428c87033e12b4512828f141d12b62618e311c5e30bc32087d311120fd455a81dc891b0e7c71784ef0add0e7e2468a4a858b38c472a845b10121d5c5ad8833111a13340ee82c50bae234c2c38a60858b38c472a8757106613343f888dd08b61e6c7178b190589045e65e812b057601e4142875710660e7a03ccc87022e064403c44598f6629ba1cfc7b304410b861cf8e708557294c2f08a60826b277c50289311389034e069878d0f1e055c3b4876708b20bf40308b0b1a9a09343a4874117521c2c1ce85670ae615b422a8267002e027438c87250cee04d4155875f18622c14291833285570b840ca82aa826b072c00b8e550022357c287813503de116c2e880cf0f36237441687bf115d034e3c6878f02ae1d643b3845900c22c2c6a6824d0e921d045d4839d0ada034c22a8267002e027438c84250e4a13145af813488b3055c02f85c3095232e400381ff0701085635386fb08b21da43c6878f02ae093403084ad09522a5410a8cb8849309243c644d593ee269c4f489e113ce277c2f081f888b31bec35387490ece1e343c7852502ae0e74030845904a22a52125c5bb0496194a1fdc06b009213741fd84d48bcf1eec4e845e587fa195a0c3c61d0876061c331413b827626ba2ecc7910bb21e3a2eec841129a176e56d80488b8f279c66185db002e27da2c3cae5139d15e663f85fc8a1305d42f645078d5e3142133c78d19d61e3a125c26704960a0a0c7c623031d13ce141874289c30a7414f806a818b031419182ca8387188c67b87690666348c31481c30856398a252c4d70bd9125e31286ed19c5110e55d8a3e887f0aa40354431886237b446f4437920a2022206c0150c5e33820efc6ed0c4a194432981df121e0ae426886d686df370c33b8ce11cc61faa15bc64315d6231428987d30ec62a4423e8a690b4629d2004cadf0566002415b828d06de3742016c6830fc600b46e8440594ea144c23e8a690b460ca45438a5b197a101453f8c43152628e2202c3291681058e039816287ff0c041d143d18d6e10121d1c28717f62ee4572436d85360d6a17fcaa716dd0ad6377871b07090ac61478db519750abe27a84ef14b2341c524425d8eb21424283825b8dae1b74252848e84a7348451f8a5d09de23320d2c50b0a1201aa0c4c79f0f422dfc0ba8048823315042a285d312b1038e6a685c319c9035e2b8832f018e0462067c6b9019e2cc452540cf8d721be44fb8a750a26033c19383310ece283c4e08567016e296c30080df08b62a646908cbc819f144c206889b0df232f428985fb08fa226c5638a6914ea168c4fb851318e610da056ca3f143229b4501828f177d00fe44d80408037201440387c5034a1f22003cd210b8e01dc2d080cf18e61ad4096812b000e006c52e89eb1406293c14383f106622b1c2fd8a2d14da167c621886914d6015c1298a6e8037001c69085a10b8e01dc067812d02561ad463981f700b2006c50089df135224ac6a880b7056205f43b3885b10ca2d342bb88450ffe21fc21c80ad0216183401f80e31411006e2d08d210b8e01dc19e8147003629344f389b119ce0a1c05b817d10b6219420588450ffe2d9c3b388e90216346c2bb80d701b610e4056803f14aa1f643bf8801024e007200dcd210b8e01dc0a3812b0b42006c4d389e90f66037c63a817d13ee21a4438886b0ece21cc3ff88810aee04243068439015a00fc4f880e38fba1dfc42b8585092e11d4270401b9a42171c03b81470256168419e8761050e373c00d89b312d224bc3d984370ece15dc05689bb0efe06244db861310122d6c40c84f30bba038a0c4c3ff0df6183c15a40e38efe184c4048e5f0fce2d6c43783f7103a146c2db801d1282049c157836d100d02b6377871b0f1e1cfc2738d4c800f34842d085c700ee033c096812b0d6a31cc0fb833d13ca28f44fe805914760bfc1438a3f12fe250c4d785cd182605f4434887110d61d9c43987ff106622042bb80070212214c071825b0c1a10e4056803f0fb220040318127096e161a096c04b1c5e1ad43b482fd009617bc29b8c73087e253c488898b14ba04b44f58a03136a29d42778287073215e442d88d7156a21143f3879b0fbe37141d18585031209741e8443f925621740e887b3016e05f45348a3919ce)) (q (ReplayFast.packedGroup 6 0xac446e88331032072c66b8d6f081a0b841c940238ed20bf402c80071b763394639899701a61e445a1835f0e021bbc36f8215002e012c0bc83e50336008c02e8dd70e161cec39080411c6201e4275807d014e0e3401840a793c2285450d8a1d1432285c50885d3120d01f65038a0313fe27ec20c8967159d01e629a84c1190a2322018c3e5132e00c2032c9e713d6330c0fc89a680631fc43ab82b1107222943ff8b67106606ac0e5803106820cfc0a98d6f0dfe08740c286c1044a067c23b847319aa210c4b840238f2e012c2ca801707ca05e44cb82150336017438587211c621d5c4048b671066206401b826b00460e2c1b487a317fe17444f38c1313bd008e4cb83e50eae2d9c62388330046168c4f48a010dfe0e2201bc9f901a2284a011c99707ca1d5c5b38c470ffe054c404881916b620cc3f888a5110221dc0538d5102320b6429f8064800f034c38184ab00461cec01b804b0f421e7c02e82650bda0a0c0038c7302f100de0698703095623fc03e8037000e31cc03c8059005100de10a80d30dde1c0c47f807d0956008c02786df022600dc03c85a103c21d9c10f8e31197a04ac11d89f714d22a343bf8238847738c409587790876225c11c89ed13e2270c4f789df0d06317211cc43b10d208e45208c63166e0d2211cc7e515d608e410484be847320245ad87e515d6303c72f83f504722fec2414239934a15cc4e4421f94b6279c51d89cd14a2294c4ff877314a907861428355132d00de01b8113842a034c377870311fe01f465e84ab0256008c39d890302aa052c2d088e7163a068c141826504c6098467c86790a22183c3ac875b0c5a213c20783e50152044c06a81e10da2150443887ff1b560a2442e41e1886e029a0e4cd3913d9029e4f38a3b13622e9459b407d8ece15ac03c8769104e034c38184ab11fe1bbc2d0807d0392029c09641c98ece15ac03c87690046034c3818283066601d40388265006e38742c58cf8814f1de42d08007064e265c040407d904e168410a89f714ea292c53489c1073e29e4673812d0ba20782011c0d30e0612ac47f82150dde16843b4876700f2008c02c8007064e265c1f2807d0052159c09685d1010227dc525839f063e078428e4081842a12142b785d714de28fc3da8613059100a60958cbd09aa00a415d407d81a61bbc38188ff09560854011800707ca01e43b48327132e016417e85a10dbe1e5c02581370b2a066c02e870b0e4238c421d87570fca1fc440487f9105621a443f8b671076229c43b8b5b02a6311c6a880650ba2171c3d1838b05b235bc37f8b2b0d82160c356406587ca383472481ab0d8600bc37f8bf9010201f4306405d8f4205d43cf402380f21da410a80d300460174025813700ca1e54053819b809217b42cd40a78e0612ac3cb85950dde38c417e8903029623fc02785a10dbe0ccc5b183b107ca1e8c3d085d10e161ce40538199008a03c4509419993da045c50d40f187ca01144f089c71432285c4d58bfb16ae339a022c0450b2a03c408b89f1138625c449a88f513d21a0c6518c911112103c6038c64822f0a2410f40f193ce206c4e640a79c6224644c9895714c22a0450e8d7719462072032c05d026e012c01180790ece1da4069870309560854377804f0b42240c36f8577065203a4394804900ca281c50289fd13fe266c4fd40658096085425585a10e6e130c47f828701e201945218a4107fe272a032c7970b2a38c42d080650f460eb41f281170876397c666882b014d01962e8817500ca045a09bcbab15e5045e2618e3107ca10ec3ab8597105621a45b3837b03ba04dc6bb40f1895623fc1c58e19071a01941f2859680cb052c2888357033208e202ec0d30dde085401180790ece1c0c25588ff0b421b7c01b805d173215ac0958cbd04de1cdc717877901e20a1c1cc806481e3281c4af8a0280cb38c456c834d1cbe0fd42de405d8ece1da42b98332806f034c37782151c6201e43b3876905fa1c0c25588ff0b421b7c66280370ace01743bc885d00ba30bc0958d3f00ca01fe3d989d080cb32f45fd8683111222444498b17124e21143f387fd102e18d4145828d02a6102c03f85410a86217c2f4815d0b1226ca02ec9f713ba29fc54388870e3900de26180370eaa0e7c61787b314de29745168bb3147d00de53c8037185e1ecc4f589d1145a094c4da403787ca38f401b885d1c5e0a2408b4037943a28440738a12804701e43b3876901a6240c0a5870309560854377804f00ca33140cd80230eaa1b3c01b856700961ecc53c403780461d5414280d30dde1c0c47f804f1206052c3b4806503360f946628079042a07243b3815502a212ac3808577035232f42fc80f100ba0ba421084550e8e2f8c21286710cde08ec01b817680bb15dc1c582e500ba1c2c39c879b11ba21ac20582ed0a8103c6512828913ed008e06986ef0e06013c481814b0ed201940cd8cc500f21d9c0aa8151095623fc10a8701004615dc07881a98c061c845b28bcd009206760ba87a081e315dc09583e5039232f42fc8e3d03520ba4210845508a21d1c5f184250cde19c411d8177124a00de0ce80f1006d0ba633483a7195219e45fe8759109e0ba405443a78e72109423381771b660ba433b41a987160b9402e870b0e7206a4176c40f08ce36cc33b41a9835228942f88a5a83530bb456c405d80ba) (q (ReplayFast.packedGroup 6 0x286c5288a2f14ee2c4462c8c048037000434d86b30d6a085404a821500021ad434d80790256027465f86b3010204ac04e8cbf0126006c07e89071a7d02764fb8a7f144a277454384bb001902564e98a1b140a318c53b8c590671024e5288a1513ce27340068a52810328bc4f18a1113920034518407d9482284c4e58a43001a279203cc0010d361ec423e403180021ad4199876b00021acc018857680cb277c4e289fd135223344fd403180021acc34d86b50cfa08543b08d3500f205e40cd805d0e161c6c0188bdf149a273c4d98a01006a2982018c3e51c62265c1998031194a27fc14089fa80630f940188065142a13d4053406592c60f941c68d3d09ea1dbc03281f9001a26e203cc03701fa01e451c8a5b1382277401a8a8680f303f44cb840b09ea32040e840378c0a2972018ca51030213d452f402f834600bc01b8a1b0062281201bc1a3005e116c01b8a39144a270418f8a0f13ba2a1c022c03d040d00de4578b15006313bc718845b05620a3c61685a3058900be2618a6914be28ac4e789b3142e28f45008bd114c1008e27d87e2800f104c4f34001842a034c377800719ca36ec0008767004600bc2b3857300621e5c72a8e3d006e1e5c20587971c7a2c5442e8e2f051213b45c08aee806300040038dbb0ed2034c3b3802f0ae60ccc2b3802305fa339438186ef0dbe085401880170c060f9414181370352066c718805d07621c2c39c87a30ba2066471883e5008a284c50c8a17143a168c07840459c6201e44f489e513d627bc2d1804480f30a240db882516b601e44d289cf13a2339c4e540798512206c0d68a6d14c226e40158a42806339544fb8a7f151a28943098116805f008c3b3876905fa000406980071b76339437786df042a00bc018856b0652165403c89f714fe2a345128a390c2a277203cc997042a005c0bc83e50336017438587211c62130c3f387e5087601f42cb881d0d9a20ac1c68d77081221f40ee899f17e900c6018857680b3180c1154031842a012c61f402f8ece000406980071b76339437786df042a0f743b482fd000e1e441af8dbb0002034c37782150046191c3cb89030292339438086df005e0ca471e8997006e016401887e713c6284466589c880b313ac049812a806f184c22c403180fe38943478de4805f008c3e14029938e0a244e140238ece000406980071b76339437786df042a15b40148001000e36ec3b480d30f221d9c2b883330ada158c3d882fd16861c0c37786df042a008c52f8ccd14a229fc51784f50c060a0c09b83b70e161c8471884c306b1008e3d8802f0046273c4e889dd139227342e984f50c060a0c09b83b70e161c842618c9313a9008e3d88dbb004627dc4f489e713d6330c4f1860309ea1a3c1418137076e1c2c3908c9313dd008e3d88ce5035a00c45128a151432285c50880230c0619041418889026e249c1db8abb0e422872018c1ad0f220d7c4218b4b006100be3078e310c262a343018721005e2d92018c81b035a19145fb83e7147228c429a86030e422d943ac802f99f60eda014c07f003630bc3d98a6f055228b2011c9c70d1e284200dc7b313d5000663980d3000e1e445a18dbb19ca1c0410a803109d600046b08078800300c427580d31206001c3c88ce518e6008c3778e5500b236ec4cb81490e02024c014839f104e0004040857f0add000604e800719ca36ec06989030f2231cc02c876905fa008c22d80310dde1c040a484eb01260e7c45780291caa265c5a1835f027e1d8409680cf05b20b5c06a80010396006c3cd80d10e160e8433a401b812a00bc1cf88af132e237446d8821106e311c01b864b128a168c2d9815d09e227a44c3801a813b016410a8767000e339406989030f2231cc6dd80230dde1c040a4803109d6024c014882700821da417e845b073e22bc72a899716860d7c09f87030ec217442a6854f025a027406782d9005e000404a80d111ba236c4108837188e00dc32589450b4616cc53189e9130e057430f801b803604a2068c39f0f3611643868e2f09de2982067c99710562e9c068409d960a071c04e875b0c5a02a6054806a813b163433981cb0e16226416b4093813a16742cc84cf092218b4464403181a6001c6728c730046116c3778e550ed20bf402c87671b76265c10a80310ace15b406788af01262074068c7b3188d024e4cb8ab50fce0444139403181a6240c003879119ca31cc011845b076a1bbc72a87670ed20bf402c8dbb132e07dc0a7814906be04fc36f8215006215dc29c80d1115e024c3078e31178e1cf402480e5103a2ad416c82d701aa072c0bb854d0ced03960e48c530c2626ec5ff8a448127265c3ab8b6718a6044c32d809281a327dc525831f068a2d4c28e409388b6265c3f8875710121f9441c8b6710662d6c57580fd188e00dc16c82d706820cfc049815d030a09640ec880d101e2e5c40587f51a9603944a280d119ce08fc0d8411388b6265c23e875710121ffc5b3883316b6054c623894501fa0b64017811313c626b44bd851e822720245ad83f50a3235fc2d1868114c103f64578a0e81a319144218d0e8063034c48180070f223394639802308b60ed43778e550ed20bf402c8dbb132e053c0a48b430e0208543d8870500f232f42fc87590a06141403580fd02ee0344718807d0062029a068c8831a4d00c63f887571012) (ReplayFast.packedGroup 6 0x174c5ba8096805f0004359845d005e01e401b402f8a2601fc000869b0d6a08540538119005e0c945ba8299010618ec49c819103162c7c2a5875e805f01fc03b845b014e034c1fa80010d361ad401789dd150e28944e08a0f12c60112017c07f00ee01e465f8513014e000434d80d300461acc35a821512c600bc5c985a10f6602b208cc0a700fe034c011807900021acc34d86b50cfa04a465e81188253144c52d89dd150e2704200890b0c220c944258083173a18fa053c07f01a601dc011807900021a6c33e8c5f025232f408c8a5b141e2a1c512828f014d04a6000869b00fe317c069802300f219f465e840502331ecc5368a4f0c221064621827d0b422e4c53740d3842a38f203fc5130046000435986b5042a034c08c8d2f14f230bc06981191a5e008c03c80010d361ad4094807f139e27a446689b2825327bc4ea88cd137101fe10a80010d66008c35a851301a604646978a7900fe085400086b300461ad428980d3023234bc53c877b10ba0fd446681ad001a35244d5889119ca2d6c2d08c8a8233144c011807900021acc34d86b50cfa0854094811913ee29fc4ee8a87063e06b41878611056d04a652f8a4d139e29844f483f5035a35244448cbd1b290466000869b004601e435982150232339465e85a1185e144c1fa851910b6249c3d9859e82331dec000869b004601e435a867d042a024c2f08e3d005234fa089c6fd0a2630144348ba7005227b450d89b705120c440db4029980a21b4366884d10d22e7420c83f50c22029c5d68449162607ec01440d380021a6c0698215000219f435a869b00f203c400d848500f2044c4698a0e8227044c4fb85d713d5044e00086b507ea19f410a811313ba175c4e84113850e19840e980511b8a181a078ca5f139e28045308a6913d20a1c0e9830500a23712011c079004604ac025848c804703c4011856309d60854000869b0d6633645ba80991a6a1dac059c7d105c6244c3af83631909008e6dc80f119b234d43a8807900021acc34d86b50cfa0854089890914a229344c18947145227345298a151362279c527830f007a06b4499817d104620945758b830ffa190c6e480a302160fcc0e682790166008a089c4f509ee13e452f8a2b139e24344f489b3130e285c5308a5d061e24cc01e817d104620945c1884d0ffa044a08bc1110211044e0848dc9077a044606e883c81e334d4275807900021acc35a80470d3619f410a80f10ae2043407e893d09ea006c52f8a2b139e27a45008a610a760c0424d410d8ae2000410a8c5f0ed6006c2e88b0d1906043429885330b863612078c0010d661a6c10a867d0d6a34d403c80f101fa36e438a40fd94a228a44ff89cd14a6285419c80511b72279a078c7550ea213d451589cf136628040298a6081cb211c525402d9c620f9421d401b842a006c0258e3d00021a6c00d804b005a034e54380010d3634fa016c01b009600b442e80fd00021ad44c2869b0036012c359821501a6133469a831f0c0d034e143839915ca000435a807e805b006c025885d10562e743088215000219f435a869b0d66006c025802d01a603944e28997035a34d458989fc81cb20ac5d38b9d042a000435a869b0d66006c025802d130a034c4e281351be22fea069c04b00021ad433e805100fe2772028c82f0d9a2e0c4158b9d0c22074c5be81ad1b9210f46a4402d945e278c4e489fb146228e414381ad0602074c1cc8dc5074620ac36f8ba7058e1e3a00dc07900021acc34d86b5042a006c69a8997005a28bc5148a11145628c40ee84f50f0618446da402d803634d403c80010d361ad410a802d1436294452f8a77162220c440c8abb14d500b600d8d3500021a6c35a802d142a279c4ff89cd0b7e294a016c01b1a6a265c000869b00f21ad410a802d13de28745308d771cd213d43c18361103a20d442287e7067e183c7188223199e1bbc36d85a11c1500b600d8d35000201e435a802d13be27144fc8a0109ea00ce3c1800c805b085400086b500f2006c69a802d083218445be89cf138e270c27a8783120d00b644b8ba7005a13d4018c9e90372285a016c89d1032301200dc0010d3601e435986b50cfa0854095801b1476290451389cb148627f471b81d308321e74436401b803633942d080010d6601e4095803102061a6c35a867d042a1e14019893f120228bc4f18a29139225ec4fd8a31145a0a1c18081d3040618441fb802d104620744128aeb17061b343f38b5b17f6246c60b86bf0b6e1baa016c3f7035a110468d82b309b202c4409802c8067006c67285a100021acc34d86b50cfa0854019891512a6263c4f68bd513a629445028a7718c60c0420c886910da21c44778b4d174e2134366883301721274220887d09c61f8a019c01b19ca168400086b300f204ac34d86b50cfa0fd4711885b10c221944938aeb109a2d9c01983d900f60144602852d04062732028c00116920fd403c869b0d6a19f44f789d5050e31dc22086610dbe11e424a8266803701e409580010d361acc35a867d042a265c00d809500a2284c50a8a11014e2872028c12b019e014451580d18f060202067ca3d0f0601f2028c12b012a265c0288611014e0512028c3f5132e27bc5308a0713aa35dc73487830cc20d8440e881f00a220d43078e310dbe0cfc38d8dc0814f184420c8c43159e168466783e4812b))))) (q (q (q (ReplayFast.packedGroup 6 0x6b43088419192221a43858b9d020e099c02f8aff09521d1414182610c061b6421a400f8012001c011807900021a6c35a867d042a006c0078a1b12ee23f44e38a17143a284c50a861119b226ac01e8319003227844c6802f013a00c4489819b06be286425a85d302fa2aec014886910e22e745d387ff11d6315408b402f807a106447e893b12ee178413e8c930a8e287c385881110921bbc0518275089500660038db91425003e0048007004601e400086b30d361ad410a800f147a1e0c03e8b750aee01fc717400f8036008c03c80010d361ad410a8db9001e297c4e78a6113d229340dc881d001a249c25d83e501123012007c783003636e40048cd905a6008c000869b0d6a19f410a80930032246453b895713aa26e473a89ef007a06b418a882316ce0d841448b830eae003c6e480a30c2e34ac13b81da8033085400086b50d36008c3c1801b1b72024c0048cd90d6619f420c802f12260d7c018819b096a1c9c57987a10ba20e2c602886910da21c440c8ba710e6213436687ff0cd601ec019805313da274c535803d062a00640be85a708960f2426f827704f21702029c4190c222eb401b89c311ea27ac01e831902fa31240858109011a044201bc289101100ce4db89a51266269a018c41900ba0ec4385871b0f4638c42e88c90805f085400086b50d36008c3c1801b1b72024c03c809d1baa21a46178611117a2172014c419191a301200dc007004601e400086b30d361ad410a8a2b144e28443c18db901010026011807900021acc35a80470d360854004802f1a6a00cc49e801b14560344508401b805e000435a82150d66011c0048033127a006c03c8ccd005e000435a82150d66011c0048033127a006c2e8869b1a6a00a401180790cfa03f401882370e161e7c04e85e101e100c601780010d6a08543598047001200cc49e8d3500f2225c44f8ba7106600c401780010d6a08543598047001200cc49e801b0d3634d42e98220805f00a4004800700f2000435986b50cfa08545208a27147a272c4fe8611005e28ec0258c5f14962794028848a805f10645be889d1032110a014c00700021a6c5218d350d6628c410a80090d6a011c019893d005200ba019c00909fe0432014c00700021a6c521800900f21acc35a8047042a24f4155801a8013001c000869b001200a46dc8a42805300246dc800900ee001c011807900021acc35a82151482289c51e89cb13fa26bc50983a50c220c2c3c1828f00a60ac451d804b01c90026003802300f20004359869b0d6a19f410a8009005234d45138a3d1396290c4fe89af13ca08241d28611062a00f414382051736204c2e68ba70876012c3bd846c8053001c03c80010d661a6c10a80291462290c38a801b055600be04b8a868053265c0048007004601e400086b30d6a19f43088029144e28f44e589af13ca284c10483a5062a00f43c185fe80530024011807900021ad401489c5140227e401989de8053000434d86b3042a1c540048611132e008c03c86b50052273c4e489cd134a271c20c80df0f0610da014c0010d361acc10a8715001218444cb802300f2074c0148a2b145228444f189ad01be1e0c1808db505b500a600086b30d36085438a80090c22265c01489a700a6279a014c0010d361acc10a8715001218444cb802300f219f40d68301005226cc01989aa8053074c01e8053040a285420b88170ead002600380010d661a6c35a821513da274c5178a77148228144db871505f22942003c513004601e400086b30d361ad410a802f009600240148037000e05e404b83cf014e066c04a805d07ea1c2c38d851907ca216c72f8b17156a0f8411b8414800f00bc30180070f462bcc1154007805e00dc01480090096144c011807900021acc34d86b50cfa08542e8857716ea044c003403780520024017804b0a26008c00086b30d361ad433e82150ff615dc05380070ed60ccc57b83a90ba21e84385871e805300bc02580010d6a085401487fb006e006c2e880458f462bcc1d6819a80530024017804b0a26008c03c80010d361ad410a8045012e0ca405380ad0dde0f9401440ad80f21e3c1b18266805300a404940a780f2000434d82150c1e38c466786ef0e3633bc36a40298c0619f40538419015a1c2c3cf85d1159e00a44f68289143502b633e8db70fde174414287a315e6326431e40a793de29dc4ea8a1d061e2c9a04bc04b004601e4000869b0d6a19f410a801b132e17443cf8bc10e1638c41f287e7012620743f78d76808b0024017804b0a26008c03c80010d661a6c35a867d042a0f3c03f817903360174385871b1c620f9404a83f50a32397c1f0885b008a2c5c11b8a60812b333404a40458a260fd40568e5f0ba636dc503828f143900260178513004601e400086b30d361ad410a8a2f139228ac5188611001201145088783010201fc28b89fa81070e34158407f956236ec197804b00f2000435a82990c061e2c141826709521d14393819b161e03aa022c0010d66012c514807914561ad410a87fb145a174c00d803795ee0ca415083a905ea05cc6f1400980021acc10a8a2f0d3628c4308802f009601e4515897b0d6a2724480893f0a26008c33e89ad063200dc3fd8ce5145a278c2d081ad19ce02dc3e9886516ce002201bc0010d361acc51480791456008c35a821514221e0c0408a2d0aee) (ReplayFast.packedGroup 6 0x4d204ac0950f3d04d66eb8bc10e361e841c581750c92088c36c82df099e342c0cd412b809601fc0018837119e1ddc1b587850d2e1e2436f80d117821c6c3d0838b02ea192411186d70db218c4267800b091e127c72040958f420e2c0ba86490bda088c26786d8800701fc00140898f0a0222001c0030f722972012ccfb0129000e3bb8b8904122e9c3c28289041a1a5c2d285630ada15c44a789111406293c4da8a2d09ea0c0c21d8b1b0c1e067c0018a6d0c320be464e89d10dda04d2001c4f50eee0a2421d8ba706062c6c0c1819f0c1e0dac6c980df171215b42b18637040220dc32d869517b20ff467081cb03d620c440c802502ee10440958002841b2e241b58777119e1e2436f820d042a1a9c1254215841a1ddc3d78b8904120a24156860f0e9e15c42b5859508750836467836b0eee1e2436f8b89174e0a24357886304ae0bf45ed8b1b17fe067c5c386530ac6183c21d84f5176908265c48201174e233c3bb836b05120ab419e86a718e61da466282fd16762c6c0cf84970f72253c08c8a5d13a229bc4da856318aa306c52784f504121b7c3c485af0fd20d9a104c24b0c1e10ea102c2fd15c5080e18789d084031ee44c541fb8c2e0a543f340a383f634b405141fb923a1e3206ec0150c6603720f2c3f1147d05f6069875e821305f418c8108838713fc2b18ddb0ab605cc0e141e18dbe1e220eec0bd0a61076e12386d881cb0a6c0728235116212c206ec6d70db6134424740d981ba036411941d9881e043a07cc2c3064e03e43e741d18be60bea087c10f1acd03265278a0314ba27ac4da84f506060a1c6c8408d865e15c4064808c839b288c5458a6714b227d430c84f5111507263cf87a107560a4a0e3c7bb13d5070e3788979080e14ca0d8ca0d150a276c30882ff067106b60fc89be835319944df83031b21068e31186950e422f1466f820d1cc62f620ccc0d10b56266a0c2c0e1132e0a3c0ff89c48303074c041417b8d462e3a03cc0790f4504e601e8897027105de27a85e301ba150a07ecb7f111e03f204cc56306520c9404c416b89ea2a8a0b3c5711639009e01384c9031104ce390813281eb264407a82f10c5a19ea0b2c69f03ca19e20aec75b05d5054e212846f0cf103463dc80d0829b132c0a640d194d61b84537409f9492317c52c81070d2e310a009c28f061a0342008c01302d60042009c09f02d6004a0a4c329126d00e61938038828f2d1c0034145899e142209fc32505320bcc58f8171164501ae620806a827b15b46684139957204e2037c56b00dd04ee34c8d550706189c0354139883213d442588690a8a177c06e844681c3286400080e0826f15c43b641358d5e194a097c12f07c9035e51180d7002e2522097c0171ca904b6599864f012a199a095c28f0f8a1f043f6839b122d04a607b875e823b184401440cf8696146a037c06f019d00ce05a80328237144c08e40518d1e014208cc6cf188d045e2708da08227186438740c585320312086c929034503e655580c281ef140c07c40c3854603da035c0c300d50406097806a81eb03d403540bd817a01aa07dc13900d503e6282806a8137026c03540f7854a01aa009c01302790046008813c81df004407c40bb802203ea050c0110201021614c810d010a17dc2fa846f05ea172c0508c94810b0a6404280bb05ea03dc46387a681770ec42374085810a0afc14c810d00e601d405d8423045a38141fd82bd037e07c205dc07500e6021415f8299017603d46b9806b037e10a40f88de907b502ee0428073057e0a640868559156e08040ff857a810b0a6408683bb01de02141d883af196e148455b85fd03e202ec03541118f7629ba086c75d021a0bd40d2888f1931043607783d501ee142c226879e820f299c53985d314b103f61498aed001503c6539817d137d03ae50c8a03136a07e452740e592a230cc03540d789b630d451140d3854e10fa068c68d1611033e0778329008e18ec0b3811a818f106427a80b38c32015c3cc40ad818e0cbc2b88047019231b406b8165015a317c080893d053e100c6de8445059902b606b832f0ae231b40b282ef19620402053c2870c220c043418d0481471e442e28abc813b1a546628b3504ae1a543118d250ae20b540e18ce906dd025e2b8876a80df0ca4077806f0eba2f0c0d2406f865215ac6818a9d085e025c0ba806f0eb60ee204bc5cb012d01be2b58a9d085e340c0ba83b915f20a8c152806e812f384c2aa855c812b05d461540938b460fd434783c6811b031c1684089802e0e12040c14713520c444ef407f802e012a03ec67504221d1a018c031002e00042304031800200c203dc3310bf5009e3d187f3004e01e61d680488063327c0188a8a80a7351c255870719e5012e0008384807f303428c813b136d00ce0bd85ad15a61fe2018c77f14cd008e011802f8bea1e8a011c7a30bee3864024401b8e5a1cbc0244019993210bc4c8400f8d5e319c622832d007d002623a8d44800f18ac599872b0cce05d42f681790f7a134c4c840018012001c007804b00022dd42b18e2e80030064004800f1a5e001c011807900021acc34d86b5042a006c2b184ff0ed602cc04c401b819e284a00cc00f0096001c69a8e2e801f0024003802300f20004359869b0d6a19f410a800f0ff6339469a8a3f13ca29045138a3d1396290c51d85d31576)) (q (ReplayFast.packedGroup 6 0x7242fb829300b20e2c07080d704ca283407486b50d4e276c10b8a7d060a20c402886110ffa27d425c8c5f081e26fc07880ef007a042c0c08a490a2a081a015c69b0e422c745bd879f111e17dc2a68152801f003c01580bf13e900ae357808d18ce26fc0078039141a0c1c3118017028a01f452484ef14e61a5c05b82870056366c0cf83610286288c09980f2801f1abc0468c67137e01f4524801714e6051400789f519ce21945b38c7301fa2834070836100d1023600b814500fa29242778697020e02346308869169a07fc12b8dd880fb1abc052807d002e05140528a5909ea041c357813718c22a144348bf30a0e28344fa8287035a288c0948057151502963578d06811b1abc03e402d816202e409a401f8f0a17443db83850f722f0400b804514ba293c6d28a6f01c213d41b2829d12e618640d1867d0d661ad43538a2d008e274466680d1033202940c1808d17b604e45ce88cf005a06e435e8c4b0f120a5c1f585b1003d068e3dc8785070a17445e08a6f053a25cc30c801714ba13d40708da50ed20bf414f89eb0d9e000c3ab882b16ce0a8c6398cc513a22f6c08c8dd7145a068c09c42a384420cc442c429f8f721e141c285d1178229bc30c801714ba13d46d28c51058227440c0820c853b1e145b2838485171714481427992262bd20bdc69d0e4205ec12741b59a1609e46114137866204da094c6250d5e1bb43298651036a0ff4069812883270ea43d084d70c0630dc0b9816f0325051652e80010f72299a03ac7a1028a1b52038c07500e217b2142cb9304621c6c377878f15622c2c1bb827d894630043d0427b82aa0dfc1654279916e1f42039c07300e210cc00a81f483871ccc3e840ef89fe158c0e180fd0ab6017c1c380ef0de22fc402a42778f3e0edc264824e84eb2b941c58ad50095076e0ed8c0080130e3c0044273823e295a137c5c310f612aa135c4ff1ae1099e03a872709e5098e0318854837f06fc6f741a3945a1a24536407d8c46239c39081a307b6131c03e42618d52350a042c22704520212121c2430e8108e614b829500fd08b60f587e6845729c452b8e2d0ba6005c53240a7814e20aa10fc22d043d087611c8806826b08ac10e40d981be0c2c16e407f826a01fa042c085026a036209cc085026a04e2004c135010a002212ec085026a374212cc085026a3352129c135010a256a00fc085026a007a11fc13510bd08ee042813507d908e604287c6846f02143e04233826a02145b9422d810a1f12115c085157d088e04281351549087e04281350fd9018e09a808500c5013609a804c843b04d460a4215810a182a104c085026a2fe2100c41911dd079e243869113a506ce3a28e41050506c60d88a7c8323085454140878322062c0f3804b010e082410081b312e5082600081e68403012c54281b38d362ef2043c1e70096062c10081b3064a021a0d9c135010a079c1008077053a012c0c8875f09d6196c00b81bb031a06cc0cf801501fa31fc6eb84c3015a17ac0228bdb041234dc0bb87b90372274452e8a6f149e28b45ce813884131e841ae816f0949080614e81e7009606443af84eb0cb6062c0dd81b3033e080408f80011bae011c04680bb02f217ac0cd821d0f421c6c104421d809605d45e082098f7206e45dc822081772c7c3f083b10175080614e81e7009606443af8017031606ec0c681b318fe080458f854b16e908060258017043e03840bc8209043a0e2c100421f80620df406b421d8cb638c438d825c841b280c3dc800114190826011804a8403317c4b184eb0096005c00086971596209c1008a030f722832100c65b051e0ac472f8c2d0f721a2a0f3c191031606ec0c681b3053a2bd41188db9002e36ec0fe8201025e082471882050ebe079c2758c7f0e4e1ca402488fb0419079e14e818b03222bd41188209040a063410081bb1c6236e400b8dbb03fa04bc0d9875f0f3e01742758c7f0aa6223c0f3820d841a085651089d90a2e282a106c7ad02621eec5018c2d010508265bd8b650e4205d42c9875f0cf615442f6420594da1eec54142018e362b120fec3771b6217620f5ce1b144106e63dc89d114d629bc60f8a6c82ef1b74267825a81af05dc06b4183947a174c51f4085810a060c4ae4085929e1ee404240958f421e7c7238292810b00044b0400f8d5e319c007832d037e0254042833a83071eec4a7417b8d3a2f8c1328b7a82ef25243c18a66828719541e981fc825b1a8c315872b02f604b4473802700f904d609a8999040200044ce413b8d1a1d8a09ac7bb13150256357813a810303443c4407f92ba247c11940038f6e1ee40258003119e0dac3bb807f0f12034436f812b106e29ac38d80950ac62d1c68385dd09fe29b435a8a03014e274203fc28906d62e9c09585a1037205dc3c2804b00fe0a241b58ba7025616840dc86c7026a32743c380030402228c3bb82ad0e161c8471881830d821b0c6398159093208a411280811676050c21d8c1509ea252c2da41b98ac6308c102876a830701fc0018ba705120ab40dc8e7509ea06820bbc785009601fc363813500062e9c144833d0f3e1e840ba85ed00ea13240bc8c730372093c27a869b005904d62d0804b0256000c41b81351bae2f0438d845f0f420e2c0ba8649044609ec68585ed099e1b743ac86310c66030429a41358b42012c0958003106e) (ReplayFast.packedGroup 6 0x11436f89f3102a06ca028c22b14ae288405382310c06005c5328783148e13bc3508af514e22a0c0528c430c22276451a8683001a27cc1428dbb1562014454482831616013c03f84e70d9221ac43387f10e8a14642a48ab90e4e0f2c11c815b009102c65b2872116f605942698058814b28840538231002e29943c186a1148e295c27a822b0c062bd45388a831886184451a86b7016221dc2c2847100fe2a24377871b0db2090c310407f8f0621dc2c2888100fe02241c88475014902c6118801714ca1e0c3508a4709ea2bd453886c910d61fc428d87f7051202ac06a89f316ba36ec0288bcb1616082c292407f8c221e0c48f8877114a08cc044801d0b0a082414b8295024611d423b825900fe1b9438886c2814f08c400b8af506be0d8402889f2814b0f141c782630c19014614c8dbb15621e3c2ec86fb04f6321c190805080b70ddc14d85d903fa321c0a5818d00b50236505828515122a0c30c8a470462005c53284ef0efe13f46dd8a71123e28840f58191045a0e343ab87f110b620ec04f835f0f1e1bec0468a7a813f13bc3bf8341067e08cc0908123024a089411382290baa08ea046ca71148e322c51a877f09de18643f888a5011e21a4415838d0dbe240c089815502a2027c4de83070a32146c15881ab011a0fbc05781d501b601fa04fc32b17462b0c2b480d50fee295a04ecdbb002e2db41bb829b0f1e17643c581fd190e0cac234409196f60e2c390805d16ca174400b84fd14ca2a24538891f144207ac0bc83b308de17b4132806714f6358c04b8a3501d202442864097884e1bca048c4ef0126322c36f86c90f1e0d7c119408f948e13bc02b408d83ae0e5416b408b80022a82044c4730b52161203dc179033a066a03ccb7f111e0a4c03c406f83d20a4a022c68f18f900f60478141024d00ce3dc80330d662cbc01e8a750a2601bc23e896f028a007c52780330d6636943ca8769136a0bf403d8325008a27ac36783f880f726d4527851308fa051447b891114060fc406f80ed03f207fc434887113a230b45a68873106603641f487cd0b0a162416d8397015e02d41e68291043a049a037c513011225bc47b801f00661acc6d2803d14ea2c74691806f08aa05ec07c81ff011501be3908d2311ce1bcc65487a10c1e18bc1c582e504da032437c81ee807b1e1456640338f0a00cc4f5803d136a2b841c2831106e2144c00b814512de13bc4148d9b01c20a1c106804d95ee0ea45bd8192807b00cc4f58a2d0a262e3400b814509de0134527806f0d4e00f412b8203198a29b404689d1140610644388287016620cc13a8a6e80df144c01989eb171a013400b896f06e228b4535809714da1a6c662807b14d627ac4e8830f145a280c1438d3b14da01a634d8068809b00ac2b588f300de03f40708221025620aa01ec785007a0e14015809c807b144c5c6802b0aee2e22019c033017e00cc6d2851308fa29b40a2896f09de1a9c5c68c7b03fe2e2450182d513a2258c2bb80fd01c208840c083651056183c46781e1049500ce289809108fa29b40a2896f145a29ac04b84ef0d02144c3da891103fe274462f89b5111a00f418c80e710c200cc37386e9109a01340e74097949e007c62140918a260244473802b163a0cbc2bb40918a260432046c01f0b3d022e0f28a02810f0004007407d91421f9c36086c3052a11dc23982250269014604381c4807304fc08b4031850e029c572400f870a00c401c89db18a227d40078d611492005c34b8145055e2b1c4df8c0d10ca1ffc05b87690a6e069c17e8456807300c4007801703ee00e450682c113ea014454287670ed233142b3856d05fa26fc34b8d0910b621945b3804501c2073414481df036d01160c9804480a300c401c8a0d058207dc0078017027a34a434b81491bb22d3443f8017001e34a4083813d0d2e0144539403983ee003c01c8a851a46003c6948a59002e041c09e869714e605144df8c7510d62204028c0f1011605ea01cc017028a00c4157800f14e6248c0e987670ed2159c2b6857305fa041c52c8697149226fc63a80df10d221c44358c1d169a21cc419888101e2046c28c801d0b0a036416d860d0122057c1e68395052212dc10f40318d66003a016c18b03e1003e51b803914b2005c0a284f5020e0144016800f03fe29f40188a8518c2163c34086110ed231cc4388c91066220cc38587d7155900c601681ff13ea003c00b81450072296427a8b7b025a0e2c0188c7300f6283414381a8805b276c0288a370072296400b814509ea041c0348a8518c21a24434886d109a1b3401685eb0c0609dc385871b04bd00b65d38b4d007229643b38a3713b61a242c78017028a13d4083892305aa27d46628571141a1a5c52485cf0dc6061c22084a70402127401640698e422d94038827680a329cc51b803914b2005c0a284f5020e19f435a86a70d36276c53e8a8518c218442c7811d10e232440e581d30ffe1c2c506879f0326038406b800d13ea0c9458f80d500a226fc04b809e80a300f40844039805600e438587270e52012414987a316b20eb407080510cfa1ad435381b080a303840158a8500721c6c5458619006228dc00b81451a0e0abc3b387690d2e29242b589bf01e201444ed800f18e61a2c0c28e5e80a30bf401e80cf016e27d41928181141900e60158a85146e005c3cf888f0f42))) (q (q (ReplayFast.packedGroup 6 0x233c040401b831a091200ac0150096005c031801b009a00ec1068001001e00cc3dc8b8712e6293c4f58dd709ea07fc0568a2d13a20f044da40158096005c031801b009a00ec00a820d050e0004045800f00661ee45c38a4f14de375c27a8a2d03421064063886913a21f2c0ac8bda807701e4025402780662e1a00dc04b0d361c845b28b7f0312009c12788e70e8e134c1088678802b00040078033170e005438d804a802b00543d0804a802b013400a835306a230cc01d80f701f6026c080816d0036117c36c804f091e0ae42518534809f058c267879e807700541a98c970a020d44619863302da013400d825b02ee2f040b14015811e015401d82350962005406e800117a5005601d84b10fb608d43198015011e0e14721872d02ee2f0201dc03b18660d3c318804f0dba0ad436d404f8076122402583ad0756002a01dc0f700aa023c069817d00761b4c1ad8001070a2f4c24784cf178100ee01d83ad0756012403580f702fa034c02a804d03921e7c264804f06b608bc365806100ee02a407f857111e606ca03bc0bd0a5237ca030c0f7011a03fc05480c100c212cc2958df2809f00ec05183ad00d6034c07b8055009a0d1c36c8255009e030404680ff015100ee03580f702fa034c0268163070a0de42558077009205c457480c10dee00ec1a386d880ef09a444a87db0db101ae026801b075a012a02ac077009a01543ac80f709620dd4072801b075a0e1202ac29b1866013464b8be5191201ac05481710122006c049822f068e0152049c36d0db212bc1b9401b803637da048c6d306da0dcc25184a10a69023e00b80a30709023607b857103b90136026804a811300cc043408581c22882041c6ed0c4a1b5c5d786d515e2389a03fc299161603140de401185360c8c1d480c516c6004417a407d8c4e179203ac71b00ea1e82038c7d50cfe0bf45ca865e80c729740a287bb14c901163d18af300b100f61d482a10e4e12942f9816f008900de0d2855e80471dfc21d829700f90026501820d0f76282a003ca7115ea08c400b8a65000e36e413c89f306be038c5108363007a1e3423f8ccf0dbe240c5a18a7b1ac62a240a78023006e08ac0048b6502ea01c42f683b3099202c44ec817b17ee28d201bc4ff111e14c429a80590ac2101c6428c29023d008e6dc801714ca2dec61e8023001329ec4f98a83103627641448783123e295c27a80370fe22064031823307220022031c4f5180a28d43c187f1114a044c3ab883b123e14bc3fb80d5062e26f404283430b021b12004ca7b13e61e0c01b886f05121fc43ab891f0466082400483c3035e090201ecdb901c6288400b8a6506c60d7c53885a1051612ac11e824d04a200f45bd8c3d15062b54544861900a2018c30187a3009230e40ad8a5709ea00264f982890f06247c01b87f110de08cc2d380090b09018e6dc8b7b150627cc144801714ca1e0c3d0870b0e52018c51a839d0cfa0a0452b82930f45018e13084811416005c532878313e629ec03189d907a2072c0fa81970106065427a827280c72d5465a403d89560944123824d051617146dc80e306c60d7c00b805b0c9e00f438d81db18420f8c5f5405b80b201463b88af2807b2a241c5828b0b422884240864f007a01244c0817516ca014454186190902282c4f98a210512005c5328783123e0ac40c887f103960f441198e530456159427f855880a3005c53284eb09ea295c2af85590aca15842938337073a01041ef80730cae086435d403d94160e2c00b8a650f0627cc3948e410e8213a435b86a90d3a118c4ec8a7b1ac62a0c01884eb0301001e118801715ea29c4350800700f208ac01e838b07520eb41d5804900ea014402d8dba80a3005c5328a890efe282c52384ef13e61204143806316ca132426980511ac610ec72f882b02fe0b5c0e586f280eb0eb41d580490e4e1bbc57984cf0db20d1c3c740639506295c52384ef123e1dfc30c808f04a6347c567887f078a0e541cb88770832107430680630112215202fc231002e2bd4142805a807b001c1188b7b00f208ac19e80170d422bd43d087a30e361c9c25285f302b605bc5c8803d054201160f68dcb05f500f64f98a830f421c6c5448619002e29943bf8a57148e13bc5058481050e017c68f8acf077e0e5443b841d1a62088c00e8b970079001e1188af5008a01fc327808d000e024c5448075012218645414093802e1bbc38d805d012a01243188beb1c9d02461188045011a28844f9836114160e340f5801714ca1e0c52384ef0d4229c448f8a89045a1d5c3f8885b1076027a03ac091148d001e5238075000d02360228a4704622bd414280910119001e00b8a6514421e0c52384ef03d61fc41158a5714160e34350891f090227cc1b08253150608cc0038a8880eb183c03a8a890c32024454140758dde1c6c03a879e80ff28840228a0b071a07ac118801714ca1e0c57a8b7b011a120402fcb7b150630f45058a47123e1e8c3d08e1905261c6c52b8a890c32094a022c2310c06011444785da808b08c4301801715ea011453d86fb08fe1e3c0ab85c900be0d8c25482990af2014403f872700b201243d1817305ea0bec19081f080ff1bec3d08cf50d5606ca028c7210d2633d2022c231002e299452384ef0d422bd4538863700a2051c5b2872116f602c46b1805913b213240bd8a350126) (ReplayFast.packedGroup 6 0x26d400e8a2d008621a435b846b081e2d3a011c31b027500760308613001200ec3cb859500062e745a68873114610ec6048519041216242c28297052a28b41f786c3024611d411b801504461c44025400f8c26230445f8b4d10e610ec49381fb001e146428d85890b0a0a5c5a7801d07ea0504091841f0dca008c388823e803700242324011853200ec0048377075200440344013805a006c088803b0006002423284ef00c21dfc30987bb14060c24009828f13a210ec03788c100831f54025401b9b760ddc14d8b6b1206321c0a5801a806313bc2d689a280431bec34986230492063a007c4ef10a10026004800d007500266dc800f0076000c00f8007022201540278d3500fe1dfc0178613004214e427f8561006a020c00482931c3209b4132838b012e012c018804101021adc2f340418f1a2d0c4b5402180c20a240038003002a0084043402f805a001a00acb7b010a01ac02c84e502f5003e6dc803b0006007c0078053025e001c088805500c2013c23f807100fa1bec144826f009619f430c8086801f001c6dc803b003e000c18981111a6a1dfc030828900ee012c71884cb010e00d46dc804f1a6a0d8c44784e909fe003c3c684ab04de094412680150e8a1ca414980490f46020c036856500e600bc020400f85162d0c007826b00ce0132043c16b004d01de6dc803b003e34d40308289000604443bf831316f62d943908077006a02c4013805903ce13d426987631322057446080f702c101de5bd8b6502ea1c846dc804f1a6a0d8c0428179076613a42378e4100ee0a2c5a1800e80fb1bec03e40718c461bec038407f88fe2cfc37d84ab04a2098203ec4ff08fe2cfc44784ab0b86094412684e900fa1d14219872905262e2c02440718c1201fa033cc8500cd01be5b28721010a1a7c401829303c609fc074401980e201bc00c80c30f5210b4708855e810b2dec5b281790a11003e27f800e8107156446c855681031ca4145874080ff1a4c56040418432086c35b804080e3006403f406787ae2322031c0630c461a4c68980670e4219440dd81ef07b6020467c8743089e2fba01ec045007a238a00dc36d112a006a034c3771ada2e4406682cb059e0c84234401d8efe21cc00e84770b0900060138001005b1eec535400181a238c400080690096002c6dc84650dbe1e343c78b0b09521254022815702d236e404e812f0b42174430188150646000c27a8299153e00b4030811100e201ee20d83ef021d01c602285d10c06000c27a86df0dca007443488970a86035417b82f500e2016c385828304261cfa00ec8730876007414a8258805b0c8c14c88c1117e2d344938c4d0a8602ac06a845305ee0454107802c80d31b7c001867d0cfe01a43438639150a29b4518807b008636e43c680050ba612a452185a103b211aa000c001004319fc0254001800613d436f800b009636e43c685a1000204bc03087bb14de26d451f86e5063a16443ea853d117e02d40fd80af004102063988080806f2dec02c83af0105006602c873100de10bc00c80f5006d020e0588051102a0a0a040c3db098e018c34981c104cd01fe0378d990f522c844708048803f27ac3dd801e806b011430182928047230401188be805304c40148305006900fe2be85c8802f144c01f40138f02004a008c01700210086010825c80f70c8c03f40778c5a383a03ac723097901ae35282c280cf1c84033406988720532031c623020901863d68084804f365c0134033973e00ca02fc0b10075015618981c68003000402f404f800209e2026c00108f5012e0008204807700041184039800215d201ac00113b100ce000891e805f000419b402b80020cd2014c0011415009e0008a56803f00044f9401580021aea006c001001a2bd2007c5310a6a1584260400d8dde1e3c667800d0dde01d438d801702ae0e04126824700a230843188beb1959003637780750e362ac43c78b9304fa2c2a003c001000d002e0008af48007005c0314001809e00bc000800f006628fc001804b1bae00ac00540038002003c006802702060054527801f0096005c031800309ea0c9407540038002003c0198a3f0096375c017806900050036025803b16ee239c527803b005e27440138a6d001a24b45168035041a31ec001400d949e29b401d801501c2005c0318783009a009c01789d10632040c53586830c2200344f58001001e007c0c0820d0072072c3b5856d005228b201ccb1f017600e2026c04b002e018c27a84ef149e2ddc51f403b811228fa017c087005e00cc3828a3e805f0004527804b002e018c27a802702060054007801f18e603aa013c001136a003c017802714da00cc0b38a3e805f26d4007803302b228fa013c9b5001e196c0198a3f0ae200540708cd911e20132001c04f149e29b451689eb0832005c03184f5002a0384000800f003e000c67e400b8002003c0138cf10002003c0198b870002003c29c8015009625cc5bb803b041a0c9404c87d103860b9c017800b129a0344065403b807601542b180010ece003c35a87b913a10156527804f80021ee4007403b85a600ec00a8bc10e3601ec42080830f4213fc2b1829304d2099416f88b912aa117a01dc08703ee0b4c00a80e10f72293c01d89b5015a013611089eb000620aa01dc563002a038400b80630f060b4c08181b50b420ce41b2882b1712)) (q (ReplayFast.packedGroup 4 0x401d801f00061e5c0048005002e00ec00180090f2e000400f800f000a006c277805500262304718843b00f2265a002c5950022015400988c11c62001421d4013808200ba002c2870009003e01d800f0026005e03c812e802700ec001800f003613bc0008055003e00245bd872116ca01e4037888f00ba265c015846f012e079c023876311822d345d3843b0d6215342aa8d6b0232168c00b400f8076000c008800f010900463bf8110801f002401d8001003e01543cb8595001e183c3a98b7b16ca0e2c13883ad004a01d42c9867d0d3e00e40e58df90ec600ac02380a1117e35ac55a8ced05ae0192007c00900761e5c2ca800100aa007c0018b7b0e422d941c5827109a60014143843b010e20ac33e8764800b1eec5014001800e004401d803500020044007829900762ac402286030df600140df8685050607c4028805b03a1003e00880010df6003a008c03b001a00ec0008003003613bc0088dbb15622db459f86fb1616001425481bf197200a433e876311821eec5378a0314da28641478056802300ec00086fb00c5000601d800d000200ba007c03700750006088803b002600240088035004e01846dd85a100361e5c2ca80450ba204bc14c80030f7600cc007802313a2017c190804b04f61f54481803f063a0014254800101ce) (q (ReplayFast.packedGroup 3 0x40018009006a00fc01e8362801f280c0098011001e001401d847f0b422cfc1af86fb001a000400f83130006005446087630cfa29bc277877f0c32397c3ab83e716ce07cc32c401580260044007803b000613bc006805714dd004e000801f050e280a007c00f14d900460048a3e801f0084002c007005e006c0008055001e004c45f89271182001401d8001003e2d340018031165213bc0068035008a22ac01e85d1025e10ec14486cf051a1b4450e85a3115201ec10a400f805e002401d8005001e000402a801f001a00d439080b111c600540f38763117e044439a8060801f1e5c27580190b29001601d800d001e) (ReplayFast.packedGroup 0 0x2c00380010f76003a000c00500762cfc23f8157001a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  intro h32 h44 h58 h59 h64 h112 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,Z4068,Z970,Z970⟩,Z1733,(R Z2433 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3760,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u120 Z1202 120),Z4153,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1883,Z2650⟩,⟨⟨Z526,Z3915,Z526,Z526⟩,Z1377,(R u121 Z2096 121),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z800 1),Z3994,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1528 u96 96),Z2285,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3566,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1003,Z4087,Z1003,Z1003⟩,Z1775,Z2511⟩,⟨⟨(R u65 Z408 65),Z3801,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1255 121),(R u70 Z1938 70),Z2681⟩,⟨⟨Z590,Z3934,Z590,Z590⟩,Z1403,Z2144,(R u120 Z2837 120)⟩,⟨⟨Z847,Z4013,Z847,Z847⟩,Z1552,Z2329,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z164,Z3616,Z164,Z164⟩,⟨Z1079,Z4116,Z1079,Z1079⟩,Z1815,(R Z2563 u58 58)⟩,⟨⟨Z454,Z3859,Z454,Z454⟩,Z1303,(R u7 Z1976 7),Z2721⟩,⟨⟨(R u6 Z638 6),Z3956,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1451,(R (R Z2191 u44 44) u59 59),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z889,Z4031,Z889,Z889⟩,(R u32 Z1595 32),Z2365,Z3319⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3712,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1139 71),Z4134,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1841,Z2617⟩,⟨⟨Z490,Z3896,Z490,Z490⟩,Z1350,(R Z2034 u56 56),Z2758⟩,⟨⟨(R u7 Z706 7),Z3975,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1482 32),Z2251,Z3052⟩,⟨⟨Z928,Z4049,Z928,Z928⟩,(R u65 Z1684 65),Z2394,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z977,Z4072,Z977,Z977⟩,Z1743,(R u64 Z2449 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3775,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u57 Z1223 57),Z4159,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1890,Z2657⟩,⟨⟨(R Z552 u44 44),Z3919,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u32 Z1382 32),(R u121 Z2104 121),Z2804⟩,⟨⟨(R u1 Z808 1),Z3998,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1533 u96 96),Z2299,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3572,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1022,Z4103,Z1022,Z1022⟩,Z1783,(R u121 Z2523 121)⟩,⟨⟨Z417,Z3817,Z417,Z417⟩,(R u121 Z1261 121),(R u70 Z1946 70),(R u120 Z2685 120)⟩,⟨⟨(R Z602 u5 5),Z3938,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1411,Z2156,(R u120 Z2841 120)⟩,⟨⟨Z856,Z4017,Z856,Z856⟩,Z1573,Z2334,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z190,Z3652,Z190,Z190⟩,⟨(R u70 Z1093 70),Z4121,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1823 u44 44),Z2570⟩,⟨⟨Z466,Z3866,Z466,Z466⟩,(R Z1317 u122 122),(R u71 Z1993 71),Z2732⟩,⟨⟨(R u70 Z667 70),Z3960,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,Z2197,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z897,Z4036,Z897,Z897⟩,(R u32 Z1608 32),(R Z2377 u112 112),Z3327⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3718,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1150 71),Z4139,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1847,Z2626⟩,⟨⟨Z503,Z3901,Z503,Z503⟩,Z1356,(R Z2059 u112 112),Z2771⟩,⟨⟨(R u71 Z721 71),Z3979,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,Z2258,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z937,Z4054,Z937,Z937⟩,Z1695,Z2401,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z4078,Z982,Z982⟩,Z1748,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z376 1),Z3782,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u57 Z1231 57),Z4166,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1901 u69 69),Z2667⟩,⟨⟨Z563,(R Z3923 u112 112),Z563,Z563⟩,(R u32 Z1387 32),Z2112,Z2819⟩,⟨⟨(R u65 Z828 65),Z4002,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1537 32),Z2313,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3578,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,Z4107,Z1041,Z1041⟩,Z1794,(R u121 Z2531 121)⟩,⟨⟨Z431,Z3833,Z431,Z431⟩,(R Z1292 u58 58),(R u70 Z1951 70),Z2689⟩,⟨⟨Z616,Z3944,Z616,Z616⟩,Z1421,(R Z2166 u122 122),Z2849⟩,⟨⟨Z866,Z4022,Z866,Z866⟩,Z1579,Z2339,(R u64 (R u32 Z3271 32) 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3665,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1100 70),Z4125,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1827,(R Z2588 u122 122)⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,(R Z1321 u122 122),(R u71 Z2000 71),Z2742⟩,⟨⟨(R u70 Z674 70),(R Z3964 u112 112),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1466,Z2207,(R u57 Z2926 57)⟩,⟨⟨Z905,(R Z4040 u112 112),Z905,Z905⟩,(R u1 Z1659 1),Z2382,Z3335⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3724,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1156 71),(R Z4144 u112 112),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1852,Z2639⟩,⟨⟨Z512,Z3905,Z512,Z512⟩,Z1365,(R u57 Z2072 57),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z729 71),Z3983,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1494 32),Z2265,(R u57 Z3106 57)⟩,⟨⟨Z947,Z4058,Z947,Z947⟩,Z1704,Z2422,Z3408⟩⟩⟩,⟨⟨⟨⟨Z35,Z3534,Z35,Z35⟩,⟨Z998,(R Z4082 u112 112),Z998,Z998⟩,Z1754,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z396 65),Z3787,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1246 121),(R u6 Z1914 6),Z2677⟩,⟨⟨Z577,Z3927,Z577,Z577⟩,(R u32 Z1392 32),(R (R Z2138 u44 44) u58 58),(R u120 Z2833 120)⟩,⟨⟨(R u65 Z835 65),Z4009,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1541 32),(R Z2325 u125 125),(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3593,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1053 u69 69),Z4112,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1799,Z2553⟩,⟨⟨Z440,Z3840,Z440,Z440⟩,Z1296,(R u7 Z1965 7),Z2693⟩,⟨⟨Z625,Z3950,Z625,Z625⟩,(R Z1426 u96 96),Z2170,(R u120 Z2888 120)⟩,⟨⟨Z878,Z4026,Z878,Z878⟩,(R Z1584 u96 96),Z2360,(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3696,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1122 7),Z4130,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1836,(R Z2593 u122 122)⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,(R Z1345 u59 59),Z2005,(R Z2750 u125 125)⟩,⟨⟨Z682,Z3968,Z682,Z682⟩,(R Z1478 u125 125),(R Z2219 u123 123),(R u121 Z2942 121)⟩,⟨⟨Z921,Z4045,Z921,Z921⟩,(R u65 Z1676 65),Z2387,Z3351⟩⟩,⟨⟨⟨Z315,Z3739,Z315,Z315⟩,⟨(R u32 Z1174 32),Z4148,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R Z1874 u5 5),(R Z2645 u123 123)⟩,⟨⟨Z521,Z3909,Z521,Z521⟩,(R Z1373 u123 123),(R u57 Z2080 57),Z2788⟩,⟨⟨(R u32 Z745 32),Z3988,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1516,(R Z2274 u112 112),(R u57 Z3116 57)⟩,⟨⟨Z952,Z4063,Z952,Z952⟩,Z1721,(R Z2429 u112 112),Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3443,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z973,(R Z4069 u112 112),Z973,Z973⟩,Z1736,(R u64 Z2438 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3762,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1210 u96 96),Z4155,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1884,Z2651⟩,⟨⟨Z527,Z3916,Z527,Z527⟩,Z1378,(R u121 Z2098 121),(R u120 Z2794 120)⟩,⟨⟨(R u1 Z802 1),Z3995,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1529 u96 96),Z2291,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3568,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,Z4088,Z1004,Z1004⟩,Z1777,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z409 65),Z3803,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1257 121),(R u70 Z1940 70),Z2682⟩,⟨⟨Z596,Z3935,Z596,Z596⟩,Z1404,Z2145,(R u120 Z2838 120)⟩,⟨⟨Z849,Z4014,Z849,Z849⟩,Z1553,Z2330,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z187,Z3619,Z187,Z187⟩,⟨(R u70 Z1086 70),Z4117,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1818,(R Z2565 u58 58)⟩,⟨⟨Z457,Z3861,Z457,Z457⟩,Z1306,(R u7 Z1978 7),Z2722⟩,⟨⟨(R u6 Z651 6),Z3957,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1453,(R (R Z2193 u44 44) u59 59),(R u120 Z2908 120)⟩,⟨⟨Z892,Z4032,Z892,Z892⟩,(R u64 (R u32 Z1596 32) 64),Z2372,Z3320⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3713,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1142 71),Z4135,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1842,(R Z2618 u59 59)⟩,⟨⟨Z493,Z3897,Z493,Z493⟩,Z1351,(R Z2035 u56 56),Z2759⟩,⟨⟨Z709,Z3976,Z709,Z709⟩,(R u32 Z1483 32),Z2252,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z931,Z4051,Z931,Z931⟩,(R u65 Z1685 65),Z2395,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z978,Z4074,Z978,Z978⟩,Z1744,Z2450⟩,⟨⟨Z368,Z3776,Z368,Z368⟩,⟨(R u57 Z1225 57),Z4160,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1892,Z2661⟩,⟨⟨(R Z553 u44 44),Z3920,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1383,(R u121 Z2106 121),Z2806⟩,⟨⟨(R u65 Z821 65),(R Z3999 u112 112),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,Z2303,Z3204⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,⟨Z1034,Z4104,Z1034,Z1034⟩,Z1784,(R u121 Z2525 121)⟩,⟨⟨Z421,Z3818,Z421,Z421⟩,Z1263,(R u70 Z1947 70),(R u120 Z2686 120)⟩,⟨⟨Z607,Z3940,Z607,Z607⟩,Z1415,Z2158,Z2843⟩,⟨⟨Z858,Z4018,Z858,Z858⟩,Z1575,Z2335,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3653,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u70 Z1095 70),Z4122,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1824 u44 44),Z2573⟩,⟨⟨Z468,Z3868,Z468,Z468⟩,(R Z1318 u122 122),(R u71 Z1994 71),Z2733⟩,⟨⟨(R u70 Z668 70),Z3961,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1460,Z2200,(R u57 Z2923 57)⟩,⟨⟨Z898,Z4037,Z898,Z898⟩,(R u1 Z1644 1),(R Z2378 u112 112),Z3328⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3719,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1152 71),(R Z4140 u112 112),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1848,Z2627⟩,⟨⟨Z506,Z3902,Z506,Z506⟩,Z1359,Z2064,(R Z2777 u56 56)⟩,⟨⟨(R u71 Z723 71),Z3980,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,Z2259,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z939,(R Z4055 u112 112),Z939,Z939⟩,Z1696,Z2419,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3509,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,Z4079,Z984,Z984⟩,Z1749,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z379 1),Z3783,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u57 Z1232 57),Z4167,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1902 u69 69),(R u120 Z2674 120)⟩,⟨⟨Z569,(R Z3924 u112 112),Z569,Z569⟩,(R u32 Z1388 32),Z2117,Z2823⟩,⟨⟨(R u65 Z830 65),Z4003,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1538 32),Z2315,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3579,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1045,Z4108,Z1045,Z1045⟩,Z1795,(R u121 Z2532 121)⟩,⟨⟨Z433,Z3835,Z433,Z433⟩,(R Z1293 u58 58),Z1952,(R u120 Z2690 120)⟩,⟨⟨Z618,Z3946,Z618,Z618⟩,(R Z1422 u96 96),(R Z2167 u122 122),Z2850⟩,⟨⟨Z873,Z4023,Z873,Z873⟩,(R Z1581 u96 96),Z2340,(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3670,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1102 70),Z4126,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1828,(R Z2589 u122 122)⟩,⟨⟨Z473,Z3876,Z473,Z473⟩,Z1322,(R u71 Z2002 71),Z2745⟩,⟨⟨(R u70 Z676 70),Z3965,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,Z2209,(R u57 Z2927 57)⟩,⟨⟨Z907,Z4041,Z907,Z907⟩,(R u65 Z1670 65),Z2383,Z3337⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3733,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1158,(R Z4145 u112 112),Z1158,Z1158⟩,Z1860,(R Z2641 u123 123)⟩,⟨⟨Z513,Z3906,Z513,Z513⟩,(R Z1370 u123 123),(R u57 Z2074 57),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z730 71),Z3984,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1512,Z2269,(R u57 Z3110 57)⟩,⟨⟨Z949,Z4060,Z949,Z949⟩,Z1705,Z2424,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3546,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z999,Z4083,Z999,Z999⟩,Z1760,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z399 65),Z3789,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1249 121),(R u6 Z1918 6),(R u120 Z2678 120)⟩,⟨⟨Z578,Z3928,Z578,Z578⟩,(R u32 Z1393 32),(R (R Z2140 u44 44) u58 58),(R u120 Z2834 120)⟩,⟨⟨(R u65 Z837 65),Z4010,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1545,(R Z2326 u125 125),(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3596,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1054 u69 69),Z4113,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1800,Z2557⟩,⟨⟨Z450,Z3841,Z450,Z450⟩,Z1297,(R u7 Z1971 7),Z2697⟩,⟨⟨(R Z627 u69 69),Z3951,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1427 u96 96),Z2181,(R u120 Z2889 120)⟩,⟨⟨Z880,Z4027,Z880,Z880⟩,(R Z1585 u96 96),Z2361,(R u64 (R u32 Z3283 32) 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3707,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1127 7),Z4131,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1837,Z2594⟩,⟨⟨Z480,Z3882,Z480,Z480⟩,(R Z1346 u59 59),Z2011,(R Z2751 u125 125)⟩,⟨⟨Z686,Z3970,Z686,Z686⟩,(R Z1479 u125 125),(R Z2220 u123 123),(R u121 Z2943 121)⟩,⟨⟨Z924,Z4046,Z924,Z924⟩,(R u65 Z1679 65),Z2388,Z3352⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3756,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1186 u56 56),Z4150,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R Z1875 u5 5),(R Z2646 u123 123)⟩,⟨⟨Z522,Z3910,Z522,Z522⟩,(R Z1374 u123 123),(R u57 Z2081 57),(R u120 Z2790 120)⟩,⟨⟨(R u32 Z751 32),Z3991,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1517,(R Z2275 u112 112),(R u57 Z3117 57)⟩,⟨⟨Z954,Z4065,Z954,Z954⟩,Z1722,(R Z2430 u112 112),Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z975,Z4070,Z975,Z975⟩,Z1741,(R u64 Z2443 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3763,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1216,Z4156,Z1216,Z1216⟩,Z1886,Z2655⟩,⟨⟨(R Z550 u44 44),Z3917,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u32 Z1380 32),(R u121 Z2100 121),Z2796⟩,⟨⟨(R u1 Z804 1),Z3996,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1530 u96 96),Z2297,Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3569,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1013,Z4089,Z1013,Z1013⟩,Z1778,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z411 65),Z3805,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1258 121),(R u70 Z1941 70),Z2683⟩,⟨⟨Z599,Z3936,Z599,Z599⟩,Z1405,Z2147,(R u120 Z2839 120)⟩,⟨⟨Z850,Z4015,Z850,Z850⟩,Z1571,Z2332,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨Z188,Z3620,Z188,Z188⟩,⟨(R u70 Z1089 70),Z4118,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1820 u44 44),(R Z2566 u58 58)⟩,⟨⟨Z459,Z3862,Z459,Z459⟩,Z1307,(R u71 Z1988 71),Z2725⟩,⟨⟨(R u70 Z661 70),Z3958,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1455,(R (R Z2194 u44 44) u59 59),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z894,Z4033,Z894,Z894⟩,(R u64 (R u32 Z1597 32) 64),Z2374,Z3321⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3715,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1144 71),Z4137,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1843,(R Z2619 u59 59)⟩,⟨⟨Z496,Z3898,Z496,Z496⟩,Z1353,(R u120 Z2043 120),Z2760⟩,⟨⟨(R u71 Z717 71),Z3977,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1485 32),Z2253,Z3098⟩,⟨⟨Z933,Z4052,Z933,Z933⟩,Z1687,Z2396,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z979,Z4075,Z979,Z979⟩,Z1745,(R Z2457 u44 44)⟩,⟨⟨(R u1 Z370 1),Z3778,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u57 Z1226 57),Z4161,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1895,Z2662⟩,⟨⟨Z556,Z3921,Z556,Z556⟩,Z1384,(R u121 Z2107 121),Z2817⟩,⟨⟨(R u65 Z824 65),(R Z4000 u112 112),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1535 32),Z2304,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3575,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1035,(R Z4105 u112 112),Z1035,Z1035⟩,Z1786,(R u121 Z2528 121)⟩,⟨⟨Z424,Z3823,Z424,Z424⟩,Z1269,(R u70 Z1949 70),Z2687⟩,⟨⟨Z609,Z3942,Z609,Z609⟩,Z1416,Z2161,Z2846⟩,⟨⟨Z860,Z4020,Z860,Z860⟩,Z1576,Z2336,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3656,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1097 70),Z4123,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1825 u44 44),Z2579⟩,⟨⟨Z469,Z3873,Z469,Z469⟩,(R Z1319 u122 122),(R u71 Z1997 71),Z2736⟩,⟨⟨(R u70 Z670 70),Z3962,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1462,Z2201,(R u57 Z2924 57)⟩,⟨⟨Z902,Z4038,Z902,Z902⟩,(R u1 Z1647 1),(R Z2379 u112 112),Z3331⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3721,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1153 71),(R Z4141 u112 112),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1850,Z2630⟩,⟨⟨Z507,Z3903,Z507,Z507⟩,Z1360,(R u57 Z2067 57),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z726 71),Z3981,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1492 32),Z2263,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z942,Z4056,Z942,Z942⟩,Z1698,Z2420,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3512,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z988,Z4080,Z988,Z988⟩,Z1751,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z383 1),Z3784,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1234 57),Z1905,Z2675⟩,⟨⟨Z574,Z3925,Z574,Z574⟩,Z1389,Z2126,Z2824⟩,⟨⟨(R u65 Z832 65),Z4004,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1539 32),Z2317,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3589,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1048,Z4110,Z1048,Z1048⟩,Z1796,Z2537⟩,⟨⟨Z434,Z3837,Z434,Z434⟩,(R Z1294 u58 58),Z1958,(R u120 Z2691 120)⟩,⟨⟨Z619,Z3947,Z619,Z619⟩,(R Z1423 u96 96),(R Z2168 u122 122),Z2858⟩,⟨⟨Z875,(R Z4024 u112 112),Z875,Z875⟩,(R Z1582 u96 96),Z2341,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3689,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1103 70),Z4127,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1830,(R Z2591 u122 122)⟩,⟨⟨Z474,Z3878,Z474,Z474⟩,Z1336,(R u71 Z2003 71),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3966,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1476 u125 125),Z2214,(R u57 Z2928 57)⟩,⟨⟨Z913,Z4042,Z913,Z913⟩,(R u65 Z1673 65),Z2384,Z3339⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3735,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1163,(R Z4146 u112 112),Z1163,Z1163⟩,Z1866,(R Z2642 u123 123)⟩,⟨⟨Z516,Z3907,Z516,Z516⟩,(R Z1371 u123 123),(R u57 Z2076 57),Z2784⟩,⟨⟨(R u71 Z732 71),Z3986,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1513,(R Z2270 u112 112),(R u57 Z3111 57)⟩,⟨⟨Z950,Z4061,Z950,Z950⟩,Z1707,Z2425,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3563,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1000,Z4084,Z1000,Z1000⟩,Z1763,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z403 65),Z3791,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1251 121),(R u6 Z1920 6),(R u120 Z2679 120)⟩,⟨⟨Z579,Z3930,Z579,Z579⟩,(R u32 Z1394 32),(R (R Z2141 u44 44) u58 58),(R u120 Z2835 120)⟩,⟨⟨Z840,Z4011,Z840,Z840⟩,Z1546,(R Z2327 u125 125),Z3257⟩⟩,⟨⟨⟨Z161,Z3613,Z161,Z161⟩,⟨Z1057,Z4114,Z1057,Z1057⟩,Z1803,Z2560⟩,⟨⟨Z451,Z3854,Z451,Z451⟩,Z1300,(R u7 Z1973 7),Z2700⟩,⟨⟨(R Z628 u69 69),Z3952,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,Z2185,(R u120 Z2897 120)⟩,⟨⟨Z882,Z4029,Z882,Z882⟩,(R u32 Z1589 32),Z2362,Z3317⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3708,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1129 7),(R Z4132 u112 112),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1839,(R Z2615 u59 59)⟩,⟨⟨Z481,Z3883,Z481,Z481⟩,(R Z1347 u59 59),Z2016,(R Z2752 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3973,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1480 u125 125),(R Z2221 u123 123),(R u121 Z2944 121)⟩,⟨⟨Z925,Z4047,Z925,Z925⟩,(R u65 Z1681 65),Z2389,Z3353⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3758,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u120 Z1193 120),Z4151,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1880,Z2647⟩,⟨⟨Z524,Z3911,Z524,Z524⟩,Z1375,(R u57 Z2083 57),(R u120 Z2791 120)⟩,⟨⟨(R u32 Z758 32),Z3992,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1525,Z2276,(R u57 Z3118 57)⟩,⟨⟨Z955,Z4066,Z955,Z955⟩,Z1727,(R Z2431 u112 112),Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3446,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,Z4071,Z976,Z976⟩,Z1742,Z2444⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3774,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u57 Z1220 57),Z4157,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1889,Z2656⟩,⟨⟨(R Z551 u44 44),Z3918,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u32 Z1381 32),(R u121 Z2102 121),Z2797⟩,⟨⟨(R u1 Z806 1),Z3997,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1531 u96 96),Z2298,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3570,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,Z4102,Z1019,Z1019⟩,Z1780,(R u121 Z2522 121)⟩,⟨⟨(R u65 Z412 65),Z3806,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1260 121),(R u70 Z1944 70),(R u120 Z2684 120)⟩,⟨⟨(R Z601 u5 5),Z3937,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1410,Z2154,(R u120 Z2840 120)⟩,⟨⟨Z854,Z4016,Z854,Z854⟩,Z1572,Z2333,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨Z189,Z3651,Z189,Z189⟩,⟨(R u70 Z1091 70),Z4120,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1821 u44 44),(R Z2567 u58 58)⟩,⟨⟨Z463,Z3863,Z463,Z463⟩,Z1312,(R u71 Z1991 71),Z2730⟩,⟨⟨(R u70 Z664 70),Z3959,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,(R (R Z2195 u44 44) u59 59),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z896,Z4034,Z896,Z896⟩,(R u64 (R u32 Z1607 32) 64),(R Z2376 u112 112),Z3323⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3716,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1146 71),Z4138,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1846,Z2623⟩,⟨⟨Z500,Z3900,Z500,Z500⟩,Z1354,(R u120 Z2049 120),Z2770⟩,⟨⟨(R u71 Z720 71),Z3978,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2257,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z935,Z4053,Z935,Z935⟩,Z1693,Z2398,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,Z4076,Z980,Z980⟩,Z1746,Z2488⟩,⟨⟨(R u1 Z373 1),Z3780,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u57 Z1229 57),Z4165,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1900 u69 69),Z2663⟩,⟨⟨Z557,Z3922,Z557,Z557⟩,(R u32 Z1386 32),(R u121 Z2109 121),Z2818⟩,⟨⟨(R u65 Z826 65),Z4001,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1536 32),Z2306,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3577,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1039,Z4106,Z1039,Z1039⟩,Z1789,(R u121 Z2529 121)⟩,⟨⟨Z425,Z3830,Z425,Z425⟩,(R Z1291 u58 58),(R u70 Z1950 70),Z2688⟩,⟨⟨Z612,Z3943,Z612,Z612⟩,Z1417,(R Z2164 u122 122),Z2847⟩,⟨⟨Z863,Z4021,Z863,Z863⟩,Z1578,Z2337,(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3658,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1099 70),(R Z4124 u112 112),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1826,Z2583⟩,⟨⟨Z471,Z3874,Z471,Z471⟩,(R Z1320 u122 122),(R u71 Z1999 71),Z2738⟩,⟨⟨(R u70 Z673 70),(R Z3963 u112 112),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1465,Z2203,(R u57 Z2925 57)⟩,⟨⟨Z903,Z4039,Z903,Z903⟩,(R u1 Z1653 1),(R Z2381 u112 112),Z3333⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3722,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1155 71),(R Z4142 u112 112),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1851,Z2632⟩,⟨⟨Z510,Z3904,Z510,Z510⟩,Z1362,(R u57 Z2070 57),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z727 71),Z3982,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1493 32),Z2264,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z945,Z4057,Z945,Z945⟩,Z1701,Z2421,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3515,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z994,Z4081,Z994,Z994⟩,Z1752,(R u57 Z2497 57)⟩,⟨⟨Z391,Z3786,Z391,Z391⟩,(R u57 Z1235 57),(R u6 Z1909 6),Z2676⟩,⟨⟨Z575,Z3926,Z575,Z575⟩,Z1391,Z2135,(R Z2830 u56 56)⟩,⟨⟨(R u65 Z834 65),Z4006,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1540 32),(R Z2323 u125 125),Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3591,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1051 u69 69),Z4111,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1798,Z2541⟩,⟨⟨Z437,Z3839,Z437,Z437⟩,(R Z1295 u58 58),(R u7 Z1962 7),(R u120 Z2692 120)⟩,⟨⟨Z622,Z3948,Z622,Z622⟩,(R Z1424 u96 96),(R Z2169 u122 122),(R u120 Z2886 120)⟩,⟨⟨Z876,Z4025,Z876,Z876⟩,(R Z1583 u96 96),Z2342,(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3691,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1110,Z4129,Z1110,Z1110⟩,Z1833,(R Z2592 u122 122)⟩,⟨⟨Z477,Z3880,Z477,Z477⟩,(R Z1344 u59 59),(R u71 Z2004 71),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3967,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1477 u125 125),(R Z2217 u123 123),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z916,Z4043,Z916,Z916⟩,(R u65 Z1675 65),Z2385,Z3341⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3737,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u32 Z1168 32),Z4147,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1869,(R Z2644 u123 123)⟩,⟨⟨Z519,Z3908,Z519,Z519⟩,(R Z1372 u123 123),(R u57 Z2078 57),Z2787⟩,⟨⟨Z735,Z3987,Z735,Z735⟩,Z1514,(R Z2271 u112 112),(R u57 Z3112 57)⟩,⟨⟨Z951,Z4062,Z951,Z951⟩,Z1710,Z2427,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3564,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1001,Z4085,Z1001,Z1001⟩,Z1769,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z405 65),Z3792,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1252 121),(R u70 Z1935 70),(R u120 Z2680 120)⟩,⟨⟨Z580,Z3933,Z580,Z580⟩,Z1395,(R (R Z2143 u44 44) u58 58),(R u120 Z2836 120)⟩,⟨⟨Z845,Z4012,Z845,Z845⟩,Z1547,(R Z2328 u125 125),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z163,Z3615,Z163,Z163⟩,⟨(R u6 Z1063 6),(R Z4115 u112 112),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1812,(R Z2562 u58 58)⟩,⟨⟨Z453,Z3858,Z453,Z453⟩,Z1301,(R u7 Z1974 7),Z2702⟩,⟨⟨Z633,Z3955,Z633,Z633⟩,Z1450,Z2188,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z886,Z4030,Z886,Z886⟩,(R u64 (R u32 Z1591 32) 64),Z2363,Z3318⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3710,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1130 7),Z4133,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1840,(R Z2616 u59 59)⟩,⟨⟨Z484,Z3895,Z484,Z484⟩,Z1349,Z2022,Z2753⟩,⟨⟨(R u7 Z700 7),Z3974,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1481,(R Z2222 u123 123),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z926,Z4048,Z926,Z926⟩,(R u65 Z1682 65),Z2393,Z3372⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3759,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u120 Z1196 120),Z4152,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1881,Z2649⟩,⟨⟨Z525,Z3912,Z525,Z525⟩,(R u32 Z1376 32),(R u121 Z2093 121),(R u120 Z2792 120)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3993,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1526,Z2277,(R u57 Z3122 57)⟩,⟨⟨Z963,Z4067,Z963,Z963⟩,Z1731,(R Z2432 u112 112),Z3439⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
