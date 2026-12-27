import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2446607 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15033171973) (lf 286725) (lf 286725)) (lf 89464347826477860678582280) (lf 1679437) (lf 16980484301)) (node (node (lf 1695879) (lf 835601) (lf 1695879) (lf 1695879)) (lf 12819226791) (lf 1630359) (lf 14093889002892771967038)) (node (node (lf 6789122479188201341064) (lf 12483084346) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416614552) (lf 139103322218701) (lf 3457321)) (node (lf 2214846489) (lf 12819316910) (lf 57731273482279) (lf 3457381))) (node (node (node (lf 1089541) (lf 1187975) (lf 1089541) (lf 1089541)) (lf 102815948431523) (lf 8707854109071898132676) (lf 131407344681134)) (node (node (lf 1812111379) (lf 123155503644696) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 51133398278219) (lf 3187075)) (node (node (lf 120409073885339) (lf 125358553464916) (lf 120409073885339) (lf 120409073885339)) (lf 104466222637210) (lf 123710025195727) (lf 3522869)) (node (lf 3422871587) (lf 13356277955) (lf 66527500738633) (lf 3359091))) (node (node (node (lf 1368199) (lf 15033171975) (lf 1368199) (lf 1368199)) (lf 7315267629) (lf 16040714443) (lf 1153051262549885104)) (node (node (lf 46732801187861) (lf 128654135607336) (lf 46732801187861) (lf 46732801187861)) (lf 103366442524820) (lf 999920078253801626) (lf 3260685)) (node (node (lf 6241361941) (lf 15033368672) (lf 6241361941) (lf 6241361941)) (lf 8389107757) (lf 1013431976714698912) (lf 3391811)) (node (lf 88255274378863047984037892) (lf 1026932878448541828) (lf 109412288176132714901618730) (lf 3416479))) (node (node (node (lf 1679517) (lf 11275477032) (lf 1679517) (lf 1679517)) (lf 3288719403) (lf 12470404363979179180050) (lf 2072701)) (node (node (lf 30238247673875) (lf 12482723894) (lf 30238247673875) (lf 30238247673875)) (lf 3825655833) (lf 68725718556749) (lf 3277079)) (node (node (lf 4228128799) (lf 1032312) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 59930162520101) (lf 3391835)) (node (lf 56628003282983) (lf 50033081278531) (lf 68726792429613) (lf 10200743941)))) (node (node (node (node (lf 548899) (lf 835589) (lf 548899) (lf 548899)) (lf 101716168319113) (lf 6241755205) (lf 9298226494919463764140)) (node (node (lf 927837191354318982) (lf 983057) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 6510256153) (lf 70927023841377)) (node (node (lf 828750302635278472) (lf 12483280954) (lf 828750302635278472) (lf 828750302635278472)) (lf 33539064422427) (lf 8265136760400524181660) (lf 3260715)) (node (lf 6509830169) (lf 105015844126878) (lf 13208364209916567371846) (lf 3424615))) (node (node (node (lf 565253) (lf 11275395112) (lf 565253) (lf 565253)) (lf 129204361715875) (lf 5302214727) (lf 16040927409)) (node (node (lf 5570224147) (lf 10201530392) (lf 5570224147) (lf 5570224147)) (lf 3959840803) (lf 50033349713947) (lf 3260675)) (node (node (lf 120409073868947) (lf 138552693194836) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 14967070927) (lf 3473719)) (node (lf 11208532131) (lf 1613893) (lf 15638241449) (lf 3539315))) (node (node (node (lf 684626317392527492) (lf 835591) (lf 684626317392527492) (lf 684626317392527492)) (lf 90673421238059478307651620) (lf 53331750412361) (lf 1666398938913718322)) (node (node (lf 99516071190675) (lf 12080037940) (lf 99516071190675) (lf 99516071190675)) (lf 30239992635415) (lf 53332555817045) (lf 3211535)) (node (node (lf 12684861595) (lf 128658162139236) (lf 12684861595) (lf 12684861595)) (lf 103916399665325) (lf 1153045214430625952) (lf 3457353)) (node (lf 125905692565667) (lf 1630279) (lf 130857723322570) (lf 3359103))) (node (node (node (lf 385041) (lf 1187894) (lf 385041) (lf 385041)) (lf 3154468903) (lf 51132995624981) (lf 141304224653533)) (node (node (lf 10671562903) (lf 15033172022) (lf 10671562903) (lf 10671562903)) (lf 66524279136281) (lf 123709890978005) (lf 3277083)) (node (lf 6375596055) (lf 4228309039) (lf 13134550210374361710628) (lf 3342685)) (node (lf 88858040197222780681601030) (lf 12175256455500821782594) (lf 15906726117) (lf 12080021509)))) (node (node (node (node (lf 1597573) (lf 983045) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 14027432139) (lf 61030076833839)) (node (node (lf 401425) (lf 1032209) (lf 401425) (lf 401425)) (lf 11215841098488869093392) (lf 8120967241) (lf 8658083937)) (node (node (lf 50031738724379) (lf 15301640264) (lf 50031738724379) (lf 50031738724379)) (lf 94905178124558541550600218) (lf 1826911) (lf 3244337)) (node (lf 1008894837821505680) (lf 11806492702015303909408) (lf 13208364209366475784230) (lf 3391851))) (node (node (node (lf 1613957) (lf 1105974) (lf 1613957) (lf 1613957)) (lf 1053937981860438178) (lf 7449862223) (lf 17248886993)) (node (node (lf 10403111059) (lf 11274731560) (lf 10403111059) (lf 10403111059)) (lf 33538661834789) (lf 104576584816600607743361050) (lf 3449251)) (node (node (lf 1286173) (lf 14630568026) (lf 1286173) (lf 1286173)) (lf 33539064504365) (lf 6510338141) (lf 3440955)) (node (lf 1351717) (lf 55530505183301) (lf 61030211084331) (lf 3424633))) (node (node (node (lf 630801) (lf 983047) (lf 630801) (lf 630801)) (lf 15906218155) (lf 15101206735) (lf 8389615707)) (node (node (lf 117110136283283) (lf 119858847760436) (lf 117110136283283) (lf 117110136283283)) (lf 11437260579666835849238) (lf 51133398294605) (lf 3326223)) (node (node (lf 14832378013) (lf 15704342630) (lf 14832378013) (lf 14832378013)) (lf 139100906021021) (lf 6778806307) (lf 3293515)) (node (lf 125906229469349) (lf 56630151012419) (lf 130857655943338) (lf 3473791))) (node (node (node (lf 647199) (lf 1187912) (lf 647199) (lf 647199)) (lf 7449468967) (lf 12544200348022960848916) (lf 140754468700348)) (node (node (lf 18143619768341) (lf 983094) (lf 18143619768341) (lf 18143619768341)) (lf 66524279119913) (lf 121510733455565) (lf 3277089)) (node (lf 14966595743) (lf 8523341855) (lf 130307766132901) (lf 3342687)) (node (lf 95668787273862) (lf 120410282221763) (lf 139104127639781) (lf 12482723845)))) (node (node (node (node (lf 1335443) (lf 1032197) (lf 1335443) (lf 1335443)) (lf 10994520702001000833058) (lf 14027432133) (lf 69826438291503)) (node (node (lf 1450129) (lf 102264782405656) (lf 1450129) (lf 1450129)) (lf 797232803100295312) (lf 1794139) (lf 8658034785)) (node (node (lf 10404368998033204142098) (lf 16912449608) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559963) (lf 69825364451407) (lf 3375413)) (node (lf 2885984291) (lf 1597507) (lf 57731273498665) (lf 3342701))) (node (node (node (lf 319495) (lf 1105992) (lf 319495) (lf 319495)) (lf 4094009387) (lf 14966989007) (lf 1153052362330144944)) (node (node (lf 46732801122323) (lf 119858042454056) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 121510733373595) (lf 3211529)) (node (node (lf 2214830101) (lf 14630764634) (lf 2214830101) (lf 2214830101)) (lf 68723570860061) (lf 123710025212113) (lf 3408193)) (node (lf 55528357437477) (lf 125907840311491) (lf 61030076801067) (lf 3187075))) (node (node (node (lf 1286289) (lf 1032199) (lf 1286289) (lf 1286289)) (lf 15906218149) (lf 5704933443) (lf 8523833403)) (node (node (lf 117110136348821) (lf 128654940913716) (lf 117110136348821) (lf 117110136348821)) (lf 31339772813353) (lf 68725718605853) (lf 3277077)) (node (node (lf 8117414157133615939732) (lf 15704457322) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1135011022429913260) (lf 7181459523) (lf 3227987)) (node (lf 1368103) (lf 5436416071) (lf 59930565189677) (lf 1089543))) (node (node (node (lf 1433745) (lf 15033171985) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 14765695124) (lf 69826438225983)) (node (node (lf 3825410069) (lf 116560715481146) (lf 3825410069) (lf 3825410069)) (lf 8120639513) (lf 139103053766813) (lf 3309861)) (node (lf 12819095703) (lf 69823216705583) (lf 129757943210148) (lf 3260771)) (node (lf 57727649128487) (lf 129207314800843) (lf 139104127639725) (lf 14227767301))))) (node (node (node (node (node (lf 548871) (lf 15033475168) (lf 548871) (lf 548871)) (lf 89464347826477860678565896) (lf 5167996997) (lf 16980484269)) (node (node (lf 1433759) (lf 1187942) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 14899789974) (lf 14093884496544365527102)) (node (node (lf 720660063086346376) (lf 128655343566906) (lf 720660063086346376) (lf 720660063086346376)) (lf 12416516248) (lf 139103322218653) (lf 3522857)) (node (lf 6509830175) (lf 12819316894) (lf 61029942616103) (lf 3539301))) (node (node (node (lf 73733) (lf 10200743943) (lf 73733) (lf 73733)) (lf 129204227498147) (lf 1695823) (lf 16040960233)) (node (node (lf 3422724115) (lf 125354526933016) (lf 3422724115) (lf 3422724115)) (lf 3959873587) (lf 51133398278171) (lf 3195139)) (node (node (lf 102815008776339) (lf 14227914836) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844155546) (lf 123710025195679) (lf 3359031)) (node (lf 6644097059) (lf 13624713411) (lf 66527500738601) (lf 3391859))) (node (node (node (lf 1630343) (lf 15033491552) (lf 1630343) (lf 1630343)) (lf 4094009381) (lf 16040845519) (lf 1007667)) (node (node (lf 83417800140907063963435012) (lf 11275272232) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101167217803412) (lf 120960977551514) (lf 3293453)) (node (node (lf 6241624093) (lf 138553498501216) (lf 6241624093) (lf 6241624093)) (lf 8389107741) (lf 1153045214564941984) (lf 3424579)) (node (lf 95119098552483) (lf 1026937276495052932) (lf 131407546245323) (lf 3441021))) (node (node (node (lf 1679533) (lf 12080021521) (lf 1679533) (lf 1679533)) (lf 3288719399) (lf 1744981) (lf 14020102025499227553884)) (node (node (lf 30238650343447) (lf 589878) (lf 30238650343447) (lf 30238650343447)) (lf 8120639543) (lf 68725718556701) (lf 3162395)) (node (node (lf 6375612447) (lf 16912466044) (lf 6375612447) (lf 6375612447)) (lf 4228341815) (lf 59930430971941) (lf 3440987)) (node (lf 56628540153895) (lf 58829174300739) (lf 13429720636300764741676) (lf 10201636888)))) (node (node (node (node (lf 9518817198302440767492) (lf 1089638) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521225897) (lf 7315497029) (lf 1957999)) (node (node (lf 1187857) (lf 1187960) (lf 1187857) (lf 1187857)) (lf 26941189365801) (lf 8120868937) (lf 8658083965)) (node (node (lf 828750302635262088) (lf 14227767368) (lf 828750302635262088) (lf 828750302635262088)) (lf 32439015923739) (lf 9298167940976811278492) (lf 3309867)) (node (lf 87046200935750735069642768) (lf 4228358193) (lf 13208364209916567371814) (lf 3457383))) (node (node (node (lf 1122437) (lf 12080021511) (lf 1122437) (lf 1122437)) (lf 129205167055019) (lf 6375989323) (lf 17248919785)) (node (node (lf 3422773267) (lf 138548666662936) (lf 3422773267) (lf 3422773267)) (lf 3959840787) (lf 104576584825608357357961290) (lf 3293443)) (node (node (lf 837756402579759250) (lf 14228111444) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124085) (lf 14967070879) (lf 3522871)) (node (lf 11476967587) (lf 55530236715075) (lf 15638233256) (lf 3252619))) (node (node (node (lf 756683911430455428) (lf 1106022) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879686315) (lf 53331750395977) (lf 1693423836756508728)) (node (node (lf 117108257235091) (lf 102266661453876) (lf 117108257235091) (lf 117108257235091)) (lf 11437260579666835947558) (lf 53332555817037) (lf 3244303)) (node (node (lf 14832345243) (lf 15301804132) (lf 14832345243) (lf 14832345243)) (lf 103916399665309) (lf 6913040483) (lf 3162443)) (node (lf 125906229436579) (lf 43435608825923) (lf 130857723322538) (lf 3383707))) (node (node (node (lf 647185) (lf 12482723857) (lf 647185) (lf 647185)) (lf 4228243499) (lf 6241820741) (lf 141304224522429)) (node (node (lf 10671546515) (lf 15301640246) (lf 10671546515) (lf 10671546515)) (lf 3825639465) (lf 123709890977997) (lf 3522845)) (node (lf 6375858207) (lf 4228309023) (lf 13134568224772871192612) (lf 3211615)) (node (lf 88859811084653856798556166) (lf 12175328513094859710530) (lf 16980484331) (lf 12080685108)))) (node (node (node (node (lf 1204359) (lf 1089656) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 13758980293) (lf 69826438324303)) (node (node (lf 663569) (lf 1187966) (lf 663569) (lf 663569)) (lf 11879702701) (lf 6510157849) (lf 70926889590881)) (node (node (lf 50031738740763) (lf 835656) (lf 50031738740763) (lf 50031738740763)) (lf 94905178115550791936065562) (lf 69825498701915) (lf 3260721)) (node (lf 1008894837821472912) (lf 11806492702015303843872) (lf 1908841) (lf 3441003))) (node (node (node (lf 1105927) (lf 12482723847) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 100949364644900102929465414) (lf 17248886961)) (node (node (lf 84672462880915) (lf 102265856147496) (lf 84672462880915) (lf 84672462880915)) (lf 11363464596172608782372) (lf 104576584825607806998102042) (lf 3482023)) (node (node (lf 2214830107) (lf 128657491050586) (lf 2214830107) (lf 2214830107)) (lf 33539064504349) (lf 6510338081) (lf 3522875)) (node (lf 29139809902627) (lf 55531042054213) (lf 59930565173323) (lf 3449251))) (node (node (node (lf 368669) (lf 1106040) (lf 368669) (lf 368669)) (lf 11879686309) (lf 15101206733) (lf 8389615675)) (node (node (lf 99516339658901) (lf 123157382692916) (lf 99516339658901) (lf 99516339658901)) (lf 11437260579116744491030) (lf 68725718605909) (lf 3178773)) (node (node (lf 12684861589) (lf 983142) (lf 12684861589) (lf 12684861589)) (lf 139100905971885) (lf 7181492323) (lf 3457357)) (node (lf 125906229502117) (lf 12027628456416746422278) (lf 1941613) (lf 3506559))) (node (node (node (lf 647215) (lf 14227767313) (lf 647215) (lf 647215)) (lf 7449600047) (lf 121510330671253) (lf 1153060608667254972)) (node (node (lf 2214797335) (lf 16912449590) (lf 2214797335) (lf 2214797335)) (lf 66524279119897) (lf 139103053766869) (lf 3457315)) (node (lf 10671579287) (lf 34638576148527) (lf 128108474179749) (lf 3375457)) (node (lf 95668720124038) (lf 129206375243971) (lf 130307900350669) (lf 12483338298)))) (node (node (node (node (lf 1597587) (lf 1089662) (lf 1597587) (lf 1597587)) (lf 10994736874783114616866) (lf 14832738501) (lf 13503516619794991923246)) (node (node (lf 1712273) (lf 10201137176) (lf 1712273) (lf 1712273)) (lf 3691421747) (lf 52233044189267) (lf 17249050849)) (node (node (lf 120407194837147) (lf 1032264) (lf 120407194837147) (lf 120407194837147)) (lf 103916399583387) (lf 69825364451359) (lf 3391797)) (node (lf 3422855203) (lf 5033730115) (lf 66527500755017) (lf 3285391))) (node (node (node (lf 581639) (lf 14227767303) (lf 581639) (lf 581639)) (lf 7315234859) (lf 16040730831) (lf 1071986469257216176)) (node (node (lf 29139004497941) (lf 123156577386536) (lf 29139004497941) (lf 29139004497941)) (lf 11363464596172608667668) (lf 122610245001371) (lf 3178765)) (node (node (lf 4093911069) (lf 125359358771296) (lf 4093911069) (lf 4093911069)) (lf 4094074925) (lf 141302345490653) (lf 3440961)) (node (lf 55528894308389) (lf 125908377182403) (lf 109412288176133265261609034) (lf 3219847))) (node (node (node (lf 1417361) (lf 1106046) (lf 1417361) (lf 1417361)) (lf 15906349229) (lf 5704933395) (lf 8255266907)) (node (node (lf 7822122132367603810436) (lf 12080578612) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339772813337) (lf 68725987057749) (lf 3293461)) (node (node (lf 1302559) (lf 138554169589866) (lf 1302559) (lf 1302559)) (lf 1135011022429913244) (lf 7181459491) (lf 3277139)) (node (lf 30239321546787) (lf 99135754491495030974873608) (lf 68726792478797) (lf 1187845))) (node (node (node (lf 1695889) (lf 15033573472) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 14295793812) (lf 14093889002893577404510)) (node (node (lf 88520954929301) (lf 119859250413626) (lf 88520954929301) (lf 88520954929301)) (lf 66524279021593) (lf 123709890928845) (lf 3162407)) (node (lf 14966579351) (lf 69823216705567) (lf 127558718357668) (lf 3375461)) (node (lf 57727649128485) (lf 129207314768067) (lf 16980484325) (lf 14228168788))))) (node (node (node (node (node (lf 286739) (lf 15301640197) (lf 286739) (lf 286739)) (lf 101716168335497) (lf 7315497035) (lf 139104127590605)) (node (node (lf 1695903) (lf 15704342545) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 6510256201) (lf 2105473)) (node (node (lf 828750302635278484) (lf 12483231802) (lf 828750302635278484) (lf 828750302635278484)) (lf 1531963) (lf 139103053717709) (lf 3162411)) (node (lf 2214830105) (lf 105015844126878) (lf 61029808365607) (lf 3359079))) (node (node (node (lf 172037) (lf 10201653272) (lf 172037) (lf 172037)) (lf 129205167038635) (lf 6376005711) (lf 17248936169)) (node (node (lf 5570207763) (lf 10201382936) (lf 5570207763) (lf 5570207763)) (lf 3691405347) (lf 51133398212635) (lf 3219847)) (node (node (lf 120407194820755) (lf 128657088397396) (lf 120407194820755) (lf 120407194820755)) (lf 103366643761306) (lf 15101321423) (lf 3408183)) (node (lf 6644129827) (lf 13624729795) (lf 57731139051561) (lf 3424627))) (node (node (node (lf 40134926082057) (lf 15301640199) (lf 40134926082057) (lf 40134926082057)) (lf 7315234853) (lf 8781650092566125297862) (lf 811059)) (node (node (lf 83418980732527781374738436) (lf 138549740404776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103366241058964) (lf 122060489179290) (lf 3326221)) (node (node (lf 85837127663781805736280084) (lf 15033417824) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810925) (lf 9445746397716005126304) (lf 3227975)) (node (lf 99517145063587) (lf 8412670172895966150788) (lf 130307900137643) (lf 3473789))) (node (node (node (lf 918828892453732484) (lf 12080783412) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228259887) (lf 6241820755) (lf 14020102025499227553852)) (node (node (lf 10256524826167014998022) (lf 14227767350) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 31339772715033) (lf 105180088500219139439820828) (lf 3195163)) (node (lf 4228112411) (lf 4228341791) (lf 13134568226422340206660) (lf 3178845)) (node (lf 56628540137507) (lf 58829979639883) (lf 13429788191944845393964) (lf 11274616837)))) (node (node (node (node (lf 1204357) (lf 15704342533) (lf 1204357) (lf 1204357)) (lf 128105521160329) (lf 7315628109) (lf 69826438324327)) (node (node (lf 139273) (lf 16912449553) (lf 139273) (lf 139273)) (lf 3288719401) (lf 5704851481) (lf 70927023808609)) (node (node (lf 1269787) (lf 14630469704) (lf 1269787) (lf 1269787)) (lf 94905178124558541550665770) (lf 9298154428528259072156) (lf 3522861)) (node (lf 123705863954589) (lf 4094042145) (lf 13208337187768711561254) (lf 3539303))) (node (node (node (lf 1220741) (lf 12080701492) (lf 1220741) (lf 1220741)) (lf 129205167022243) (lf 6375989319) (lf 15906709713)) (node (node (lf 5570256915) (lf 10201579544) (lf 5570256915) (lf 5570256915)) (lf 92484965266054652776169490) (lf 104576584825608357357961242) (lf 3350935)) (node (node (lf 981871590655615122) (lf 123159932829786) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124061) (lf 1008928926708908190) (lf 3359035)) (node (lf 11476983971) (lf 55530505150531) (lf 1925227) (lf 3375481))) (node (node (node (lf 237585) (lf 15704342535) (lf 237585) (lf 237585)) (lf 11611234469) (lf 12396644407632502292496) (lf 8523849851)) (node (node (lf 99516339626131) (lf 12080185396) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579666835947542) (lf 68725987057755) (lf 3260687)) (node (node (lf 10805813397) (lf 138553766936676) (lf 10805813397) (lf 10805813397)) (lf 139100906021045) (lf 7181475939) (lf 3195211)) (node (lf 99517413531813) (lf 56629748359235) (lf 1071986469458493610) (lf 3408255))) (node (node (node (lf 253959) (lf 12483436602) (lf 253959) (lf 253959)) (lf 7449468971) (lf 6241820693) (lf 140754468831452)) (node (node (lf 711652314142883974) (lf 835638) (lf 711652314142883974) (lf 711652314142883974)) (lf 3825639449) (lf 139103322218715) (lf 3211553)) (node (lf 10805829787) (lf 8523341879) (lf 13134568226422339960868) (lf 3277151)) (node (lf 96218610196643) (lf 12175328519692063703115) (lf 15906726093) (lf 442373)))) (node (node (node (node (lf 1335431) (lf 16912449541) (lf 1335431) (lf 1335431)) (lf 58827831894059) (lf 14832738507) (lf 69826438324271)) (node (node (lf 1187977) (lf 92369177608216) (lf 1187977) (lf 1187977)) (lf 11879702697) (lf 8120967193) (lf 8658067577)) (node (node (lf 50031738707987) (lf 15704342600) (lf 50031738707987) (lf 50031738707987)) (lf 94905178124557991190806554) (lf 69825498701903) (lf 3309873)) (node (lf 1335331) (lf 11806492702015035408416) (lf 66527500755045) (lf 3457387))) (node (node (node (lf 73735) (lf 12483354682) (lf 73735) (lf 73735)) (lf 3288703019) (lf 14027448523) (lf 15638077617)) (node (node (lf 1220629) (lf 11274879016) (lf 1220629) (lf 1220629)) (lf 11363464596172608782356) (lf 122610379350219) (lf 3547567)) (node (node (lf 1946378261) (lf 14630715482) (lf 1946378261) (lf 1946378261)) (lf 68723570860085) (lf 6510321697) (lf 3350935)) (node (lf 55528894275619) (lf 55531042086981) (lf 59930565173291) (lf 3473785))) (node (node (node (lf 630829) (lf 16912449543) (lf 630829) (lf 630829)) (lf 12685025453) (lf 1008921229322190992) (lf 8523833451)) (node (node (lf 117108525703317) (lf 125356405981236) (lf 117108525703317) (lf 117108525703317)) (lf 1515577) (lf 51133398294557) (lf 3195157)) (node (node (lf 14832345237) (lf 16912449638) (lf 14832345237) (lf 14832345237)) (lf 139100905971869) (lf 6913024067) (lf 3490127)) (node (lf 6641602578041397330052) (lf 13893165251) (lf 68726792478821) (lf 3539327))) (node (node (node (lf 9961593105864873607174) (lf 14228267092) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 14765695172) (lf 139104060407996)) (node (node (lf 18143619751945) (lf 1032246) (lf 18143619751945) (lf 18143619751945)) (lf 3825541145) (lf 121510733455517) (lf 3178789)) (node (lf 12819095707) (lf 34638576148511) (lf 130307497435301) (lf 3408225)) (node (lf 1384489) (lf 129207314784459) (lf 130307900350637) (lf 589829)))) (node (node (node (node (lf 1597603) (lf 1187847) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 15906480325) (lf 16040943823)) (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 52233044189259) (lf 17249042656)) (node (node (lf 102814874558611) (lf 119860995244116) (lf 102814874558611) (lf 102814874558611)) (lf 105015911211163) (lf 12913153249393756454942) (lf 3424565)) (node (lf 6644080675) (lf 6644392003) (lf 66527500754985) (lf 3309935))) (node (node (node (lf 1122439) (lf 14228185172) (lf 1122439) (lf 1122439)) (lf 3288703013) (lf 13893198023) (lf 1153052362329948336)) (node (node (lf 46731190542357) (lf 125355600674856) (lf 46731190542357) (lf 46731190542357)) (lf 103915996881045) (lf 122060556427466) (lf 3195149)) (node (node (lf 6241394717) (lf 15033221216) (lf 6241394717) (lf 6241394717)) (lf 4094074909) (lf 123710025212065) (lf 3522881)) (node (lf 55528894341157) (lf 125908377247941) (lf 109412288176133265261609002) (lf 3375485))) (node (node (node (lf 1679505) (lf 10201735192) (lf 1679505) (lf 1679505)) (lf 8707709976289488486564) (lf 6107586627) (lf 8255266875)) (node (node (lf 7822230220957683957892) (lf 138550545711156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524279136309) (lf 68725987057741) (lf 3211543)) (node (node (lf 2214846491) (lf 15704506474) (lf 2214846491) (lf 2214846491)) (lf 1135011022429847708) (lf 106993846205060452603936802) (lf 3391829)) (node (lf 56627600613411) (lf 1663051) (lf 68726792478765) (lf 1089553))) (node (node (node (lf 1302663) (lf 15301640209) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 120960574849172) (lf 14093889002893577404478)) (node (node (lf 101715094462613) (lf 123157785346106) (lf 101715094462613) (lf 101715094462613)) (lf 101716973658265) (lf 139103322218709) (lf 3227943)) (node (lf 14966841503) (lf 69823216672815) (lf 129757741613220) (lf 3391845)) (node (lf 89464347826477860678582308) (lf 981897982156300482) (lf 15906676941) (lf 14630469637))))) (node (node (node (node (node (lf 548883) (lf 15301910628) (lf 548883) (lf 548883)) (lf 128104984289445) (lf 7315529805) (lf 139104127590573)) (node (node (lf 1695919) (lf 15704662122) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 8120967253) (lf 70927023841401)) (node (node (lf 828746454143238280) (lf 138550948364346) (lf 828746454143238280) (lf 828746454143238280)) (lf 34638710399019) (lf 139103053717661) (lf 3195179)) (node (lf 6509830173) (lf 12819218590) (lf 61029808136231) (lf 3408231))) (node (node (node (lf 303109) (lf 11274616839) (lf 303109) (lf 303109)) (lf 102816082649251) (lf 7449747535) (lf 16040927441)) (node (node (lf 1812127763) (lf 128653061865496) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 52232909905947) (lf 3227907)) (node (node (lf 120409073901723) (lf 14228062292) (lf 120409073901723) (lf 120409073901723)) (lf 104466155389082) (lf 15101321375) (lf 3424567)) (node (lf 87650737709102135901454371) (lf 111063963566275) (lf 66527500509225) (lf 3473779))) (node (node (node (lf 79790579942186610048679940) (lf 15301927012) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315365933) (lf 1712209) (lf 679987)) (node (node (lf 86321931657363) (lf 11275321384) (lf 86321931657363) (lf 86321931657363)) (lf 846777897163456660) (lf 1810525) (lf 3162383)) (node (node (lf 10537361557) (lf 15301656676) (lf 10537361557) (lf 10537361557)) (lf 68723570810909) (lf 1153045214564843680) (lf 3424585)) (node (lf 125905424130211) (lf 1026937276964839556) (lf 131407411765419) (lf 3539325))) (node (node (node (lf 253969) (lf 442385) (lf 253969) (lf 253969)) (lf 7449485359) (lf 5704933397) (lf 14020102025499227422780)) (node (node (lf 10268893331) (lf 14630469686) (lf 10268893331) (lf 10268893331)) (lf 66524279136297) (lf 105181121531399715324264476) (lf 3244315)) (node (lf 6375596059) (lf 8523341883) (lf 13134568226422340206628) (lf 3277149)) (node (lf 56628540203047) (lf 58829979607107) (lf 13429788191944442740780) (lf 11275378728)))) (node (node (node (node (lf 1335429) (lf 15704563818) (lf 1335429) (lf 1335429)) (lf 6789194545579406164104) (lf 100344827939109294114947140) (lf 61030076833871)) (node (node (lf 270353) (lf 16912621692) (lf 270353) (lf 270353)) (lf 3288703017) (lf 8120868889) (lf 8658083961)) (node (node (lf 32437673631771) (lf 15033172040) (lf 32437673631771) (lf 32437673631771)) (lf 94905178124558541550665754) (lf 9298167940976408625308) (lf 3178801)) (node (lf 725166411895472272) (lf 11806492702015303909424) (lf 13208364209916567142438) (lf 3359083))) (node (node (node (lf 1351813) (lf 442375) (lf 1351813) (lf 1351813)) (lf 837765199746654370) (lf 7449731143) (lf 17248919761)) (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 104576584825608357357895706) (lf 3416479)) (node (node (lf 981886983818403986) (lf 125358956118106) (lf 981886983818403986) (lf 981886983818403986)) (lf 8389107771) (lf 1843297) (lf 3391803)) (node (lf 93469629776035) (lf 55531042021443) (lf 61030211084363) (lf 3408249))) (node (node (node (lf 368657) (lf 15704580202) (lf 368657) (lf 368657)) (lf 12684992683) (lf 14027448525) (lf 8389615723)) (node (node (lf 117108525670547) (lf 116560312827956) (lf 117108525670547) (lf 117108525670547)) (lf 11437233557518980268054) (lf 53332555816989) (lf 3293455)) (node (node (lf 12684894365) (lf 15301853284) (lf 12684894365) (lf 12684894365)) (lf 139100906021037) (lf 6778806339) (lf 3244363)) (node (lf 125905692598437) (lf 56630151028807) (lf 129758144315562) (lf 3441023))) (node (node (node (lf 385055) (lf 589841) (lf 385055) (lf 385055)) (lf 4228243495) (lf 51132995510293) (lf 140754468831420)) (node (node (lf 1253401) (lf 15704342582) (lf 1253401) (lf 1253401)) (lf 8120639541) (lf 123709890977949) (lf 3244321)) (node (lf 12819112095) (lf 8523341871) (lf 130307766132933) (lf 3318163)) (node (lf 92370185240710) (lf 120410416455883) (lf 15906726061) (lf 1089590)))) (node (node (node (node (lf 1597575) (lf 16912523388) (lf 1597575) (lf 1597575)) (lf 58827831861283) (lf 15906480331) (lf 69826438291535)) (node (node (lf 1319057) (lf 10200989720) (lf 1319057) (lf 1319057)) (lf 11879686313) (lf 8120770585) (lf 8658067553)) (node (node (lf 10404224882845128286226) (lf 983112) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105016045559979) (lf 69825498701855) (lf 3227955)) (node (lf 2617548835) (lf 11806492700915523780640) (lf 57731273498697) (lf 3309933))) (node (node (node (lf 188423) (lf 589831) (lf 188423) (lf 188423)) (lf 3020251173) (lf 14027448519) (lf 1153052362330144976)) (node (node (lf 29138736029715) (lf 116559507521576) (lf 29138736029715) (lf 29138736029715)) (lf 11363446580124630417428) (lf 122610379350171) (lf 3383707)) (node (node (lf 6241361947) (lf 138553095848026) (lf 6241361947) (lf 6241361947)) (lf 68723570860077) (lf 106390194929471084095471648) (lf 3375425)) (node (lf 29140078370853) (lf 117111747289283) (lf 59930564976683) (lf 3539321))) (node (node (node (lf 9887797121271134814212) (lf 16912539772) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992677) (lf 6107603027) (lf 8523833435)) (node (node (lf 117110136316053) (lf 12080431156) (lf 117110136316053) (lf 117110136316053)) (lf 3825655861) (lf 68725718605901) (lf 3227925)) (node (node (lf 14832607389) (lf 1032294) (lf 14832607389) (lf 14832607389)) (lf 851282596235411612) (lf 6913024035) (lf 3211601)) (node (lf 8412490009117514285188) (lf 113263053914246) (lf 59930565189709) (lf 1105925))) (node (node (node (lf 1302673) (lf 14630920282) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 120960574849172) (lf 1153060608667254972)) (node (node (lf 2214797333) (lf 12482838586) (lf 2214797333) (lf 2214797333)) (lf 8120639529) (lf 139103053766861) (lf 3227941)) (node (lf 14966579355) (lf 69823216705591) (lf 129757943210180) (lf 3514795)) (node (lf 26940786663461) (lf 129206509461699) (lf 139104127639757) (lf 1089608)))) (node (node (node (node (lf 873787397950718084) (lf 1105937) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361732267) (lf 15906611405) (lf 16040943791)) (node (node (lf 1543675923) (lf 119856968712216) (lf 1543675923) (lf 1543675923)) (lf 3557187619) (lf 52233044189211) (lf 3162371)) (node (node (lf 120407060603027) (lf 123159530176596) (lf 120407060603027) (lf 120407060603027)) (lf 104466222637226) (lf 15101321435) (lf 3473717)) (node (lf 2886000675) (lf 97322144410151951708749891) (lf 57731273269289) (lf 3482023))) (node (node (node (lf 1237127) (lf 14630838362) (lf 1237127) (lf 1237127)) (lf 4094042157) (lf 14966972619) (lf 1153052362061512880)) (node (node (lf 46732801155093) (lf 11275124776) (lf 46732801155093) (lf 46732801155093)) (lf 103366442524836) (lf 122060556427418) (lf 3244301)) (node (node (lf 4093878293) (lf 128657893703776) (lf 4093878293) (lf 4093878293)) (lf 8389107765) (lf 1153045214564942032) (lf 3547567)) (node (lf 88253503491431971867082756) (lf 954875284410613892) (lf 109412288167125515646877738) (lf 3391869))) (node (node (node (lf 1417373) (lf 11274616849) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 6107586579) (lf 8255135803)) (node (node (lf 1237015) (lf 12080627764) (lf 1237015) (lf 1237015)) (lf 3825655849) (lf 68725987057693) (lf 3227927)) (node (node (lf 2214846487) (lf 16912449656) (lf 2214846487) (lf 2214846487)) (lf 1135011022027194524) (lf 1876069) (lf 3424597)) (node (lf 30239724216359) (lf 58829979623499) (lf 68726792429645) (lf 1187973))) (node (node (node (lf 1433735) (lf 15302008932) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 1826967) (lf 14093889002893577273406)) (node (node (lf 101715631349909) (lf 125356808634426) (lf 101715631349909) (lf 101715631349909)) (lf 12416614568) (lf 123709890928797) (lf 3375401)) (node (lf 1318945) (lf 69823216672799) (lf 1062977070777794724) (lf 3424613)) (node (lf 89464347826474012186542088) (lf 1053955576194228418) (lf 15906676909) (lf 14630821978))))))
set_option maxRecDepth 524288 in
private def p2446607 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x142c2868877111e1944357809b012e151c34284c71116220c546870110ca2a2c4de87af0f821efc54447019116131c3578883151a223c04d80970a8e1a144348a81137a1ebc3da87c10f3e1efc38086630cce174c194887111061abc3ef882108e6035c2be885d0362074443081e3008a07fa410c47b0ae60b123efc8830fbe208450985770af2120c1dd81b103a2072c430801f03c6039c0ff804510b92a362cd887095172a044344a13904201ec509857695130cfc3334a8793ae192a542c36d10d12a0e357809b012e222c5358a7d8d36151a53bc3670cf929762a685668d971b2c03a478f8f1e16f24f9c653066a199a3e4c65313e51ade32182ca8d5f224c53b888f0d16222c541886914ee223c4498a5d0a22131c540864d0136026453e85930c961eb43d786b70d5e1f243df867b0cc6182c2e9863c94fb193404d809914f929062a58a40950729dc28884c700f601dc29d852d096e223c43488930c9a01e403b838714421f2435b87bd0cce0ca4197832110d92a0604b809505aa0b74174886510ba035c0854a7f9446199a53ec6410c7e174c3058a7b8cc629e6511867a8eeb27943ba4a7794ba01ec03b84f309fa14b253ac29b0565295e1e48a5694df02d45374a7385c621a2535ca6b10f529c617f80d7060529be1d4847a94db06ec4dc4a6b892221c2534c5d30ac9299e0f1858a94bb29744454a658596298e3e787278f661c9a530c7cf14bf1ecc3c44a5d90ea296e245887094b306ec15d4a578c16162252ac4f30979294e4d1856694a316844384a4f89da19c239ec7d507221ad635a873c949b18342c44a4b85460b324b7c96f0efd2926306858a9487193c5214a4787621592521c695148529163278a438baa1992520c1e30b191a8e3dd86a28d7b1af403a4a3f85360b3251ec5c10b7a10141f44a278caa18345134a3b85de0a7419582b294731aec02b46a18b420ecc2b2469f8d421a7a51bc33f0d2a199a51ac0750c361b3c3b7879c9467084c10b84ad0956044408a83e707be25fa3a5c7b90e950d6e1d1841307890d661ad805f06b128c6338866f0a0e25e2517c54b12a528b632686670f7a1adc3e48976932b26a41fe472188360efa27cc4f913291b4639086d10c9528ae32b8a208e931e7c3a44a29901a17544024a2786da19f2512c663144727543de4a2186da19fa50fc0270046078c2cf81fe943b1e143bd4a1b901227344024a1983a2285e2d48578884f07442d485e90af1109621284268da31ad43db46ad80ea1ab43684a15866a0c3a509c3a107ad284630b867a941f0d3433a4a0d8bfa0192381c6b50e05282e2f4863a941327543bd4a07940a199a4e6c029004e27324bcc60112f128164b7871c9407152c2c44a018a9616323b9c67b13aa1dca4ffc281011127f638d8738884f109c33d471b8f821c6a3bec7c10ef91bfe39186fe8b2318342c846b18d621ec2371c7b90dc527ee3d887b30e7527e60be838693ef19fc218867c8d9301d408c86c90dcb1eec37249f5877a01924f9c32f0ccd1ace359870093e3192438c87cb0f4127be29483f9098927b61db847493d7181c03249e98cce279e3d789e58f821efa4f1c9d50e31278634685130cfd277e1fd84c493bb13a425f49db8d6a1c823aec7c10eb927663c0871e93af1eb44eac7cb0f91274e3c287ac93a3133433349cf879e16224e6c54b0ad11bf63d586fc93970c34396c6b70e5927260138025056d271e2f8866e8e8b1eac3a249c58aa619224d0c9a10e35270e22b87f893831ba4384c79b0e1126fe14e8335056526f6343864a8f0b1f2c3c249bb876615a24dcc54b0acd26a620a89a881e30a6c3e487cf0d6e1ac438c87370e4e0ad41c880f1059926de2bd8579083a17fc03249b58af615e420e83be936708b42e849b18d0e19f24d7c54d0baa16ea4d6c54d0baa26ac2dd878f8f7a1f2c3c749ab867e1a2c33244f789ee24fc32a89449353105c33649a7843a0c8a4d2c6030cdd268e3be89a18f821eba4cfc2cb0b162676394898d8f3e1e2a4c4c1e503ce25ce4b9800a930706c42be44f7928a26344a184f7131208ac116822510f6210c4018657130624b41fd83f907ea007c0448065025213e44cdc32102fa12fa4ccc129097d1e063598780930f078c16544f7931208ac112887b1086200c4c389450c9a195c4a1892d024e048404485f700ca172427b84430979265e20f85c8930f2624112898710f6200c26189450c9a250c4cb84f900c9265e27b84c2932b13dc0324989931225124c9c3510bed26264c4887b100619344a18993064a260e326894306a2260a4c9c5cf0bee0d44192498990f6200c4c48149128a19344c189430bee173a4c7c5cb0ba2096c20b8064931321ec401898702420c7c4c4898f0b9526462f58674931f17dc4a1898d8c9a25124c5c281035d26260ba887b1086200c1428089088225142e7864d0cae250c49681210bed261e49689858cae25124c1c87b1006193432b8943125a0d3c1fa80648d7b1b24352c0570d4a1af234fc69f001526061fd85ce92ff002c02b869f0f721aea4bec2cb12f71eb4391c7cb0e4525e630180648bef17e42fb806492ef0ddc33e4975867e19924b9c0750d461eec36449718d9201d24b7c6b10f8525b61d185c892d7035c23d496985ee22c24b3c2e305de23224b2c02d015e051c095807700c9) (q (ReplayFast.packedGroup 6 0x20f645d8491116920e60bb812c906b253c2d188c69063283403283bd0af920b613f8283035d20a647889050fce2582412c22d1596172a40fcacb0b91205e043843f0ba20944117480f8ca6193c481480b8aa629223f7c7ef100f0d9c33f47f78fee1ffe4ae85d5129d1fee0bb812a8fef25743f5894e8fe72a2c2ea85648fdf288447047eb8a9a15923f3c3770cfd1f8e48088ed05460ddc18647dd929e231c4ab8a4111e91f66312862b0b911f5e329864d1211025604a87d70922125c45047d7921e125444d4095928222a424989168097025402547cb8f9622c417088948f970bd416f88968f8324ec24a88a28f7711ec0aa84748f73194432988fa8f67018409547ab8b961ea62be87a183561e823d3c1bb137d1e9614e82eb03760aca128c5c904a217423d0c24d03a91e7e4b683bd07fa17220dcc1b913711e6e2cc89d8803f1fec00f47798fde1e923bbc8170f411dbe401879e8ec3204c3cd475b90361de23acc80f0eed1d563fb876e8ea71fac3b047518fc61d6a3a6c80b0eb11d0e40387548e6b1f9c3a9408d8fe61d42044c7ff0e9900f63ee8742805700ac01e40338fb200ca010c0210e69012e015804a809300ac0244023811a00d40114017802e022200ac0150111004e0098088803f20f400f47a59062007a3d0c857003d1e7e421801e8f37214c00f477990b6007a3bbc84f003d1dbe41c801e8ec320b400f475b904a007a3acc84b003d1d56423801e8ea720a400f4751906a007a3a6c83f003d1d0e40f801e80ff01fc00f407d80fa007a021c043003d0106020801e807b00f400f40338066007a39ac7d7003d0206040801e807f00fc00f40578e6a015a03ac76f00e9002e3b7800a8e831dbc3a846db8ede1b6a2aec79b0ab91b063cd86c08d571e6c35546a98f361aa2389c79b0e251b363d586cc855b1eac15646a78f561a9a37bc7ab0ded1b7e3d586de8daf1eac36b473f8f761d32383c7bb0e0d1b563dd86d48e0b1ee438246fb8f721bea379c7b30de51b163d986c48e671f04549439f8f820e7a397c7c10ec11c5e3e0872e8dd71f2c37542498e7e09220a2c73f02891c3639f873288671ddc219440f8f3e103a0d3c79f034d19263d486488de71e9432446eb8f421922367c7a70c9115763bc855c88c31d6c23046cd8eb21182219c7550865103e3a9840e873f1d041cf46c58e860e7a156c717055909263868248834f1bcc0d341458dd6051203ac6cf00e91b06366807480af1b1402b46bf8d7e015a355c6c100ad002e355800a8d531aa400546a78d4e002a4d7c65d146503c616d80f0935b152c50e4989807226224d5c64f135925de2a58a9a8b231a3c513444d8aa61642072c03701c90a4604882908317023c0c540c5804a03121e9c65912ed06fe01381be8383009c0e041eb807207aa0f4c03903d1011e01d83d28047008c023409381261132061c02501851c8632689aa88ab19344d843d78c9e26ba018c0310e410f1e02183d6878700c41e1404b807a012a06dc09b08a900b601680da81bb00b406e429981320a620c7c097031d064e04b8192809300f402440ed807e03b20f8c04103e10efe01883be8323025c0c841ef808207ba0f9c04103e50f1601883c4878300c41e041d780620f1a017c02f03ad075601781d4955f00b45574a8788262a1a1adc03106b527160c482ed07212276031835e8f471f043d189c48c732b3c44e443b8c7210ec3204ad3958e247a3cac79f0f292b46159871d8f661c723c8c7c10f212b3e24b890a959b087414345f38be617242098576959717b42f780649593089418f46c78d8e01d2563c49112152b162c382ca9587137c560c3470ccd2afe139827105952af61bf8abb8a2e19fa55cc14105691b0e02b876f0d852ade3268664956b152c49046a38d46002a559c26504c60b2a558c22b063d2abe057814701b906b60d6831e955b194426686629557093418f4aa983ca155c2c54aa78c1a19ea552c22d063d0fde1fb83a695470c9c18f8149131d28362ff8a0c8f170a8c1bb830e8f1313cc3388383897e12f412d8149135201921c0c38301060e0235bc7890f161ecc3cf87cf0e521adc33e4aa193420aca54fc5070a0a0192280c5010a06019254ec06100c60d5a54dc5950c96274c2c64a99865e240a4dac9b5006215ea54bc2df152b0a8c1b182ca95271e8c3244a9183c6267e2a9899e838f071c2bc49ff808227fa518ca31151f00b4018847a94db0a7414d88e093b306ec4ec8a6c9517152c2a689508d8f1ee436349d993b20aca543c3a307fd28762c48a1d0ac92a16016815312f12a0e016803108f92a060a9847894fb0a741594a6b933a0b2a528c64f0baa198a509c64d0cc5282e04d80970a8d1d7e3d9875e8eff1ecc3bf450d8a1a1f423a3c7b30e8d20862a9860d14cd2076505887e8e571cfc395450d931a1622045c6550cf90166357809b012e016402e808b0a1229f428647db88e6040a3dfc9d70cf51ec6543867e8117222c04584fd14d51c06530867a8117022c35dca731115022e445808b0e02294443f408b91161abc02c805d0a161c0443f888f098e026c04b85470d0a21dc328881d01161f6c32587af0f621f043d987bf0f9e224c33186670bc2177c1a180570d761ee454286c70cfa19fc218851b00ea186444147018e02224a3efc9e70c951c06541805900ba) (ReplayFast.packedGroup 6 0xc143eb8367160a2c724e5c9af0476272c38c4b1d91760a7419a894105e22c743d787ad13ca1c5c4ea8665061a19f42e985b10422182c2e5893e963b250445d8ae595ca26f2582c29d066a136c4f987bd0e5a2754187830d0cfa19fc28b8485116a1f0c24c833505d609b438e829d14fa26bc15a8b050366119c37486f30e122c262dc821a960b0a7457082b5017204620d3c4871639017618281a700ba219446e8b051612233a582cb0511a52c9e338866f0c0e13e2590c5510a9e1a8a02ec1a7060a01744a1887b16422c2448f4b258c1a24fa591c6ad0ee21472590cadf12811ec622c845b0d45017602e81a70f6219642d947b18f6216ca4fec36311e91ec63d889fd05e22c7624289168ce719cc25f8329021a0c3a4fec4990f622c7428b851506ce0a3433e8b21053a0cac4fe8487163f0a744288889163e1c64391872d059a2254053830e963f0a7457082b5017221444448895163e1c9244ac2cd157e22540724b21890e23c258fc717061e1b241864b1d8932201c146c7cf0e3a26bc570829d13921f5435a87cd0e2e0d9c1958b0d071e0c3c1868a7d056a0a340cc80b9090e046442886e70dd21a9c3848b1304352c6e08684be8a6714cc1c849c18232270410d4b1388b2156437949fd817e27144fe82b49623088c2e54b0d8656060c1c8471381420464374871305212b8614e833301820ad202ec1a7060a017432c88931626258a02ec1a700ba2b82549c0170026010243fc2b5026a0c3a40dc5bd080a17022fac5f50af90176182805d1036224c463892b12c213cc17886710cda0e0c194825b0da2253c2f88b0d06ad017602e8927116e0bc441d88731526145c28a886186621ebc3db871b0e2e1ad43c4c29d06ce0cac588405d90c20bac43084f30ce219b412d832915060c1458d88070a221e2425f84bd00ba01ec44589650da211f443f85f1150d1b460dd85a30da229f258dc4f30ce20ca414e8b190f9d2186279867106520a7446188610f9e213c58c486189e62a0c43083830a22201a58cc71d162f0ad458ac0b508f129263ea86b50f9a1c5c3e7871d053a0d9c1958a4896272c2449546c984da1b22588c2b5061e0e3c4e28391014204cc14680c50dae1b2a1c1c671070619b2549c29d09320d9c19582eb152619fa587c5f70cdd2c360a48153098611f4585c43f150d2c2627986710cda096c54187890516054c03289a9098602bc3fd428b89e611e20d3c1a70516234c4678b05890a2332145c1a705162bf64a0891f15bf122c4874ad98e1a1f52145c1a7051624ac2d9c48712c10a2e0d388a110060a2c2d98513090e2472567c2f1135f0a7456c45b3890e200c1788331073b1eb44ea88068663192c2d3890a8517257c450828b15fa2284403428b8f9a1cbc3e7829d060a249c4088851111224d422b84c90a261bcc25684ab0222045408983dd10a6252c1248959159e17c4337866d0b9e055c127827f0a1208bc20d81ab0af909261ce87cd0e5e1f544d7855b07be0f942d986a30d3e28e44b88331036e0a2c124481388b2116c34f4803916e1ec624388c2834f069c3d888bb1276234c40189408f63069c450881315be22bc46a88d10a26236c2d187b09603117c35347b186ce0bdc3d84adf9026069c450829d16022c141788803125e144c1b3832b0cfe1f3c3ea871d0d621ad41598adf0c95200e17885a310052c1e2f280570f312c164a588a115fa214a580c813034e228445e88b90a260d9c33f87cf0d62230c4278b010c952c0e10d87090db12c062d088b495ff20f44614afd8a2624d257dc88110921af257cc1bb14dd2bd62d389109027069c46f881312c129be3be871b0ad229bc15b4813929e231c41a82f11007192c3d7871b0f49069e450881315ea25144a1880310f622ec49688d3132a146428d893f12820bc443c88011082243c2d3864b0f5e1ed40d3893c95eb204c57a851315ef24d4248890c95eb2bac4b04af38ab22bc622e8732834f263414e85530e66117c22e8af10b16184436586a7042e06cc0d34af183c207744b9481390262bbe4b08aed928a2bae248891a95d306c451d48139142204c45d894111a60bc457447bf8f7e192a574c8070f9e1ac4573c64b15cb169c487481390262b864af84911231204e40988db15bb1244466481391422b8440387cf0faa1c7452f86b10d6a2b7446183670656204c175838f03f629f256ec83d0b3a2b72571c2ef0c95204e19583671026222c461899505d625641c78a7d03ee202a570c8a106ce19fc3e787d50e3a1ac435a8adb8656254c45f8adb05de28ec56fc1fb071d2b7632582f110792b6e4a988bf05e2192a56cc33115af06dc15949958be2265454f866c932b181c3378257049e15f42e585cf077611044ca4ad58e9628e2567c5f10b9219b433789a902ae142254dc6b50fa92a4e3e787cd0faa1c7438b86b514930ad418789c5072204cc050815d02320314520c6d70dcd28ce1bb82cc944f0dec1bc86bc943b04544bf49e38dae1afa43bc5eb0cd9022643b80170026005404449d98e560b2a4d8c29d0e65228632c865f1271225636f86ca90b71f9c42bc7330f99214e1b387a513c619fa427c84f05ce0bc4464484f915e0b7445847a586561e92425c6590cae23ea423c2a30595210e1168aa285f7210c45882fb112d210e17482e7112920fe47785d511d5))) (q (q (ReplayFast.packedGroup 6 0x8625b9c1d10af12dc619f82eb03762dbe3bf871d0ace2db632282b2831f05c40c746cf8d9e15925b5c4f711f92da643d801500261dba5b3c3450bc219925b2c551053e1cca5b1c03b0d4a2d82076c17301d92d86216816b12e127d623c847b02ae27d25afc5a30c952d7600a8017007d2d6e28c8a1096b3123448b46d185e21b425abc5a713792d561d4847496a7146433d4b518d3619b25a7c45709592d2e5a588aa969b1ebc3254b4b892e24625a4c69b0ce12d1e5a2830c9343268415a4b45833208dc10d419d833a07025a0c6590e621f3c5a04b438aaa1bca5a0c30d0b6219f2386c70d0f8d2cfe08a811101892cf635889bc96730e841e04a0b89d211e2367c7810d9d27ae48a848b1249181630289ea8d5f282c04b809b0d5e152259ac4fd08f114d629a839096630bd456e4b2989be0ce43334b0385560c3a573c1e3108d2b862ab81dd0b152b6e23a8a838746292620983c093cf279c48f47758eea14da502c4951289279e0018aee891312240c541a5834a2cc24d7c71d0569214e4f287248f1328144f9450d940a0ad2264c617079e14345084331950612f2146c927034f069c4a042498bd215da039c6d70189016e4f389f28007000c02d86610d39016e02d87cf0d6201cc45d894105e22b9a039c05b00e60cc446182eb00e6000c02d8331124e2224428881112be230c3e6872f0f9e1c7432c829d15c20a3459a893508ae132439984ab095a0f7408a81130492214c4ac894b0be2173c2e487a10c4a15e2146c05b00e60cc449388c30cb2126414643318f9e1ac459482f1090e0cc2039c05b14922b6c46189351672254c17586591112214423187d50d6a1f3438b87cf14be1c7414e89af06ce0cac5868789061e0c341c78a7d056a01cc0888115036607ec0fb80c510162c0a403c4cf100d2cee4ac854d12952ce63ea86b5166f0d9c57ec32b13892b6e02d8a49092a118c56d88b90faa1ad43e687170f9e1c7432c829d109e0d9c1958a3b061e0c341c782b5047a044408a82610522031436dc6db0e292b6e02d87cf0d620bc4325859d0f9e1ac43ea86b50e3a0d9c56d4a498932118c02d8afd118619641758a4895fb12642318659109e292202dc05b1176250417888e906ce259449e4807822212b202dc65900b6201a541c1770985122636086f080b7122414e830500b6230c4af83670a2624d428888f105b22bf438c87230596078c4a9405b8912124402d891892cb16740f1864b12f6211a02dc4910a2620f4288865905e20d9c486829d060a13cc57e8a83097e12f423a84790e32043420981470e5a0c3c4b2832900b625e433a4afd89e62a0c23a8479097e12f405a8147015e04ac1d18413056a021403b832907fe17dc33a4829853a20a2244cafd0912218459ac513123a121c49a4b1f8be219d2430c659100d20a61998ab89007103435244898cb20c1424487e71052121c47244899006122428a85170cb2218428a85170932196424388f106ee0b641e9832b163d12262448495124d2ca624388b6963308442e5486190e620ec49382f110c12c5e19b866504760c32582c37b06f225c2572c5e1037128ce1518a3295bb0d9c2ae40038006247a4e5c30d06220aac08c491f91b6217e56e88d28823104406d455d865e06241c8405d90ca004c00b80150ea5000e5778003060a01743eb885f05d6000c02e83050fae157442fc8bb11720d9c42f455d8006017448f8367125a0a7419a83050fae250457e855d13e62b9438c872d13952b9619a829d056a02d44f984c708f1272e4ea830f093e19fa48fc003060a01743eb836715ee217e266851313e6288c33f400380062bba3b4c54b0b3215a2003c29d162d000e5828499060a01743eb800311760d9c175800712811d9638e8730800f247c43c8801053a0cd400387650f7a1cb44ea830f02ce19fa3b2c29d066a27cc33284c7081a272c58c86c90e6204dc18746c989ca1aac3b34007800e15763e186b115c9001e48f83350da221e4400829d13e619942638b190e62001c0a082b513b61edc5724007881a0a7419a84e50eca1da43b386e300ae26bc11d85dd0e32276c18987b7023226f40028007015a16742ae86ea80072c1424c805d060a1f5c1b380030d92213c46146cd802a1cd2364c7e510be0a7419a86cd0d9219fc3e787cd0e3a279438b8a7d056a27cc187830d046e066405084dd0d7e1b0c35586f70e161ba40e08119148a01bc10d46c98d9a209c42f829d066a145c28a8b370f861ef438e872d13aa0ad4187830d0cfa02843644003860a1f5c175800290ff00543b0400380061b3614e833510fd000e24c829d066a2cd43e187bd0e3a1cb44ea89c914fa26bc15a830f061a19f433f81b3014209b428b81190dce1ba436b8709018a086c2dc86f30d9a000c594849511112cd624c8b35166f14c44f9487f95861f0c3de871d0e5a21fa594c5150a2e0a7419a8b290f861ef438e872d13aa0ad4187830d0cfa02dc3644b298a2a145c14e833513e6199426e89cb0d4a1b0c4b88797166e19f43e787cd0e3a1c5c594830e966f0a7419a861504da0c342f187310e3a1e9a4e5c29d1395278e4f180c4966b292433f4b338c1a254a598c5b504352cbe23c8926965b03bc04a4b2b877611d2594c29d135e0ad435580a10dd2046258ec00500121182582cb050b6716cc4a24b0580ba) (ReplayFast.packedGroup 6 0x284a61ac54d148a175452886150ace291c0a182430d561a943b389710a2e146c2724c3382420c92618c59511ad1bee30688d88deb1bec37a4b9f896212ac0b38b9e985f076435d4c2d8916233a615c48b119930a6075807c886b05e40594411886a1042613c7cd07a50b4e1bb82a305a529ee3268a7a984b19345098a231441308e055811698432e3c5118c0a935b0ecc4d64c1f8e661f343414a798c9e29e45284c1d84ae0c7a4c5c05907f60fd4090812900ca262c03f4c1b944621824d6c5971359301646582a311910ffe20a83fe9807017c28740b1816204aa2aec2e106c615725aec05900262d725f9c15306bd2e8e02c8015002e004c3bb4871850601644384003855e000a3f9c5ad0fe529762ec8a5c971b01640a38064962f194c58b4a5385e2294a598c69116612b7634b8adc8abb1a5c2ae4afb90122bea56bc2eb15ad2ca63298b28966f1a4459b48078cbe201a0dcc59903712bce32d8af2902f110c40b4a4d8aa6293243dc65310f52b962cc8ae496b7195c5ad4b6180762d825bfc68b17191f9e32c87e68f1719643c541a58476069204bc43d012d2a860d58aa081db02c40764a9380b2005400980170e9927fe02c89fe90e30054549405980b221c2445c377108d016602c888a951b0cfc53ac2d714e929fe329833517450b6e05f82db056929ce28a8a1094b7035c525c2fd05852926263847490f70cd4332405980b221ea515c36d16f1224e0d5802e911f08b42e5488781ae0b12441c01901b921d61b18a4a84cb0e441cb8265052121b614d82ce90d3186422a826f0d7521963be85648dff0b3c37f81fe903b29fc33e479f8482091c1cb423f847e0a4235dc54b0b151ade17b8b5e8d5f0b7c1b6854b0b32078c35b858a81371a7431e40998d22144c5154097874a0f1a02cc05910e101de09e839080b3222c4498c03111e01dc43686530d5e016404d809714e6150444188690a222a343f389d7137901de449888b1806223c32680770d5e016404d809714e61504288867b0f9e1ac4325859b110501ee19f807985360ad203bc077110e224c306888280ef1aec305888b0132300c44788930c9a296c43a86af00b201e403b89bd0f5e279403d85d30e421994432832908f20e1c6028b7f064101ee305807b0b92292402c8a5b17e501ee52d88750c16016403d85e9180a1e7c23a4099813602642c985a11039016652d887509d2016260cc343182f138c3334a5b94b6222a60ac2e305a1304e255866307ba174c2e446af8d0a1aba608c1cb0589303e30c8454981b193433d4c0b8ca60cbc3324c0987f612f21cec6590739301e4eb808a980b026c04b851f0a81300e34d86ae980309041c74bff83020e425fec12906492fee2ea856690f7124443d4bf997720e425fbc12909852fd6530867c97e711d443a4bf181ae11e25f7c34d063d29264b68a4897db2384484882112052fae11685ce97cb0b0c15f815317c92fa615f8be786920d2c0324be584b601924c5c5c304b2262c5514be386420c9c0ab824f00c92f862958125097d107e20f815700c92c0622e8b0097bf2f6c281850112f22f761a7866e97b719c4336835112f12f662fb83550ce1291e2ef8a4697af21a400a8013002e1de2299c5330a62199a299c7c70d6a14ca5eac67d13ee2eec133897097a71a54347896297a300a4013856c979f015c3cc85e2979b15845b64b7f81a20364096485d96fe12fa3a8c85d002a005c009875096f30a6c16b82ca801b00345bc4b7d801a2df25aec00d16b918160068604961f003458749f5801a27d21c1c00d07052c9e0068b26952700345494831801a20c24cac00d13292096006882490870034421407f801a01fa40fc00d103d01f6006807c807f003401f4081801a0202020c00d0081010e0068042953f003454f4a0d801a2832280c00d0a012a8e0068aa2959700345654979801a25e227cc00d09f126de00689b680cb0034032498f801a263a2fbc00d0bed264e0068992979710741e04bc988260ff25e3c14902552e2627e8b50954309341174a8f85ba0a6c550864a8023007c243876e801f06d414f82b6801b0044007800d17122a3a3c4c789137d2f1619d81bd05752f0e0c280bd02892f0628d867e884b18340454093884a024a5dfc3710d792ef625e84430b912eee0b081630cfd2ee64f2873884c709bc13141a18342065c159426384c60e3a5dbc2a708b61cca4bfc09f12fd2ed632787a29767134c328866695af0cec56b4bb186760acc11ec23d071d2ebe37b81c0975b10b42c449d983c627625d5c285070d2ea619f836d05360b5c3e787d50e3a1c9c35a82b3059607dc5d3c33f0d160e3a5d2c67f13ee2c8a5d1c50d0cc92e8630986c686ff0dfc16681690cfd2e7e0508116973b0dfc07182cc951f003c0068011151e007a5cdc39b07d12e6616a820e961b0d945864b978cb20dec55d413b872a04ec1c747b1836a1ec25cac1bd06760aca55fc37d157e19f25c9c22b0b952e461b682ca971f196453b4b8d8c9a2a22529c5a30376294c3254b8b82fa05dc1914b898ec22e1e24587548a9f153c2a8869e970b02141e34b83876a0ebc4bf4b818dd61ef25bfc43f098505c60b8819094bb06f452e4b7d86a60d540324b79869e0d445bc4b7b8e5619225bcca9f00ca10743364b778242130a5bac321049e0c9a134c269033e)) (q (ReplayFast.packedGroup 6 0x2444674c4911275339e65f8c949947328c4304ce192b618344aa4cdf85fa0b02665c41901b50f161e28c9502ea32b665f8478878b0f146564cc78d0e1d82656c35b196e32b42948017078532b61ad84bc878b0f141ad828504f2130c25e83190cea32b265cc2ef05ae23c2656ccdf19951ece6558cc70fee19fc3e786b10c9632e21e2cce106b632dc3d98cad07891ece1ad84c2878b005c00987b307892f1e5e3867499cb339432c865512053396484865d12b933861ad8ce1098532fe0578cbe901f203c483865d12b533860418ce099c724a424389428fef1fdc4b14ce18786075c00d87b299bf10640eb485d883218f2260c85d19ba00542608ce1199e337a670c57319b5337e2608c95063219d442e8a87097a337400a8279050a00741e084191995130642e8cdd0982005266ec17d02ea12fa260cccf0981335e3bf856899472a6c59844c18106130400c8479197e3252260c85d003a328c66b857319b60054093817d09822a1c1fa83be99b70a0466cc227035d335e00e83c299ab15243254cd3917a251c4a488eb084a29844104cab994a32aa668c7d70cb2241a667c28504fa172a666c8c712c2237c17888c712ae25844be88f4942b1c5c50a4cab9956258a1bac3751255332e31e8cc98a3e1a72663c77b0f0227543da867f0c962582651c01d077e01842098ca3196f05f40ba84c09947006409584c290bb32dc65180850032217423c8cbf828e04aa346c68d12c232fc4b14cbd853a2852651c01d194632f2662c1070212053406e4cc38aa6162a660c9250aa6248a5f3cbe7117532f60428cb7003a00641df8061025632f265fc693128932f629484c0996f021c42e831d196e15cc2d481f1035d32de2948cb69977213c3254cb992b2252c3f9895e9957193432a895a8d1b1a34655895e8d1b1a1c3468942996f007425e83ef07812f4e6458bd2996b25644a5895312be109450487f296672ccc4ac4cb3929218344a34cb192c2326e64d892a994f2564653895289ef1eb43db89d50d6a19fc32a84f711b227144534caf994a322c33e4cad8a5212f2655c689128132a614c809a83fb25344aa88c511e6237414d81fc994f19543804a8b951625242a98946994b1934327895c99470fbc1df4ca1853625f264fc06507ea207a619c703186505ce0bc8173064d32762ca86bb13a6192a64dc48712890dd6243851f12890dce1b9837512e132660f086118c22162a64bc5270a4a31ce00a8c72934b0d4c4d24c9590ba2a1c2614c9389e62c9c33685f10c0a05240a9885d09862a1c23e4c918c3a187c5ae4c8f8c7a18dc13a824b0b520a62646c3290cce322e34a868b12c1322609384be8af716a42bd4c8792d6035c23c841b153e2df4642c1cd058d320e4b588e4943b044450e4c81866a21ec63fc70d061d31f638a826498f714ec23a4c7987f6172263bc48f0916226a63ac33f07212d2613c863c8c0319b43008b4898e7004c00b875a98e31bdc35f4c6f87f630f2636c69512a931ae0328c69877a11d2521c9111232290c48a4aad93ca2ab261ccc4308f11dce2918c388c77187c14a863a8a6f1dcc29b4ba18c2a2e824bfc68d00051bd6319862b04b907de25f84bd02420fd403241eb867e098c1c782b3176207dc0f586f50381200e345864d06da16142aa897e84830cfc345864d0e761f0c3e78ba707221c84544824117aa04f44014ac9869e2b222a4c2f905c6225a0c7c549031e14fa633ca310c023196337866d0a0a2df24bfc33f05ae0a6c33e87cf0f9a1f5438e872713ca1ad416582cd151225d45d882b503420504206897e8e031834380880a98c72c641864c618ce219b4300c60116f9317e358864a98bb08a400a45438a8218c42a14c5b86a231661a7806498af19c433683510c0931561ef86bc98a70d3c54f4c51857e29c41624bdf8d362f7a3c7c54d148a17543c74a358cfa27dc51a4c01848e300211ec2430479313e16f82a503b62e42626c12d00ca05d41a78221063d2bd630e861f002527462e485cf04fe18741c547b989321ee44e845a38b462bd445e45a38b2a168c45f441f929a168c462405980b2107a5f1c05917c52fa602c8be897bf01645ef4bdb80b22f6a006c05900192df602c8b7c8c0b01643024b0f80b22c3a4fac05913e90e0e02c8382964f0164593483180b220c24cac0591329209602c882490870164421481f80b2207a00ac0590029004e02c8012802f016400b4a9f80b22a7a506c0591419140602c8500954701645514acb80b22b2a542c059150928c602c8a3092f301644bc44f980b213e24dbc059136d012602c804880cb0164032498f80b2263a2fbc0590bed264e02c899292fb16740f1897d0c95312e2a585950ac931262f585cc988f016427a84f100c92fee2a68bfa97cb0964162487f80b2005c43f457b80b207445b9857b083a2f92622c645059d2f9e47481e312791c0e02c8be68ddb095c0ab835c8dab2b745dc8c0a8d9b1b54376438b80b2005c36641fd85b2078c2cc854b037615a43bd87830e461c0c4ed82cb03fa0e2c1594c4380b213ec27f80649883298435d4c3f987e258c3288938987f193432b8936987b173c2e4827f045d30ee02c80150026005c04646dd8daa1b725ecc05917b219b25e9cbd312bd30e602c83f500ca13bc08d84be816305cc058462f8a8618bc2a04c3789a6) (ReplayFast.packedGroup 6 0x34746ad8d7b920a2564461895311e218344108a6107a5356e68e8cfb1af21a344078be7958e144425e4ac7958e240447688bf1ac20ddc1738d5a958f35543808be7090e2b1a6aac903118235544774d1d92c20dd468e4d798a3e12f26bbcbf1012935d649e8d0511f935ce3068a4d101619ec01d826f085a05ac5914d7186ce23da673c67f19ee183465b4a0b99ce282a6a7c437010a2a1c19849d393a62fb24fec9fd121132de1b38900886f353c6868cb70b5215cc21b4d4f9a1a32dc1de85a90ae635c46028d4e9ae3020c0f883310b8e353c09281af00f9353e29584be886f2ef41c585cb1aa610dc25f84791a9e343a21bc22f1062087c095438b97a6182c30f8af5002a30ec6398ba3071621fc3aa8b8f05ee10da6b7c523097e30140b686250c4e151265bccfb196e17242e7861d066231726b6c33507a623226b5c0d518712ef61fc8bbc9aab0a8c1738d5486030fe429084bc841f059408c404980920c04107426b86260c3c135821a9aaf194c6ab49c993921fa2080c2ff020108be02f811f00fe08ba6b4cc71037d359e15188f0934326843254d4f9aca0fd46a985cb043e353a6b2c5c904fe173a6b1c8ff07a623aa6b0c9010fce23b264ac1c3035d14ee29d8c9502ee11e26afc36d11c135765c783671ab72b9c3e74d598d1a279a6abc335062535561bb897c9aa731742e54d0d9a1a16ac69984130786353423c4c058236049460280649aa302c424149a393461da26a7c065045e033c03f4d4d897a05dc2614c05962201f2536ca6d1809352e1bb88e49a930dd44b04d47992a0a2c0bbc177197d2826482894b12b2257c47885d50fce28243f54d298f66192c68387af0efa34a26a2c9051a6f23dc24888fc9a5334a41bb8d368fef253c4ae89630fee25bc5284d43920e25544ad88f31a7718341e94d379a6e23fa694cd2911d534de3f989029a5323bc41f87ea9a3f12f429d835a9a172a0c1e0841b0979341e1b389069a0b18345c74cf786ce240a5c2c1bb11b904ae009812a92cb241c4af88c511e60b9c1b189648a7712f467b8085150d11164ac8925090e24fa1c2cd070cce294454c43818a42111213ccb85070a347c6858d050ae60e0429d84f9069e09e400b83a1074614a469b427984fa09e412e453b9a0a15cc1c28b851a3e342c1d083a30702106c69484ef00ca14ec69bc4c5063a0c6412e86351a6d34a61c28b851a52347e1d185cf199e25b418e84c502fa347a682cb8507460e141c08d05188e34e469d4d4191c612444744d3f91d60b7446a4d3d8922251269dc3811a0a13a42798d299a161a7469483869a7308942e74d378dea09745a486291a6b111400b4d338b520f02685c17d1a1534c64a888c1194223ba691c4250bb6185457d4ccd91ea237c14d8ccc970b0e0469184f309d21a7469484c189822e141c34d29810e34a2076c0ed0905205e2e785cb07f2182c22a8c7289830e1c0bc817d09050f160bc8b5c871313e41a78b26870b0e041c28ccf07120074260881702fa005a1c4c3811a4613a41c283c5199e0e040188473071205e40b785a90096040c04a4d2f89d200c2696c90513e6236a690c2e712f9130600d83fb098133c64f389088a77148429d85391692005a1c2c3c51a420e140be83810ae614a428f8017199609f413c8cf109f209743358b4899e334841c2817d0a52005c13c828519e134ae27780649a53332c5a44d218702348c27484f31a420e12693c9191a4b12444a14d198a52005266ec9251a3224aa1c2c385074633741c04d19884a248a4ebc15502ae0b121c2c381070a348a21bc9d716ad0e1627484f309ea34641e38085086e0e12691c0310701347e221801692cb241c479895512be25944624d078f9223fa573c7270d62192c48288c312a62b9c47843c59a3e0e04683817d096a0f141c44d079a3e0e0420d8b39090605e46834d1f870234142798d1f09d234860be852919960e161c2869d16930a145a44d1f8702106c59c8d0509ea34666888483150e05e404383889a23120c05884c49a1b106c1e04d0b810a05d454384c49a0b0e0420d81d699bb006c260c4c5029605d4095438189820e046888d190ae6333c68683bb19ba347c6828d0a9a3f07dc25f82250632172c314825c9a1b34740be8d110702333c68284c119f6172422180171a19347667d84bc9a371c0c1624d199a220e0454184c3063a173a68bcc091332345601f80430905344e171864a9a23337468383809a1f004c686c7551a13004c6844d07999e0e1265bccfb196e0efa67bccad097d32de0318c3c878b0a142e4438189820f142b9838119ee32dc68383bb192a340c0948d0b8eaa342604087610922147c5b44d0789820f142b9838119ee32dc681851f0a52005c009801180221d8267bc08704fa09e45438bf7098601fc18c8121077233da682c013087e2fda681c99919de12f20f5c1a103d534064b08ced0c9533fe2128901053a0cd45a0887a99fb256c4798955104223125f6c90117da22ca663c68d0a4231cc00b8013198e2e8a67dc41307460efa67cc90511b60a741874cf784ba019265bc085150e32da67ac29d06560c3a679c92b115a123c4b043c5878a130464a812919de12f418c867519ba0e1c5d5808704f233c266bccd70f9d33c628f8ccb013533be54383a301011bee37d88d699db23d416e88de99d7)))) (q (q (ReplayFast.packedGroup 6 0xb1c19487b30f9a27941c28d251485274628883a90b261a345778a091a5234fc69b8d2713a21bec53c88d893a30cd416e8d7f11dd268e13c800d12d312dc5ba8c4690e32dc43e1485d905a003425a8d650a7520b600682790516106c25b8be28a7714a429580168787279c48340dd8cf618341e1400d801a0e8c25e800d0746006c06e853b09860cc45e3453b97a614ea20cc41915a51fee20686648a77003406e83a30216130c00d87fb105a018429d81d6905b0eec1d185110b2616a46bc8cb1102f203c563890512be249c4a084db18351ece673867a81bb03743bcc51f0b9b17344b08691128117363478699128910e633a83b718b1037600683a301ba283c085859308720edc28f828d0a22326c4b389eb088b192c3d689d50caa1efc33f860d1b0110e600683a30986048406e8c590ce903765e98cc901b910662438ade84ef1bec306833f12a9089e242894082e30b8c4b440dd801a0e8c26183310216037409081711956144413c83a90b2616ac2948017052a089c18f83290e0609dc6c28419076e18f4305867b0f9a279452189eb091624846bf892882e3147c00683a309860cc408580dd0a22164c0b88329075211120b8c5930752037457785ab1956048428882790872019420c8529002e0a540b8863c88730a5c21c8017043a0c7a21cc439088618f2222cd8504ee32ac4b3864b0f661efc3d68d810c1a27541e1ca2111dd089e10e827f10ba01920b8c60b19b2259c3df40dd99560484288801b0b2615cc1dd85a90772012c0328529002e0874149825d0e06037428f8ccb088a05c431e847f0206182c6798d910cf635dc46d88c3175223c2085c331177a359400b400d801a1a143368bd2801b09e4145800d02161de428880110b260f0c1138d3308262fdc26187610ea60c6c6c685cd0c1618943ad866d0f7e19343bb477997d612ec01843c382161444006828b002209e42c98aa5044e34cc030806308262fdc19886750ec21d4c03f87770102363432587ad13aa327c639860b1819089e2d585a90ae6042c006828b002209e42c98227163e0f0c11681ad035d0f0e28883c309760c821e1cbf7066217244e887610ea61d6c3bb860b1b11089e085800d051609e4113841319f6089c25d8327044a2a04032422789860c6c2e7410b897a104c699810b0022003414581f7044a12fc09384bd07f209e41d48593063e266412b8227108620b400a42278ec21d4c3a1874d0e6a32ec0dd89a2821716a4006828b097a0fe425f812703ee08942e588710ae600446c589990b26360c3b0877719761eb44ea807f0ec21d6c40b836d0ef100366c7810b051609e46698b0b09860cc41138ca7078619d4006831b0c4a18cc68c81ed83da0a1a113c28b19a62c2c1988d8f04f2365418f82271a3136566538d3300c600441458cd31616366c2614d85929e25746bf896299a7042c68541fd99a607f46bf8d84994f042c2d5427792b2257c6bf894a82170a2c00885930ae6363c00c85a9009609dc3368bdf0cea1a14194834f06a220c46ca817119f60374261831b035e076428882ff021633cc6538cbb0f6a13dc4c68d811016249424788a684ef15cc6c785a90516366458583311af214a4665869d04ed366e090835e9b3312f46ca8a871b06021c0f84d97999609da6cac4bd097e104c09080649b270db44774d91909e1efa6c7c28b0022164c681851116162fdc19887610ea601fc3a687591b1a1d6c30686550f7e1a143368cc69b1b0b743bc4d8b851607dc1a786749b1319346c3c2f10f7d36164ac894911b2230447781bb151d360e11081ae970b2e144624d8186da23b2555c9130b22238a018c22d064d00461458279002200c420d8473188e1c0c5558d1a99a723ac1b68cd2806300445f8809500220a2c507827908f200c45418d788063034406c85930ae60ef45f4870300ca0b5418f8321044a087411081270ec21ddc3ac8d030c9e1444663875b0f7e18343a64011806200441e14d7f8fe625bc5224d7792be23144aa860d1aed09de00a835b105a09dc31e4cef90d21af266cccb519530db4478435b99b20052008c573051609e41ad8bf7141e16a41df8063083235fc00884bd0a5232a4310882d00fd32a634e8c8f195218f4677807e80232fdc5f580109aff0a2c13c835b1af135de17b87be99df09dc0d7435b88260d6c3818573063e0c8468d8129171a08941108cee9a5f021465f47a5928e22fc3d288d69a1b25bc2b2428b8516343427980309a1b0a2c6868d2f0d19343614584c71a1a15cc2c985a9006211cc6bb890512a6230c4af87c90f861c9c6beca0b11e1306e60d87c89aef13a42638d7713ce353c48387af13ca2a5a6bbc4c7058a0b0c19482d50c961ebc4f289651ab71f5c3334a238f92288c5c74d4f92ce192a54bc7d70cce0cbc4848b7f1195282e0f18a96886f0cbc19f88ca85170a2c68684370cda1a1450589611a3b25644a9860d120a164c2d488c3171e1f3c52f8be7904223c2505c28b1a1a10dc33686750d0a164c5058be7077a2df42d489d297cf3394342859319f616a45f38c9a94172d4421b428b9a1a10dc33686750ae618943ec85cb19f6093c4188153051510de6868593086e353c2d48d1d14161a345778d5b1af5350e67e8a611a85356e505868d1aee274e4f389d31975347668685a9086e164c67d8d790d1a) (q (ReplayFast.packedGroup 6 0xe243364287909e11146c987348097012c08381d597be2bba025c107001a15f43b985a90b26012c4a989591186236c0d4c2eb11e2078c410829b133a2e42025c5a9001a041c2be87730f422f7c2e6804b0b26075400c81c9035213e433686750c621894319832906a2019421083ef050e0d8418c84bf0a2211fc17f8475198a13dc66a4287864e0a1c093801483ab16a4083800d0afa1dcc5ef81d504ae19d44d1c4f308311dce50781d309f11cd669888d88a1f289433e44bb988e11f2228c9a7133212fc25e812108a10f1e26383dd09790876094899916ea0c842628c47102e055c20a850e820f00342d481070dea21b41e38c730a561bd44368c73024e08742be81d3039612fc26283f507f601945f189a30eb5087637a886d18e6049c25d8031043a15f225dc36117a633321e3c10710da1bd41e384bb0a5621fa10ec7a1043a075225dc3c7020e16a40068593097615f40e5852b10da1bd439a44bb8a561bd443684bb045a1cd600b8d0e897726042e585cf0c1612ec39a817d064d1cd628880151746004c02e8cc70c9a361c39a43c7820e21b437a85a9001a0f1c43f8127141215f40e981cb097e13143b98c4707ea0fec5f1850f0ec2268e0bc89a294131bd4436887f024e12fc26283f50afa1e84504806502ae0c92504c257064921fe009887e878f041c00683c70afa074c4e8c1f7134f311c40b84189347055405943c7878e041a3d4c60b16210f1e2d4800d0f5205ce37a89810b960f1c2418173192121b630f8b9290bb333c558481789d634aa3e5cc1d03a91bd61fc861d0b91041e37a891b020e258428f8d3c8e0319ec30689ea8deb041c2888cab0b5200342c9851f0d1a1c0431481070a3e1bd2380c7cb12a6230c4ac870103c623c23e5c7f7105a18346c841078f96041c57746df8c321b1a249c1d31a35041e3e58107001a124c314c96b0129124e3e5868d195616a42c9862910a222244a988c3122e256446d894111e2154c16c829b03c6208438087870f1a145428b87330e5621b416580a906fa1b2c36f849301c918a63e5868d0b52164c31487f79226124449e462999761ed44c68629107a20b4248882111c51f2e083800d0e9f13a423a46f588320a32083c107051a041c20c463580c6300a314c8bb127e208447443c9909e32ec3d686b113aa0f22083cbd3020d12e63438cfc890335cc21243c98cfa1bec1e4842511022124404824112a90f26442884d101a09044ad4107820e26640068d79097e04841e4857d03a6072c228c06507e234521e4c107097e04842d4800d0b2632ac2be87a1077e0c7c1b08ccd07020f2421189670c961ebc3d687b713ca275435a867d0df630044ba438192aa23144af88f3070223721e4cccd0792108e4a988c312b2236c4788ba908490f2666689670c961ebc3d687b713ca275435a867d19ba27dc37d8c1918ea34c44ba8bbb1a450efe12b835e820f2f4c083438185ce328213bc92904ea257a083c593001a16a427584ef020e019210ec2570645041e263857d036207240e987a104ae0c9418f8129097205d45578361020e25544ad895f12c6087465d410780960d8465582ff070e3334228807f074e0f2424081070f960e0437d83a11a62183413b8a8f11d90e864a98a4d12b10e062288ccd195e108c3e783810d622934325895281fb005c09384c480230cfc46d400d801a106c00880fd03ad0b1e1b389fc8517240c48489010b222382080c04b020109e649482758916246210ec60d180d03f607e828b074609d400683a1098a052c6a841fd85de1f7a07ec573002209d4006841b19f60efc00d83a1098a052c093806501fa08741a78b270c6218940fe86f481fb15cc68d8be9005a03f4241421d97a60044006841b19f609d41df84c50296143c0328d391956049c1d0801d0b5215cc26382790b2612640f782c70c1618a410e895f12c633f45308816843b108c333832904ba08744ab8b7f11ad108e3e187bd0d62275465d8d0107d332a433e421d88a20e64108821d07d2108c00b44518f0e26344f287b5197634045bf88da87d30fa44b088c317ce25621f4ccbb0f5e27943c883810aa6330c40d85890b820fa43a7874508a2122c0234451916e078c472438192ba2dfc46c42c7898a049c1638381159a005a1c0c45107010b1e31a82931a69004600684e909e6311c23984f504ea106c26383a90b260b1c59c80110746344469c85ab0fee073468d47f78d1a1fdc66c8d4f0f5e1eb44f289d5102e284c41685d519d22aaa416c915092224fa40bc95512b6164447941fd843a34d2008c275001a106c16384f309d21a3462384c704f20ea42c9828b002234cc5f181290972345469c82210fee0c7c19481fc858f003427484f3188e09d420d82790ae616a41dd828b058e131409481271a2a08840d781f10d3a021c6cb42c789722f8a13fc24f0b9d09d6006827509da173400682c70836075c006827509da0b1c14682750b5220b442e8279001a12dc27c853b04fe339427682c70a22164c56382c706e909fe1a789a684eb003420d82c703ae147c2948ccb10ba1a34416853b001a106c163850f02ae12dc28882790b2616a413a88171a9109d6191827504fe026a1c2c9130916248a163c9a3001a13a42798c4708e620b41dd885d0a22131c1d489d10d1a164c5778a091a520b5440785ab039a) (ReplayFast.packedGroup 6 0x58a56fc70315a62b5640b81f695a708940e6825c850f1c0c1434acd89e611d2563c95312b21834326888910221aa433d8a6107412ac64218c790ec12abe094821d13de0c9c295822b00251cd61b78734954b2b944b789be950301142d54a79988e07da53bc0d908f129ae25d806494d32b0c35e408f811e02441ca4319863215a2521cb7d0ce92896276869b10ed28265948a2693b302bc16248998e060c8418f81211131274e4f2883d0e69272632c8b6a8cf317b4006889282c7192c3d689d50f6a263443487b70d6a1ebc41e89e50c9a30644df86790d861a944fb871512e20a440b18394937f17841a08ab6933b193428a851712e21a9426f83430ccd260e0f086190d7525f620685649133089403248938bda0fd4275842080ef1edc35a87af13ca0d0c03b8666907b27943be85df189610245094771807600e42c646798a961eb44ea87b5131a21a433c816b0d76162401c8770901f0fd421047ab868e305a3c6c53f0bde205a3b9c67906de05ac2c48771885a2c8a3b6c593075229a4006475b849a224a39acc19177d0ed61da85df0ac91806276869b0c011bfe2158b9a8d53195433d87cd0f2227943e7877f14f22fec3f98a4507ae1024121814308522b545cd46398f5e1ed43d6877d13ca26344ea8bfb0fe629445228a4d10d21094121840902862d8a237c62b0847003423a438b902e14fa1c4c79113ca29441e383d6863311bc15d42e598ee18e2167c2cf11ed0b66480860d1205012e068847c808b012c4b0804512360b6469e404b808a012c16c85cc85171e543e8404b808a108c2fd804b05ca0a2c2be81d3039613e461e8b1f07ea2df2145c28b008a17ec0258d1c851701142fd804b05ca0b642d484230b260a2c3fb8d550c1a357417d82e309ed0a2e5f68a6105150b9602282d90bf6012c2d484230b260b942fd857d071219b4593825709f10b964e9831885b317ec2768b50856f11945da422f91c613dc1c5405b8c960334248848b00b611d427480d391a60b7447440cd919a0b74471405b919e0b74472404581a6108c2c985a900b617a41178909118e246c15b857d0362074c0e58c3d07ea0fec032875b023e033405980df12c2255c47a82a303c60b9c07386ff008a22b215bc963121216a42f4842311be0a7419a857d12c2231c46f82f10b2606c4159871b0f5e2f4c325422f80b617a42d480d30846164c15b857d0362074c0e58c3d07ea0fec032822f1186245c4828761023e033405980df12a623c415181e301ce22a402282e50dfd08be21182b700b617a42be81d301a6072c2d48593187a0fd403284bb045e22dc24588b4845f0bdc61e83f500ca0fec35481b105b20d9c11744bb81b212ea354c68d0d0e205c28f87770973047c25f422f987a0fd403283fb19a22b9c3e7867d0cfe182c28885cb045e269c25f438b892e225a16cc90711ee2404459808d11c212e408f80cd03c626f405987b50d66039c0ff804511310ade069805b0bd216a42c982b7122e24146ac852f11b60a744af83351186254c428881119a21bd424c88f103c60ddc16c88470e4a1ca4393871b0e2e26343e789bf056a33e418681b3014208444c085cb0c160e2c2c7868302b60f3c1e6851d0d521db215bc0d300b617a42d484230b262f4c15b43c3866a0a7418642cf891623e215bccd119761eb44ea82cf056e2402167c3c314ed0ade536884f19761ebc38d89c90f5a1c8c3da898d106621ac45988cb11c2078c4be82cf06fa0adc1e1c60b0f550ade3df858b15c2163c5b085550d46027c4c182b680b72f4c06985a900b624244ab88c712c223d415182e706c625f202dc0d30b52164c6a1805b01a616a42118593078518ce2008064878735ec1e189bd05f613dc17388b5107a122c45b857189d22fc227bc8e30916320a25cc8b305ce23821e1c80f09321ebc3da87ad0d6227944c689d517da0f0c25c895111da0a8c1bb832f16822ada25ccd55104218342a98a4d084a20bc43388e30cf632641e7837b09031ab43b884910a39108e2b7800c878722fc4608d3b1161016e06985a90b262f4c24c805b112220644ab8961121233c44b1895d118e237c14e83350a5e0bc44d0864b0f5e279438d8bb513e621ec567846910521034364405b901e126402d888d12aa257c4ad88c511ba0f0c178852f0902192a02dc05b101e108c4a9895911b624141b38d59066a109428f87cd097e1c5c0868cf889031ed43d6898d13aa1202211ccbb0f5e1ed43d686b113ca26344ea8bed0846236446b88c9104222ba211c4b90846254225ccd5508470d9c67f405b898e016c34684e9084611fe4b084459236122c495442394da0c6442784b90d0e1e344aa88c511e6341c4ec431994da254c4ac88c311b623c448282d91042078c1bb8a6a80b70c64484896311be016c68043199a860c6465d895312b2236c47889050c1a0cd451643198f5e1ed43d689e5131a27546ad8bed1ada0cd437d4287864a171426141078f2216ea069c04b0ae217a42d485fd141a164c08382871a362fa40698302850f14442e98bd319560c641f7884f0c960a1c3d7896311be27944ba43ef99522582083c121020e275c25f41078b26041c1b083188793311c25f431997a632ac66683810792108a083c121097e04840ab832080970034083804b0afa1dcc18c83898b5218943d085ca8633))) (q (q (ReplayFast.packedGroup 6 0x5cc4af851100be010431a84bf097a02c60588097090501060068a81008a252c49389530a9614442c980410f861ef452f89d5039a017c482891712a6123445488f1043a03243d483d2808308cc1578905122e249c1d9864d111220440fa859302c630240208c0b18321d842ef86c3032a2c4437c860b037e335c5c741738042249c48b8511090a25040b9838b8c5618b43c6417382e62b52134c6bb04de19f20b9c22502e508de2f78ad28417193428a85171652282451c86df0cf905b61128bfd02da1d82095c20b00ca04ac25c876082c7131c3e44021808a164c24c802102c608dc43e8845128e24444a4838b0c96124424b893b04d2228a1c5c7b50f5a26344ea880b149a1094137842d02d6120211bc163004232ac0228a8b150207d42c9849907162154446895512b6246467082370c96124424b8943115609a62b88966846f1ebc3da87ad0efa1e444c689d510162934212826f085a2d841e6816b0d961c1c39f86fd147a067c0f4837704d2176411b85668717058c010804515020e2c20b8c4708ea003420e8608882f0114545851100c6017c20b800d17962ce43b68a830ba600743c087c51426131c6818d10882f164c02d83c78e9e18a21c5ccab151614442c987af0efa27943b683c70ba6284c263838b0c12105c25e438b8f5e174c3be856703620e2c2a3853e8717018c3d784f71a36035c2a3838a878f1ebc3be876d0b260f1c3d785930a8e1ebc4f28903086a0cde2f08337156d10d62c9843489ef08cc3d78547086b1eb44ea87b5131a1ebc4f28885109a20344a88903107a21a43a784f70a2a145c59486bc878f1eb44ea87b5131a1ebc4f284990a8e2214426880d12a220f443483c7188e16fc46c8b670a8a203442688850f5e279423184348b7f11f406b838a878f1ebc2a38297078e14fa2a3c9e50efa118c28885d507122f4430686131102212461a89128a7f08cc3d689d50f6a26343d789e5110a2134406895111b220f4434853f0a8b13dc28a851714d114fe46c880d109a22141198463093210d62978772878f018c3d7879113ca14441a481cd1a36097406b82110716175452883c70b7d0e2e48a8497114d058e02281f7004201142888593086a174c315862d04f2106429f84eb03ae2a2c11787af07161df40b14435808a00842c9800d045e10d413c422f8c9608bc4b34435951610d2228c5930c96106417289a71af2150c228809712ce071424180fb149510d621a838a89ef24f449f880110f218e221ac7af0efa10d42ea8bd10d4221bc31c8912886b122c48a422f9a2608ba1c5c923124a21cc3fc863882c72f44350886f122618e448a402180422b2c2f7862d0c5614440228163188e0f2425e8147150611f20b1c51107161062010c021001a14440b18c47079212f41fa8b8d08ed07ce5b38a3880931bd4024801482c700840b18418831b00746374163801a1444105881700ca12e42888817181200341058065130204ae0b186f51aa606342a140498c3e354a010c0490a220114010891119d2244401e81f2804301242888021007a04ac693421d87f60e9c52b881e8257008400684750a220124010803d046633442c984c7011a04ac3d787b50f5a27944c689d51ab6284c2ef83010a2a145c10e89f30672235c43187e9105633ba10ec7f104390c0647e89f311a50876465883310d61d4c480412b8c96049606680d38922034a046c03d001a18a201ec06309d227746048d6f1959008620c8279011a0124540802100be144410e84bf0602049401e812a843b1444604852f052e164c24c81f506b205b4573874c838730b4466416d8386088c12e40218a22302429782970b2612640e6804100422c440b1c6250c4e14fa020c4bf06020494009803d95ea00ce10f85ca804307d4015874d003e00cc01e802100822e640b1408d801a01242c984c7011a09e456f84c7152d023600680490a222a040e6808d0f7a275416782e509ee0f4c3058b11019203ae1fd8250819334540648a4a811b2a040248cd104f2073414b805f0a223234046825d07f6087c37a87d9098a207c00b862702da151a046c1cd052e33442888c8d04ba088c10f808d13b213141fc8097002603ac24141fd8f922402046c7c90119012628880490bde27420a7c14f0a8901262888045009224440fe8ce914f2018c5a884e91ade266418088930e8507f6022804903ef24440f9c48b124105561fa815500c9012654081fd03ee1fdc2888a7915a60894593851114f22b4c14b822500c62d443bb8129043a2ff4262825707f21a7406d8b49086a032c0f980488eef1dbc24887548ea72b0c67741f788c614445a88593093214bc27489dd060226640fb812704662b4c449874d006600843a9803d0eee0bbc3ef87738c9a152c39082ef1512177c32586c90f6a01dc4c6877283fb07f420c4435843a10d40094b5187f61bd443680fc968330cc0324207962232543058c2e83fb0e1400685111502164c10381fd15a926063aa848b003d07f6297851103ea12641128297130207f44cc8ae7164f070c58881af0c1607644b38c9c912721b400a41fd844a260426382790c9a224c46781fd146d224e44983290cce2b7e3e186b100b5224e12e8bfd03862e1a103c00d040e082e2298892840f2b7c103820b17d12b4e1a4829715a52b9e3a98033004200f43bb801f05de) (ReplayFast.packedGroup 6 0x340b18173101e18c433641738bd6058c0b6cc5b0ce9026e010800b0136249c48b8485144a25020b1c4f9096a34e2024c4ed134500ce010800b0a2217ac0b18c09097e12f41fa83f910ee1894602804910fe1d8408f803300c9058e48b8511013604f6493812b89da089a066c77d0e661ec42b440218042002a064c32b05de0e3a010c5eb001a008204dc5eb001a13cc25f84bd0cea3024336847d07ea18945c68c05069e32fa01ec8fd053a234a010ca25159a1062005c0450b2612640058021007a252c563895e81271f3c3bf876d08e9012e09e8264807b00840058045007a034c675804501a61fdc2c980451956034c6938a8b0932012c3e7877f14be1ac409589cd02c620b4248860d149a21e4354404b8cf61834416403d83ee32ac13c83850e021f3420c89eb0a3e18341c44021819200f448280cd1282164c54089170016257c3268953008a252c2a584c911122144408802108c616b424c809b10c21f3c3e6877f14be279438b80930eda291c19b8b290d861aac385816d11b611f402580d91a9a08741fa806515961d84111820682db1ba414e8cbd07861bcc056811908c201bc004821a81271df44f28a470125026e48284c7183500f62c980210192254c022894b0a9605cc3e78a5f0efe1db40f6803d155e1d84114818c807b2a0402280210192257c32681730f9a27942c989531296152c3e78a5f0efe1db40f6816d007a187430f887f02fa322201eca81008a0084064895f0c9a05cc3e689e50b26254c4a5854b0f9e297c3bf876d03da05b4066891704161d84094899917c22fdc4f78d0907ea036c14a803d0136236c2e9872082db131c62386670bde0a5c194816c82e703244af864d0042002c022867b0cfe182c1b0818d02522dd40b9418d90862ac43b085ef15960fec6238b76819b011406980208193008402280c91222034c67440c980420334064818d0f9e1f343bf89e50922075c4a1893d0a961db40958a490601075e02280d2831b0324668800b0fdd034e2748d7915061d3a064c0cd0b26063406481d70f9e1ac4069864a83af063406681d71a4908a60188623024e0122105c22d136620942e583f900be174c53c89b90a5606c44ff835a83db0fec10e812109ea130a0ebc18d019a0084005864d0cf619fc305836110861244557876f07f61744128822b0a7629e2064c02101922a020b9cc4702e611d20c6c021008a13a43a78173801a2a0c5bb8aca807b08dc01e40cd8042002c2c98919019a063446681730f9e1ac457141738c9a05ca0c6c64d1226152c09587cf02e735c433f412b8efe1db41e340cd9502246432689130042002c2c980c9119a033448781630f5e1eb44f2883d13aa2d9c561812a82c72b8c466412b8fea21bc51c89190c9a20dc508867b0cfe18641b886c6819b244c2a58593019a192c3d7877d0eda1d3a064c237188e00f42f68422807b311c44c8b4100ca0c7425d8287001900862d6800b008a2a042c9849900422044428888912a6252c48b895f124e152c32684c9007a236c06487cd07de19fa087c861120903261d9854b0efa27944dd83b516ce1eac0da8a390d7e1d2c40983ed0e660a8435383cd073d00f64af854b124e00f4482864d11e21f9c15187cd0e66119460d403d846e245c24289410a3e2b52010c00b008a2a04010803d0709016e0da826a807b07dc13c84190c9a152c0fa8593093214bc01e81d700b61ebc3da87ad0f6e1df44f2883d131a275435a8869142219fc06489cd0ee2122c43988cf16ce0cfc1778a3706e21b2403a813d18f9032648588cd10de20dc3fa864d13ca2d9c4e9402180421062049c33714110086010800b008a164c01e81d70126218416740938f9e1ac4117403d88a619e2010c2790c9a0084011c51f083100865408237001611443d689d50cf619fc30583611132018464f400b808a164c24c80211296245c0058959004600f4493408d94ba25bc5b3403d92a618344af864d0a8e1f341f4402392a62564306894b12be17544448851076612144d68cb50fe610b40b5877b16461e14137880a801700844af864d0a222a04005802311b60234482829d007a311c1e48c09097a04341fa83f900ca046c08f887f0ec2187c14a822903da01241b085d3190100f648288db12a6144411985ef007a250404985310f7a1cb419a864d11e20ddc51683c30c162c62049c51511b6241414e864d1112214440885111a5a131c26e84bf1412082c0868a150f99023646d895f11122144408851114f217bc14b800d16a205b4478832905360fbc65c82410e3a0ad405a847a8047002c28880450046311c60484bd1a160fd453540239502144400580230bde0232020c4dd0bbe284a011c23714f1002e010895f0c9a01144a589530a962a0448b81f50b26249c1d981730082236c0058b670bc23432005c81110a222242428905053a0cd41d985ad0c9a152c24c80c90f861ef43bf87470de627543968a471376116c22c81b50d46002c35386b90eae1dac38586bf012609ac087848d0a3a008c1e783da8193241414e83350766152c6ad84c709c203242b4877b0f061bac4ed84690571032644487ab102228e4382829d066a16b42a588510a2206d440986f30e622c6c13540418042249c48b8511090a25041c58021122e249c0b9848512821444020818d001a205c09540418042)) (q (ReplayFast.packedGroup 6 0x125c3a88bd70d1e14444bf845b07822f2c27d8bf100ba0b743df860b0c1a17243ac497f952621fc2cd86308a13106c16289d708e6142213fc9e90c95016602c81570afa106c1d1827f00c90e2e5b7838a92fb275404c476182961d824b3c325063e05d45d542c793fa0b1c6af483f907e23ca3ffc7ff12c5227649789370baa24ca44cc7bb00c90a66043829891272dd45f983209073147c41c476b94420db43b587ce80f7237c47a807b12c522365c78d5f0cf90f3e46988e906da1b521e6c3cd079e25ca244c945092a12221a7c66f0cda0d3c28048858ab61cca0a3c33f028d220602c8c6485631df45fd81b514ba27942a68a51148a08bc15883470e661afc58086c890fb1c9c1204485920a121446d416186da301c689415f82c2057c166448997e222b21d9c3b3124d0b8617088a882670574099848890f313bc40b886b839e26da434c78311d9218e2ed85dd0d7d1d6600b8013002a1d6242dc1cb0af1030e52080c287ff049c1ff4231849a08c21d9c9170766252a42bc92311ca24842ca8d12907b2ba446b481d936e073c032480f86821902401c93d0b36243a3f9c78312261f662d089468f63168c32543a5874a13123d4c05917c910f665c896711b50e9621e83a507fd1e9e0e5857c8f4b256c2a6894c841f083c189478f8c8e0c3a3c6c7830b3616742f48b7311691dde3bb88dc839307242bc47838b2a166c488477b8c0a019433a82570af11de64a688dd14a623123bbccf5120d1dce4ac894b0baa257a3b7c1870721064668d8349049a0c920a8c191029a054423c476d8f4a24023b5c7270da90a2e14585c08ec31d6c192475786da23ca31ac635064d17be11285ef0b951d56030889c8ea70884192474f8caa16ec145808a86030c04489474d8aa616f23a3c29b10ad1d0e326881c8a1f193428742db85360b6a39fcbbb072103f6041808501f90b2616489228e7b203442688850d791906402884510fa1af204dc09b064909ee320863704f60a6239ac08b14c2202a380c5d511b1037606e8d810cfd1bfe50685768deb0db416646df88ce0ad21ffc4c507fe12fa36ac2d7147d1aee12d835e8d73299433e450d8a1a199a354c3f909851a8615386a68cf3072c095467380be074c4db400d8afa00342bc463596ea08c21d0c29b05ae18d41d040fd87f603f232ec67f0cf60d8430588428743193414d836d05ae0e8231fc6530cb2258a31cc6590546216a31ac5c5172118c60098017002a1d52316ca390d7e1a7c37b80b9056a0ae417581c08c030d9467a412f8d16180200cc019025d18ae343883c8c5314bc4bf46278d1626fa311c2fd190d188664989948c131a6c4d2850118c1180632687348beb1a444ce45c58072200a299c6930a6502460488bd48b7f1a24651412f989a04ba2a3c6890da910b632c842c8a8b1a2c552453f8d16288a29dc68b183514762e2898a89f31a2c61244f78b2a21a2046c64f011912ee2cc89828973193c3c744b58cae2782242c29d14fd120614e8d5688df194c65e42c7860a0b1a201c4030dfd11862018b9a88b70e8c5e4405984b6016222cc5f10af111461b786190d0110ee2fd866c886b028413543e98aee0fa42bc442d86ce2e3c56c8cf48847190421d80da81270ad40498718883b1f245dc8adc882f18345da87cd011502fe1b380be87db072c4da43e999f6064e6b28aa10b9d05660ac816f032502fe197829d017d0f1e320863f0bde18821e1c2a316f6282a1d0c6f3048102fe17680bf028f26bc120402d815e051c016439f95362cda12acd63129d094e129825505890b4653182d087171f0c55b43898d1630821c1cd4b11f10d7637d88de86032454306891a85932494306892a852b1cc418742878546194c1978c0b06c631fa13cc95111de282c460426582920192128c38f072209840ae89c0845f10244be4229839e17d2113c98f049e0d7210ec3f5132d086e6be89528417017419a8c3a840f194c1e140938cba024a0f6c2a30e65075e17887a6831b17640dc410b8b1a0b2437540e787f6042a01fc0e7007d05ce39e842482c7264c338414f8cb226c209ec2dd147d04ae11681ae81a72a143364045814a0312005c00b008a04ac49580d315dd04ae0118960819b125c48d40238916246a005c00b0ef20334011800b0d0a1734276810f0c5a053c4bc410f89da19b2066c02300161a1452785cc813709f41904093853a1baa024c01716d1008e5e9800a80430064016400b8016008401184f30092043c6a384748093002c01184f3008a04f2011c023122e249c0b98593008a002c01080230092245c4a589271516024c4828227122e249c1d989590caa254c444885110221a6c30088db053a34143e787cd0efe297c38b80cd0fd60e842e983cf160a19ca049c00b0046012448b8927044e026c0054049924e04ac48b4023808a008400580490046244428f8ce880471444545816319ca008c27980930f65058e011810f89e611bc5ed4049801601240b18021021e011400580491a3e11d20b1c4190d360e0a087c00b008a0124087813d95b612f2087c41901371a6c5ed40338caa2a9a010c00b0bd600340198021122e026c0b18905027a043c3e7871d031a236c14e8173124e19d423e8329016a32e415a418d8bd600345218bd90c62203a0b9c51f044d043e0b1810e827b13cc09e41638bd6) (ReplayFast.packedGroup 6 0x279432987ab066a199c43d8717053a11a405c873302320594103846f10f206924c0c9e50ca60cd433384d910f610343dc8717053a262c4c04999968a081a4c0c19d0e65156e3dc89e50ca60cd443d866709b2156c431400793ca0cd43298667098e001a2adc40d0f721c5c3298335053a156c4c587328ab7194c2ad85dd130125ce428881112e5260638b8af30b6a26024c5c4a3160206642404981943a0c4a0cec24518e2067243cc06f023121ce4f28b7f0e2e0d9c23781370e4210343458653053a000c399852f094613923dcc8731111001e38d80068d271a4c3dc487390f221cc38d89e50ca60cd414e82ef146e262c15a48799112122c437419d8ac20672435c981146d1f7e26c827e8ce71f7c33145b3865e09fa005c00b0ce616cc4b1467392c221ac46f8673133121ae330833f10d624ac4b08c8b090e2514277895711ea21e44db88c703621674547486b92ae23d427a84e910d626dc346891b118e06c44b0859f151d21ae62384f510d5266640b8c47193520fe46382f112c116ce279892b09da16ca2fbc55105521baa0b1c16318a626620b1c1630cd90f1e0ab8153078e0fec05944bb897618641b78bf4876b177c41f83b4887311e423a80d50bee10e20c7c453031d1bbe377818a831f13ec0c7439f873e034241fc96f142519a62ca8956887f19a404d84bf098610fc0094669824e266a302c9a70d8e2e845a945758586074c4fa82c0886b0314002843486ab0d54239ca9f06a611ca1aac6690c0a03641aa847d0aea0b12334c475077a290a239ca9f03a611cc1624607877615f2239ca9f03a6141c30284730af91426303883f153e13cc33481d30a1215f241fc5fb141d1c3626c86be878b0a141e247018e1a27ca320c397051218f2036c06d138115c61b88aba8a4f0d0c26f827e80db19843b986950fb201b4689883e80db19843b9848b139a125c4df849113a232943ff869514521eb4358852713aa019c0368371008619fc380851b0ae1149e4e986610ee61a5465287ff0f5a275446487d915161ed44c689b10ee21ebc4f285270c8201341a1866709b2137c59180dc84e3163413885888e7f0dc439f49dd97f2199a44ec4d915810b6e14d89f105b515c62b8889c8a4f177c2ed89488a4b149429380128fb31e0c3ec49d98a5614a400949d3928e17544a84885854a22124e8c9d11275190632089490bc21cf2320c5dd0baa19024e8c5d5127d273649285d51241270648a85d512211c0638088d4937f229c2ea88a2936b284430b8bac803f1a6c00f49b385ba0a6c1bf49b18c2e273a4d7c29b05ba0d1c55c827e935b0db402149a78a360dc433f49a5867e2eca4d1c9870c8a299a440c99911022f62438c87112e9043e31f8ce512121a6c2f5810f1095267621882670d8d042660c8109147204bc5d0867c9303131c23b48c98c3221f235ec62b09ee1af243ec36f0cf90eb659085670aca06d41d6470d8e1a081a244c4791656032a20ec2d710f90de6344841c841712244b0412d8cb20de2068c691041501f6068807c823b047403e4123824601f2063c0c700f9032e065807c825304a403e40af815e01f204ec09d00f9006e00d812c8eaf1d5c4b147d7930223220d7c1cb035d047e08f807c8c7f18fc3eb89068eb313343ac487d90fa2de24cbc2df0536265a4ccc6710a0e2c3a30dc06f00e2186a4cbc1bb1325265650382b29327090419f8ad09317131c58a4983927a2c944a2498186da237a1abc15304ae0af41ab460798ae2a7c3038bdc85030a040f8497f8a2600ca43fc3e518a920e61b187a287070e0c49540d3946213f40698b34903f0d9c47d40b3816601f23a0c909053a237a201c42b04321c2c3a080750a36100a3edca6114cd0fb600e83ec8a13142433a45e78f32179a351cc5b163d187630e861f002501fe042807e875b1a8c1d686a48f470a8c5bd88468883172c22085ce8e8f1d1c5104175864a0c7c0ba83868eb31a242898a7a819f033c03e475192ae23d44638a0b121118c6116832486f318641bc867c8aab1554578453d92be258429f89048a73310c635452d81b213fc23c425984b200ba172c2e511522d644934503921e144c48d445b97a220121e3c11b098509ce0da8005001e0acc09f89e2810f19ec139867e810319c42818b0e80ff021c1c3407d810201fc03e80128417144c430410989c2176c509408985ce078c445405d8cb61e8a024c4b1080a198a021c2ef048100ae22b86ea803f13f443b401586da0b5c14d8146802721fc00a8017002600ac00f848b0c6100ae024887f002e0054009800b005614b468a402b81122a4c4bf8015002e004c0158631092e34543a88511192e2f5c4b5868f0cae11d423d805d188613f405a829b05ba2e8c4d087bf0416182c30685ef0eb100ae0158751092e18c2015ca930212005400b8013008600ac5ae83c70905042622d808917e201744bf8015002e004c68a8511192e2f5c347865708f20b7406a87bf0c16183440f8758809321fc4bf8015002e004c0158b5d0c62122c24884971a2a007c0248751192e2a4c3478bd7021226041de83c708f22fc405a80d500ba1dec0328839136e0b7414d8ba3049a095c4d0832504150f1e29e87da821311d423d8c7b0a7a310c29c8109078e0a5c5384981802e005400986310922012468a8c970a3e022432b848b003e))))) (q (q (q (ReplayFast.packedGroup 6 0x9f40d746c387a60bc2360c33d0edd1afe55a892287431e1439189a285af0b5c1208727074102b61ba820e80cf0b9c1074035806a019a026c04d01591af602689728d5b01345e746ab806a01344d646a7806a01345d24605806a013430246a5809a00d443f43ad809a00d41d646a1809a00d44ce469f809a00d435e4693809a00d44cb441d806a013420e463d809a00d44c94109806a01340844403806a01342014273809a09ca1e6c035009a0f32021c04d006a010a31cc035009a2e0a00ac035009a00520a3c035009a051a158c04d006a0ac2099c035009a04ca316c04d1ad118a602688628bff00d4026862c8beb013458343a1806a01341d040bf806a013405f45e3809a00d4591412f806a013409745c5809a00d42fa45b5809a17122c7c04d006a28d21b9c04d006a0dca2b0c035009a2872120c04d006a09022adc035009a2e822a7c0351601024601a809089cb00d44094469806a2c82226c04d006a289a21ac04d0d910f6e01a804d11290f4e01a86a686eb00d434f42f3806a01344b842f1806a013436542e7809a00d436342d3806a0134356426b806a01343604075806a013403a424f809a1aaa11dc04d0d85015e02680568473013435f4229809a1a92107c04d14710806026898883ff122c48841d79296254c2a58953120a230c1e188f0811f359c482406b9ac2255a01dc961120a254c4a588f10a9618e201cc04d006a1c5c15183d30fce0ddc5198abf06fe10c444a80750152029c38587330f160c5411c8b08806f193447a40359092214442c81d7011e20bc0ff806b006e083c01c803500761acc4c6844d1402163c42688450c1617a431e8637051216a441382e7040107fe4178039006a00ec22388370b36093c3598749131a08ec1ed844d1402122c1d4884d108a20ec2f4896b188615f4415822903620b740ff8826849f20bc01bc039006e1ca43da82d31066344c3438bdf10a908ee2cd803500761d241ed848b075211d441d408f811e2102107c85100d6214441782e310a21a1401c80370c961ed43d6898d0e4631143b841d7906e125c411408f892220da035c59b106d01a64c7822d044d019e15286a080a3020c0ba404d809a2222027c67f0d02190c562404d841e21bc43381d700d601a40338051009a013c4488afb0b361a3c68989fb011d083e433836d112107ce61c80d50a71073606b8a5b039a30e20ebc2e310cd06962ce864a833b093c280416580fa11e2023cae103ba28042178046826f311c1ba40ad815a136426b86c2815b199c33183430bbe1b0a037ca0d0bfe35aa003c2af0cc204dc4b080071ab214bc38d8335053a20fc15a81a5118e06cc56781d710b2009c3dc89e50ca6322c43d8667081a05043558bcf0ece156c05684e50ab218b2003c13712c20abc0fa81f300de322c676800680df07cc0fa813712c2069401387b90e2e279432983350cc20a7418289450d1a1a4c43d8667048a1034355819d0dd21ccc0b2806f000a06641074207875211da066c0cd115907ce645813712c21c6c4f28653066a0abc3338ced105104de103813713ca194c19a8c8b0cce1c6c1578629109e000c0f9823a840f04dc4f28653066a322c333871b03ea081c1778828840f2794645887b0ca60cd4333840d034a009c3dc829d033a1ccc1b3816593ca194c19a8667034a1c5c103846f0332128c037413793ca322c43d8653066a199c20681a5048a009c3dc8717053a21441b3820708de066409b86c30d5628e43cb876702ca1ccc251881300de07d44394165848a15842da85e2815b069401389e510f6194c19a8667081a09143dc8a390cc20a74157855b0e663564409887880df06944f2887b048a194c19a8667081a1ee401386c30e161afc37b86ab0dd21c5c14e81c1148a09ac056811900de05944cc400d8bd2003211dc829000f194c14e87b9034a009c4f283350cce21ec206819d0e660914297871b056a11a4364823b000e20ea0f9c1a513ca1a1c43d82450ca60cd4333840d004e1ee438b871b053a075c1b382f108de0ad44148bcf0da611a40f9423b834a279443d82450ca60cd4333840d004e1ee44c0870c834b322c0d241f389461b220d2c71b053a0cd415c802514fa1ee438b89e50ca621ec333840d028206942af81f304761aac5e786e90db2153c17987330b6a0c341898165014210d408c454f8f72279432983350cce21ec206871b053a0ae401281a50abe050411d8bcf03e61c5c4b088f10e660ddc2a746d393ca21ec38b8653053a1ccc1b3854f8b6a081a11dc71b1476279414e8717162e0d9c4b041f38e360a7419a82b913ca194c3338141098e21ec05a8a7d0f721c5c23480a50a9e08ec58b831302ca128c08c86e70dae07ca2a7c0a508d20504263840d016a009435586d903e703141798b2e834b1c6c14e83350572279432986670282009453e81a508d202940f980f9018907ce4f28653066a199c43d840d0f721c5c14e86d30db21b8c3558b6704762c5c4a7831306f6128c08c41a58e360a7419a82b913ca194c333814110f610340128a7d0f721ccc0d282f3016e21444a5854f03e5069614e89e510f601b42d6871b066a0ae453e82af034a34fc4a54435976603120d2c9e50ca60cd4333814110f6103401287b90e2e0a745b38b650d561b0c37486d90e1610d413584d3034921e629786c8834b) (q (ReplayFast.packedGroup 6 0x27dc4d3826a835706ac11846dd8dba0392419c5c912da0fcc44c435f82ae0d7a417c6e3041d0a5614e81130de60a5240fc18306e20e423fec025004e0aea056c3e707be02b221cc43908f11fee1778b948f1b0a5c12e44778d3219f423b87428cef17a42e585c90822323a1c6c40b0be902a605483da8503028c140423586ce02441c686e5045208d44e5403993ee0a8c01c800507b514c61b3869908ee14c4430458d81ae337a20ec67507ef0c7c1128a9e86830a841e9433186fa303a00cc50700310ba62c9878c84db2afc2c740fd906624d4417893901fa239a099c3cd0b1903f649a868f01fa107449b40fd926a243417489350d1e247448682e307ee310c33b813310821ebc4f2836d00ee1ed43d689d50ffa1ac402188d108aa182c19880fd1426174c1a0898d0ff609b423c8c4301b20194412845300fa0fcc4b684208ff7174c3fe855f187203640328a19080222e440f86ac81fb0d0448e8c430a5e1ff407e840114ee0192198c93506da0b8c347890d0a5e1ff43fd8330908324d417489bc8ff71ebc3db87fb13ca1ad46008664826724d41b682e30d1e243429787fd11f604cc151832f1082192c3d787fb13ca1c5c58b484185d224d21fbc841065e0fdc47d48419082131c02f82330cee24d41b682e30d1e243448e852f0ffa21244978a0d0ff626f42c9849708f2072459580cb113d1fee3d7807713ca1fec21a48498b42192c3d7807713ca10d42ef866487ef19dc49a868f121a0fdc48e4845844a210e4b385ca908319dc49a868f121a2474099833107ef0ca419f88d107ee24bc2d0826d0bde08944b343f780be28340e98a1918a10cc649a82e30d1e09fc174c59b126104ce49a82e30d1e243448e852f11f604cc19787c911a209fc3de85a107ee0ba44978299117109b61368935125e14bc32587af0efa2794313892f0ffa24cc03682ff148a0cc43f544398872032a1cec39d0c95107630488d102662f7c47d41eb867e107414d81ea907f0a140be8443002520ee5198b9d01c2080241bc29b157d09be0b5826f0bc50fde1fb8934903f208449847138bbe08a21fbc5a712190ba647d872313aa24d417482a3157d0dae4f6816484db24d417188e684c3152c4da869e83f70dac1794133926a24e418283f7103e05745c7832b05de21844fb811902660e4208cc32b053a1cec39c871d0e2e0ad41868cf504da059c0508135023104ce49a8939060a207c1fb815d13ee2e3c19582ef17762bdc0998739071e099c353413386560a7438d8717056a0c3467a80f704da04ca0aec32b053a0bbc3e787cd0faa1c7435887170d6a28ec15a864b061a33d41c88bb1071e07ec09c826102ba1c4a419caf71259155e2ab83d2905f122c48642718a96280413881e88093135c024482b88f211d406a83bd0ef51a163428c668f03249c22b805c8ec7322c33240498ca21d8c3e180488edb270c2a7471f83ce0da4165415f8f6e1ad43d6872306d6057c1c846778cc230fa29ac2f70b3a078c325897b18290ba644f88fb05d20ddc1518b9d0d4d01ce171829b0f5e1c6c15a87b70d6a1eb43918bb1027a271411c809f00e5121e171836d08ee14c451044778faa1ad429a43198922244a103c95303ea0abc2d182070e361ebc65d868f12ad081e0fa85a30e3e174c4a381bb05d60abc263876d0f022d7c23b87af12aa1df41038923090e24f434d867706522db418c42078cea0ca45b682bb040e15a223bc2eb16be1ebc38d877d0376131c404833f0bc20acc5b682bb053e0a842b480b5028218e41d4847712451c7e263882b03ea0abc263868512a631b43c0871f0ed91e063428bdb18d91c7e4a381bb098e1c7c3c0856710ee2a2a415c94703ea0abc415882f0e361ebc65d8952905f06ec1758b6d14a6254a415c94706520cfc4aa895314a6264454544d187be134425541db8f5a1c8c4ea87af1116076c01c4829867e1a2c32687c30f9e2dfc332881309b21b22413cb150029208e1b6841c9027269c5ad82e685070db44724281813e0b320f7c1ef03e20a0414188428f9700a401284708f731a5c3e4411982321b9417947a18132238a3cbc9a7010e0bca135c18b04d61bc21d1c3a30aed1c1e38382f28ee302e406080ac8edf302c14387c3094e1bca1fbc8a1109624221eac3d507ed1d4e1268a9e840f02d410340198a0a2a7c2798c5b00321d4a3a4c23b0e291ca619f82bb16da0acc05a85690c860ea443546898d420e52020c68900811c36620867c8dfb1e843e541e985e21bf40f446a58d42083a109c21504261a9231ac9790ce917f606b8a9f0cd615fa2bec1e30af915fe17e8c8485872504288851314aa24d214cc0d705fa0744161427b84f6108c14c80da88130ef4204457d8132298c5c844c182660e421abc3570af900be00e802e881317f42bf4345836e0d1454743ff90322024306880c874b1c0c04d4331881203f60a18434810b020c0938085003a03f431a817d02f20e9424140fd810a03f41fd8331188e089469c825b17150f262d1867285ff01b43314205820a040c10282fe878f25844a78c9d12ad0216093808507922dd404184c0810b02140be817b12d20f1c1984085810a14ac1ff43c7824e0c845ba83f500620f1c03246e78252130a369c08f0dd51b2e61480b28d9317742ed820e8d8f12cc257854f099e08e213ec01313fe) (ReplayFast.packedGroup 6 0x175c2a688110ba608741f2867b0f9e1f3438e87910b8201c426384cf0cea283c127823b0652236c36c870b0432001414f819905660ae417680c480e3256432a85130cf61f3439783e500e2204425584af05d6117c0c380de85d7256428986550a6e112448b421d861208c4482894112c2144c2e6855f0ee625642ec85d70ba6254c01987d50d6a087432a8513006620440c185370f9e297c17589168307061c0c1806685d7165c1ec8a02843b204426384cf0cea283c11d82290652236c38a82f306e2060c10e839305d60a42184cb3312c108c64a089610a4625841b383051282144c2af877312b219542ec85d70a9a20442e987170e5e142411885b70a92148426384a50cea0ca4188423192c20d9c4a085130b9a20444ac85d70bb2142434087cf0f221cbc38b86550a9a17042958217099e08c418583090756245a284c72f0e2e144c32a86130c2a16c42d78529099e08a417981130a12191c18a4521895a148460f45498c8e12a418a452b8b8212ac10b845d0d8d14a632a86130c2a16bc25781130222019a1e5c72f0e2e201c088878e8757175c2ec823904521534186830f0b6e085410b81130ac2153c17983ab07961b12291c7cd01a1148648282a90419147e32d872f0a3e0f9c255451f8e5e1ccc5a782a90ac1098e2a982630c2114762a9860f139d142e0e7878c80bb1cbc32d888500ba0a9c05680ea8987134c22b89e50e5e304a16fc45717022eca0bcc17111e20b7c4614093853a024a023c599008d0136328804c80030a7c00040eb8c8e03aa03dc17900f5082632d820889331264285401b8932006a1fec49907f903f626180fc897b12f407e44bf897e03f2094c12901f9047e08f80fc89e313c407e44f589ea03f208dc11b01f9048609080fc824f049c07e44f389e603f21f8c3f101f913be29580fc89db148c07e44eb8a4203f2274c51f01f9134627780fc898b13b407e44b789d603f2243c4e901f90fe61fc80fc88ef14a407e43fb87f603f21fac3f501f9110e34b841e887f19840058ac2883f0cfc330800b0ccd0f1e330800b146d01ce34c80728563193c15842138cb6084a16bc64d08ed09ce1b682d6808f00240234001800209ca085c785021503ae32180ea85bb0b7441b43c58cae1e5a1dfc691090d0eb632a8604870f2f441d6435f99ca1eca079c0f312090c8e32b8812831f0b7c2be406180c2063a069c69b01a50c5e42b892682c31a3c0b042e180161dda167c77912bd0a16555891684ef16d4411415782ae1f72042c653010909462d4881c843b1a4440f420988ae1342012c0250ee1081632b89a683f31a442b841d58d1e2322014c0290c71009e013862c8323018c0c8419f900625020bfc82d12b105f6167890482f727ac4ac417999da25820b7c41f12bd055e41a896082ab1f044a54137898a03f2082c6590cfd040e0cf8250801b00fc00640f783ca1392079c90112ee23fa043c571010e0b9a075c4ab0962059c61140e790a61ee206fc82f022d031e1ee84ae816707545f840858d2a16ca034c54905c223c201bc95f12b2252c0088d7e80632a2c3d887af0f2216f4460894914a62362005ccab001630fa00bc3a910c9003606380b2801718fc0058127001a04a411680170ba22a8c447851d070d005e31f858d0015003631f800b024e003430e80ea801b0fec31f800b024e0484032800d097a187410e400d8c7e002c09084b71596039a005c63f00160fec4ef8323098619344b0813713be0fec00b400b8c7e002c04d8321064a18c4112843f001a27bc009400d82fa05e426281550165002e042863f00161c0c1a583f500d20874373400b8c7e0214079864d17a6258419488df001601a444781570bd200dc018894f036219a4547400b8c7e0214079875517a603dc00586a91a2e193446f89610652190c01b810300ca054c05980df02f6004c115832706c21b54392872b0e361edc1598d01036219a4006894e8207089412d85ca801703cc32688df0c7e2f4c07b89610652190c1af800b078e2dd44a780b506c219a4059864b01be1eb4391813d006d03de079864d12c20b8c47a40f392be03cc17188f281e72f4c042863f01e60d24381834b07ea01a414286e681e723744af8329010a18fc3ab88f302de03cc034888f02ae17a44a6803103622a3c2d08918806318fc0188cdb13f212fa079c0f30166037c36a87270e760e4407b803f115503ce4af863f0c86268415a87190e361c8c39c82cb027a0e3c1c881d901be07e40bf80f3118a22ac0828103041204ac059416f82a6224c35d83170b95021631f86430c16110c1fa83f90b8e170c1938325199e0f1441f83290e06004c5e9808502de10f425f815706be0efc10280b3016a0f1c3268276878f258400588df129e19a44d04205887a2f4c31f88831b060764102864d00160f1a102c95f1252123c10288aa8887131431f883f064e08ac4ec43238c7e0fec4ef84c3050a005e00b80ea850b257c40b8c4719c5005e22182251a72096c1918b8b050a005a2c6c1270c39142632b84b2841b20444828959022a044405641d592d6106c2c68a5b0c461c0c376415183aa258a091c34d0a1104065ef847908f6141428383bb003200fc059812302a204140818101041a2072420c2a316f621d2363c56104631b1c26584ae842716f410985ba82771cec3e7813b072a))) (q (q (ReplayFast.packedGroup 6 0x2aa42c5858903ce0f320d6c54f16860f4a0d5c43f09be1dd20d0c5c90bde0fd4032419785861e2a0cac5650ada1544121802681ff019409084be81ef0fe427584bc80bb0fd425e403588ae19541b386830f9a1cbc104851e804b0dc41b785e2804312dc2688064800b0094002802117be1dca010c8f1004210f41f7895912c200940cb8927000a157c01a8bdf12bd00d646d829b0caa20442ee85db0022090441180150e3a2c4c0d080c10bfd008602e83ef12b2258432a8025032e249c47880051022174c125877312be2f4c01084c7096e1344381806503a60b1415f8953166602d416a8743048a0d0c32386c901ee1ae2010c5d3000a009402e824b0ee62f4c4af83ef12b2258432a8197124e23c4408802109d212fc25e8953166610943e787cd14be279460c86c909ca065455481290b260e8a010c5d3000a009402e824b0ee600d401080b5058a30440e982c1035500d64ac85d3000a009402e824b12be17743b98bd307de25841828197124e23c440883290e06114c07f81ad0f4e108401a895316660fc420b874302520a942718327097e1b244fc870504be08620d6c3ef12c2256420983b901fa04a40d783ed03b2164c4a98b330e6903fe381845312c2084418d8035082603f201ac9590caa10844a98b3307ba154c14584248043174c002802500ba092c4af877317a60fbc4ac89610caa065c49388f110220a4c271862904fa08444a98b330aa6105c21280350f9a0e643c880210b820f7407e4021863a048409481270396304401081ad04420d6c15f80ff00ca113c275854084fb0fbc4b088f110220c7c028832500fe09f40948399006a105c4a942938ba60014012805d04961dcc1228293063e0144192807f04fa0b06090812900ca0fc422983b908410a4e2e98005004a0174125821100ba2f4c4af83ef12b2258432a8197124e23c44088292848b174c002802500ba092c4af8bd30ee60fbc4ac89610caa065c49388f1102209140e9825d04220a4e4a98b330aa6105c2128743054a0a9c3e787cd06861d7c3c886c908e217043a5837507c61182125c4c5141d0176012805d12be2f7c002424584960a4c0ba40938ebe04e4238405d92c22ccc0cb892709a6115c012830512b2254c4b085dd0cc223c440883ef17a61d0c04583430f9a1b24371805c804b0b0421e88db11e224141b18959004a1dcc4af855f000e1ce43e6895f11e220444b08bd30482109438e81ea804b00142e9869b004a13143364025920a0b0446d832b087a23c41b1808f19ca065c49389591022174c22b82eb12a6154c3c086d3052a024c37987a30f0e1c64060873103ce079453a830d036209142d882ed0bae158c012820f0b120f4417342ed942e252a175c197124e115c48288f119ca256446189530aa60f0a160c005058218243b942c1920a00144ac85d30582286446142c3821a12fa160c8f106c6254c10d87270f9e18244b08bd30849065e0cb82c1000a174c161808f05d6074c0e58c4316560592175ca1918a20d241a588308587065c2e982c112a6245c4788a19118605e42cf81e312a623c44ac896107de2ccc4cf419792b2174c00282c11712257c46d8011087a2584478829b0bba157c408836d10461a2c00a863d0482065c393895302e6261c09c81c10dee18a2160c0050ba62e243b94005800a25820a5c96b077625ac5f8841b0932275c0a581cb00190ae616082c503a20c0a091c8c311e20fbc0f18122814f1f3c52f80a71041048e47885cd02f21ae2002c0050519029e2cf891680af0eec2bb4005800a256415c82c3165a254c59985cd05d61f5435a87d30f9a1e4438b87cf0e4e22a42e6894b0caa250440888f107de048c4828a0b11860a6446d843d085a2de436a86c106561c7c6008b0d014e07941c7830d0b6e015c1488917080e1c3c1e682e70a2a10ca091c3ef11e2154c4af85cd129619544a088110ba6048c46d843d0d8230044c380571186100440d8c5b042219d42858a9e8587001415c894112b220442ee85db05da137c11c86d7165a173423189590caa252c40888a90586236c4a9855305d61f3c3798045002a23c2176c9590b9a00144a582b912822cb445482c311b6110c3de89d512a60bae65484248587245c4ac82991186254c599859f11e20fbc0bc8a90857302540d38927000a252c2e988f1011e0a6c46d829901ae048c34e896b04f70ef468d857303a609ea02bc0570bcd0936303807c84630f7425e41ab864a026c0d5421d83f227dc1794083810606ac02841878b2e245a06fc4ef08ee004a002c1a70abe1dcc49389590bb2175c2e9800509e6037c23c8177030e11d20bbc4bd02ee03f20c3cb0b150e34bc25f40df89e619d41948959141e01c203cc8db11e210f403c407189e617344b086550a9a157c4a0881108ea245c54184bd058611dc277801304be254c01985970faa13241f7843d0d6a060c1c840058b9a157c3b989590bb2175c4a085d304620c240028071165a097c00989610a260dbc34089270faa1ad43e7871d120a256432a854d11520004507834d110e2a7c126805080e325044b085130b9a0dbc34087d50d6a1f3c38e89050caa153459688a9124e258403f8001141e0d34443875317dd000647885131022236c21e874700021b042a78238800b0c242af8773046224144a089610a2617344ac86550bb2) (ReplayFast.packedGroup 6 0x1c9c38e881107de23c45bc86c1053607945d880ac8033054400040038032053c069806115da00042fd801b01a6049400187190f5a192c6a28593147606c42bc40038036034c00080030a26195c4ea87ee8007049401e88fd033e0cac001864b0b521ebc3d6871b13aa0acc02881b108b1018600c814f000217ec00d80d3024a157c279867506522a7404180b10f5e1ed43db809f0e361c5c4c686b512362424678874112ae166c51d8b0d03ea16a423a81b108b23394030807f12ba019408682630a3a08cc18982f103322eba058c4f30c9602542c9882a813f006c00c84f3000217ec33a8a9d0f5a275404f851109de037c1af861d0b96087c106409f897e12f40a480b08107006c00c80010bf613cc33a8a9d029e034c4a288fd1392064423a800302ba0eec69988610ef614440a484be8033020c575801b01a600040928163010600643d689d50bf6195c289867f0cf605dc1b0860b013e19742f78c5b06a205b200cc5fb0c9602542c9815300ae0064065810082ef05dc041816301a625fc0bf41778632020a0b6c8310be616a437e413b853e0d02041c163029e006c0698125100225144c2893d033e192c3d787ad0f6e1ac438d89d50e461ad45ad820503aa01d438a816d0b5a23a4041829b06da348409d8bb1052105b649e8945127e16444744163800217ec0a8c4f30cea31a462d414f8036034c48f40d58cbe044c300409f8cfe0d8420e407189e617ac33a829318b500060698aef0002006c06a8071087a006c069894108c6144c482836711b60cac32b87ef11e20b0c1cf87cf0f9a1f543b5872707961ad404f8217161a1b72038c4630036034c00080d5024a053c038865714da0b1c3f787cf0f9a1f5438e87270d621c5c35a84950c96351424885a3119a244447181f50ff60cac67a80c9056a2cfc55986db0521053e09286570a26200401e893b11fa234c0c8828b0656192c3d787ad0f6e1c5c4ea86b5061e03241c88115094e0244234814e81ab0004279847908ea2a0c0bb407191fa0a2c1ce40018cc2054400d807101aa058c4a5816d01de034c4a088db122e17ac21e88f107de026414d87cd0002100462d820d044a28bc13e859712a509f657c8a6f118606c43c64001887a236c47880990faa1ad414d87cf0e3a2ec432b8463145e00020b1c0d501a617ac0388657003604940b6827d0fe6058a145c93b0b42243a0b1c1630c961efc3d6860b13aa223c33f843906c219ac1fb427d8cae144c28185190a36200449d88d30fb223a449e864b0536152c0ec87af0f5a29bc37582f1036a153a041c8d30cae0f3c47480e105360db416e8a2b0106163a06ac0710036034c23180d5122e252c0028959167625040b680ef11b6195c21e88f107de026414d87cf0fa21f5438e86b5176200041d883df0896132c20740d580e2195c00d80d3024a035413e828b0f9e1ac43258491057f1e0c489428b80e2195c06a80d30036049413e8491051509f649d890f0b42260c3df416d81a6025206ac0d300e2144c49d85030b420afa038c66102a2034c279825f09de037c0b6851105aa252c0028959167609f43e7877f012a006c46d84f308f211d406a83a90c6a15ac1948c5b037a1004038427d92b21954599867a82db13cc115827d0bd60fd40b642d581a60b5432a817e85ab006c069812509e6097c288885f012a11e406a80b50c6a0ca406e87cf0e3a1ac415a864b053621a2161c07911e225f438c42c187e61722149c3f501fa04a609481270c390a2e3d0890e84cb2a0c2e7425f95b612f20a9c47510560ef42b7816c80c3054c0a4807f08f9006e342801b16fa14145f88060832325141b388fc810715541004061812a006c0308b7c80ff03f458584be80a30a4c6ba893e803f190c32384b080370a2c54f801f0bf211cc282850709e60b0406b801b12d62a0c0c9888680372b24112819100a201fc00d83fd04f9007e14584730a0a141c54f84f309fa007c13282c101de035c12f85a312d60f040418ce50586192c16387ad13aa12d457542c3928a24ec47488bb11fa076c35b40839a36020c0c842c1851613f404a42bf927e25144c1816111d10a4e289835e818f0d5c23e401f85262204478801f1282258415f80d717e2131c2798a9f0cd617f432b80990a26230c3e787cd0e4e1cbc063821b1209031e112819112ce04340638c48857f0a4c00f8094852725843048941052613cc47880990f9e1dfc1aa800512b2252c04a896b0c460ea446187eb0b4a245a149c265128223c41b68959052610944a942938faa1ad45f888a903120e44194828b8cea29dc4bc427d8c3a3122030c69b00c1020e041801a84cb01a4311817884bf0d4c2bf425b85c63502125c7ff12ea258a10bc281018907ee1b481fa841b019454f847902a619d201ac9530c1a154c26284fd124e115c2808233098e19542d680051022092c37987310f2616ec3a683e717be24141b38035042e146c106424b8a02180c34d834f0a02241414e88db06a619ba122c9171296165c32a85ad000a154c36783a908ea0eca110c24f0ecd0856336867104b612f425f89a904c9084e1fc84bc841b24144ac80050b7a08542dd881104260f94106832d16061af210cc71715e6135c22f84a304720f4c10b8314825304841048825025108261fd85c883b30df430c81e70e19072e0038c26835f)) (q (ReplayFast.packedGroup 6 0x1f9415888c08063002c03685a311be235c46c88af0df61a1c4de8c9d0f7e00c43d787ad03c207743be89e50f22275462581b9156e0f5c04583070805007e0008bd3000225542a58963170a231446e85a30a5e008c23187b1059e1ebc3da87ad0f6e1df438d86b3131a275435a801f001600042d68955118a2e143b4840b0a9626d409385d311ba14bc2318119120e0314102848709d204a425f40c585a61e642f2833b051e1e7c5e280c501ea080a08cc001102a046456785f4803f000400589550efa1da4205854b12c626d40938ce112b61efc33e818d02d6007c2f1411986661b42040c0010016241c68380808193153c399405591d20db412040538002002c40a89071a0e0a74195815d171e21844fb81190192054c1c882670d421c3c148805300aa2ec43b28234834b0db40f541a389ea03c20cec4e90327121c12f40fb81f6150a0c8c0011a4d05de31b84110b9105ce35588e2818b014c0db828f15ae0aec1cb82a103161b34062416d93ca1df438d80a383761ca200fc0010016192c3d689d5040a1edc35a87af0e5e1c6c3be881502da05cc19e8bcd14b20acc2b480a3026a04e4323829f003e0e44256839b06de146436141738002002c10288150bea083c2ad887d075905b6000881502da05060a08143057505b611084e682c7050c2b3822f048610d20a9c00b0e7d05460058260804705444938023034d054620c8023887a008a0a7c0010016257c2b5896f0ec5008e011894b12a6152c49388db029e0a6c478414f8002002c46d895f17a600440a782b50a1a1c6423286ea829f002c23684671702107a0a4c4e107690306005834709c6030428641278016186413440238046248435f892b1246233c1778001001624a434385950ff214bc4de87af0f6a1eb44f28007056226344ea872316ce23e449289b501da1a7c4d988e481db002c098889d068e2b2c274827f025203b2011c02303fd049625f812382422b2c0944023821e048c3438022824730ac3f9810f02462b8c3d787b50f5a26344ea87230916246c00589e50f562d9c3f9877d1436152c4da869f1366238a091c48b1225044e00088f112c2257c40883ef0d25043e000827480170004005410185e2153c2f140f181be0392076c4c7097d039610984bf024e004a070c4bd097e025c07640d3845208ec0fd82f30df20b2c0ef81c0819715542ab87328033145428b80ca8003000406989270032069a069c01900021062068c59111d5032e03a81830e2a0142058c3d5002502761f7808a81030a741958b471475016638d86df0e6500d6480859b11ed00ae17b81a480331a6c015896107de00d42f580190cda0164262401991e2182446d829b087a16b400089271296254c2a58bdf120a006419580cb08ae1bcc324883910820b6c14a873113b6079c67c830d14fa04540728b450e121b8201ac02b12c21a6c4ac8035087600ac4ac802b12a6258401a88f10002249c30488db0536032c22b8244805702740658059005602c202cc6090bd61a6c5ef89c70cda020454e80590a0100ae0658657013a182421e85ad00022f7c1638a6d01a2031c47588e511da152c01540d18d1e10f43d683170c96122c15f40c78d1e195c4ea8723017222344fb820503aa1bd416582f103ca161c2c285830eda042a040c69b10ee067404040b98d1e2754391820504d9027604e80b18002111204ec0cb17be33941638001013a239447788ed0d1e115c2a984250f9e1bcc3048a6c813b02c404e85fb01962f7c67282c70a5e0004347860914da02e43258593018e115c24583010d7222343e7871d0de616042bc883d1201031e67287f9124a23e449188cf05923374195842d01e21ae43e781730222044c08a81e5035a1bba05cc68f19ca1ebc3d680b90e3627542d4888d0af20b64574835c81731a3c67282c70f5e1eb406389d50e461914102888d13ee1bd41658abf05b20ffc01c81a305e209e4070855907a502c6000809f01962f7c000860914da10f45458ce5058e1a3c06383170916192c2478457016223dc39986eb0e8e0cac39287cd0e32146428d82b5111a02e41ed40cb8d3613142748214818f339416387af0f5a275466e888d08ae07b416c40b19862235204fc8e30916239202cc2570882173c02c83fc813b182421e4083924a15344904071824e13b425f40618cae146421484aa80a30e5411f8390807b0b8c54a401b823e12fa00cc659021d000e29785e30d4e218408740018002034c2e640018006258406989410036236c00080190be2188401e8905053a0cac32c836700a203443e68717061a08442e785cb0882189402b8577077a0ff2028c01b0006236c01e890506560a740698001003217c44b084f3163e2a7406383bb00a2230c4a983670cb2086c09187250c161c5c63140518be216a41288459038e047c0c984bf082218ec06f403d81a6000400c85f1000625844a0801b11b6254c03888f10536063c46185a908b215dc0e783bd153e1a8a00cc00312c2006c46d800512b2195400c8905053a0d9c4a98b33171e154c216874f0f9e1bcc08683dd095213cc07e4019800625844ac8917003600f421e8018807b000c4a9801b11b6230c2cf81a88033000c4b080d300022ccc002895912a6154c32a89410bf600644bf87cd0f2216ec00d88db0b52015c0e3809d12c225fc3ea86b50f9e) (ReplayFast.packedGroup 6 0x1ad40f38041087e093c36c88f107de01e44e282168033258409d826303f2006412f81df07161f0c3e381bd14be1ad409382e70e1e0a441f78ba68033258409d88110bc2177c02885110a26007c09184bf098e13d45bf80650f861f1c5ba8a5f0d6a0d840938113003101462ef85e10ba607e4131845102d6021c0c182f30c16083c02881ab0f8e111c35a864080a3079c020843f0451011646d813b120a01142ea860d00a1032e00387250396160c445400b8016032a02cc00b00b102e600580b883b3002c0ec4219801608620a5c00b04390006000814a857f002c44e42b380160b7a158c00b09850a860008498810f002c04341d78016075a01bc001006d0a7e0008b4a8073002c01c429580160efa149c00b1109076e00581da851f002c1e4428b80161dba13fc00b05fd09f600585f684f3002c339427580162afa138c00b136509b600589dc84d3002c3534267801626d2131c00b14e5098600584ba83f3002c0fc41d58016075212fc00b10e1095e00087568213002c084424b80161552122c0010a79090e005827e80f7000403d410b8016042a11fc00b111908ee00087a4846b002c28640dd80160372119c00105c108ae00586b8844f00041134077801601da110c001070108560008ce0842700044b2420d80161efa103c0011a0d05be000816e8407002c5cf41ff80022f4a0fdc00b183107b600585328123002c04841eb80162eda0f4c00b06fd079e0058b6683c3002c5a741df801625d20eec00b0991073e00589f68383002c37941bb801619220dcc00b0e6506b600587e28353002c3f741a780162af20c6c00b144105b6000881482d7002c33d415d801619f20a0c00b061d04fe000895a827b000434e413b8002257a09ac00111b904c60008928825300044aa41258002250a08cc00112c5045e0008918820f002c18940f580160c32076c00106b10326000894c8177002c33140b7801616ea054c00b0cc901d600088c480b7000448340518016152c14e8007066a072c3cd87870f9a0e2c4da880b024e2e5c0da81e8808b0004005854b11b6257c4088905053a001c19a87870f9a26d40938b9705e201d417986d70e16014402d8665090a0e2c3e187bd168a1bcc3968481026a011202dc00b066a0a742f08073087e137c3de850d132a1cb409a805a80a30004005895f11b6241419a881100a201cc332848507161f0c05b81bd0efe0e1a039c5e10e2501460058335053a137c05d850c801f003c4a387830002003c4a688d5129e20144de86b10d5623aa021c00b0d0e26f43df86730f5e1274083400f801e1fdc0058001001e1a3401184630b2a192c3d7877d13ca286c021896311be2514003843f0062110c1258909098e133409184bf01be00043d78963000e242419f822b11ea0c9c1b0807280870004005868d0b2a192c3d689d50f6a26343d789e50efa152c02188dd11a603140fc852702a1010e000868d0086250c00585950c961eb44ea81f9092a002c2ca864b0f5a27543da898d0a9626d439187af00a2191c040836d0cfa02a409e4081800223ca028c00b00021ccc14d88f2809b000468384250101010e021800b0b2a192c3d7871b068e09fc02581bb0281010e2ca864b0f5e27942a5877d018a1eb44ea87b5131a1ac40a88371008500c600585df09ba19ca00fc4f10bda0a4a007c0010016003c00f852f0046118c5e980310b2a152c32587af0efa279438d8a1b018a013446f8975083e177c0288435135e23d2028c00b0b2a192c3d789e512ea177c2a5877d018a1c6c44e82390e5206d42a78733053623d2026c1f50097002c2ca864b0f5a27543da898d024e1ebc315854b0efa279406287b70d6a012c5dd837100ee1d24028404b801616542a589b5024e054403a83430e2a012c13f403180022f4c00789570062002c46b833f101214bc011846313ca001c5228b670e422dfc48089510ba6177c263804d086a01c4098861d0341013646b80230fe6002c4f28b6710121c842ef889d049e1ba4026879d047208a438d833f179a2914003872f0efa192c39487ad0f6e1ac40da89d50d6a010c2a7815306de1ccc57d82a102761464005864b0f7e1eb430d89d5022e0f141f084b2818b002c2f086650486159a051c00b0b2a26f43d689d50f6a26343d7868701460ce43ef40a38016279434383370b2a152c4da862b0d3e11345e040318f5e1fcc325400f80022f4c00089550a9616544b188dd003e07d429780230c961ed43d6898d13aa049c01880010b5a165432587ad13aa1ed44c687af0e361df446e800f0146121c274812500a5028e00580010a9616544da812711ba205410282f10a9e1ccc14d82a104e20f3448c400f8002152c2ca8815053e06d400787fb056626e42b4813f071900c6000800b12aa258c32587ad13aa1ed44c689b50f5e205467087bf0cfa05ac17885e311e60a6c55480c8803f00045e980c5003e168c01187b10f5e1df44f2871b0062028c4634031803e0314018800b0f621ebc4f28b670b461df450d87b70d6a1eb44ea87b5131a001c01180f502da22cc076833f02a6054207ac8bf040e2dfa062c01f0b46008c3f488df11ae22bc4de87af0f6a1eb43be862b131a275457284f7033a022e00589bd0f5a27543438323041e0d0c3ef40318002007c297802308c600c45e9806d1516168c3d88a530f5e)))) (q (q (q (ReplayFast.packedGroup 6 0x17407f401186f60102007c2250041003603880f70025001e21e8006801727945948b9702a1001e008800d001e001c46d896112a6204409d800b124e115c13988f08017204409d88f10066209c04388c2800f07fc008807b000e070c0038385000e07fc008800d00fe002c02889bd0f5e27944d2801880170294172400783fe001c006800f001604d446b88cd0fae166c4de87ad13aa109422a88d90c1617a444785ef016d002e006800f001620240948d8111da090414d80150d6218f405a89bd036211e42c980788017003c0ff80110abe002c0288023137a1ebc3d686b113ca1c6c4ea82bf067e0f1c0ef81d50ffa131c26b88290d5611e435688b1016a06dc15d400b801a07fc007805500160a7a03dc9570232237c19f891b0b36192c12187af098e134c38d892b08f202d403d40b7987214e441980ce8017002c24b87f511c60db419f81730d62209c41189bd098e160c3a1400b867e226c3f088970b36002c41340a5801e015400c845709161fd413988e28033242c00c859b1679015602a808789f613fc128404d81160bcc20584050dca080c23840198ff21aac472400b898e090a003c011001a14bc007800b0276204446d896112a6241414e8007066a1ce43e681ff01da021c1b38861040a2e3c49381470c7a31d41c7823d166602d40d8813905121a8410785e91872097426b82110e01002e008800b023204d40ff8129022e166c02d864b0f5e1eb438d871713aa04b45ad804d040a1c1a005c00b098e006446b88cb014a233200cc00b098e00644ab8909123602962cd808480331a1c00584c7001a003c21b82430b2600d43c481b1003201e627f89b680170044007855f03fe002c3f488df026a235c46588cd0b360d9c4de80850f5e1eb43db807709ae014e4f289d50d6a01e4605400b83fe002c4ab81191212246c003859b1699002e0ff801100a605b4094805b040e045c14e859b0c961ebc3d6871713aa08cc06a8b5b025a2184253811500160bc2029c1ff00a605f400cc385000e1ebc4de859b0031014e21b81ff002211e405a8a6d058e0ad411a871913b6275439681a9093e126c23781bb12021fc413b88e0808b0c0424582c88023011409d801103fe254c4b088db00a60034297800f09d202fc4ac80051666154c0ef80590f8a1ce43e6879502a605740b580b706de029202cc9e50f2202ec05b84c704610116022844500b201140e1405983fe0114007855f00b2248c09488091b0223b412080150e3a11b40d28bb9083d0166022807f001a030402280cb0916245419f8553050a238c3e6829b00b1032e0ff852f0592330419f890b0b3626f410687b50f5a1edc4c689d50d6a26c40ea81530bc50306029800d001e02fe2f4812303fe13a425f84c7096e134401081a1044a182c421832706520d843a182510045014e022847f008a0034297805311b6254c49380871209029621585e2810f04ec00387cd0e720cd414e881103fe030405f8367171e054c1c881cf0c3209aa029c04500a6070a03ccc01084a1ab2029c00d008a014c21b81ff0a5e01e40be80070f9a021c1af405383fe04d402981f50045021e00387cd0e4a0a740ff82c7010e23b40e7827504e2178a046c901005622ca043c0070f9a1ce4096815304d101e6022807900ff043c0984079801e01e42c989bd0f5e001c0be40798bd20fa2022c00d008a003a028c59d0b3622d2022c48708f213a40378045097a01440f98097039203ec241406f890e13a4070405580de12242d481c680a328340a6862e808b121c274848901c1008e12b8220801b00341468419001b003c006813b1022236c4b089530046230c478803383c6208a011c94112c217340118905027a258409d85cd006625640028b3303be1ef44ea809c806716a42f4824900ae0ef402840238276001c3e68032801b1734007800d0046255c08c894511be231c19f802b0b3a090c26f84dd02321ebc4f281df0f5a1c8c3da898d0e36255c463859d067e20642af891b11ea0a6c546834502be06cc356851d01a5008e2e6800d004624f44698125100222ec01586b100a9008e2e6800d13ce01140078023027a17343d689d500f21eb44ea817f09220a1203cc6770c16187c0b5815d0a22144c1b080e5003e048c5f1404580b610dc48088fd11661674121829511c100de27a80648047192c2488aff0b3a244a006c85f03222bb4007813d004617346a28037001a200402a819f18bd00361de83bb00a200342e98a0d008a144c55687cd01b900361de83bb0b52071c211829700ca0474006809480a316a42f4817704a2071c30e811d019e1b2a022c12109ea01fa01bc5a90f761bfa011c5cd000e1ebc325819f0922246c48980198196238a007c037001e254c09d894b11b6004400c802303fe258409d881111e20fbc089829b03b2208c00a82730c7a079405281bd008a11742a783750e220a445d3873913ca02a415f85df041d011624388268083146c0824019803200de007894b030e254a00cc13d001e173400c8940806707e409d8811053a001c5c7836710c21c9439c843115fa051c478828107b50066007813b0022258446d894b0046118c4a98045060a00640028959166600dc0ef838b011a26ac25c87c30f7a06d452f89d5024e100c0194019827600444b088db1022118c00c87cf0f9a1f5438e872713ca) (ReplayFast.packedGroup 6 0x17c017401d8832001c02b813d01ae001c001847908f613d427883c11a36019400e825904a616ac211405b8686054202bc00700ae01ac0c88057800e07fc02d81cd088a1fcc00381cd03ea015c0fb89bd0f5e1df41c28a1b009501ae0e6807e80cf116c490808302c50086003823702460084006c0fd001a0fd41d2405d89d212f202dc0390831014e12680068007000c029817100d2015402bc2e3013d01560e6800680a7096c001405185f2228a027c2f700e900f62e485cb07ea0fe406d8c8e807302cc0034035963203d2019c007041217241fa85cb006601941138223015e0b12019c2090236354c08f4031822213541968bc280570a8c42382cd01c60802008c0010831002e2bd80068007001c0018119025207fc00580810426109c10a813f02c2166c08b4003800e000c0ff800b0022255c484832f11ea0b1c1518d21118e109c4ae8553056624ac14c80cc8023000c0ff800b058e004448088ed065e0a8c015892309a62ecc159853f0f7a1cb405c85b9035900ae0038913092e229414c88bf03b62d5a008c2c7000607fc005803500620cbc0158011137a00f43de87371766302c3e487f911ca249466e8c0109b20a8c3e68219082d00ae003832f0abe16b42138033005622c445b82a31766031c3de4035800e0b1c00181ff001600c401a8011137a164c01e87bd18161f242e984c700ae216c0b24035800e157c2138041137a00e43da87ed0fea1f943598a1e8063238401882d9120600d40b04031800e23843f882c7000607fc0058427011a22cc02088f70f5a348429a83a113aa191432382a5054e042c30c8205079900461b387af0f5a1edc01889e513aa1ad460587c916b61094008812d1802103439e403386ce0cbc3d787b70062279435a8bb318161f243fc80328007013c001844480370d945ff40038006013c1c24003858e0144297804f03fe006c029859b007a1cdc00187cd02fa05ec18088e3121614fc15182b6800708fc21281cf0c322a64001403d93aa1c8c11f84250b060b6401e88ee8037001c02882c703fe002c2f480130f9e1ac417489bc802713a4297823f0352073c30586190412172c2e485e307ea0fe40ad801318ba087c010801b00c9014e0ff800b0abe26f43da87ad131a27541af80530aa6202c212826704dd014e67b8903101a00e2028c419009f001c027848717e201ba027c00703fe002c02789571212251447a82c70546125469088ad0532231a027c2c700a2001c027859b11ee243c174832f06020b5a028c04f058e04f40ff800b0abe26f43d689d502ba182c33b82d907fe00e2027c901196e24f4197853103da14ea020c0511226169c45f4039937a02143d787ad0f6e00c44f289d50d6a302c212803398021034356403186ce01da001c1530005002e018807f001600c43438444801700c402a82c70016251c4a788ff100a24843f980528017015416380310016255c495890911ea152c2ca832f05460acc32587af0f5a1edc03b877d13ca1c5c0f587230d6a031452280f50282040c423400b80aa0b1c01880330016202402e400b80aa00cc16380310b2a26f43d787b50f5a1df44f2898d13aa1c8c50d833709ee00e4005804100d500ce16389010fe223842ca8033137a15140f185350f5e1ed43d6807701e626344ea872302a205a40274055806204a402d81190192015409880810a96165429782a30c961ebc3d681b908ae0ddc15189d50e461f9c13a81cf00cd01ae4728383054607a4134406783d2178a029c64b010a1ebc3d687b700ee1384029405d92461fcc020c32f0c9602143d787ad0f6e01dc27089e513aa1ad419b8861171e054c352838e80630104018812900b6046403a8081040e0a8c0ff8d20806307fc02085a30c961eb439187510082168c32587af0efa286c3d6872313aa1c5c4f280310352019c02e803911da07f4197849f0f15019e0d48511032501762d187af0efa286c3d689d50f6a263448088b311fe18ac27b8ae5011501060188041025204640ff80c90a96165402d816d0a5e192c3d787b50f5a26344ea8723025a099c04082a30fce222c0f481b903ca040201cc01101462d6c475825505460ddc4458039049620ea020c05d008207fc3f9802303ea192c3d787ad0efa279438b8a1b00ce255c4a7854b018a0cbc3e484c709b2135c23a83a90ad2009c154827d0332128c08340678f6e1ad43d689d50f5e279419787c918160d9c1c7839109b2135c6008229012101760fa89010fe2242447f8687009501060ce803180aa01042d185cd0f621ebc3be8a1b0f5a1c8c3da898d13ca0174033895711ea25144a788c702ae152c151803116522b945338987045210bc1b940678b4617343d887af0efa286c3d6872313aa1ed44c68067128e22f404488ea80cf27942e6833700e224f4476806b00622ca45cb82a304ea1454033407193ca0cdc00588bb011223a202ec5a30b9a1ec43d7877d14361eb44ea87b5131a24044708909116623f447f8ae5034e098c34f84df0686090a02ac5cd0252016c08c80c9024a020410385950c961ebc3d689d50e4605745cb8495007101060fa85cd00661fcc003832f058e173432580850f5e1eb43db8077098e1df44f289d50d6a286c605838f0722300420682290122082a019c9010fe2242402588fe80470abc003401989b6250200ac4e90042)) (q (ReplayFast.packedGroup 6 0x131c38b81968057000c00b800b005a24140108055115225841b3832f03fe254c4a5854b11e2023c03489170b2e0764015828b0a361464179807309b200be0c2826c8057000c00b89531296165c4788961120a0d9c0ff854b035200ec0ee87cf08be1174393802a805b0674010c003002e002c482896106ce0cbc0ff89531296152c4a0828d0042230c2cc854504c200b44548b310b7e062417a873b0e7209b43bf89e5045e1712016c003120a2504001800b118601bc10d84c701cd008e001800b12c2001459983888043000c4b0894103fe252c01c80030016005c454890506ce23c404780690aba151c1bc873b0e6e10342f084df0e4e2754114871f029500763ed816a802f000c408400b8276000e01180170016000c0038040802f1fcc005c00b053e1a54025801d08c6192c00b8021088a192c3d689d5091e002c45288a70b22225a010c4630f5e27942af800b000600445d98329011a00b4190848f06c200bc22240118bd221b4091800f002203c406f8137082a01aa00ec0210c961eb44ea80170016000c00e8007060600dc028803d810614e201bc063004a019a00ec92b05063372003c01d0b52001c2048a0d00ae01e200ac083002a0212010c00b002e022c001830303de01fc17285e9010a025402b801580a6009429c400f802a01240074017802e002c14f4017804600f401b8a8b00da008400582fb03fe005c021403d804600dc545806d0042002c17d819d0016173400b8154806f008c001802100be020c56581ef006e131c23c8475008a04ac116886d007a05d202fc003003e07fc010800b05f61ec43d7877d143600dc26684d7127a24ec45d805f128900de010800b03fe0bec001828f0486174c194885d02ea1d6c03a401f803e048c035809b064a03c4112803680a3002c04a404581120194112826480430084011c00b05c900860ff80210016008c5458045008601a400b40439516002c4a7894919660144021401784f2192c26387af002e11d2022ca8b0042118c0fa800b19aa01a43d787ad04f21df44ea8a1b008a251c4a780d1129101164f280a902861df42b380c5045e009c1278b1d033606e2011c02103ea002c001804519aa01a43d787ad04f21df44f289d509ae13640548023128e253c5ad820503aa203a011c27909b2135c2638b55004500860ff80210097002c03440218c961ebc3be8a1b0f5a2754036800300f600842e9804b11da255c1b6809908aa24f43058c43111e20cc043404b800601b432587b5131a01ec2e981f50016012c4a788ad0a9601dc04882430652125403e8944812301b42e984c7011211d45418bea80ef002c456806500ae30e4502404b8f6e1ad43d689d500da16b402588eb06da026403b8c0112761ab4041863280fb30e40018843045a01f41db83f30582295c1d3402180da000c005802100f6007c091806b00ca0c8402b84f502b1011603d801f024601ac032809b0345000602280008047008c0ca40079432001a046c2b9000d000600080068117109c003408986d6001a043c165000d02162ba800680fb01f400340838a5a001a013c023004d02063d4800680ff19e4003407b846e001a03ccd1b000d01d6628800680e325ac003406b8e06001a033cbe9000d016e01182ac80af0364003404f81ae001a026c023037d01261a48006807b0af4003402583a6001a00ec1d1000d00360e280068017002c001800d003a011403f401d8322002e001800d0016246c00e848b008a24aa00ec00b15d9004609e812310da00f442180df0b8e04da005c00d001601040128003001a002c2af81ff002201140b8864b0f5a1c8c4ea87b5131a00743fc88b7121623944918283040a0cc40f18c4f130e19141538132808b001c06b896b03e60ef42494011804a00340088006804b000c006800b03fe05c432587ad13aa0124035802502ba182c02285ef0029009629781710c961eb44ea87b5131a000c1b08d81009a364c06e82850a3a0092026c12316ea0052024c00d027a106400380030016035c4b58bf104f613d4506400b800e0bf4005402f8046134c22b8003060a1ebc3d686b10eba279439789d50f9630dc5d981fb040a091c017401d8046192c3d689d50f5e1cbc4f2875d0d6203bc001830508ae134c3e58c371766091c10281fb003a00be0e781090d5a0124205840508e2080c05080c2803b192c3d789e503f61eb44ea8205186e2ecc123845709a61d743e5872f00060c141b78d8116b60132006c00d00fe001c0ff800d0192015c027807516be1eb44ea87af0efa04640b7800301ae007412b815d08f2182c4b58c3909f60ea468d81b10bde08ec2b4400d80e2111403881ff00ae168c0b8864b0f6e1ad43d689d50f6a26343d789e5003a14bc006802f048609e412381f70efa286c1c2820500b500be07784d309b2135c3fc892111ca189c102824f041e0db40c686f102ba062c344400d8b4605c432587af13ca000c006802f048500362d181710c961ebc4f2877d0a5e000c263800d00da02a403381f702f611ac3f54071800e07fc02b85a302e2192c3d789e5003a000c06b806f000e07fc2638c4304fe0d243d4884480df2fc4003406b800e121c5f8405f8a8a0984045402f84fe0ca4007c123001e003600381230019003e0078324803b106400e8057000e035c001847912d6106c1508d1b0782) (ReplayFast.packedGroup 5 0x3ac055805b001229441f5402b802e002c2a2854b06e204bc17982f10f861f1c114874514be07041a18185017a051424680ab008e016a010cb5b0c2e1f3c3e68a5f0e5e01842c4401b8006252c4b081ff12a600a4461801b001a23c4357860b166617bc01040298006002c00b801f0036004c00681ff12a6252c2a5896105ca23c41f7802912b2001459984250a1e1d3c3e787cd09b212840e089e505260a9c31380ac805301ec010402780160d0c01740219886020c23a8acb00ca104c5f58044803f000c010801b812a004e0018017001600340ff89531296152c4b080130036230c2cc854504c2007c4938149004e115c26988f102f20fbc357860b1666185c1d980290a360bcc11481fb06861f0c049826c8053000c0058961031a0ac43e640278006004c010c00d03fe254c4a5854b12c20fbc007401f8006230c0ff894b12c2254c027806f187213ec4788049010201e4357875b10862cca00dc003002600340ff89531296152c4b081f500aa23c41f7800f0036146c28c80030016249c4a5854b122e0ecc2cb81d905e20bcc37b801f1a1a30da00fc0170016178403981fb06861f0c159877f054a01344dd401b8016000c49384d308ae23c40fa854b031a13e43e787cd0bc2177c3bf81c113ca07ac15281fb004e00a448b85970ad1003e001800b12a613a40078959000a2ccc21280590f99004e001800d00260a34027806f00e200e420d806b05421d8403c4013800600340ff894b12c2004c14680031186254c00f88f116661aba009c00300720a32006c00300160034461801311520bd44a5896103fe254c13080210a5e24141b3832f11e2086c0eb87250e4e279438b873b0f9e1f243c5801b094609a2009c003001a0084297890503fe252c4b080ef0016000c4a988c304c20d9c19788f102f2086c35787250e4e185c38b873b09821e2a006c0030016003403488f1120a254c4a581f5005622a401880210a5e25841b3832f03fe13a401689170b2e076400984c7048a09b430b81810bc5004e001800b09d223c4482802312c20d9c19781ff12a612fc08682870f16174c38b87cd002500c600580170006249c4b0890506ce0cbc0ff854b0566134c22b8bb305560aa4122853b0f861f1c30b86190a361d7c35a803105e20bcc35e86f700e60ebc0a78471009a03e411e400d8006002c0158927004214bc4828023065e07fc4a9894b0a962584478808f056613a448b859703b200b400684c7048a1f2430b87bd0bc61cb40b3878a801b000c00584e911e2241407b805d097e025c1fd810d090600fc14380e9001a174c30e8032805b000c00588f1120a0cbc0d4853b0f9a))) (q (q (ReplayFast.packedGroup 3 0x72008c13d0ced003e0058003001225844a981ff001a00444ac80051666154c009892707de143c00780188027000c4b08009001a0044599895903fe254c00388c3013a029c478400d80062414011800b000625844828367065e07fc00489530bd2022c46188f102f2023c10d81e304561c94305871700690026001800b002e003418281ff12a6252c2a58961002622a400f8029118616642a2826105ea006c493845709a60524010800906da078c0138229041e0bcc19180e305a1002600b800b0a96166422b84d30042052417a82610a8a00ac0138229041e08e417986e30e960c8c28d87cf0f9a07044f2872f03c2) (ReplayFast.packedGroup 2 0x182c30e822b02ba056c32282a70f9e297c0d74011812e33ec1728525090603a4058803e800f000c14680018016000c0048961001e00040028b330eb225040068007007a012401280748003000c4a9800d0012001c46185e9122e167c0ff800f12c2000447881ef060601fc00a89410022144c0c7860b0c8a)) (q (ReplayFast.packedGroup 1 0x249c2698961000e001459983ef0a1d001e0018017000e07fc000800d001225844a985e9011621b446181f111e20fbc0bc807f03c6245c2cf80110b92) (ReplayFast.packedGroup 0 0x6002c0ff800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446607 : (runProg 6 (evenMask 217) (s2446607,get4 s2446607 0) p2446607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h96 h100 h107 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446607 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3923,(R u1 Z6 1),(R u1 Z6 1)⟩,Z976,Z1905,(R u120 Z2793 120)⟩,⟨⟨(R u71 Z310 71),(R Z4003 u115 115),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1153 71),(R u123 (R u107 Z2216 107) 123),(R Z3236 u59 59)⟩,⟨⟨Z574,(R Z4084 u115 115),Z574,Z574⟩,(R (R (R Z1424 u91 91) u96 96) u124 124),Z2369,Z3512⟩,⟨(R u32 Z745 32),(R (R (R Z1582 u91 91) u96 96) u127 127),Z2598,Z3780⟩⟩,⟨⟨⟨Z35,Z3942,Z35,Z35⟩,Z1035,Z1952,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u1 Z373 1),Z4024,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1226 57),Z2281,Z3318⟩,⟨⟨Z616,Z4116,Z616,Z616⟩,(R (R Z1477 u89 89) u125 125),Z2410,Z3570⟩,⟨(R u1 Z806 1),(R u65 Z1670 65),Z2661,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3963,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1073 6),(R u71 Z2000 71),(R u120 Z2911 120)⟩,⟨⟨Z440,Z4043,Z440,Z440⟩,(R (R Z1318 u89 89) u122 122),(R Z2326 u125 125),Z3376⟩,⟨⟨(R u6 Z651 6),(R Z4144 u124 124),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1496 32),(R Z2483 u108 108),Z3623⟩,⟨Z868,(R Z1742 u100 100),Z2726,Z3875⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3982,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1113 7),(R Z2086 u43 43),Z3158⟩,⟨⟨Z477,(R Z4063 u91 91),Z477,Z477⟩,(R u32 Z1381 32),Z2346,Z3427⟩,⟨⟨(R u7 Z694 7),(R (R Z4166 u124 124) u127 127),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1534,Z2548,Z3735⟩,⟨Z905,Z1863,Z2771,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3927 u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,Z991,(R u6 Z1923 6),Z2804⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4009 u124 124),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1163,(R u44 Z2236 44),Z3267⟩,⟨⟨(R Z578 u108 108),(R Z4089 u127 127),(R Z578 u108 108),(R Z578 u108 108)⟩,Z1436,Z2377,Z3522⟩,⟨(R u32 Z758 32),(R (R Z1586 u91 91) u127 127),(R Z2615 u59 59),Z3787⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3946,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1043,(R u7 Z1971 7),(R u120 Z2892 120)⟩,⟨⟨(R u1 Z383 1),(R Z4029 u124 124),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1234 57),Z2294,Z3323⟩,⟨⟨Z625,Z4121,Z625,Z625⟩,Z1481,(R u107 Z2419 107),Z3577⟩,⟨(R u65 Z821 65),Z1693,(R u120 Z2686 120),Z3841⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3967 u115 115),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1079,Z2016,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z450,(R Z4048 u91 91),Z450,Z450⟩,Z1336,Z2330,Z3384⟩,⟨⟨(R u70 Z667 70),Z4148,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1512,(R Z2487 u108 108),Z3656⟩,⟨Z878,Z1746,(R (R Z2747 u113 113) u125 125),Z3880⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3986 u91 91),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1122 7),Z2124,Z3198⟩,⟨⟨(R u107 Z507 107),(R Z4069 u91 91),(R u107 Z507 107),(R u107 Z507 107)⟩,Z1385,Z2356,Z3446⟩,⟨(R u7 Z704 7),(R u32 Z1539 32),(R Z2565 u58 58),Z3749⟩,⟨Z919,(R Z1874 u5 5),(R u120 Z2780 120),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3933 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1004,(R u70 Z1935 70),Z2819⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4013 u127 127),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1186 u56 56),(R u44 Z2240 44),(R u32 Z3274 32)⟩,⟨⟨Z590,(R Z4106 u100 100),Z590,Z590⟩,Z1452,Z2382,Z3547⟩,⟨(R Z789 u96 96),(R u32 Z1610 32),(R Z2620 u59 59),Z3803⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3950 u91 91),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1053 u69 69),(R u7 Z1978 7),(R u120 Z2902 120)⟩,⟨⟨(R u65 Z405 65),(R Z4033 u91 91),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1274,Z2301,Z3333⟩,⟨⟨Z633,(R Z4134 u115 115),Z633,Z633⟩,Z1486,(R u44 Z2436 44),Z3593⟩,⟨Z845,Z1705,Z2704,Z3860⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3973 u124 124),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1093 70),(R u120 Z2045 120),(R u57 Z3111 57)⟩,⟨⟨Z457,Z4054,Z457,Z457⟩,(R Z1347 u59 59),Z2334,Z3390⟩,⟨⟨(R u70 Z674 70),(R Z4153 u115 115),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1517,(R u57 Z2497 57),Z3668⟩,⟨Z886,Z1758,(R (R Z2752 u113 113) u125 125),Z3884⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3992 u100 100),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1129 7),(R Z2142 u58 58),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z528,(R (R Z4074 u91 91) u124 124),Z528,Z528⟩,Z1390,Z2360,Z3472⟩,⟨(R u71 Z721 71),(R u32 Z1544 32),Z2580,Z3757⟩,⟨(R (R Z949 u91 91) u115 115),Z1883,Z2784,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3937 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1025 u5 5),(R u70 Z1944 70),Z2824⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4018,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1210 u96 96),Z2276,(R u32 Z3283 32)⟩,⟨⟨(R Z602 u5 5),(R Z4111 u100 100),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1457,Z2396,Z3563⟩,⟨(R u1 Z798 1),Z1640,Z2651,Z3817⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3956 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1065 6),(R u71 Z1993 71),(R u120 Z2907 120)⟩,⟨⟨Z431,Z4039,Z431,Z431⟩,(R Z1294 u58 58),Z2311,Z3352⟩,⟨⟨(R u6 Z644 6),(R Z4139 u127 127),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1491,Z2463,Z3615⟩,⟨Z858,Z1725,Z2713,Z3866⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3977 u127 127),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1102 70),(R u57 Z2072 57),(R u57 Z3118 57)⟩,⟨⟨Z466,Z4058,Z466,Z466⟩,Z1377,Z2339,Z3417⟩,⟨⟨Z682,(R Z4159 u124 124),Z682,Z682⟩,(R Z1529 u96 96),(R u57 Z2505 57),Z3701⟩,⟨Z898,(R u44 Z1804 44),Z2760,Z3897⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3999,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3231⟩,⟨⟨(R u44 Z543 44),Z4079,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u32 Z1394 32),Z2365,Z3495⟩,⟨(R u71 Z729 71),Z1549,(R (R Z2589 u113 113) u122 122),Z3771⟩,⟨Z958,Z1892,Z2788,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3924,(R u1 Z11 1),(R u1 Z11 1)⟩,Z977,(R u6 Z1912 6),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z311 71),(R Z4004 u115 115),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),(R (R u107 (R Z2218 u105 105) 107) u108 108),(R Z3237 u59 59)⟩,⟨⟨(R Z575 u108 108),Z4085,(R Z575 u108 108),(R Z575 u108 108)⟩,(R (R (R Z1426 u91 91) u96 96) u124 124),Z2371,Z3515⟩,⟨(R u32 Z749 32),(R (R (R Z1583 u91 91) u96 96) u127 127),Z2601,Z3783⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3943,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1037,Z1958,(R u120 Z2886 120)⟩,⟨⟨(R u1 Z376 1),Z4025,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1229 57),Z2283,Z3319⟩,⟨⟨Z618,(R Z4117 u115 115),Z618,Z618⟩,(R Z1478 u125 125),Z2412,Z3572⟩,⟨(R u1 Z808 1),(R u65 Z1673 65),Z2662,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3964,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1074 6),(R u71 Z2004 71),(R u57 Z2925 57)⟩,⟨⟨Z442,(R Z4045 u124 124),Z442,Z442⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2327 u105 105) u125 125),Z3378⟩,⟨⟨(R u6 Z653 6),Z4145,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1497 32),(R Z2484 u108 108),Z3625⟩,⟨Z872,(R Z1743 u100 100),Z2729,Z3876⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3983,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1116 7),Z2117,(R Z3179 u58 58)⟩,⟨⟨Z480,(R (R Z4065 u91 91) u100 100),Z480,Z480⟩,(R u32 Z1382 32),Z2348,Z3441⟩,⟨⟨(R u7 Z695 7),(R Z4167 u127 127),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1535 32),Z2554,Z3737⟩,⟨Z907,Z1864,(R Z2776 u56 56),Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3928 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z995,(R u6 Z1924 6),Z2806⟩,⟨⟨Z315,(R Z4010 u124 124),Z315,Z315⟩,Z1164,(R u44 Z2237 44),(R u32 Z3268 32)⟩,⟨⟨(R Z579 u108 108),(R Z4102 u100 100),(R Z579 u108 108),(R Z579 u108 108)⟩,Z1445,Z2379,Z3524⟩,⟨Z761,(R u32 Z1589 32),(R Z2616 u59 59),Z3789⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3947,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1045,(R u7 Z1973 7),(R u120 Z2896 120)⟩,⟨⟨(R u1 Z385 1),Z4030,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1235 57),Z2297,Z3325⟩,⟨⟨(R Z627 u69 69),(R Z4122 u127 127),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1482 32),(R u107 Z2421 107),Z3579⟩,⟨(R u65 Z824 65),Z1696,(R (R (R Z2697 u100 100) u115 115) u124 124),Z3854⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3968 u115 115),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1086 70),Z2022,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z451,Z4049,Z451,Z451⟩,(R Z1344 u59 59),Z2331,Z3385⟩,⟨⟨(R u70 Z668 70),(R Z4150 u124 124),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1513,(R u57 Z2490 57),Z3661⟩,⟨Z880,Z1747,(R (R Z2748 u113 113) u125 125),Z3881⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3987,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1124 7),(R u44 Z2128 44),Z3200⟩,⟨⟨(R u107 Z513 107),(R Z4070 u91 91),(R u107 Z513 107),(R u107 Z513 107)⟩,(R u32 Z1386 32),Z2357,Z3458⟩,⟨(R u7 Z706 7),(R u32 Z1540 32),(R Z2566 u58 58),Z3752⟩,⟨Z921,(R Z1875 u5 5),(R u120 Z2781 120),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3934 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1013,(R u70 Z1938 70),Z2820⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4014 u127 127),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u120 Z1193 120),(R u44 Z2241 44),Z3276⟩,⟨⟨Z596,(R (R Z4107 u100 100) u115 115),Z596,Z596⟩,Z1453,Z2385,Z3548⟩,⟨(R Z790 u96 96),(R u32 Z1611 32),Z2647,Z3805⟩⟩,⟨⟨⟨Z88,Z3951,Z88,Z88⟩,Z1057,Z1979,(R u120 Z2903 120)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4034,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1291 u58 58),Z2302,Z3335⟩,⟨⟨(R u6 Z635 6),Z4135,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1487,(R u44 Z2442 44),Z3596⟩,⟨Z847,Z1707,Z2706,Z3861⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3974 u124 124),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1095 70),(R u120 Z2051 120),(R u57 Z3112 57)⟩,⟨⟨Z459,Z4055,Z459,Z459⟩,(R Z1348 u59 59),Z2335,Z3412⟩,⟨⟨(R u70 Z676 70),(R (R Z4155 u115 115) u124 124),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1525,(R u57 Z2499 57),Z3675⟩,⟨Z889,(R Z1768 u43 43),Z2753,Z3885⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3993,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1130 7),Z2161,(R Z3208 u125 125)⟩,⟨⟨(R u44 Z534 44),(R Z4075 u91 91),(R u44 Z534 44),(R u44 Z534 44)⟩,Z1391,Z2361,Z3483⟩,⟨(R u71 Z723 71),Z1545,Z2583,Z3758⟩,⟨(R (R Z950 u91 91) u115 115),Z1884,Z2785,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3938 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1027 u5 5),(R u70 Z1949 70),(R Z2829 u56 56)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4020 u100 100),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1220 57),Z2277,(R u120 Z3304 120)⟩,⟨⟨Z610,(R (R Z4112 u100 100) u127 127),Z610,Z610⟩,Z1462,Z2398,Z3564⟩,⟨(R u1 Z800 1),(R u1 Z1647 1),Z2655,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3957,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1067 6),(R u71 Z1994 71),(R u120 Z2908 120)⟩,⟨⟨Z433,Z4040,Z433,Z433⟩,(R Z1295 u58 58),Z2317,Z3372⟩,⟨⟨(R u6 Z647 6),Z4140,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1492 32),Z2464,Z3616⟩,⟨Z860,Z1727,Z2721,Z3868⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3978 u127 127),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1103 70),(R u57 Z2074 57),(R u57 Z3122 57)⟩,⟨⟨Z469,(R Z4060 u124 124),Z469,Z469⟩,Z1378,Z2341,Z3418⟩,⟨⟨Z686,Z4160,Z686,Z686⟩,(R Z1530 u96 96),(R u57 Z2506 57),Z3703⟩,⟨Z900,Z1822,Z2761,Z3900⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4000,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1146 71),(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z3232 u59 59)⟩,⟨⟨Z554,Z4081,Z554,Z554⟩,Z1395,Z2366,Z3498⟩,⟨(R u71 Z730 71),Z1550,(R (R Z2591 u113 113) u122 122),Z3775⟩,⟨Z964,Z1895,(R u120 Z2790 120),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3925,(R u1 Z15 1),(R u1 Z15 1)⟩,Z985,(R u6 Z1915 6),Z2796⟩,⟨⟨(R u71 Z312 71),Z4005,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),(R u44 Z2234 44),Z3264⟩,⟨⟨(R Z576 u108 108),(R Z4087 u124 124),(R Z576 u108 108),(R Z576 u108 108)⟩,Z1428,Z2372,Z3517⟩,⟨(R u32 Z751 32),(R (R Z1584 u96 96) u127 127),Z2607,Z3784⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3944,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1039,(R u7 Z1967 7),(R u120 Z2890 120)⟩,⟨⟨(R u1 Z377 1),(R Z4026 u115 115),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1231 57),Z2285,Z3320⟩,⟨⟨Z619,Z4118,Z619,Z619⟩,(R (R Z1479 u89 89) u125 125),(R u107 Z2413 107),Z3574⟩,⟨(R u1 Z811 1),(R u65 Z1679 65),Z2663,Z3837⟩⟩,⟨⟨⟨Z161,Z3965,Z161,Z161⟩,(R u6 Z1076 6),Z2005,(R u57 Z2927 57)⟩,⟨⟨Z443,Z4046,Z443,Z443⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2328 u105 105) u125 125),Z3380⟩,⟨⟨Z656,(R Z4146 u127 127),Z656,Z656⟩,Z1499,Z2485,Z3645⟩,⟨Z873,Z1744,Z2736,Z3877⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3984,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1118 7),(R u44 Z2118 44),(R Z3180 u58 58)⟩,⟨⟨(R Z496 u43 43),(R Z4066 u91 91),(R Z496 u43 43),(R Z496 u43 43)⟩,Z1383,Z2351,Z3443⟩,⟨(R u7 Z700 7),(R u32 Z1537 32),(R Z2562 u58 58),Z3742⟩,⟨Z913,Z1866,(R Z2777 u56 56),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3929,(R u65 Z21 65),(R u65 Z21 65)⟩,Z997,(R u6 Z1925 6),Z2817⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4011,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1168 32),(R u44 Z2238 44),Z3270⟩,⟨⟨Z580,(R Z4104 u100 100),Z580,Z580⟩,Z1450,Z2380,Z3534⟩,⟨Z769,(R u32 Z1601 32),(R Z2618 u59 59),Z3792⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3948,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1048,(R u7 Z1976 7),(R u120 Z2897 120)⟩,⟨⟨(R u1 Z386 1),(R Z4031 u127 127),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1237,Z2299,Z3328⟩,⟨⟨(R Z628 u69 69),Z4132,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1484 32),(R Z2432 u127 127),Z3589⟩,⟨(R u65 Z830 65),Z1699,Z2700,Z3858⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3969,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1089 70),(R Z2035 u56 56),(R u57 Z3106 57)⟩,⟨⟨Z453,(R Z4051 u100 100),Z453,Z453⟩,(R Z1345 u59 59),Z2332,Z3386⟩,⟨⟨(R u70 Z670 70),Z4151,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1514,(R u57 Z2493 57),Z3663⟩,⟨Z882,Z1749,(R Z2750 u125 125),Z3882⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3988,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1126 7),(R u44 Z2130 44),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z521 u91 91),(R (R Z4071 u91 91) u115 115),(R Z521 u91 91),(R Z521 u91 91)⟩,(R u32 Z1387 32),Z2358,Z3470⟩,⟨(R u71 Z714 71),(R u32 Z1541 32),(R Z2567 u58 58),Z3754⟩,⟨Z925,(R Z1876 u5 5),(R u120 Z2782 120),(R Z3909 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1019,(R u70 Z1940 70),Z2821⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4015,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u120 Z1196 120),(R u44 Z2242 44),(R u32 Z3277 32)⟩,⟨⟨Z599,(R Z4108 u100 100),Z599,Z599⟩,Z1454,Z2390,Z3550⟩,⟨Z792,(R u32 Z1612 32),Z2649,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3952,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1060 6),(R u71 Z1988 71),(R u120 Z2904 120)⟩,⟨⟨Z421,(R Z4036 u100 100),Z421,Z421⟩,(R Z1292 u58 58),Z2304,Z3339⟩,⟨⟨(R u6 Z638 6),(R Z4137 u124 124),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1488,(R u44 Z2448 44),Z3613⟩,⟨Z854,Z1710,Z2707,Z3862⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3975,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1097 70),(R Z2059 u100 100),(R u57 Z3116 57)⟩,⟨⟨Z460,Z4056,Z460,Z460⟩,Z1375,Z2336,Z3413⟩,⟨⟨(R u70 Z677 70),(R Z4156 u115 115),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1526,(R u57 Z2502 57),Z3686⟩,⟨Z892,(R u107 Z1783 107),Z2758,Z3886⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3994,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1139 71),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z538,(R (R Z4076 u91 91) u127 127),Z538,Z538⟩,(R u32 Z1392 32),Z2362,Z3488⟩,⟨(R u71 Z726 71),Z1546,Z2586,Z3759⟩,⟨Z951,Z1886,Z2786,(R Z3915 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3940,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,(R u70 Z1950 70),(R u120 Z2835 120)⟩,⟨⟨Z368,Z4021,Z368,Z368⟩,(R u57 Z1223 57),Z2278,(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨⟨Z612,Z4114,Z612,Z612⟩,Z1468,(R Z2404 u43 43),Z3566⟩,⟨(R u1 Z802 1),(R u1 Z1659 1),Z2656,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3958,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1069 6),(R u71 Z1997 71),(R u120 Z2909 120)⟩,⟨⟨Z434,Z4041,Z434,Z434⟩,Z1312,(R (R Z2323 u105 105) u125 125),Z3373⟩,⟨⟨(R u6 Z648 6),(R Z4141 u115 115),(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1493 32),Z2465,Z3619⟩,⟨Z863,Z1736,Z2722,Z3873⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3980,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1105,(R u57 Z2081 57),(R u57 Z3123 57)⟩,⟨⟨Z472,Z4061,Z472,Z472⟩,Z1379,Z2343,Z3424⟩,⟨⟨(R u7 Z688 7),(R Z4161 u127 127),(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1531 u96 96),Z2511,Z3708⟩,⟨Z902,Z1852,Z2762,Z3901⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4001,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1150 71),(R (R Z2168 u105 105) u122 122),(R Z3233 u59 59)⟩,⟨⟨Z556,Z4082,Z556,Z556⟩,Z1415,Z2367,Z3501⟩,⟨(R u71 Z732 71),Z1552,(R (R Z2592 u113 113) u122 122),Z3776⟩,⟨Z973,(R Z1900 u69 69),(R u120 Z2791 120),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3926,(R u1 Z16 1),(R u1 Z16 1)⟩,Z990,(R u6 Z1921 6),Z2797⟩,⟨⟨(R u71 Z313 71),Z4006,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,(R u44 Z2235 44),Z3265⟩,⟨⟨(R Z577 u108 108),Z4088,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1430,Z2374,Z3519⟩,⟨(R u32 Z755 32),(R (R (R Z1585 u91 91) u96 96) u127 127),Z2613,Z3786⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3945,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1041,(R u7 Z1968 7),(R u120 Z2891 120)⟩,⟨⟨(R u1 Z379 1),Z4027,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1232 57),Z2289,Z3321⟩,⟨⟨Z622,(R Z4120 u124 124),Z622,Z622⟩,(R (R Z1480 u89 89) u125 125),(R u107 Z2415 107),Z3575⟩,⟨Z814,(R (R Z1687 u105 105) u113 113),Z2667,Z3839⟩⟩,⟨⟨⟨Z162,Z3966,Z162,Z162⟩,(R u6 Z1077 6),Z2011,(R u57 Z2928 57)⟩,⟨⟨Z448,(R Z4047 u127 127),Z448,Z448⟩,(R Z1321 u122 122),Z2329,Z3382⟩,⟨⟨(R u70 Z664 70),(R Z4147 u115 115),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1500,(R Z2486 u108 108),Z3654⟩,⟨Z875,(R Z1745 u100 100),Z2742,Z3879⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3985 u91 91),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1120 7),(R u44 Z2121 44),(R Z3181 u58 58)⟩,⟨⟨(R u107 Z504 107),(R Z4068 u91 91),(R u107 Z504 107),(R u107 Z504 107)⟩,Z1384,Z2355,Z3445⟩,⟨(R u7 Z701 7),(R u32 Z1538 32),(R Z2563 u58 58),Z3746⟩,⟨Z916,Z1869,(R Z2779 u56 56),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3930,(R u65 Z22 65),(R u65 Z22 65)⟩,Z998,Z1926,Z2818⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4012,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1174 32),(R u44 Z2239 44),(R u32 Z3271 32)⟩,⟨⟨Z583,(R Z4105 u100 100),Z583,Z583⟩,Z1451,Z2381,Z3545⟩,⟨(R Z786 u96 96),(R u32 Z1609 32),(R Z2619 u59 59),Z3801⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3949 u91 91),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1051 u69 69),(R u7 Z1977 7),(R u120 Z2899 120)⟩,⟨⟨(R u65 Z399 65),Z4032,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,Z2300,Z3331⟩,⟨⟨(R Z631 u69 69),Z4133,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1485 32),Z2435,Z3591⟩,⟨(R (R Z840 u89 89) u113 113),Z1701,Z2703,Z3859⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3970,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1091 70),(R u120 Z2040 120),(R u57 Z3110 57)⟩,⟨⟨Z454,Z4052,Z454,Z454⟩,(R Z1346 u59 59),Z2333,Z3388⟩,⟨⟨(R u70 Z673 70),(R Z4152 u127 127),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1516,(R u57 Z2496 57),Z3665⟩,⟨Z884,Z1752,(R (R Z2751 u113 113) u125 125),Z3883⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3991 u100 100),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1127 7),Z2135,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z527,(R Z4072 u91 91),Z527,Z527⟩,(R u32 Z1388 32),Z2359,Z3471⟩,⟨(R u71 Z720 71),(R u32 Z1543 32),Z2579,Z3756⟩,⟨(R (R Z948 u91 91) u115 115),Z1880,(R u120 Z2783 120),(R Z3910 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3936,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1022,(R u70 Z1941 70),Z2823⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4017 u91 91),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u120 Z1202 120),(R u44 Z2243 44),(R u32 Z3280 32)⟩,⟨⟨(R Z601 u5 5),(R (R Z4110 u100 100) u124 124),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1456,Z2392,Z3557⟩,⟨(R u1 Z795 1),(R u32 Z1613 32),Z2650,Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3955 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1063 6),(R u71 Z1991 71),(R u120 Z2906 120)⟩,⟨⟨Z424,Z4037,Z424,Z424⟩,(R Z1293 u58 58),Z2306,Z3341⟩,⟨⟨(R u6 Z642 6),Z4138,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1490,Z2459,Z3614⟩,⟨Z856,Z1724,Z2710,Z3864⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3976,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1100 70),(R u57 Z2070 57),(R u57 Z3117 57)⟩,⟨⟨Z463,(R Z4057 u115 115),Z463,Z463⟩,(R u32 Z1376 32),Z2337,Z3415⟩,⟨⟨(R u70 Z679 70),(R (R Z4157 u115 115) u127 127),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1528 u96 96),(R u57 Z2503 57),Z3690⟩,⟨Z894,(R (R Z1795 u100 100) u115 115),Z2759,Z3896⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3998,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),(R (R Z2165 u105 105) u108 108),(R Z3210 u122 122)⟩,⟨⟨(R u44 Z540 44),(R Z4078 u100 100),(R u44 Z540 44),(R u44 Z540 44)⟩,(R u32 Z1393 32),Z2363,Z3491⟩,⟨(R u71 Z727 71),Z1547,(R (R Z2588 u113 113) u122 122),Z3763⟩,⟨Z952,Z1890,Z2787,(R Z3916 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3941,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1034,(R u70 Z1951 70),(R u120 Z2836 120)⟩,⟨⟨(R u1 Z370 1),Z4023,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1225 57),Z2280,Z3317⟩,⟨⟨Z613,Z4115,Z613,Z613⟩,(R (R Z1476 u89 89) u125 125),(R u107 Z2409 107),Z3568⟩,⟨(R u1 Z804 1),Z1661,Z2657,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3962,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1071 6),(R u71 Z1999 71),(R u120 Z2910 120)⟩,⟨⟨Z437,(R Z4042 u115 115),Z437,Z437⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2325 u105 105) u125 125),Z3375⟩,⟨⟨(R u6 Z650 6),Z4142,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1494 32),(R Z2482 u108 108),Z3620⟩,⟨Z866,(R Z1741 u100 100),Z2725,Z3874⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3981,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,(R u57 Z2083 57),(R u57 Z3124 57)⟩,⟨⟨Z474,(R Z4062 u127 127),Z474,Z474⟩,(R u32 Z1380 32),Z2345,Z3425⟩,⟨⟨(R u7 Z691 7),(R Z4165 u124 124),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1533 u96 96),Z2541,Z3710⟩,⟨Z903,Z1860,Z2770,Z3902⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4002,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1152 71),(R u123 (R u107 Z2215 107) 123),(R Z3234 u59 59)⟩,⟨⟨Z565,Z4083,Z565,Z565⟩,(R (R (R Z1423 u91 91) u96 96) u124 124),Z2368,Z3508⟩,⟨Z739,Z1553,(R Z2593 u122 122),Z3778⟩,⟨Z975,(R Z1901 u69 69),(R u120 Z2792 120),Z3922⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446607 ok2446607)
