import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2464939 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139104127590573) (lf 286725) (lf 286725)) (node (lf 1008894837821472912) (lf 14228168788) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 104466155389082) (lf 14967038151)) (node (node (lf 647185) (lf 17249018073) (lf 647185) (lf 647185)) (node (lf 3837174995301750325284) (lf 1753105) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 4228259873) (lf 68725718556749)) (node (node (lf 7822230220957683957892) (lf 1157564759124410608) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468971) (lf 138550679928886) (lf 7449468971) (lf 7449468971)) (lf 44535120453641) (lf 53332622934048)) (node (node (lf 120409073868947) (lf 3195187) (lf 120409073868947) (lf 120409073868947)) (lf 34638307581975) (lf 6375989319) (lf 7584161833))) (node (node (node (lf 873787397950718084) (lf 17114718415) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 93469629776035) (lf 17046741118) (lf 93469629776035) (lf 93469629776035)) (lf 68723570810925) (lf 136903762026697)) (node (node (lf 1187857) (lf 68727732019293) (lf 1187857) (lf 1187857)) (node (lf 128105521160329) (lf 92369177608216) (lf 128105521160329) (lf 128105521160329)) (lf 3615931174303144902723) (lf 123709890928797)) (node (node (lf 7895918115861830975622) (lf 3211529) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695688749) (lf 125357748158536) (lf 62125695688749) (lf 62125695688749)) (lf 128107668971721) (lf 141302345375905)) (node (node (lf 6241624093) (lf 3342667) (lf 6241624093) (lf 6241624093)) (lf 3825655849) (lf 62128917192783) (lf 132506789388457))) (node (node (node (lf 1237127) (lf 141303419363561) (lf 1237127) (lf 1237127)) (node (lf 99517413499043) (lf 14227767303) (lf 99517413499043) (lf 99517413499043)) (lf 4228341815) (lf 51133398278171)) (node (node (lf 5570224147) (lf 139104060407996) (lf 5570224147) (lf 5570224147)) (node (lf 11745452195) (lf 102265856147496) (lf 11745452195) (lf 11745452195)) (lf 97926681079912863791333380) (lf 69825498701855)) (node (node (lf 119307817394327) (lf 3227925) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959857203) (lf 16107880560) (lf 3959857203) (lf 3959857203)) (lf 13893198019) (lf 59930430971973)) (node (node (lf 6375612447) (lf 3309933) (lf 6375612447) (lf 6375612447)) (lf 101717107974313) (lf 8855378520966094717072) (lf 16040681643))) (node (node (node (lf 368645) (lf 1007715) (lf 368645) (lf 368645)) (node (lf 3154436131) (lf 17046683655) (lf 3154436131) (lf 3154436131)) (lf 96114251522628260181950494) (lf 122060489179290)) (node (node (lf 46732801187861) (lf 141304358887615) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 119858847760436) (lf 11611234469) (lf 11611234469)) (lf 1630279) (lf 140202699612375)) (node (node (lf 7969822190145161560200) (lf 3309861) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 270246767524986916) (lf 136354743648356) (lf 270246767524986916) (lf 270246767524986916)) (lf 15906480331) (lf 1062977070777794724)) (node (node (lf 14966841503) (lf 1187845) (lf 14966841503) (lf 14966841503)) (lf 33539064487963) (lf 46734747664404) (lf 13429788191944442740780)))) (node (node (node (node (lf 548883) (lf 7584211023) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 14630821978) (lf 2885984291) (lf 2885984291)) (lf 4094124061) (lf 123709622509781)) (node (node (lf 647215) (lf 16711884985) (lf 647215) (lf 647215)) (node (lf 92919941079177) (lf 15033171985) (lf 92919941079177) (lf 92919941079177)) (lf 34088887451680) (lf 105181121517887267174711324)) (node (node (lf 30238650327059) (lf 1157563659344281824) (lf 30238650327059) (lf 30238650327059)) (node (lf 11879702699) (lf 14362820666) (lf 11879702699) (lf 11879702699)) (lf 468414498119122952) (lf 141302345490653)) (node (node (lf 981886983818403986) (lf 3309887) (lf 981886983818403986) (lf 981886983818403986)) (lf 279253966913847318) (lf 14966989007) (lf 66528037642341))) (node (node (node (lf 303109) (lf 62129856946257) (lf 303109) (lf 303109)) (node (lf 29140078338083) (lf 10200743943) (lf 29140078338083) (lf 29140078338083)) (lf 103916399665309) (lf 123709622395033)) (node (node (lf 663569) (lf 68727664902236) (lf 663569) (lf 663569)) (node (lf 8560118005452542083208) (lf 109961363914776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 111063963566275) (lf 139103053717661)) (node (node (lf 1253401) (lf 3244301) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 139651399532616) (lf 62125695672361) (lf 62125695672361)) (lf 8560262138234951729288) (lf 9445746397716005126304)) (node (node (lf 14832345243) (lf 3195219) (lf 14832345243) (lf 14832345243)) (lf 66524279136297) (lf 62128917192777) (lf 136905372803273))) (node (node (node (lf 40134926082057) (lf 141303419347177) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692598437) (lf 14630469639) (lf 125905692598437) (lf 125905692598437)) (lf 4228309039) (lf 4501428942933745877018)) (node (node (lf 10134659219) (lf 69827243663423) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 119858042454056) (lf 1417261) (lf 1417261)) (lf 117111747289283) (lf 12913288357932668928030)) (node (node (lf 101715631349909) (lf 3227927) (lf 101715631349909) (lf 101715631349909)) (node (lf 3691405347) (lf 123159932829786) (lf 3691405347) (lf 3691405347)) (lf 1679437) (lf 486445941139456036)) (node (node (lf 4228112407) (lf 3342703) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 5704933443) (lf 15839346858))) (node (node (node (lf 630829) (lf 811059) (lf 630829) (lf 630829)) (node (lf 96218610196643) (lf 11274616849) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866543) (lf 68725987057755)) (node (node (lf 86321931657363) (lf 17114587327) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 136351522422836) (lf 12685025453) (lf 12685025453)) (lf 12027628456416746422278) (lf 9371954918371161194702)) (node (node (lf 50031738707987) (lf 3309863) (lf 50031738707987) (lf 50031738707987)) (node (lf 270246767524872212) (lf 138554572243056) (lf 270246767524872212) (lf 270246767524872212)) (lf 14832738501) (lf 7449665575)) (node (node (lf 53328528793625) (lf 10201636888) (lf 53328528793625) (lf 53328528793625)) (lf 4501284810151336230938) (lf 121510599237781) (lf 16175177901)))) (node (node (node (node (lf 1335429) (lf 8523735119) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 15301910628) (lf 3422871587) (lf 3422871587)) (lf 68723570860085) (lf 123709622509769)) (node (node (lf 1695889) (lf 8523849851) (lf 1695889) (lf 1695889)) (node (lf 128105521160359) (lf 16107044881) (lf 128105521160359) (lf 128105521160359)) (lf 1597507) (lf 123709890977949)) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 131953878499386) (lf 11745452199) (lf 11745452199)) (lf 110514274869385) (lf 141302345490593)) (node (node (lf 1946378261) (lf 3227973) (lf 1946378261) (lf 1946378261)) (lf 12416639127) (lf 16040714443) (lf 66527500738601))) (node (node (node (lf 1351813) (lf 508967238281003088) (lf 1351813) (lf 1351813)) (node (lf 55528894308389) (lf 12080021511) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 9150593986187843240088)) (node (node (lf 1712273) (lf 141304224653533) (lf 1712273) (lf 1712273)) (node (lf 1342097980676988962) (lf 123155503644696) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 46734412128323) (lf 9298167940976811278492)) (node (node (lf 252219172996694036) (lf 3162383) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 97318524526761) (lf 125358553464916) (lf 97318524526761) (lf 97318524526761)) (lf 1486230763086635074) (lf 6778806339)) (node (node (lf 12684861589) (lf 3162463) (lf 12684861589) (lf 12684861589)) (lf 8120639541) (lf 123709085573321) (lf 1117024664621449416))) (node (node (node (lf 110512261243017) (lf 141303419314385) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412490009117514285188) (lf 15301640199) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8523341855) (lf 122610379350219)) (node (node (lf 1220629) (lf 69827176546366) (lf 1220629) (lf 1220629)) (node (lf 7315234859) (lf 136350717116456) (lf 7315234859) (lf 7315234859)) (lf 125907840344261) (lf 140202833862875)) (node (node (lf 119309428007061) (lf 3244315) (lf 119309428007061) (lf 119309428007061)) (node (lf 92484965266054652776169490) (lf 138553095848026) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6241787981) (lf 130307766132933)) (node (node (lf 10805829783) (lf 3219847) (lf 10805829783) (lf 10805829783)) (lf 833265998702641304) (lf 12470404363979179180050) (lf 62129722662989))) (node (node (node (lf 1679505) (lf 2040023) (lf 1679505) (lf 1679505)) (node (lf 783718705347707014) (lf 12214255633) (lf 783718705347707014) (lf 783718705347707014)) (lf 860289795624386718) (lf 51133398294557)) (node (node (lf 117108525670547) (lf 141304359002353) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 109963377180726) (lf 15906349229) (lf 15906349229)) (lf 118211393151171) (lf 9371954918370892693662)) (node (node (lf 102815008792731) (lf 3260715) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 139654889193596) (lf 103915996881045) (lf 103915996881045)) (lf 1695823) (lf 60480119423014)) (node (node (lf 6509830173) (lf 12080685108) (lf 6509830173) (lf 6509830173)) (lf 105016045559979) (lf 990910679573102740) (lf 16980484301)))) (node (node (node (node (lf 1597575) (lf 16175194319) (lf 1597575) (lf 1597575)) (node (lf 3615787041520735256611) (lf 16644087928) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 4094074909) (lf 136903762043033)) (node (node (lf 1433759) (lf 8523833403) (lf 1433759) (lf 1433759)) (node (lf 128105521160357) (lf 16912449553) (lf 128105521160357) (lf 128105521160357)) (lf 6644342851) (lf 139103053766861)) (node (node (lf 118209782161559) (lf 3293443) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452263) (lf 116561655005256) (lf 16040452263) (lf 16040452263)) (lf 114912455598217) (lf 123709890896033)) (node (node (lf 4093911069) (lf 3227975) (lf 4093911069) (lf 4093911069)) (lf 3825655861) (lf 8781650092566125297862) (lf 62129453998121))) (node (node (node (lf 188423) (lf 132507192107241) (lf 188423) (lf 188423)) (node (lf 88255274414894044227608580) (lf 12482723847) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1135011022429913244) (lf 1794139)) (node (node (lf 3422724115) (lf 140754468831452) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 138548666662936) (lf 102815948431523) (lf 102815948431523)) (lf 55530505183301) (lf 53332690034767)) (node (node (lf 88520954929301) (lf 3293455) (lf 88520954929301) (lf 88520954929301)) (node (lf 797232803100295312) (lf 139652204838996) (lf 797232803100295312) (lf 797232803100295312)) (lf 120410282221763) (lf 1876069)) (node (node (lf 1302559) (lf 3342687) (lf 1302559) (lf 1302559)) (lf 3825541145) (lf 132505178579145) (lf 1117024664621220008))) (node (node (node (lf 237585) (lf 8892402629997261095088) (lf 237585) (lf 237585)) (node (lf 30239321546787) (lf 16643981319) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705583) (lf 122060556427466)) (node (node (lf 46732801122323) (lf 17249067247) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 102266661453876) (lf 4094009381) (lf 4094009381)) (lf 8412634141899923931268) (lf 123710025162911)) (node (node (lf 7969714099905612644488) (lf 3277089) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834773) (lf 136354475212896) (lf 33538661834773) (lf 33538661834773)) (lf 7315628109) (lf 129757943210180)) (node (node (lf 12819095707) (lf 57349) (lf 12819095707) (lf 12819095707)) (lf 1116994424494424216) (lf 46734814781461) (lf 68726792429645))) (node (node (node (lf 1679533) (lf 1761463) (lf 1679533) (lf 1679533)) (node (lf 1384489) (lf 13422362641) (lf 1384489) (lf 1384489)) (lf 1144019320927797406) (lf 68725987057749)) (node (node (lf 117110136316053) (lf 141304224751857) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (lf 963883583311200390) (lf 53332690051105)) (node (node (lf 120409073885339) (lf 3244337) (lf 120409073885339) (lf 120409073885339)) (lf 103366241058964) (lf 7449747535) (lf 7047258185)) (node (node (lf 123705863954585) (lf 12483338298) (lf 123705863954585) (lf 123705863954585)) (lf 104466222637226) (lf 990910679573102740) (lf 132507057823917))))) (node (node (node (node (node (lf 548869) (lf 9298240007367613317292) (lf 548869) (lf 548869)) (node (lf 1008894837687255184) (lf 1753093) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1548349) (lf 14967038103)) (node (node (lf 385031) (lf 17249018041) (lf 385031) (lf 385031)) (node (lf 3837174991453258285064) (lf 1753233) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4094107697) (lf 68725718556701)) (node (node (lf 1237015) (lf 1157564759124410592) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 139650191573046) (lf 4228243495) (lf 4228243495)) (lf 44535120437257) (lf 436900847076114464)) (node (node (lf 837756402579759250) (lf 3178813) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253966913945638) (lf 7449731143) (lf 8121032777))) (node (node (node (lf 1089541) (lf 17114718383) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 1187847) (lf 1351717) (lf 1351717)) (lf 68723570810909) (lf 119311307448473)) (node (node (lf 139273) (lf 68727732019261) (lf 139273) (lf 139273)) (node (lf 6789194545579406164104) (lf 98966247473176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 139103322218701)) (node (node (lf 7896026202252887867526) (lf 3227913) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3288719401) (lf 131954818023496) (lf 3288719401) (lf 3288719401)) (lf 8560262142083443769540) (lf 9445746397716005191888)) (node (node (lf 10805813403) (lf 3178833) (lf 10805813403) (lf 10805813403)) (lf 3825655833) (lf 53331750395977) (lf 136904835899593))) (node (node (node (lf 1368199) (lf 132507192074449) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 14228185172) (lf 125905692565667) (lf 125905692565667)) (lf 4228341807) (lf 52232909905947)) (node (node (lf 3422773267) (lf 1153060608667254972) (lf 3422773267) (lf 3422773267)) (node (lf 12550791339) (lf 109962437656616) (lf 12550791339) (lf 12550791339)) (lf 97926681115943859833552900) (lf 69825364451407)) (node (node (lf 119307280507017) (lf 3277077) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557187619) (lf 16644751480) (lf 3557187619) (lf 3557187619)) (lf 14698537163) (lf 59930430971941)) (node (node (lf 2080595991) (lf 3342701) (lf 2080595991) (lf 2080595991)) (lf 101717107974297) (lf 8855446076609906966672) (lf 15973843146))) (node (node (node (lf 630789) (lf 1007699) (lf 630789) (lf 630789)) (node (lf 3691307043) (lf 17046757502) (lf 3691307043) (lf 3691307043)) (lf 105015911309487) (lf 1810525)) (node (node (lf 83417800140907063963435012) (lf 141304358756543) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992683) (lf 123157382692916) (lf 12684992683) (lf 12684992683)) (lf 4899528771) (lf 122610245099679)) (node (node (lf 1269787) (lf 3162407) (lf 1269787) (lf 1269787)) (node (lf 270246767524986900) (lf 138553766936676) (lf 270246767524986900) (lf 270246767524986900)) (lf 14027432133) (lf 7449944103)) (node (node (lf 8191210140627843104918) (lf 1089553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576115739) (lf 414377900465750036) (lf 16175177957)))) (node (node (node (node (lf 548899) (lf 7584210991) (lf 548899) (lf 548899)) (node (lf 3422855203) (lf 15033171973) (lf 3422855203) (lf 3422855203)) (lf 8389107771) (lf 119311441764553)) (node (node (lf 9961593105864873607174) (lf 141303956185305) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402149) (lf 15033573472) (lf 128104447402149) (lf 128104447402149)) (lf 34088887386144) (lf 123709890978005)) (node (node (lf 10256524826167014998022) (lf 3162371) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702695) (lf 119859250413626) (lf 11879702695) (lf 11879702695)) (lf 468418346611163144) (lf 123710025179345)) (node (node (lf 981886983952621714) (lf 3350935) (lf 981886983952621714) (lf 981886983952621714)) (lf 279253416822489110) (lf 16040730831) (lf 62129454227529))) (node (node (node (lf 565253) (lf 62129856946225) (lf 565253) (lf 565253)) (node (lf 55528894275619) (lf 10201653272) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 136904298930329)) (node (node (lf 1187977) (lf 68727664902204) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123400) (lf 116558433779736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 9298167940976811344076)) (node (node (lf 18143619768341) (lf 3260685) (lf 18143619768341) (lf 18143619768341)) (node (lf 7583703085) (lf 14363033684) (lf 7583703085) (lf 7583703085)) (lf 8560262142083443769480) (lf 9445746397715736690848)) (node (node (lf 10805813397) (lf 3277139) (lf 10805813397) (lf 10805813397)) (lf 66524279136281) (lf 101553310987325458780586000) (lf 136905372803241))) (node (node (node (lf 79790579942186610048679940) (lf 132507057856721) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229469349) (lf 14630838362) (lf 125906229469349) (lf 125906229469349)) (lf 4228309023) (lf 4501428942933745811482)) (node (node (lf 10403094675) (lf 69827243532351) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 123156577386536) (lf 3288703019) (lf 3288703019)) (lf 125907840311491) (lf 12913288357382577569822)) (node (node (lf 119307817394325) (lf 3277079) (lf 119307817394325) (lf 119307817394325)) (node (lf 3691405331) (lf 125358956118106) (lf 3691405331) (lf 3691405331)) (lf 5167996997) (lf 468429893160960036)) (node (node (lf 6375596055) (lf 3252619) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 5704933395) (lf 15973564586))) (node (node (node (lf 9887797121271134814212) (lf 679987) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100616656707747) (lf 11275477032) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866527) (lf 53332555816989)) (node (node (lf 99516071190675) (lf 140203773386943) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 138550545711156) (lf 15906250925) (lf 15906250925)) (lf 113812943986883) (lf 8265145767599913156766)) (node (node (lf 10404224882845128286226) (lf 3162411) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447589) (lf 139654083887216) (lf 103916265447589) (lf 103916265447589)) (lf 15906480325) (lf 60480119652422)) (node (node (lf 6509830175) (lf 11274616837) (lf 6509830175) (lf 6509830175)) (lf 4501284810151336165402) (lf 119311307415701) (lf 16980484325)))) (node (node (node (node (lf 1597573) (lf 8523735087) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 16107044869) (lf 6644097059) (lf 6644097059)) (lf 68723570860077) (lf 136904298930391)) (node (node (lf 1302663) (lf 8389615707) (lf 1302663) (lf 1302663)) (node (lf 101716705222821) (lf 16107315312) (lf 101716705222821) (lf 101716705222821)) (lf 4765294659) (lf 121510733455565)) (node (node (lf 118207768879251) (lf 3227907) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 136351925076026) (lf 12819226795) (lf 12819226795)) (lf 128107132035271) (lf 123709890961617)) (node (node (lf 4093878299) (lf 3342661) (lf 4093878299) (lf 4093878299)) (lf 12819292327) (lf 14966972615) (lf 57731139051561))) (node (node (node (lf 1613957) (lf 508967238281003056) (lf 1613957) (lf 1613957)) (node (lf 55528894341157) (lf 12080701492) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 9150562459341049888920)) (node (node (lf 1204243) (lf 141304224653501) (lf 1204243) (lf 1204243)) (node (lf 1342104577880981547) (lf 125354526933016) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 55530505150531) (lf 9298154428528259072156)) (node (node (lf 252215324504653832) (lf 3211535) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 132503030849709) (lf 131955623329876) (lf 132503030849709) (lf 132503030849709)) (lf 1486237360290627659) (lf 6778806307)) (node (node (lf 14832345237) (lf 3211615) (lf 14832345237) (lf 14832345237)) (lf 31339638497305) (lf 132505178595529) (lf 1117024664621449384))) (node (node (node (lf 6198790635083801870468) (lf 141303419314353) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526037914533249156) (lf 15301927012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 34638576148527) (lf 122610379350171)) (node (node (lf 29138736029715) (lf 69827176415294) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 138549740404776) (lf 3288703013) (lf 3288703013)) (lf 125908377215173) (lf 123710025195679)) (node (node (lf 101715631349897) (lf 3277083) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 139652607492186) (lf 1482805) (lf 1482805)) (lf 7315529805) (lf 130307766132901)) (node (node (lf 12819112095) (lf 3277179) (lf 12819112095) (lf 12819112095)) (lf 1116994424628740264) (lf 1744981) (lf 62129722662957))) (node (node (node (lf 1286277) (lf 2039991) (lf 1286277) (lf 1286277)) (node (lf 819747502366670982) (lf 12215001142) (lf 819747502366670982) (lf 819747502366670982)) (lf 1144019321196298414) (lf 68725718605901)) (node (node (lf 117110136283283) (lf 141304359002337) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 116560447045686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 927851487757353094) (lf 9371950412022486253726)) (node (node (lf 120407194837147) (lf 3309867) (lf 120407194837147) (lf 120407194837147)) (lf 103366442524836) (lf 5436465227) (lf 1908841)) (node (node (lf 6509830169) (lf 12214255621) (lf 6509830169) (lf 6509830169)) (lf 105016045559963) (lf 120960776315028) (lf 16980484269)))) (node (node (node (node (lf 1335443) (lf 16175194287) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 16912449541) (lf 11208532131) (lf 11208532131)) (lf 8389107765) (lf 123709622493385)) (node (node (lf 1695903) (lf 8255135803) (lf 1695903) (lf 1695903)) (node (lf 128104447385737) (lf 16912621692) (lf 128104447385737) (lf 128104447385737)) (lf 5033746499) (lf 139103053766813)) (node (node (lf 100615985488019) (lf 3326211) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 14362935368) (lf 16040583343) (lf 16040583343)) (lf 128107668906181) (lf 141302345474209)) (node (node (lf 6241394717) (lf 3342663) (lf 6241394717) (lf 6241394717)) (lf 31339772813353) (lf 1712209) (lf 66527500509225))) (node (node (node (lf 319495) (lf 141303419363565) (lf 319495) (lf 319495)) (node (lf 95119098552483) (lf 12483354682) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022429847708) (lf 67626341212251)) (node (node (lf 5570207763) (lf 140754468831420) (lf 5570207763) (lf 5570207763)) (node (lf 11611234467) (lf 139648178307096) (lf 11611234467) (lf 11611234467)) (lf 55531042054213) (lf 69825498701915)) (node (node (lf 84122774184073) (lf 3326223) (lf 84122774184073) (lf 84122774184073)) (node (lf 1080961229026328720) (lf 14631485530) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 13758980291) (lf 59930162520133)) (node (node (lf 2214846491) (lf 3178861) (lf 2214846491) (lf 2214846491)) (lf 8120639529) (lf 132506252353741) (lf 16040960203))) (node (node (node (lf 368657) (lf 9445818464107209818288) (lf 368657) (lf 368657)) (node (lf 2751782947) (lf 16644104312) (lf 2751782947) (lf 2751782947)) (lf 69823216705567) (lf 122060556427418)) (node (node (lf 29139004497941) (lf 17249067231) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 109963242962996) (lf 7315234853) (lf 7315234853)) (lf 8412670170696942895236) (lf 140202833862863)) (node (node (lf 7969822190145161576596) (lf 3178789) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 29140480991253) (lf 138553498501216) (lf 29140480991253) (lf 29140480991253)) (lf 14027432139) (lf 129757943210148)) (node (node (lf 14966579355) (lf 1105925) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 51132995510293) (lf 68726792429613))) (node (node (node (lf 918828892453732484) (lf 139654621479094) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663461) (lf 13422960712) (lf 26940786663461) (lf 26940786663461)) (lf 9371806279240076607646) (lf 53332555767837)) (node (node (lf 117110136348821) (lf 141304224751841) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (lf 1646665) (lf 53332689952801)) (node (node (lf 102815008776339) (lf 3260721) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 5302214727) (lf 7047258153)) (node (node (lf 123705863938201) (lf 13422362629) (lf 123705863938201) (lf 123705863938201)) (lf 104466222637210) (lf 14967054551) (lf 139104396091597))))) (node (node (node (node (node (lf 286727) (lf 1957999) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 1753221) (lf 1335331) (lf 1335331)) (lf 4094124085) (lf 14430036119)) (node (node (lf 385055) (lf 16712016089) (lf 385055) (lf 385055)) (node (lf 3837174995301750325256) (lf 14630469649) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 4094042145) (lf 105180088500219139439820828)) (node (node (lf 30238247673875) (lf 1157564759124345056) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449468967) (lf 109963645616186) (lf 7449468967) (lf 7449468967)) (lf 468418346611163204) (lf 53332622835744)) (node (node (lf 981871590655615122) (lf 3195197) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913945622) (lf 7449862223) (lf 8121032745))) (node (node (node (lf 73733) (lf 1144046262788145326) (lf 73733) (lf 73733)) (node (lf 29139809902627) (lf 1105937) (lf 29139809902627) (lf 29139809902627)) (lf 95509714816837451367415836) (lf 136903762026649)) (node (node (lf 270353) (lf 68727731888189) (lf 270353) (lf 270353)) (node (lf 8560118009301034123428) (lf 100065759117336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 139103322218653)) (node (node (lf 7896026205551489900678) (lf 3178765) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7583703087) (lf 136352864600136) (lf 7583703087) (lf 7583703087)) (lf 7969930299079227113608) (lf 8302034753247350751392)) (node (node (lf 10537361557) (lf 3211601) (lf 10537361557) (lf 10537361557)) (lf 8120639543) (lf 62127843418185) (lf 136904835899561))) (node (node (node (lf 1630343) (lf 132507192074417) (lf 1630343) (lf 1630343)) (node (lf 125906229436579) (lf 1753095) (lf 125906229436579) (lf 125906229436579)) (lf 4228341791) (lf 4501428942933745877066)) (node (node (lf 5570256915) (lf 2089087) (lf 5570256915) (lf 5570256915)) (node (lf 12550758563) (lf 116559507521576) (lf 12550758563) (lf 12550758563)) (lf 117111478853827) (lf 69825364451359)) (node (node (lf 119309428007063) (lf 3162391) (lf 119309428007063) (lf 119309428007063)) (node (lf 3557187603) (lf 16913186940) (lf 3557187603) (lf 3557187603)) (lf 14698504387) (lf 59930162274341)) (node (node (lf 4228112411) (lf 3285391) (lf 4228112411) (lf 4228112411)) (lf 101717107875993) (lf 8855446076609772716176) (lf 15973843114))) (node (node (node (lf 368669) (lf 1007667) (lf 368669) (lf 368669)) (node (lf 3691372583) (lf 10200743953) (lf 3691372583) (lf 3691372583)) (lf 105015911309471) (lf 53332555817045)) (node (node (lf 83418980732527781374738436) (lf 17114718431) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218155) (lf 125356405981236) (lf 15906218155) (lf 15906218155)) (lf 5302198343) (lf 140202699612367)) (node (node (lf 50031738724379) (lf 3211559) (lf 50031738724379) (lf 50031738724379)) (node (lf 252230719546621972) (lf 139653278580836) (lf 252230719546621972) (lf 252230719546621972)) (lf 14832771277) (lf 7449894951)) (node (node (lf 1318945) (lf 1187973) (lf 1318945) (lf 1318945)) (lf 2287666513556575436826) (lf 50583239688212) (lf 16980517101)))) (node (node (node (node (lf 9518817198302440767492) (lf 69826572574799) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644080675) (lf 15033475168) (lf 6644080675) (lf 6644080675)) (lf 33539064504365) (lf 136903762043093)) (node (node (lf 1302673) (lf 141303956185273) (lf 1302673) (lf 1302673)) (node (lf 128104984289447) (lf 15301640209) (lf 128104984289447) (lf 128104984289447)) (lf 34088618950688) (lf 123709890977997)) (node (node (lf 10256632915856606773254) (lf 3187075) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819243183) (lf 123157785346106) (lf 12819243183) (lf 12819243183)) (lf 468418346611146760) (lf 141302345490649)) (node (node (lf 1286173) (lf 3178821) (lf 1286173) (lf 1286173)) (lf 12819308727) (lf 13893198023) (lf 62129454227497))) (node (node (node (lf 1122437) (lf 62129856716849) (lf 1122437) (lf 1122437)) (node (lf 29140078370853) (lf 11274616839) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 136903761928345)) (node (node (lf 1319057) (lf 68727664771132) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034107016) (lf 14362542104) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734143692867) (lf 8265136760400524181660)) (node (node (lf 18143619768329) (lf 3293453) (lf 18143619768329) (lf 18143619768329)) (node (lf 7583703081) (lf 119860995244116) (lf 7583703081) (lf 7583703081)) (lf 8560262142083443753096) (lf 9445746396616225063072)) (node (node (lf 12684894365) (lf 3277149) (lf 12684894365) (lf 12684894365)) (lf 3825639465) (lf 101553901283135817486237712) (lf 132506789159081))) (node (node (node (lf 79791760533807327459983364) (lf 132507057856689) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 15033171975) (lf 125906229502117) (lf 125906229502117)) (lf 8523341879) (lf 4501419935184131276826)) (node (node (lf 10403111059) (lf 69826438225983) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 125355600674856) (lf 3020251173) (lf 3020251173)) (lf 125908377182403) (lf 123710025195735)) (node (node (lf 101715094446217) (lf 3162395) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959840803) (lf 131956025983066) (lf 3959840803) (lf 3959840803)) (lf 7315497035) (lf 486444291670442020)) (node (node (lf 6375858207) (lf 3187075) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 6107586627) (lf 1941613))) (node (node (node (lf 1286289) (lf 67076786634802) (lf 1286289) (lf 1286289)) (node (lf 100617059377319) (lf 12080021521) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833775) (lf 51133398294605)) (node (node (lf 117108257235091) (lf 1153061708313116862) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 139650057355316) (lf 12684992677) (lf 12684992677)) (lf 118210990497987) (lf 9371954918371161194654)) (node (node (lf 10404368998033204142098) (lf 3195179) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447573) (lf 138555109113976) (lf 103916265447573) (lf 103916265447573)) (lf 15906611405) (lf 60480119652390)) (node (node (lf 2214830105) (lf 11275378728) (lf 2214830105) (lf 2214830105)) (lf 4501275802401721630746) (lf 121510330671253) (lf 15906676941)))) (node (node (node (node (lf 1204359) (lf 13503584177088541343790) (lf 1204359) (lf 1204359)) (node (lf 3422904355) (lf 16107217008) (lf 3422904355) (lf 3422904355)) (lf 68723570860061) (lf 123709622509721)) (node (node (lf 1433735) (lf 8389615675) (lf 1433735) (lf 1433735)) (node (lf 97318121808009) (lf 16643981329) (lf 97318121808009) (lf 97318121808009)) (lf 5033730115) (lf 139103053766869)) (node (node (lf 100615985504407) (lf 3260675) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 138550948364346) (lf 16040452267) (lf 16040452267)) (lf 119311039013061) (lf 141302345474265)) (node (node (lf 6241361947) (lf 3162439) (lf 6241361947) (lf 6241361947)) (lf 855785096552431766) (lf 16040714439) (lf 66528037642313))) (node (node (node (lf 1105927) (lf 508967238012370992) (lf 1105927) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 12214255623) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 851282596235411612) (lf 9150593986187843141784)) (node (node (lf 1543675923) (lf 141304224522429) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 131951596797976) (lf 102816082665643) (lf 102816082665643)) (lf 55531042021443) (lf 9298167940976408625308)) (node (node (lf 252219172996694024) (lf 3244303) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 132503030849705) (lf 136353669906516) (lf 132503030849705) (lf 132503030849705)) (lf 113813212455107) (lf 811075)) (node (node (lf 14832607389) (lf 3277151) (lf 14832607389) (lf 14832607389)) (lf 66524279119913) (lf 132506252353743) (lf 1080992018976014504))) (node (node (node (lf 7379382255801213173892) (lf 9445818464107210014928) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526040113556504708) (lf 16107044871) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 34638576148511) (lf 121510733373595)) (node (node (lf 46730922074131) (lf 69826371108926) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094042157) (lf 139649252048936) (lf 4094042157) (lf 4094042157)) (lf 125908377247941) (lf 123710025162959)) (node (node (lf 119309428072601) (lf 3178785) (lf 119309428072601) (lf 119309428072601)) (node (lf 31339638579237) (lf 125359358771296) (lf 31339638579237) (lf 31339638579237)) (lf 6241755205) (lf 128108474179749)) (node (node (lf 14966595743) (lf 3309947) (lf 14966595743) (lf 14966595743)) (lf 1116994424628740248) (lf 51132995625029) (lf 68727060930637))) (node (node (node (lf 1417373) (lf 2089175) (lf 1417373) (lf 1417373)) (node (lf 819750800968704134) (lf 12482723857) (lf 819750800968704134) (lf 819750800968704134)) (lf 1144019321196298398) (lf 68725718605853)) (node (node (lf 99516339658901) (lf 141304358969585) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 14362787894) (lf 1433647) (lf 1433647)) (lf 963880284776317062) (lf 1843297)) (node (node (lf 102814874558611) (lf 3178801) (lf 102814874558611) (lf 102814874558611)) (lf 103366442524820) (lf 5436465223) (lf 7584161893)) (node (node (lf 87046200935750735069642768) (lf 12214902838) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399583387) (lf 118761551593620) (lf 139104396091621)))) (node (node (node (node (lf 1597587) (lf 140203907735759) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 16912523388) (lf 11476967587) (lf 11476967587)) (lf 8389107757) (lf 136904298930389)) (node (node (lf 1695919) (lf 13946306041455445753914) (lf 1695919) (lf 1695919)) (node (lf 101716705222793) (lf 17046683665) (lf 101716705222793) (lf 101716705222793)) (lf 5570617411) (lf 123709890928845)) (node (node (lf 118208171532435) (lf 3350935) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651750) (lf 119860189937736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502109321) (lf 141302345441489)) (node (node (lf 4093878293) (lf 3162443) (lf 4093878293) (lf 4093878293)) (lf 31339772813337) (lf 53331750412361) (lf 136905372803301))) (node (node (node (lf 581639) (lf 132507192107217) (lf 581639) (lf 581639)) (node (lf 99517145063587) (lf 13422362631) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022027194524) (lf 52233044189211)) (node (node (lf 1812127763) (lf 140754468700348) (lf 1812127763) (lf 1812127763)) (node (lf 12550774955) (lf 98967321215016) (lf 12550774955) (lf 12550774955)) (lf 55531042086981) (lf 53332690034719)) (node (node (lf 101715094462613) (lf 3178773) (lf 101715094462613) (lf 101715094462613)) (node (lf 1080961229026295952) (lf 15034138720) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14698520779) (lf 59930162520101)) (node (node (lf 2214846487) (lf 3195245) (lf 2214846487) (lf 2214846487)) (lf 8120639513) (lf 132506252353737) (lf 16040960171))) (node (node (node (lf 630801) (lf 9445818464106941382832) (lf 630801) (lf 630801)) (node (lf 3154452519) (lf 16912449543) (lf 3154452519) (lf 3154452519)) (lf 69823216672815) (lf 999920078253801626)) (node (node (lf 46731190542357) (lf 17249067199) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365933) (lf 116560312827956) (lf 7315365933) (lf 7315365933)) (lf 8412670172895966150788) (lf 140202833862815)) (node (node (lf 7969822186296669536392) (lf 3195173) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286629) (lf 139653010145376) (lf 33538930286629) (lf 33538930286629)) (lf 13758980293) (lf 127558718357668)) (node (node (lf 12819095703) (lf 1089543) (lf 12819095703) (lf 12819095703)) (lf 34638710399003) (lf 50583239802948) (lf 13429734148748914294828))) (node (node (node (lf 253969) (lf 2039929) (lf 253969) (lf 253969)) (node (lf 26940786663433) (lf 14227767313) (lf 26940786663433) (lf 26940786663433)) (lf 4228358193) (lf 68725987057741)) (node (node (lf 6641530511650192507012) (lf 141304224686305) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 131953610063926) (lf 7449485359) (lf 7449485359)) (lf 44535120453701) (lf 53332555735073)) (node (node (lf 120407194820755) (lf 3309873) (lf 120407194820755) (lf 120407194820755)) (lf 1499191) (lf 6375989323) (lf 8121098345)) (node (node (lf 725166411895472272) (lf 13422862408) (lf 725166411895472272) (lf 725166411895472272)) (lf 855787295844155546) (lf 122610110881943) (lf 139104396091565))))) (node (node (node (node (node (lf 286739) (lf 8523751535) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 14630469637) (lf 2617548835) (lf 2617548835)) (lf 4094124077) (lf 999917878962077846)) (node (node (lf 647199) (lf 16712016057) (lf 647199) (lf 647199)) (node (lf 3837174995301750308872) (lf 14630920282) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 34088887451696) (lf 105181121531399715726917660)) (node (node (lf 30238650343447) (lf 1157564758855909600) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449600047) (lf 116560715481146) (lf 7449600047) (lf 7449600047)) (lf 360328107062231048) (lf 53332488618016)) (node (node (lf 981886983952629915) (lf 3277117) (lf 981886983952629915) (lf 981886983952629915)) (lf 252231819058266134) (lf 14027448523) (lf 7047028777))) (node (node (node (lf 172037) (lf 1974385) (lf 172037) (lf 172037)) (node (lf 55528088969251) (lf 1187975) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665325) (lf 136904298930377)) (node (node (lf 401425) (lf 68726792364093) (lf 401425) (lf 401425)) (node (lf 8560081976655523119240) (lf 102264782405656) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 139103053717709)) (node (node (lf 7896026205551422750854) (lf 3195149) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3288703017) (lf 138551887888456) (lf 3288703017) (lf 3288703017)) (lf 8560226109437932765320) (lf 9445746397716005191840)) (node (node (lf 12684861595) (lf 3342673) (lf 12684861595) (lf 12684861595)) (lf 31339772715033) (lf 62128917192781) (lf 128108474212521))) (node (node (node (lf 1122313) (lf 141303419363537) (lf 1122313) (lf 1122313)) (node (lf 99517413531813) (lf 1753223) (lf 99517413531813) (lf 99517413531813)) (lf 8523341883) (lf 3468402267056396386330)) (node (node (lf 3025491222364862709779) (lf 69827243663455) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 837765199746654370) (lf 14362673192) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907571876035) (lf 12913153249393756454942)) (node (node (lf 88520954912905) (lf 3211543) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959873587) (lf 17047404670) (lf 3959873587) (lf 3959873587)) (lf 981897982156300482) (lf 486445941139456068)) (node (node (lf 6375596059) (lf 3309935) (lf 6375596059) (lf 6375596059)) (lf 136901614297241) (lf 6107603027) (lf 130857723052202))) (node (node (node (lf 630813) (lf 811091) (lf 630813) (lf 630813)) (node (lf 88858040197222780681601030) (lf 10201735192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866551) (lf 53332555817037)) (node (node (lf 83418980840616371454885892) (lf 17114718399) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879686309) (lf 131953475846196) (lf 11879686309) (lf 11879686309)) (lf 5302181955) (lf 140202699612319)) (node (node (lf 50031738740763) (lf 3227943) (lf 50031738740763) (lf 50031738740763)) (node (lf 270245118056103956) (lf 136355548954736) (lf 270245118056103956) (lf 270245118056103956)) (lf 15906513101) (lf 6644359207)) (node (node (lf 2214846489) (lf 10200743941) (lf 2214846489) (lf 2214846489)) (lf 4501284810151336230954) (lf 121510599237829) (lf 16175177933)))) (node (node (node (node (lf 1204357) (lf 69826572574767) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 15301640197) (lf 2886000675) (lf 2886000675)) (lf 33539064504349) (lf 119311441764505)) (node (node (lf 1433745) (lf 1153058409375531192) (lf 1433745) (lf 1433745)) (node (lf 101716168335497) (lf 15302008932) (lf 101716168335497) (lf 101716168335497)) (lf 32989107322912) (lf 139103322218715)) (node (node (lf 87421443301523) (lf 3195139) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 125356808634426) (lf 16040468655) (lf 16040468655)) (lf 128106595147973) (lf 123710025179297)) (node (node (lf 2214830107) (lf 3195205) (lf 2214830107) (lf 2214830107)) (lf 12416639143) (lf 14966972619) (lf 66527500738633))) (node (node (node (lf 1220741) (lf 62129722499121) (lf 1220741) (lf 1220741)) (node (lf 55528357437477) (lf 11275395112) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 9150593986187843240136)) (node (node (lf 1450129) (lf 68726725247036) (lf 1450129) (lf 1450129)) (node (lf 1400875) (lf 119856968712216) (lf 1400875) (lf 1400875)) (lf 55530236715075) (lf 9298167940976811344028)) (node (node (lf 18143619751945) (lf 3326221) (lf 18143619751945) (lf 18143619751945)) (node (lf 91882494582086001678942224) (lf 123159530176596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1663051) (lf 827491)) (node (node (lf 14832378013) (lf 3342685) (lf 14832378013) (lf 14832378013)) (lf 3825639449) (lf 101553901350691461298487312) (lf 136904835670185))) (node (node (node (lf 79791760605864921497911300) (lf 141303419347153) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6641602578041397330052) (lf 15033491552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8523341871) (lf 4501428942383386017818)) (node (node (lf 84672462880915) (lf 69827176546398) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094009387) (lf 131952670539816) (lf 4094009387) (lf 4094009387)) (lf 117111747322053) (lf 123710025195727)) (node (node (lf 119307280490633) (lf 3195163) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959840787) (lf 136354072559706) (lf 3959840787) (lf 3959840787)) (lf 5436448837) (lf 486445941139210276)) (node (node (lf 10805829787) (lf 3195259) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 6107586579) (lf 68727060930661))) (node (node (node (lf 1417361) (lf 2089209) (lf 1417361) (lf 1417361)) (node (lf 100617059360931) (lf 12080783412) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833759) (lf 68725718605909)) (node (node (lf 99516339626131) (lf 141304359002361) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 102266795671606) (lf 15906218149) (lf 15906218149)) (lf 118211393167559) (lf 9371954918371161129118)) (node (node (lf 87421711769747) (lf 3244331) (lf 87421711769747) (lf 87421711769747)) (node (lf 101716973625493) (lf 139654620758136) (lf 101716973625493) (lf 101716973625493)) (lf 8707854109071898132676) (lf 57181181886502)) (node (node (lf 53328528777241) (lf 12080021509) (lf 53328528777241) (lf 53328528777241)) (lf 4501284809600976371738) (lf 120960776315076) (lf 15906676909)))) (node (node (node (node (lf 1335431) (lf 17114734831) (lf 1335431) (lf 1335431)) (node (lf 6644129827) (lf 16643981317) (lf 6644129827) (lf 6644129827)) (lf 4094074925) (lf 119311441666201)) (node (node (lf 1695879) (lf 8523833435) (lf 1695879) (lf 1695879)) (node (lf 128104984289445) (lf 16644186232) (lf 128104984289445) (lf 128104984289445)) (lf 5570601027) (lf 121510733455517)) (node (node (lf 118208171548823) (lf 3285391) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 139650460008506) (lf 12819226791) (lf 12819226791)) (lf 128107132035269) (lf 141302345474257)) (node (node (lf 2214830101) (lf 3211591) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 16040845519) (lf 66528037642281))) (node (node (node (lf 73735) (lf 508966138500743216) (lf 73735) (lf 73735)) (node (lf 88255274378863047984037892) (lf 12214919222) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1135011022429913260) (lf 9150593986187708924056)) (node (node (lf 1812111379) (lf 139104127525053) (lf 1812111379) (lf 1812111379)) (node (lf 11745468587) (lf 136349643374616) (lf 11745468587) (lf 11745468587)) (lf 46734412161093) (lf 1826911)) (node (node (lf 252219172996677640) (lf 3260687) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 132503030833321) (lf 138552693194836) (lf 132503030833321) (lf 132503030833321)) (lf 13893214411) (lf 811043)) (node (node (lf 8117414157133615939732) (lf 3318163) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119897) (lf 123709085556937) (lf 1117020815994978472))) (node (node (node (lf 7379454313395251101828) (lf 9445818464107210014896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1368103) (lf 16107233392) (lf 1368103) (lf 1368103)) (lf 69823216705591) (lf 122610245001371)) (node (node (lf 46731190509587) (lf 572024230268092478) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315267629) (lf 100067638165556) (lf 7315267629) (lf 7315267629)) (lf 7822338331541218279556) (lf 140202833862871)) (node (node (lf 6789122479188201341064) (lf 3211553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834789) (lf 131956428636256) (lf 33538661834789) (lf 33538661834789)) (lf 7315497029) (lf 130307497435301)) (node (node (lf 10671579287) (lf 3342715) (lf 10671579287) (lf 10671579287)) (lf 1116994424628641944) (lf 51132995624981) (lf 68727060930605))) (node (node (node (lf 1679517) (lf 2089143) (lf 1679517) (lf 1679517)) (node (lf 819750800901554310) (lf 12483436602) (lf 819750800901554310) (lf 819750800901554310)) (lf 1144019321196232862) (lf 53332555767885)) (node (node (lf 117108525703317) (lf 141304358904033) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 119858981978166) (lf 3288719403) (lf 3288719403)) (lf 963883583378350214) (lf 53332690051153)) (node (node (lf 120407060603027) (lf 3211569) (lf 120407060603027) (lf 120407060603027)) (lf 101167217803412) (lf 6376005711) (lf 8121032805)) (node (node (lf 123705863954589) (lf 12482723845) (lf 123705863954589) (lf 123705863954589)) (lf 105015911211163) (lf 120960574849172) (lf 132507057823949)))) (node (node (node (node (lf 1597603) (lf 140203907735727) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 17046683653) (lf 11476983971) (lf 11476983971)) (lf 8389107741) (lf 123709622493337)) (node (node (lf 927837191354318982) (lf 2072701) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521225897) (lf 17046839422) (lf 128105521225897) (lf 128105521225897)) (lf 6644359235) (lf 139103322218709)) (node (node (lf 6715326495144419672198) (lf 3178761) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (lf 128106595131529) (lf 141302345441441)) (node (node (lf 6241361941) (lf 3244363) (lf 6241361941) (lf 6241361941)) (lf 66524279136309) (lf 62127843434569) (lf 132506789388489))) (node (node (node (lf 1122439) (lf 132507192107185) (lf 1122439) (lf 1122439)) (node (lf 125905424130211) (lf 13422878792) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 51133398278219)) (node (node (lf 3422740499) (lf 1153060608667254972) (lf 3422740499) (lf 3422740499)) (node (lf 102816082649251) (lf 100066832859176) (lf 102816082649251) (lf 102816082649251)) (lf 97926090784102505085681668) (lf 69825498701903)) (node (node (lf 101715631349911) (lf 3195157) (lf 101715631349911) (lf 101715631349911)) (node (lf 3691421747) (lf 15302574180) (lf 3691421747) (lf 3691421747)) (lf 120410416439491) (lf 55531981545509)) (node (node (lf 4228128799) (lf 3244397) (lf 4228128799) (lf 4228128799)) (lf 66524279021593) (lf 8265082710607389065360) (lf 15906463915))) (node (node (node (lf 237573) (lf 9445818463007429755056) (lf 237573) (lf 237573)) (node (lf 3691323431) (lf 16912539772) (lf 3691323431) (lf 3691323431)) (lf 69823216672799) (lf 120960977551514)) (node (node (lf 46732801155093) (lf 141304358887647) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 14362771508) (lf 11879686315) (lf 11879686315)) (lf 8412670172896167501956) (lf 122610245099727)) (node (node (lf 7969822190145161576584) (lf 3227941) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661720085) (lf 131956697071716) (lf 33538661720085) (lf 33538661720085)) (lf 14832738507) (lf 129757741613220)) (node (node (lf 14966579351) (lf 139269) (lf 14966579351) (lf 14966579351)) (lf 67624193466427) (lf 50583239802900) (lf 13429788193594314162220))) (node (node (node (lf 385041) (lf 17249018089) (lf 385041) (lf 385041)) (node (lf 26940786647049) (lf 14228267092) (lf 26940786647049) (lf 26940786647049)) (lf 4228358177) (lf 68725987057693)) (node (node (lf 7822122132367603810436) (lf 141303956250849) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243499) (lf 136351656640566) (lf 4228243499) (lf 4228243499)) (lf 40136939708425) (lf 53332622934096)) (node (node (lf 120409073901723) (lf 3162419) (lf 120409073901723) (lf 120409073901723)) (lf 30239992635415) (lf 7449731147) (lf 7584161865)) (node (node (lf 1008894837821505680) (lf 14227767301) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 103366643761306) (lf 14564384919) (lf 139104127590605))))))
set_option maxRecDepth 524288 in
private def p2464939 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x234c2c288d09267022c0b68933129f27444a74c458f9e1dd45f44c4388560fea620c3710ebd30fe12587a70eb530f626a807a9877102c4564c398dbe150c3304c37899217ba61ac80100f530ce33c85e4986321c45014c2f8d6e233a616c875143d2fd6015802717e930ae014802718530cfc1b24c278d76234a612c8791405308e4ef89d911a623442c28c1a981f1ddc6074c218a8a198260fc68b0cb530764998c1b9026022a60cc42f1181305e47b88d1143d305643c89f29827201c4684c118e5e303e01580290e9530364b8816c981719a44564c0989ca1daa603c72f0e953016486896b0561259e4e5896698070d04600c029004e0d925ffc4d30a592ff63f588ba97f716143b54bf9926a26664e5899897ef022c499891112da0ac25fac5c70bc12fce2e389fe92e3254c48b897105612fc64e2897097df0d04208836097db15a403d4beb89761d2a5f4c72f0e912ef62af8bbc97cf1d743ad856b0ff201ea5f2c75d0eb615ac26b4be3858a1f2a5f0c22306f12f762b0865e97a3097c3b64bbd8ac222e25d9c0d10bbd2e465d98b5d17222f745974bad84461d7a5c8cbd116b62e445d682bd151628345de855f0d5201ea5decbd116b62ecc5ae8bad17221efc16182c5057a2a2c5278a0d118222e45de83f507e210bc010807b0a6e157404f85f711b60324076820303c52ece5e88b5b17222eb416182c5057a2a2c5278a0d112e2ecc5a485450a8614f4010809f00f6060434d8bda97bb2f445ad8bad17220b0c16282bd10ca2a2c5278a0d17ba100c5de83f5085e10ac010807b15c614dc04f886f16b20ec41b180d101be033c0878ab097bb2f445ad8bad17221efc5ee88c097bf03441b24bdd97a22d6c5d68b910f7e0af45458a0d0abe01ec0d48bdc97a32e445d682c3058a0af45458a4f141a22444498b5d169215142a1853d0042027c03d8bd1030211ac0da83fa97bb22ec46e83fa97b70fec0f0865a97a32e445d682c3058a2a2c5278a0d1122224c5ae8b490a8a2f440108bd98302196a5eac863178312ec2ee4bb184be0e0a5c8cbad05860af45458a4f141a2f045c88b5d1122225c5ad8b4902fe05e404f8b9d00f61f0c34c85970cb12e465e08bad05860af45458a4f141a2e445ad8893169205fc0bc8bd1176201ec32c8bc78ada1f0a5c8cbad17822f1c16182c510c22a2c5278a0d17aa230445e87cd173a1fac3f288ef02ea06940b88b5516ea008404f8747095612a42fb84eb17222cba5eacbc1178e2a2c50681a9173a2f545ebc8d911752f565458a0d03522e743e14bc197ae293c5458bad178e2f043308b49112e2d744498b5b17aa198c16182c510ca218c5068bd9173a1fac45886a903662d544768b2f087e11ac233886f013e2be45ac83a5070a177408184ab0976033c58f802109d612a25ecc7c317af293c5458bc7178219845a4889716ba2ec423583fa97ab0fec46e88bc97832f1c5d682c3057a2f045a4889716ba2f4e47483fa97832a2c5278a0d0cbe2f445ae889116b62f0434d807a97a31b9c372809e978f2f1c5e68b5c979f20143e14bcd90ea2cf25e5c90f00192f2606c85de974700341198ba2978f2eb41fa82bd15162834448889716b62d24217807b17831a6432f4bbb8d3201ea5d6cbad07fe293c5458bbb16ba2f045d887cb0f8a2eb45068bbf16b6224c5a48543013e2f16234840097832eec5ae8bad08d610025dfc42f17392ef65458a0d0a8a14ec5a4889316b610bc216807a97772eb45458a0d11222d6c5dd83ff176722445ad842f17652eee3e48b9d085e0ffa5d6ca8b149e28345dd81a7175a05fc5db8bb116ba22445d98b5b173a1f225dbc7c50f960bc42b0807a975b2eec0d38a8b141a2d245db889317592eee5458a0d177a06040ba8b4907f2224c5dd8b5b173a1f125deca8b149e28345df817f02f20fe45dd87c50f962e742a18b5b013e22445de4bbf97822d645068a4f10ca21845a4889711262d745ad8bbf00420fe421f8bbb08ce1f1457c87cd0fca1fac1d28b5716aa1e241c18bb90e912efe5e283f917762efc3e54bc59692225c5ae846b07f12f065068a4f15160fe40ec8bbb0f8a1f2c2b08bbf00422f040bc854300f6027c1778bc3862e08825e0cb49030a225c44981a916ba2d6c47788bc977f2a2c52785450a822d2404f8897177b11a45ae4bbb83b22a2c5278a0d0636027c410859116ba1f24448889716b62d240bc8b9c976f2d244498b5b112e2d743e48a8b149e283420181a7085a10ac03d8ae30a7614dc5db817b00421f14402881716ae2eec4378b589777219443083b10efa1db41b08bb984ae088c1104bb79692225c5ae8a8b149e027c5dac8230f892ece5458a0d1122225c5ad8b49085a14f403d4bb19046208404f4baf9266249e0358911124d2eb65ce8b5a9757242c0064ba98a8a1f225d3c0e1174b00345d1c06b121627344924ba18f121d225cfc931139a268a5cec7f30fe201ea5cdc54317331b9432c4b9788ae23425cac7cf1727106c4554b9189762c7a5c7c4eb0a7e12a25c6c26304ca2e2e006808b121e27444994b899266022a5c3c4a50f852e1607c85f49707134c125875c97031df45734b7f96ee2de41d2824b16fb0eec55f4b7b8efa2cca5bcc39706e62dde1d283b115ad2dd65ba8b610eea2d9a5bac7770efa2d7a5b9c02f019606940c1808d00f5) (ReplayFast.packedGroup 6 0x183c5414cef900a33ba6a8c7f519c1353e2d48d449a97352c6a6cd39153d352e3318a8b14ce352635d8cf49a8f1fd442d4d4583e61c1a6a1c08d144e03e4079811e9a830de412583d69a7f040c1c24d3d858a100269dc7cf0e8d34e643a8a829a67100c1fd4d0190c21dba5e9c7cd0eb51bbe3778a9b1a66198c048808d00e201b461d8a771a0222a445687cd080634e447287c30a8e00740c28bd29a73194469ac8e50f85340669986630dde2a6c61d8a771a6a2a4c68086b7015a02ac03789e511262a1c36886510ca62a2c6868cf514f6299c3118d39115e100c20d8a6f01f205842fa837907fe0f24269821d04a134e631180b1015601bc4f287cd0f9e2a3c26987c90bea1d7c29682c501f21e9c1274d359a66236c69a4c3b912a30ea69bc895194d34d63318d330dde2a6c05880af102e216c3e68d351152100c205889314ee2a1c3298bd29a6b02c405788af0f9a205c42d46ef8dde3404048808d0d2a1a7c3754d338dde3404048808d0de21a2c3794d2f8f9e22a2665c72f19951bbe43c88750dde1adc6978a9a9a6320943e14d2f94e62a7c696c891186534ae4568403081633fa694c0ad01560e5c1cf83ab14de299c30780f902c11bbe6808091011a1a5434f86ee9a4f0cfc1b04d258806348e3e688ba99d313846744d1581a23452690c0f306f1347e12587b89a370f4c07c83d69a2b12ac2fa4d0584622fa2680c07100da2a0c68086d70dc21ab2680cd0115061adc038806d153e341435686510ca634545498d1b015e02c43f2885b100a235468ec44d1a31346e68d87e510821f0a68dc7e5016202bc68d880510be22d446788d5113210fc67f4d1b816202bc42e88b110b134566828a831516198c68a8d1990f229ca68aca9f14fe1adc68a8d0a9a2f1f343a34d159a1a30cc4318861144602842ee86ff0b42201c3be88d50eda1dac181845f0926344e2748bf997f2022a688c807119d343e06f83649a1b16a437f4d0b90e22a5a684c23106c134166828a9e9a0f02c405787e510bd341654186cd150e225c53f85c71a021adc33186490c8a233c46981630a5e201421f844714ee0fec45b87c29a07310c53b4d01950601c403686b50d9a1aca67fc3fb14ed05160a88145019d33f620188ac99f72a7c12f8cf9889a0e0a67bc25f065a0a1267ac1f30e0133ce4378a9699e3034406f837514dd33be3f2885a99db0cb44194ceb90e629ca674c8050ed5339e20188c099cb1a3c45e4ce3888e309a670c8f11175337e1de80b1015e111c4688489100a07cc42d88fd1515337647888b899b70d1c1c24cd98b5220da66bc38304f6121a66ac4b90e8d334e35b865899a311041c24ccf895617da666c7cd1181332e12f876e999319ec663c5c90b962e92662ca2313c2028406a80dd17492f2e0f680db0261243e4e8890e9223244425a8bca998707c45d7cbaf0115330616c82d3091d32fe2d48830997b0cfc1c24cbb83d6112c2464cb981b60d8a65bc1f30e0932d62028488996717a41bc4cb184ae1db2657c3b1068210141b04cad924a01aa655c78f19452eae1a2890d921a2eaa654c0df0bbd329e20d88ac994b037c1b14ca389761d1a4cec9cd133910e6252855d09b910de21c8075086d328645e88bb0d52313264fc891115932762b385630eb1326e5de8546993315a426b4c978ad2137264ac0ad01622a0c54586130e55324e3ae8a109923012409b4c8f968e183459c4bbb8d362eea646c6290e55322e12280209913225c6194c8790be0c3c42a4c8584d20aa2641c4d30bf13206176807a98ff11344684c6f8d362e7262bc80711a9313e61589f2986711344694c318052009412f8787050530b66088a0e982b092c3d0875a930b27444c24c0f8fca22e2283cc31142e0ef450185071862285c432886310c200ac014802710ea287c60788991122225c50789f71436281c3f583650bc227bc4ff842b0d2a2302283ca030a0e30546188a17076e30aa611c24b0f42277e3f1875a8a0f280c2838c14922f15dc6274507820630c450b81070a0e0eac5018875143e1134501806313be00ac0138025184624c449b890d122e268c4da88d111a604dc40388110d6e07940f98a130d8e282c2d78bf513fe1824303872b09c216f462b49b1939a26c2283c50713dd305e01580250f2a31ba5c1c02b004e30ca283cc31142e041c081850714360eac0138025026e07cc50588f311fa287c50989d9889a304a283ca170756280c0158027004a04dc0f98a0b0a0e18244ff85e117ea21ac61689df13b2113446888d3070616143638305127726e448ec08b123a24ea283c025004e285c1d5813703e6282c0f2889f1406018c03089df005621d450f8901089a209c60b88d30d6e161430384e1184624c449b890d122e268c4dd89b50b5e1b1c2838bf513f627fc2de8b830e4a304433187dd115131f6416870498f710441f44c798b521c1263bc1810cc131d60f9813698e721ac2f04c71894613ca637c5a90a1931b621588c098d706042004c698fee01ea633c811119d319635f88d498c7134c3ac4c4d8ff63132630c80718bf1cbc3b54c5d8e5e1dba62dc72f100e1dd43b64c5988ce0fea62bc50713f5315618b809e98a713843b54c518d7e1c14627c579119d31363fe807a97071dcc3bb8785141e2e0c4f54c4b899e17ba4a6c9cd129931260f08478988f)) (q (ReplayFast.packedGroup 6 0xfea709c7e70fd201ea708cb9d1175383e15e83f89c1b067c45649319262022a705c5690ebd38263b483829c0f142c28684930985381633f8e03884622b2700c307060a0e0a6ffc45f1bfb1b044694dfb857a0bca6fcc19f06c524b603589b7125937de43387469beb1f343af4df38cd22cb26f8c8570ace21721c0c381026137be44888aa9bdb1cbc598490f921e00324c8c9cb132137ae17d82f9070537a620183f89bcf100c6f2c0d106c5263e4e8898e9bc71ebc316888e9bc3032c0d281009bbf087412a4ddd80a2055a6edc6631181376610f83f89baf0144316815e9bab224c33488a89ba70b841fc4dd184c61cdc3b64b9f8b5a2e7c0454dcf858a0fe26e6c4031b97088c1b04dc9898e1d626e3c403115537162a084a89b8713443ac4dc188020fe40d38bb69b7f1f343e24c698ff231a24cac9cd13291e363c68cec9b7b0d1c22b83e89b771a5445e84758cb6196417881a7177a01ea239c475013211ca683c67f1a0e22b26dccacb16ae2d74586832d088e121a6dbc86506c136d635486a700f536ce35186a500f535263328d489b6301dc03c84349b5f1ddc3b74dad86ee0dcc0d880fe97cb2f94019875c9b57159c2df4ca38e5e328a6d4c3471b4f11041c14da5847e1d6a62ac04318a9368e19a881f10b9368601780330be9367e17484349b3b0d0419f8aee9b37296c04f4d9990de365e43a8b429b2b069c32f4931939a24c26c9c02f006617da6c8c34106c1363e25d85049b1b0cb441b4d8b8cc630ea6c4c4ab0e8d361e3ba87469aff0cb441a4d738c4235ca6b1c861115134ae44888a88bff2a0c2ff8d0a99df21ac2ef45ff950617fc43c8cee9a0f06643804cef94e621d454f8a9b11222494047808d0cc611e46bf86551a5517fe5418875153e17fc5498925011e02343478695151629fc43c8a73074a11e422687e519de22d46838385192a0cfc1a3880514de29dc3e186551885341e4928a23014227843318d07100a20443e187c50caa0abc1fd8a7711320d1c1f788d30706071c05e8765171a17244364d07944602844f28a2713c2234446a886310ca226436086bf0bbe0e0c53b80b507f60fe45c68181058a12440104cef953e1134492868f15161a5453f8a23014227843318d0719de358c3b988d111aa218443186c10d7e1dac3b685df0bba124c05a8b8c9ac72a7c67783a51929357619f839f070934a63bb8783151e29ec3058d5c8bff24942ff868b151634a43058a7b0b52183c53386631a8917fe6948925144602b405580a113c2198c53f8d630d1e2a2c43c8a730bfe21d454f877d100e113446a88d10d821afc43088630ed61db42ee85df092603445c680b501aa3254533839702ad358e54d88791ac629ca6c2c41b06c5360639787cf194534a643c8d289aef20143e24d6d89761792694ca731a522a6c6b1c827011e024443a8a9f104a201c44889250cc622a445688d1172e1f34201843f14ee1f0c6a3c65507f534a63be89250dde288c05680ab01422784331868f0d2a2a2c53f8875153e34a430384e110f229cc403876b0ee22184433873511a234442ef845f0d7e03445c6815901aa299a694c879020621d454f8a73100e0e942268c95870a219446849258dde02c4056806d00e22a1c64a89250d5a1acc39588fd1ac635b45494925924a2a0a68ec875153d249643a89250d3e2a2c5438a9f0d762a1c44b8d1d11a533be05880af19dd31863ba8c609917151c3e14c1b90e22a0a492ca830dde325403680710d62322c5478a9b0cc602c4056872b150e224c51180a113c234bc54988f7153e22a445687db0fb2107c0358925139a347449888d111a616143628c1a991732546a3806d00e21acc5438a9b11262a0c33188711916329c5374c8b952e198c6ae8a9b016202ac4f28a2710f229cc69488a9115a1f342018d7714f6134c29285f50ebe13b40798c8a9aef1bbc6bb8d810bda03e43af8a670446092c535825f1b0701241414d818bea1d541bc4d7793ca289c6bb87590eb6181c266822304960914535802104be044c141804914cd35763b987831ab935fe22688a911a21f345e74d7d889a32f26bdc0490a1135e640288d09aef289c0488bff18e21d626bacc3b14ed35ce3d18bfe9adf224c4564d5d97fe29ea67fc43f088e33fa6a3cc95150e1bbc05880ad1a8e35bc5498d5d11e22a2c54f86bb112e234c6b8cd1d150535be69c8a871adb2a7c44b8a83100e358668e88d09a8f358464a8a870dde351c6b68a9297ff02c40558bfe9a8f02c40578d469adb02c4056872b151634e454f8d6b900e33c26b4c5a90a09359e28182869acb1aec4674d6391e61caa6b0c0911ac2023c69c88249ac3201464a8a870dde02c40568817153e35746788a8a9abf1e7c6314d5d91fa1caa6adc7f5016202bc47c8d4b8f3a217a678c6bb19bf225c4674c95950e1bbc03680710cc6352c37a87151506325430486110c2a2a5c53f86b314f6171c5e08a8f19e21c54331860914fe184453d861514ce171c5e08a8f10ea171c0478091153e225c66f88249ab312ac2ee4cdf8fea22ec2018ca914de10ac66f8a769a83111c4684cf194ce171c33185df0bba12ac6548a6f10f2350445b8cf09a8302c4057885b1a3f1d6468f875e99e303445338d4119e124d649a808a9aaf205c4764d55877a299a6a5ca8700da01c43568d4b1aa7) (ReplayFast.packedGroup 6 0x1e743ad4ecd9d9a2d1a769c75b0eba1f343fa84d316d62ca4768c7971d9f0cb466c4ecd9d2a3b2e7588e689d93116c22c8bae9d8f2b1c74d8ade9d8b05a45d24ec3928224a2760c5a90a153afe2208b029d7b02a405287049d773a6c5714eb9950e006400a801713793ade5038a49150a2b245a78231076a3aaa75ac34110d93ace74d8ad49d473a8c0b54eb19132226c5a94eaf929224d2756c7cd11713aae1a0886d06ca3644398873301c20364206890d195a3aa633b8ea7897a1772752c72f10d93a8e4a78b888ae7199443685df0c92191439887330dfe02dc2b98b8a9d430eec74fc3b115793a7674e83a9076a2b5a74ecabd073e2afa74dc40514ad3a6644c889716153a5e44c8e649d2b2d1c59e8e938d762cea748c34707053a3e15b87c69d1b2d643348b4e9d1716242c9852a9d13110420584869d0f0b146e04e858b4e16845d74e838a2a146c42c4e819d022afc1df8aa49d030eac1d48aa09cff0efc02482869cfb2d743348b529cf72d943c88ad49cf331a403d84d50ebd39de18a8319044139d61628e130f8939ce70987c29ce302742c787cb14960b1a737c5930b1e12a2736c1df024939ae2c984f89ccb3994734c44711a5399e0ed81829ccb30cc5774e6388ae234a665cb6515aa332c5814e618b2e209472fc0990de11bb6018802f06ed1ba6376809b0dd1397604b80930de1396e42088490f85396644a8891162d395e0ef81209cab131429240578156015a729ce53157e0e8c5504e5387720e845524e5196aa19a45a54e4f95f6377c56b4e4d9c961ac42f74e4b8bea06cc2f74c8b8dde1a4c6454e49912622545854e4785be1f12722c4a509923902531c01b14c5390e44a8d3711521f3c5724e418f86292c4014e398f8a38de3af8a43843a290a6efc23117dd322e3288697149601ea531c0f314bf0ddc1ba82ed04a1296e2a2853d0ca213642f74a5786820eb46844a5388820e842434a4f8a8a12a2525c7c305ca1f2a523c1f30772123a521c2e1049d28fe1a3844107422ec251dcb8709aa322a51bc22f17d128be19f8e3894571ddc6084021942a0082513ca05145d28965008a2a943b27d451349e5943a28924edca0d13b5275e50c89d693ab28844ea49d393fa274a4e8c9f113a1273e4f489ce939b28444e649cb93da272a4e2c9f9138926f650489bc936f27944db49ab93c626aa01fc02d007d00d64ee80349317008c4c54a338062377a04fc3091c6d015e016805680a700b40294055805a0152026c0a30099012e051804a809f028c027404d806e0132025c0370095013e01b804e8033006404f4017802e027a00ac015013d008652b8020945f291c0104a2b94860082513ca370041289652f802093b7293c01049d794b600824eaca630041274e51f802093a328cc01049cf945600824e6ca530041272e5178020938b28ec01049bd949600824dbca27004126ae5128020812b0254010409381260082022c0450041010e0218020807f00fc0104035806a00824c5c9db0041025e04b802080830104010406b931601aa006c98b0019022e4db808a923326dc48c492b938a24aa48dc9c5123524564e2891492f727144bd49139396244a4afc9cb12bd25264e589489283272c4a049239396248a4c0c9d1130124de4e8893686a327441a849a993a226f24b6c9d112d925764e8895c927f274449f492f939a24ba4b5c9cd12d5258e4e68962928b27344a2489d93a622724c0c9cf113925fe4eb889c9273275444e45d19356174249bc9a90ba10d464c08350925f25fc1a8408b9272022a495c937011501ae497806a925324a4035491b925601aa006c91b0019246648c800c922b2454006491392260032651c77919452e3601d8b8c9b031dfc6c0490b8052242a6d7c72f1b5d2f2e1d78bca9bc70f3c6f14dd7879e375a682c77b1a0930ae1cf8c2a821700e4085432f814e0cba0fac0a503e9039601380e481cf009c0734e3f91322e5a11ac029046908e60148238846f00a411b410d80720432133c03b04cd13a601e84e8898300ac26044bf805612fa261c02b098516ae05485aa809b0094026404b804a012a2d7c0a90b5d16b605485ac809f009402740e3804e038a71ec891172538ee44888d09bbf0b846ef4e37815e38da6d5c0b11b5531c60228c70993300cc64c4c978066325a27cc04509f113d602284f489ef011427b44f3808a13ca26dc03309b5015e01f80568b8b02c42e245bf816216fa2e1c0b10b85170605885c081fb00bc07e40ff805e03fa080c02f02010ce60578338867b02bc19e41fd815a07f2100c0ad0401014e01f8052840702b41014055807e015208fc041023d04860208120824b010409241238082048a13ac04304e9049e020812689af00cc26b433b815e0cea0ffc0ad03fd09ce021827284ef010c13b4271808609c226ec03309b9136601984d889bf00cc26f425580620952128c03104a1094e0188252849f00c41274de1805e378221cc0330871242e39787350e6e003411b890b139a256a71cc869069208d43a44e3785be0cea71ac7ed0eb538ce0f983af091138c60da86b51c5f01e421e4e2d8a861962715c5430f9138a636f86589c4f150c3e14e258b2e162442e4e2390ae162c42f4e2180a214aa70fc5430b31387602881609c371efc32f4e1984921d6a70bc7ed0f8615743ac4e1583b6))) (q (q (ReplayFast.packedGroup 6 0x2cbc773c6951dcd28265658b5d1132111c1d684051e362d545448a4d07b623444698a090fea36e2504c585080a3d440e0848892e30f8c50489711eea2dc27bfcf1519523df62e485cb121d3dee4988b89126a244c6568f1509613de610f82c69eeb2b4c1d68ad30c723dd47bbceab16d93dd644c8a9914ba111c7b3cc1d195d25c650483e312e2226456a8f6716de0eb45108a9f080a0d041ed8f751ee22ff43f587a311721d6c1768bba9eeb288454f85d31a122d945fe87eb1b6222e45dd82e305da2ea426b875e9ecf226456a88631d3632bc5b282230fd622e43af8d598cc635624b8c9711ecd3dce2028e329ecf2b547b38b6f10e63dba7b8ce9b16c93dbe51f8b029edb1fac3ad4f6b96de11047b4c87316053d9e54e8a61143e0d0431c83b51e523bbc2028caf06c6089406c8f691ece3cc40b683e89ecf3d9c5a34f6992a2254c489891b0cee12c27b3c4411e7b21e458149719e7a25c47b38ea115a13d9e1d689708f271e4c3978bea9ecb12ec2f04f638146029c1434f61855e1f127afc4bb0f2617744338bea9ebb0bf418282809eb30c045d74c1d91a61afc36088d11e52089401483411eb208b40148f1518393d4631c8f509eb32f247ac85c90bba3d6e24c886c9eb324544898953126a05b47abc30107dd3d564988b89195a3c5425e85e49ea724c449a8b89195a3c542588bc912253d467948341117622e4201866307d20f9c4998bc98b962f22258c5c9096217724b8c40512e2364279fc87915fd25c679f8e690d82111c468822d12e13d3e1a0836301b2296454a8eaf870a3804757810a92e308942028447068218e4794836301b20fa41f3816d060225c27a6c87916853d26255875e9e8f245c37f4f3f868218e45348a2d088e101446888d30d821afc794836307d20f9c06c89329e7b3cd41d68f351a823cf41ed8f3f1cd21adc7a48f469e97058c32d4f4998de1f346824f479176100c6c84f458b7e161c3e34f4389761d3a79ec23107b639a435b8f3f18de3cf279fc06d00de17fc21a88bc98df3ce463784749e7b0f6c45d88b90d3610d446688bb05d2100c11888051e7a3cfc7788f4190e22d0279fc79d10ad3cf64388b3e9e771d7c5084f398fd6284279bc7eb11713cd64388ac69e670aec3e24f31880a3cbe0f584889e5b19ec795c1f10e013ca61a0840f1b7703841b14a0987c6282444c8ad516e22ce434a88bd1172100c3f583ad1e362d92504c3e3141236ec7758b709e4f006400a80429e4b01241424eeb95a63bac5b64f238fde1d7a78ec0490a193bae1da8a9914ba3baa6ddcdbb15aa2ce45b78695076a22f445c84031e361fac5b24dbb9b763c7459a4f218fa23c7e2d388309e1708c43978d0510263c2a78ecac5076a290453e8eeb9cd21b0435f818f8682111c202818e9b773bac1d68eeb0d2a22f445c84031b2639a435b8dbb1e361fac5474f1b84623642788c2310e9d3bae34a8d9314d63b9e23a86b71cd128261f18a091d5721c45a24dcd900e2da2504ca091b2924ce1808932831f0d8c1f484871c66122405b818f064603944a089349b2b21c45954475917a11d445c4a0987b628242b9c69511721fac2b94a098d2a22f445c82f107b601b421a45738d2a22f445c82f11b2636ec2b981b100f62ef432f80cb1ccd15ce17886951b2617cc2fb86210ad6136403d84a51b290f8e7588a091b9a2bb456e8ae313de28c45368aeb15c20f8c5728ae315c21aec77343e38cca171c35d864911a6059c22c83e30ae537365048eab16b63bac5ac8eb11e222d245978acb1e322d541da85c70682177425587eb17fa37343af4f1195960ed433183db1e213c661da85c71512282c5268341046221b478983650e621ccc07080d9121a32b478bc66d1d4d3c4645e88b908061f946dc4ecd900e2d5a75bc4ab0bc13aae5048ecd1d623adc50f8a61153a2b545b88b3916a6171c332887116de0ed42ee8eab16ca3bfc6c8840317f93bfe2558ee584463b2e3f5875e9d5708c47554eb7868228247668eb11dfe3b2c73486bb0d821afc5968a0714922a145a88eb716963b945c489351e2221b47898f150bba177c24c80d9122608346574f158cf619dc4934f13876a3bbe1a08eee9e232cb45248a070b92172c4898225195d3ade1da887d068208c43c88eb71e0f0d942ecc8670bb21d2a765cf071d953c3e4038e3e9dcb116477288d09e0308941168cc69aff16a46bf4ebb8b92172c4864ce38cee3bd2543c5c70cca2f02504ca09150e2b2c75d8b54950f3ac45438f0119c62b82786c5cf12253c065438a091d623c0474d8ce316953c2e3a58b890aae249a784c7df00d6270a783c6bb10e22d3a780ca871d623bfe6718ac89dd31e6c5904a8794122a1c5764d158e9634541b24a879d662d92504cee91e023bfc35d8a09150e326c5a84f058b9a21b2781c25d04b62e2a780cecb1dff288454f8c9b16e13bf620283629df7166c37f4ef98c1e17ba774cb5b141a3ba277bc6671deb168c37f4ef38eba1d64177824e993b32742df4ef1865a121a777c40d1ddb08b41b04eeb90e23b32774ca8b19371fac64d8db51171326e40088bb05da0b8c3af87c50f9213342c88c9a9dcf233c772c8050fd61f0c45c88bb177a06d43564ee381be3b8633285de9dbf0c8c5d74edd865a0eb42434edb90e62bd276cc94112a13b5e22b83849dab) (ReplayFast.packedGroup 6 0x3445b9840306ca2304118880115193f5e35b865b02c6364c44c8a6b158e2a8443c860f157e17cc6de80f71ecf100c5ce88c09eaf0d047f44f198d763c6474a8ac910f20ed47e38af69e333c645698b45076a21e47e38b009e333f7435b86950cb6058c44c83dd158e21e455f84051b790f761a083b507ba00e401d8a45070e21e451a43dd876a1afc36085d31132063a041c89901062d6c5ac8e69165e2b2c5448a0b149a22641a08f6716921b0c3628f1916aa3f6478983dd0cda18f44938fc917123d5c46843dd8b8e2b2c1da88990bba12ac3f5875f0446290c6c887c90f8a14bc402864d07ba23427b3cacb076a2cbc5448a4d113218e47ec844711a2311c202893386820d8c1f483e701b2071c49940839132020c73486bb14922a145648b2d169e111c7b340839132020c7eb8e689fd71fac4604fe9881e37e27f3c3ef07d20b3c1808fe59e2a2e227f1c559124d3f5e35b86631fad3f8643c8a809faf22641a08f4f8cb6058c166c447026710141f44083859a3f7c1a086c10d7e020c53489eb145a2b445628abf1d3a115c71f8bc91d5e3a4470080df19522e241b282071ef9020e35f86c10c7222641a08f4f0766020c53e8a41166a2bcc78984571c7e30741c28e911c02041412c8b89129e25b40b68fd6810718e47ee808315fe115c7b940838d7e1b04099845901053d3e7a78b3515e60ed47e34f4f9fba1afc36086391fc22bfc22b839b1c7e10147a74fe18682111c7b3803900760e2c51a4f67876a22647b34fdb844a0d9265cc3b701be3bf260ec341081e32e2041c0df07661afc3608899068204cc0418c1d06c904ce06f83b306823c4c6018365044a3dd401c803702650b3644c8fdb15a22b147348a2d13d629a444c83410d821afc22388d11d4210145e48caf1e520f9c10482cd06021e4a7edc8991fb639a27efc8991cd13f6e44c86c10d7e3f6c53e8a41166a0ed40c74fdb888e3f6c7eec0a9014a1c1a7edcfdb1fb23d327edc6bf0d8222641a08405075a121c1f383e906460c9c31c8bc902da254c5f8892b000a0ac27ecc3b51e513f5e15883ee9fab104c45582d107cd3f2622d845917110f8e1f18c6f1f913f4e3ed8a369daf0d1c76b4fd1888e3f027e4c3e31f922bb27e7c0f1036d3f361f383eb069e05b27e5c87915ad3f265748abd15be21e456b8e9d1f8f115c7e2c25f1d213f0e2ad85be9f83102c7c4c1f309113d6653780150032005c4e843e387c63d647c48e7d1a6d3efe67a8aba9be719e46f94f93835e05827b5c80716653d667ac8ad51ed60e6c1da8b0310e62dba7b5cf5915aa2d7431c83e31ed63e4a7d8c1c3017a05b27c9c41107b639647028a9d143e34dc33e8eef125a25cc6c8822506820fa41f38fb11f253e3669b841106820d8c0688eef16723c6c5b283db1cb2381454e8a1f0cc619f42fb892909a625041f48b291f2602dc0e181bb01ca012409a4f6b9f1a3d645ae83e315aa3eec7b54fbd8e5e1dec3a54fbb87b6396469b8e050cc619f42088b391e362d941a08a9d14c2287c1ed8e591b223bbc1b18225125224b4068894112e617dc25584d316521e6c7dd80e51f320124284849f093a21b27ddc0b707da3ee617f82b09eb33e3431c83db07c639647ac8acb088e0eb45448a0b1f6f0d042088d37115615647778f8b032a0fa27c5c685123626b27accf8d07c60f6c72c84471f163a7c7ac4fb5802e272a74fcac71d3e3ed27acc8d30d7e1b047028a2d13d629a42088d37115619f47ac4fb590e22b427acc3411b220f9c46882db1eb13e2e1ed8e59075a3e2a7d9c0b701c93ebe00b89d69f3b3d3457f4f8b9f3a30964698341184a30047d98e0506823e2c01c8385146930966128faf1f6721c45404faf9c0a3e2c7d6c87914893e767d786391a6e198c7ce8fad142e30ae61589f29f5f18e469b86631f3a3eba7d8c08505613ebe6128fac9f171afc3608d370cfa3bbc4938f8b17113b0e76180e49f5b0d042088d371c0a0fa4469867d0d823e4a77ac67d1de93eae10482cd05613ea643c8ac69f4f001c0724fa58b3a1c12283c027004a141c0994fa38a7a16fa7d0c4d30ec13e7e2f98b349f3b0d042088a9514fa3c6c54680a301520d8c06885f70956134c53c879b0a193e6e26985ee9f3336447778f97844a2e927cac4cd0bdd3e4e1a08eef06c6246c05b8f9192a605b27c7cde50be53e361f18f891dce2d727c4c3e307b639642238f889f1723441a0841106020f9a7c4c3411ea3104445583e711a21f347a3c2af1aed3b9e33c8d3692e31afc7a3479392623d445c443e387c625c457689f114de2bac44c87931dce2b723c9c7931f0f31bc5744f85900e2b9a7c1c8bd117620045dd4c6f90e22b7a3c9c89915d629b451889ef15c62af41ed844718de1e4446888d30b0a1b0456f8ea10f26089c1178813122324c45c48f151efa177c2ee84bd096a32b406b890e8f2729b451889ef1eba24c45c4891f0f263e0c55181f3091210242038f5501aa17644884f838252013443c828304be2b5a7c0c4bb1e8b3df42ee4c6f94de27c455e8ae51d42234446988050d6e31bc45d88b9080636c45dd848705c60ba41968ae710ae216c3cf8f449eeb24c45c48f151eea3df42ef4f7581ba03547a8ccad0962243a488ca0910da1d2c1a6891094131ccc398890e92e30f8c4b88b5d16b6283454588991412)) (q (ReplayFast.packedGroup 6 0x2c32842ca8b002e00544ed4ba384562e8a841c4210fb622aa83ec733068621b283bc72f0eea201c83b876aa0f300f483e50779122201c467858120f200f44689077039a1dd439787cf209224744cd87470b02420624984e8a0ff21c454a507d924e41ba83dc6090bdd41e640387750e5e1f3c41884fd0e8d41de1818c5aa0eb21b41c283830e6a0414839c107171941c60eb811ea0df1604836c1cd171141ae1c28303070d41a60699067868a0d8a832c4af174930f62f985f5036a30f2831c4cf201d418600b80190081417e3618c669e370ed478d505d805e00cc2fc505b8f3e277a051c0a90146143453c50598b8e192282bc0c901f93fe647e88bc917f23f434787e5117d2fde0868bf71dde2b3c2238ff8a0133eac1f34ff99ff23fec51689eb14d2104444c83411a6e409c3408683124e22641f49045188e071c5c45007875e03927fcc9eb14d2226437a8ff911a53fd610682369ddf2fdc0868ff51ddd3fe62088899068234dc45590271ff20fa43ea81951f152f4e1118bd29f6f03644894eef9fbe111c5488a131f6e0eb420888991a6e22ac34086831dde24b44e08ddf0fb93ede1d686f51522284c20888991a6e40247db4ff9882222641a090071a6d3d1e1f38f4711a13fde2ac8f35925a3fe25fbcbf71fee3cd282ac325090d414e1d78ca4a0a3042c1c24ff79fee2fda827c2f10869413628784a309b1401634585f2927724ec3634bf791320d048028ad314d228b45688acf088e1014469904511a2311c4028bf7159a1fac78ccf190f892fde2028341195e0f9c1f4822b04662fda825c9a30b5540161d69004a09302a40538834a08f02b405885ff0e51411644c84592087203c4684c358ffe30d2820cf6304622a3281ec1ab0e591bbe81e80ad01621bbc396503f8d3e17ca81ec0ad01621caa81dc68f0d9a1c9a81cc5ab206701ac4d350059fbe40cc802503792562e244da86c70b8e249c81ac4b70cda17725fbc1c717ed40161d6889906822d9c52a8a91088e10147779005195d40ce2239032a00b0fa480283e6a067101477850318d3e3e6a817c61b0d163e6a816d027205632b433e87d5115140ae33f8415115940a66838ef51959409e20990258fae22aa811c2fd060a0a1280ec2db115504360868c6f203940863318ce6a03f0ee40f9848c9fcf0d1c1c28eaf0b9602d405e8fe70bbd40760868ae91d42043455e8aed088e2b7c43c8fc515ad406e39b825b0ed940662f78fbb894a3e362ae84d89da7196c647c3dd0bed0f8e2238f88821b020c56a810d075a2d741f18ee716710f8e56a83e316de10441a083630ba6323c0688d370cc617ca1f1cd3716ba0ed477386691f763e32086c08307c62dc4769810ca02b21c45a34f71924624a2769cad5080a23e45b5832d1da62b527b4c1f301c93b4e5298f68821b020c56a810d1ee10b3637f81c10e0d04360418b7116de04341f182cd0fea32bc11190151c17382c76950178b4e155c4184f4984463d2280ac2230fea0f6c7f58db11da71d7c3ad88410f3e2e1c26b4cd78b8e1772086c08315aa2dbc1da8b7106820f8c16684051e362d94657810d1da621e4581844119ad3b4e35b840506820ed41b180d1195e088c3fa8a9f16ba288474a86950cb2196c2fb88c10aba069c03d82e3153e28845db88411da504360418b5d15aa2dbc0868abb168e183c56a8b6f076a101478d8b6506820d8c06885f30bea198c26980570e0207940b0815902320f4a809cde51b713fc60f8819f0e0104361da8405153a287c1a08cf503e632bc1b187050912291c06985510882111413f8ff1026a251c086501181a217da807c60b0bdd403605a810a97bf088c5ef500b8c1e17ca76ac2fb050936e634a85f2984b182c2f9408387c6020c6128acb1b722d6c8058899075a104445587cd1d362fbc5aa82231da9402e61283e3010636e44824217842e0ac2804c341200f18f41f44db995960f6c47c8405075a36e2802cc4711a208940e3830117ed30966128f350105400e2ae865ea0031d6c3af87a309ad3aae1d98ca4984b3aac0418899088e0eb46124fff89a617d2194c3290fae20ca7fec5a30a093a160548e849ff327043ee4eab81063cd404183e31ff23aaa7fdc89911a53fe647c8ff79e823fd62238edc9fe71f0c45886589fe30ecc60e8eef124d3b762028edc9fdf13842544fed8d6e196a7f4c40306c53bae775865881070f8c041889f12053f66269879f1faf1f8c3ac4f9d928203927b3c2e30f893d3e3af8a430f910b3648383e2831f111c7b940838106063c5658b59076a3f7c7a783410d6e2d6c34a865b02c622641664f4f9d2a21e47e38af89e330abc1f3418f9132063c7344eeb83b6197a5b9c7050aa21c021eec1a5019603f20c7c08306820f6c0c78ad116da111c7b986bb169e2d0c35b8f9d156e0e6c3078b72831f020c2e988991dd61aec35b808311320d040c78ac90d2a3d3a0c7c3dd076e1afc36086bb0106174c44c84471e322924542818e9e331adc44c83410d2a196c0b181329d8300f401b8ec114792dce34a8d930be6196c06881a50196060c1b1808d1ecd0f76041834107ba2b4c5a283b510f22dcc58043dd9e321aec1a083dd1d2a2b2443c83b515ee2dce22b8bb087bb198c35b889906820f6c32d865902c63f5c1da83dd14ca2a0443c860f14e217bc2f98dbd0aba) (q (ReplayFast.packedGroup 6 0x4c008800f13ae2f242ef80e1070a0e0c79c841722b2121438086c122a9186643a8a2113ea113438d807303fe324c4f4833f073200bc016916122c6003c008801321fe27944fa88751442113438d8a0d00e607fc64989e9067e0e641a989e313ba00bc01680230c32185c4fe83850206055c1e9916511aa1b0437c86bf0912123420b8deb1fc945964fa844d07320cfc1c182570cc61c6c506802d0062231c408916503d61224246870508060c7c2d488bd11820a9c4248a14a2cb27d41cc833f1c02113438d8a0d1926278c4ee80231d5e2e2406c8f15082e0d8a8b1c9f510ea28848afc44d0e362834649833f0732278c4ee802322be37fc46988d1188e1be470084891712105c78a51619a7e05628afc33f13c627745e48dff11a2311c75750ff90ea288438d841b21fe327a8aecf710095456e3078da0a2b321f438d8a0d192627a44fa833f07320d4c4f1802f005a008c1c28383091a040c0f5815902ae185c1e989fd04f2455400385cb01b22f242f083650cee12ec494915792be08da8aac9e313ba008c08589471e2a249c2588263121d44662c0876a9f031c6c5068c9313d227d419f839913c600bc0168023070a040c0ac860f14020d841b18489090e3ce416980b503d63c544a3810a9e731c6c50689f5073212240f58487192627a419f835313ba00bc0168023020605640ab86190c2e183c1e989fd140209e45e4810b128e0d841c1895d05a6081c7c082368e371c6c88c8a208e37003c00880130e36279420d8c9313d2289c30a89f5067e0e64017802d089a0e14081815903ca122238dd1191442003c0098011144e1c6c36689bd112e1adc61989f48e3727d488c8a21089a324c4f4800f002600445138615067e0e64017802d22aa23f40108385020605640f2871b0912100c30384e11182318479c515593ea4464510844d192627a400780130022289c30a833f073200bc01683850206056430381e509c2122420188bb17fa1f945088c610041454e18887c4a29721b446887650705450e16187caa27f0c6c23c5119801e004c0089144978b0b0c5e250fd867e0e645d850f98836121a7cbc22d1f2d36ee20c8dba996b0e642208cb4a19f0fec4e241d183a2049a649c9f52232003c009801107320cfc64989e5228628943318d929927003c009801113ea0e6489f89d72296283488c8663067e43f420c84170806278c4ee802f004622f446088fd11e61f340108a21192611348868385070644b40828a27218a280406f8365040e43e48a888631e7217842aa90cea2a3278c4ee914d91a6311c49d50f9a1f23ce287ec33f002600440078ca521f944660098011001e453450080df2232452c506800f0022004c4fa8399067e4534500914313ca1a3c06f812900e632942ef8403080a218c4e28a270d9a196c0bf81fd22a2274c308903b10ea23f451089d9004145466b68feb142145368a58a0d002600440078033005e45344de868b0bed453600780130022452c506914d13ca224c653514f858610028a6c69f1b25452e0098011001e44fc4fa835302520f5419f8399005a00c40f991470706123412b831f0546452612f89caa28f003c008801313ea1134510914590ea289a8a1c41b194945064388a26a27f21c4502513d8f9e22ba89dc23106c944e67be8b88a26f00cc01887730eb944d622f83850396234a899c7d91e2215544545131816e05aa897c421204944b622f8107070943fe87f8a0ca2571f8c01980310f421d82894c6950bed261e48d8986a1f3225c2e390f8a24f1a044544c938ee600cc0188789192544963738658a05b2254816512399fa0de2890c39705453cc62228f30a23f226422d8dfca23b0edc652511b8026004400786630d1e44664de91178b8e177a632c80d18c944562468199090d444e41a84810e0d444640686bf119d443e1158f7ca21b0c947008832a217102c4555109882222aa883c5a90e0d4336019803121994416119841706c1440e22e8e0111a1440616187c4a1ff004c008800f0cc619e487ecd93144943ee44c8d40a1ef43dc45450f990da1cfe39f85e0a1ef21b439d85dca1eb06fc5d750f39122329a878c79104621d22877cebb21db256c11a50eb8e621ccc48650e9865a0a02873c25f0501439604d84f2a1c70cb4870c8071065437e20d88aea1bb219c2f050db8e52222c3924d0184be3402529c32d14a543660b0815d03a207fa86bc7e50f8543561838baea1a71f3c01050d1897a433e25a8ba4a19b1f343e78f3aa197163c32f50c983b211c2863c7db083a22ba862c6090be5430e3f787ed00f5430607c8374a17f100c1bc50bd8f5214b285dc431086601ea5f6c8bb117210c42198bec990322ec45c875b036a320285cc42d085e36d403d856b117142de2b98695117a22e4216842f0ad601ea771c5c71dc542d60bc865ea167037c2f050b18b7a14aa857c4a309f142b62de872ca15708c47de50a987f61004171843ca14f0fec1718400a14b073c39250a384961d6a850c32d0f2e20d284fc41f03da123a84ec38520d6112c498509b915622a420f841d0aa240e284cc749212f21a41b05095a00a1a2c1ee865b14b6197a848c69f117222f4178909100f6159c849c7230e5a07540fe5091836240fa847c46707f142365c8889b1619422e12587ef0fda0dcc1bb81b100f5422644a90879722) (ReplayFast.packedGroup 6 0x4e0eb8120802320f4394400f801e004c0088023144d3d0e20b823306d13ab63318ca69b270c9c117828094431b144694a158d1e22e2508d0770041283633785dc940b12bc398874a94030c7c24349f5922e16ba4f8c863114217724f6cead0e8d27a62288bae804721e401149e390f2289a4eec7350e6e244a376c6590bb3165c3e1427d837e0704469412d84e20c648a94073895a1782019c34510d900c61e08376805b0c0c016402f8422081c1b0402d85f2121a011c02d142a00cc5088023225627b2011c07313e200bc018803314220de4201914713ea1bb44f189dd004644dc2438489064e0c8c12f838310d20e243b7876d037a42fc13e8583033615645d740338026004400791470dda2884244812d13a6281401980130022003c30b8611139e07cc506427f8696172c436412d80260044007903b13ae1e3c09685d904fe12e439787468bb3004c008800f2076275c510812d0f1e1bb48a3848705a62fa213fc6ed228e004c008800f2076275c5108487025a09f417c878f091200b44f180230bb2066c493897713d20cbc500827b1e8509f64fa80130022003c376914700e627c41c18e9110ca27144558d92825b004c008800f2076275c3c786ed228e27d45108489090e01cc4f189dd00460b5c096819b0ab224a4656895f04fa0e241c181bd10d20d2c1a48913095e1d2c11a827f064614342848575126109f64f1812d0ab2008c376914700260044007903b13ae288424382d70912066c49389a512ee1e3c01682f913d20cbc500827d0976143428486fd13f315d42d7412d8dda451c4fa80130022003c81d89d71442121c16b878f091201cc4f8802f006242fc2ec84b90aa61f6428689e504fa45244f6837713f20f241a389cf025a0e122ecc0130022003c51090bf0dda451c24484870bb227a451250bf93ea004c008800f0dda451c03989f107063a4443289c5115a364e8a489e493d327a417c8d9293d300cc0f881ed141a187c4f44d93805e00c403989f106ee00b481d89e30046249c4bb832f04f20f5c8ad8a048bb3004c008800f2076275c3c786ed228e27d4510848913c6277401184bb0bca17740cb886b0b9617242ec89290706081c4894a2180e627c40178031217d27f638385770b5900b60098011001e00cc0168a0d13fa274c3088a0493fb004c008800f13fa27948a386ed00e627c4017803109f60ddc1bc90cd0806121c8a588ab065a198c44889ed14420f246c9511b8f9e43724fec0330dda004c008800f005a28344fa807313e245244fc8347228e0e14017803106ee0de42018487065a27b41e489cf144e182450084890256446c30889fd020a07b41958e9104c6454443185c718260fa44de8a2102c61b4432d515193c6277401185df0bc215542568ba4a1bb12ec86e8caa805b451c4fa86ed00e627c4017802d00624544201848709120c7c19681e503e627b44f483c902ae0a8c08182570711364e81d803310ea364c319514ba19a22ba82ec82f091d40ee019807313e200bc018888991120dda50cc4031f1100ce03989f1005e00c41bc840313ea003c008801314320d1c4e2914913ca2194456807313e200bc0188379080600ca79dc17f0cb500ce0078011002601cc4f889f514320d1c4e2914913ca198c82e8a010d021a0c0198a21089a219437689e313ba008c45588d1188e234c244848705fa070416b8bae806728640078011002601cc4f889f5068e27148a489e52076198c82e8a010cf2283433789bd22a2100c8a3800f0022004c03989f113ea0d1c4e2914913ca219445587cd0da200cc018914b1e75454603989f1005e00c41bc514b801e0044009807313e227d41a389c52292279443286ed115612243e781e5142a23dc3935149805e00c4891c42b06f140ee50c886500e627c401780312245368625a85dc9433451c50c86ed80e627c41cb86ec9adf19bc6b74a1993ea0e0c6d091491431368643e89f5070a0e0c12b810300e627c4017802d00260044007803106ee0de42018489090e07940de831f1bd605644e783d7025607cc1538a27141a3684500915113ca10ac88d89f91b4228040098011001e40ec4de85c71136452c8ac503b806600c4366903b0c0e1c9447e88b30a261d7c3d85151801e004c0088a2722aa21d4510889122a145562e3866f0bbd452603989f113ea00bc0098011001e00c41bb83cb229101ce0398a04a19f16a441a4eed882e3bb27f2c44904ca0e0a7c0c41706c23ce61698486818f03640634c9388321c6e0f8848880e727d403989f90882101465a81e51f0101ce4fa80130022003c64989e90e362834039915b14023f940e7817f137a19948af8c9313d21c6c039915b140227d41cc8a0d17920cfc6dd81b9070a3ce41c14fe593ea0e6419f8c9313d21c6c039915b1402004c008800f141a36ec0dc90cf087e078423581d3070a0e0c5108fe5112e26f432d866317923ce679c841722a9433e4fa83fb0806433c8afc44d22b321d451050cf992627a438d807322b628044fa8399067e28341b180d906c206e44f18023219e0e1424381e502160b4c79c8f15128d433e4fa8399002600440078489196a100c86750ff8c1e17d2039cc9313d2004c008800f00e6456c5124fe5a2be27d230cc67921e501ce438861922c6218c4fa88751442113438d8a0d00e607fc649833f0732))))) (q (q (q (ReplayFast.packedGroup 6 0x182453f83bd0dea288c05089e1097648e4917840318e629bc2158a771132111c8228c470912121c0e0923d83da0cac81b52398976299c3e688b321ba1d3c06880df044648e291dc22317d148e61bc8a6ea46f151432c5235816202b490f87290dde17ec5415233901e2e22918c72f195548be90f88c0a45b487c90d86b7153e196c0b187eb1fd6100c9168805118e23343e282af07ea0fac53b522d953e023c04890fb14ee0fd4915c8250f8948a622392279132304a912c6151505487605880ad243a1c92911c0df18e63d241b4522181be299a90fc68f1249486e90d8a9ea43b1b34541521b952648645398c57889a315a90cc879150533362158ccca42f1e3c5f55215a0ba1c12909c2db1e1148461bb80c91b5931ce1db8ca501be31ca907c2d7090d483647988bca4171f3441588c10806121a904c6951249481e0c083fea40b25040714e0d88460da46db8e0ca40703b431a5201832e40ce81985aca3ff26942d651fd830229da8fdc66f115147e60c0865ea3ef09dc15351f58bde29fa823ca830dae411a8f9c6630bbd3f6e1a18fdaa3e3117440788d4a3df0d2412c8cf8a3db05840af80c9024d47ae3f58a9aa3d3196c75c51e78b5a1c128f2c0f90be5478e3a5886906c9478629590af0a59477e27c84a70f854776045896904cd476e3f684cb0f86165425451d988162bba8ebc42b07f13e365c38f8ca31f218c33c85dd179203848c788aea3ab06cc64c91d3803a03fa8e8c2c50f9147261bb8373036247228e7c373239b109c214807aa3970ddc1b9875b0eba06c42b591c985e201ea8e3d08b0eb52f0e3dd82ef178637025dac2c31769471616183f906361f12821c2fb2085470e45488ad0faa105465651c187f610040da82e300f546fe1e583cd00a546f625685db06d20d8c16d820b068a2e928ddc6e302fa196a8dcc56d036a01ea786c5cd1e1946de0d18182a36b225c322905911a615fc0e280b703220c1c49589351712254c4898a0902d646ce1a6886ca363225c35d8cf10bba12f425d905911a625c437f81c5060e2e7a8d7d1ab0d4a36cc62691ad885a22ea751c64f0c8a07140ca8ea2a35722f445c842f189946a65ce84331179469e2fb875706f146962de861b0e45468e3ec8cd4a3433bd437f87010b3a06645d7519f94e6005c00a80191439467634590c4a33722b48ccc6f90911465e4688c4704fa0bf45c45195805600a43a7519384fe0d2448951918762329c20d90df179221946db89f11b76463e16d8ba30aae3cd28c6c73d212d462e07980fb0309432e865865aa313299c00b8019002a273a8c3c33f1d49461619f83990705460e33d8700a30306c407e517f957a2b5c51f8ad8a2fb3f14584517b8a3632628bcc89b10d945de1958bae804708cc01151759182100c2474bed8c2e2a0a007c00f17d942de00790b6a173003c85c50bb801e42ea830c00f20c130d60078c34a187003c8614e11801e3842845c00f211532060078c80987b003c61e5091801e424223ac00f08e93e0e0078f829e4f003c7934e79801e39e264dc00f193539d60078e749d0f003c7434095801e025272ec00f1cb939ce0078e729917003c6454093801e024a020c00f0081025e00780968087003c0214045801e01126dac00f1b6931a60078c689b67003c6d94dc1801e3702709c00f1c2536b60078dac9943003c6504c4d801e31325ddc00f17752f9e0078be680f7003c03d4bb7801e2eda5cec00f17392efe0078bbe9eff037c0f990bf1e8604dc7bf8921009d45ce0da81a907f945c62b584d8a2df188c0ac516d8aba151a8b5c2e9067545a61de8f88a2cf069c0c1516585c61f228b0c69f11fa22e28afc2e1058d456e0d48184a2a30e7c693506d8aee41b28a5c00f136e1fac3f98b9d086645444ea914b0d5236cc5dd81b3144a276c4de837506f2352412883c9139d4546007915113ae26dc5ce843322c2003c3f589cd136e2e7421987f10fe61f94022803f012e456c33186a91b662eec0d98a2509ba170c4de837506f2171c12882990bba149c25d89d2a2b7003c3f589cd0fca00848a889d70f1226dc5ce8433031a1f3401a89ab131622f447989db10ee28748af883110661e3479085a1064a0cac656892d22b62584517909ca2c7407c4e75161872e0ef41ba80f5139d452e8a589e393c628728a5c00f13aa26dc5ce8093012a0df48af844d08f238fc46889c5112e452c621515f801e45444eb87e500421fac4e689b7173a1f348af83a5086622f43c4818d006a26ac4c588f313b62fa4404822306f2034407a80fb139e28940f98cc1101604c40838f54a2bf1f94010880713a9456e0078789031a010401f8035131620c4419878d0b520cac4e589d31d0a041c4e78a27079203d430b815ca2a3003c4db8b9d08661fac3f9915111de22f48acc1b322a70dd41bc83cb04a145460078873143a26dc5ce84330fca00843f987eb012602544ea8479089a45441ba81a518863c3c4e25151886600841e683cb139e272c128832d06f206cc45e88fb203e276a8a5c1791379452647988b8974712f425a8ba2a28f07f4394512b8e5e44dc8958f5d228d44ae5f48a372255451e7818b8905020b5c4934f5d84ba3d743b65137845e44ae1138ba4a19b0cfc43b8a1ca17f08ac1a18364a077012478e89f90a11048645588610e91008e84184211b6d) (ReplayFast.packedGroup 6 0x4916046806d248a006c1628182a48b023c03789b703020b1a921c6bb1911487625384f2a437084c05880af10ba21643f28902a1ab435454b8a73089a023c462808d08f202444688e3b11aa43ec430889715361adc53b8eb90bfe196432d8545030226dc16291d707f23d64201877722a2088c6588220a1ab24945498a73089a17fc4688891153623e4607492594e6201c4928a3b98362a5a492c827089a084c54588c510fa0e943c489071c76235454d85ff117222f43e6840310621bec24446ef901e20d2300c2770545084e1098a7f147629ec30d8925015a02c439290d50122023490e86f30c021bbc90d8a93042629fc51d8a7b0c3624940588091243a02ac0388e550a56151c72d521b842629fc51d8a7b0c36249486a8a9f1f362a3c90d9077153549063e68baca3eb066c2444c2f81a20d8c07c8a6e9477435454f921b153628ec53b8895124a084c53f80b1015a2a0c30488790e4a29cc35b8e62947728ec86a8a9e9477486c54d8891147624941098a7f016202b45418609185e1c928c5c41b19ff0cfc1b14c9199220cba51dd2410dde486c54d88f7153e22441098a7f124a023c0468a3b0f9a38f44558a6f08062a0c43c8609218a11e490e918b07f528ee4028a3b042629fc27d87c31f1a33fc492821323e928ee920821314fe201449280910fc62a0c304921d147617ba920d2411a9943561098a7f1506182486a5241900e2a4a722c4cd1c894896163922a8ddf084c53f86ef19ff18245414925842629fc34589248427084c9128cfea47b107c91cc6831159446e20e88ab05ae123a6f0c681096e177267fd11b153e486c54d88910426174c05880ad0156023c046806f00da024454185ff243a1c9475c86b70cde171c91c8c3311a629cc08c83c302b210f46f08cfea47302b40558bb302c147f605680ab00da05840af80c9020146f61d28388a2ef0c948bb51b58fae0cac419511b84262a0c30a90d5816202b454185ff0dae1c92823c7e3151d409687b84c09aeb10fc6bc4d5590e611e2662c88306e931ce407845d1c7527d68cb848893731074812454b848a0de2190c8131c75084e5418d0b14ce084c54783bd1506486c54d8a230142023c04689e10122411c190854b0d6e1b5c3668a9f1d7219bc2e385df0bba233c25a91b48a97411c19085ff1506486c54d80b1015a023c04680910e4a184453d878f0976152c54f89b90fb21f6c6398cc5242e27d475c8d1f8cde335a4fad21b15362a0c05685ff01621c943088a7b09761f643ed8cc50f9e288c05089e10cb619640b1854513ea35b42f08683114e21ac2e485cb1252244c1028209136e0fb48fe49f5a4362a6c37a80a113c20374035892d134e25844fa8f1d046a081410589b710da06042eb8d74998b219c3988733198a17824dcc4bb0f1e32ac86e88ab11521d3c39887330d020b64662454ba4362a6c47b8a930f9e446c65588ab11521cc4399841d0d023312190c5ff1506486c54d80b1015a023c046809110c2224c4488eb9153e1b3447b8725152618443e78cab14f5084e541921b153648fc53385ff1506486c54d8a23016202b4050808f011a278404882130c221c9435b86d70d9a2a7c75c866f0b8e177c06e85dd1ade22a482c8645119e234c2a58d54842729ec53385d31a3e26e4046808f01220c848238a8321aa084c75c8d3910fa17fc90d8a9b00da24046398a6f0cb621e460a83d706ea032c07f4c73944602844f0841b18e6329c5c984b70d0646f2109d21b1536171c33785df01be29bc2ee8d6f115212ac25b84ad05ba1d643af8cc50ee6088c1258a6b00920a0c109821110d9435690d8a9b14460284047808d13c2024435b86d70d9a2a7c86a8eb8a08f17fc541921b1536288c05880ad0142023c04689e101221bbc39490470c221adc3668a9f14f63ae444890d58cde171c2ef80dd0bba35bc45490590c8a233c46984b71aab0b740e2857f21a9347e201832114ce21f42ff8a8324362a6c2e980b1015a023c046806f00da02446aa923d247235bc4568eb90d061a0436687250c2229ec9208a6f1a3e2a4c21d865b10f230540c08a7314d60f5c6d687830092097c11182829a3f17fc03888270cb2151426b8d1ea483288c05089e1237a31ca91cc403247148f6541921b247e2a6a190ca8324362a6c1908403247a48fe4488d1ca47b1f3491cd21b11562a6a190c3210fc62a4a91ac89123f50c8653387cd24360c845418a9b245f21d454f921f900e442e44888cea13f225488549b994ce0e5c1db83bf14de29ac125837286432a0c05685ff01621adc392861114f61e5490d8a9b0dea288c05089e124460c841de921f0d9226e448e8325213e20dc41985a5060e01ac916c41d090d487e0e581c1026204d406880df009229bc535824b06f10c8654180ad0bfe02c435b87250c2229ec3ca922324362a6c37a8d2b0d0619bc340921f0641488e2bb85851061487e0e689b3900e38ea190ca230142278436389b31372249c48e8321101e20ca90dc6f5016202b4047808d0122487c91a88fb11fa23cc54b8a9324362a7c35b872515061854304861114ce29fc53d922f151e48b475c86c30d8a1fac7f583bd144602844f08403244629bc2158a77088e4114244923d090d48be91a88fd152623ec54b88f3153e02b490f80b124361adc3928a830c2a299c3088a7b0f2a)) (q (ReplayFast.packedGroup 6 0x201475c86590cb6129492287c4947724945478071011e02340488f5914761e845358a8310f229cc69cc44d21f928ee4928a8f00e2356c54b90470eb6088c54185ff10f22304539840322a101c669c82131a1601c493a92091172306c4834071924a2a3c0379275099a342c04880711aa6151c5e78a3a9aa72a4c54d89b70fae1f541098d39124a2a3c0379275099a2a7c6858a8b0b5228ec40287c5248a47a46a94a3b953628ec54989b70fae1f5469c8a9f04262a2c2d4806f095602844f087951c76113c8898d530cfe41e42825275811e02440378d391a1601c427d84d7104a2e1a935c4e51711330e0f58cc29a97249454780b1015e352a932cd0b0eb5491e13e91a0a47f1aec33486fea4670d841b491eb868a0392377d0430ddd33ce1d8841b19e534760478091153e20943e292470f85346602483b9050d01be0378925151e342c3ac406f80de2a0a685c9251a162a3a679cdb7115929be1dd8a6a80df24945478cf315261e743d08a9714d601bc1d48d1880df33cc5499047124a2a3c3d08a6b0bfe1dcc68e8a6f0ebe088c8f5887914e6097c1418875153e01bc4348cf880df2494547875f048a084c545808f00de1db43b788050a021f143e182c7248e1bfc93a8a9b08563faa8f5c925151e411c3af822314ce0124141825f1a3134766798d1d1a31442600d80fc97bf2f7c2fb5047924a411a68ec925151e2a4c3d08a6b04be0cfc67c8d1c9a171f344db91ea99e7342c1098a8b10fa16a441385ff19e61f3443a8a9f120e22e454d87d50fae209c2ff82131516023c0468091118a354c35b86bb1d721964923922a9aa7084c54588912222288c05089e11a0e1c14467892704fa48ca679c213151616a43b9928299d7290c3e249b799d6084c5458d53136e29fc33c8d2b115222bc54f886310ca33cc2018213151619e44928a8f0bbe03441bc8223049629ac43b8a7304be1e14140847d070533ae1098a8b1aa626dc53f8679124a2a3c1cb88af08060dcc1258a6b07760e846758a969aa70244047808d1eb226dc53f8213151619e486f4d43912a4422694c0df073a0d8a4dbca3b011e02340488d431eb226dc53383b71a5249945c94d29811a023c0488213136e350c7ac8925151e49fc43e85f70be6134c31a923f0122023c0468d4324d530be35f8c66936f24945478d2924fa30bc11f89b701da354a617c091011e02346a18f591a5249f405780ab1aa6034407689b7185e0a8c1358a73067e0e7c6c24c2f872e0f14539841b067e30ba6a9c091011e02346a18f5924fe354a6a1d27d124a2a3c1258d43250b03e46a6c3c906ed350e9428d430bde198c6a688a89a872494547927d04964a14943809109a631c46a688ab08060dcc1e08a731a862a0c30388750d6e30cc54f4d4d91223532943c5f306f2198c20188aea50b084c4928a8f24fa092c43e928509a617ac31a8379080648fc455528584262a2c4928a8f24fa092c43e875d0ee61e843d38a9314f64a1431a4d2984262a2c93e8925151e01b400e84cd150634a42ff85ef0bee403c3078a7b01fa092c3ae87a115264a162d492839062201c68e527f8cc6437a8f4c2131516023c04680910d6e1aec2ff91e8a4d749ac455527d94d649fc93e5281889a461293fc925151e1e143c38a971ae629ea93eca6b04262a2c05089e118362a5c90c8a7304be0ea493f8d010ede1dc445588a910d249ec33e867f070e0e0c49381c924fa353293fc2131516486453983a904be288c05089e1150621d454f88911a5637fc455867d0cfe49ec493927d119e38ec22e906ea4fb288c050881310222e2293dc2d905aa0a0293cc21d04a1261e4c3842498a7314c292527789ce1daa6a9cd530be549d61098a8b0cc619e453f80f90bed49ce16287c4a4e321843a3526f81f20de2090c41b04620482936c6230be5336e2208cdaa4d7106c7ac52698f9e3412933c489091e0bec197526590ca0244047808d1eb203446c2526381ba48f4930c8630bbd249654189251a3937de6fb85dca4bf3a4453b525d883a3304090525b8e66081c3a45259902638ec1818d02a4af088c3a45255803a03f2929c6791a55494685e90af0a55491e1098a8b011e023404886b70d763ae4923865aa49f0b5c16e848ea49b15642a98706a4970b541974fa58d7e3e92924c9210099491e2a292449a071cbc3b64925a432249210dc21b04a12496539892514d6340c76f50d58fa632b276fc72f0ef62f426f3c7e51181340e046808f0122084c5458a7324863ae46f38805124a29ac1d0844d118a11e4403825f15261f943e187c50a8a49148c28e911a0629ba6f3ca9b1bce41dc5494de7842629cc54d8de71122113446280b1015e35e442c885b10fe240a6f3ca9b112229cc4928a6b074211341098a8b144602844f087cd1a5622ac6ff8c33188e068433e86f9083a3b7c2464925816202bc055808f124a2a4c86a88051bce2a5c3d5885d10b223e43e68a9b1c7a29bc1e5921b855609dc05780ab055a086c1554de784262a2c53989251526435440283a510fa11344628a23014227842ff872f0eee2044409921b0f5a29ec6f38a9b1122468c6ff8c331262466c20e841f1959379e046808f0122084c5458a7324863ae422688c508f21f943e187c50a8a491432d86b71866219444c838514ee040c1628c43136e3d640678de707f5) (q (ReplayFast.packedGroup 6 0x1d2459f529d80da005400c914aa4af01b48d492a3173a06cc45b87e50fd61f3494e929710c23a645878b1710de0de45ba9256a54701b48d488bb086242ec215855f25464a963e487c3062a0b1a951c06d254a4a7445d842b23524a5c74c8b172176157c2188db3036a006c0c487c90f860c5441092a12546080c43a887711ca048c0f152a380da4a7445d842b235210c485d855f0f8620143e48315015e36d4583866310c64a8c5d98376a54f21bc58952a390c20f0c1e683c925462bba952c06d253a22ec21591a9252e3a6458b90bb0abe4a7a951cb1317da2b02950c06d002e005400c89c4a53b46a494b929ca53f239c3e1529d91363ac494dc87516754a6618982c6a52f01b434c869b217638428d4c06d235222e294ac06d0856384445e929383660dd2948c06d09a63e6c3ac875d1c9615b4177807aa51f01b429e807b0d224a360b9865aa51708fc73b52898e4e1ca430885c0a36333c433285c7100e46c273fc1d71cfd213e393884f0e494a1e330928387ee1f2293fc1ab03f949f618d83130f8949d60f0925e9b1f1e3c6c75265833a249a92fc1d90cb549460bc83fea48b0af43e2522f80a20a8a910c89b0b8e21b290ec25f04c608d290dc41d221b0cac2434a2f995a24a4498895f145e4432602c89508160d1c61d909f14fe3a441f483e70ab20654656802d041e301290cc0510c6144c63268645038e44c2904c0f1019d47f615782f2a3ef095c68151e9823a024a8edc1dd019d46de928919380da0a74029518f8b0e3f0a8afc10f012544de0eb80cd236d41c6411881b15da41be83b8ae6a0db0b7c19c5061818605aa82fc1eb1d09411e17683f8a0570854158502780da151429e8179030201ec5e180949fab128c64b4fd38f52189c2914fc195b20d1c56b4f7987323342793cb11161e49a45604f03961e08c45604e4f9c9e2afa780c1dd08e13bbe33086590352060a776c0750d693a5e58887cf161d39fe06681829ce32b5c5518ad91cc70e8c2208fc09ad31e2c25d8d689c171de43ba8b229b7b01b400a90609ae71cbc6b94d878e5e361a6b9c76b0ef61dd45674d719be62cbc3378b48974f17241158ba69ac3161c2ad85c29ab710e43308659035215a435a4d4b836210f2693c06d002e006400a89e49a3b14a4295856309b9343e18c809180da0242685c7cf102e2d0267dc35f19f52ffe13c8bfe97bf23145ef408386a6020a357c06d034a01ea355c6ab00ee1aba67dc027231d3156434919298371e2c65f4bff918a3bba5fbc029226d2e8e0148ba297db1e145e84bdf86a62fda54fc8951fa92a6e3f18e0a810723140414a9780763c0a29ac53523b52a4e1ed8e96951f0eb47764a8b912a40aa53fc895204d28de3bd8a3694f7165c7384a738f3639fa537c77b1fa529ae054906c94cf225c82f4a23807a41ba4dbc8991cc5249644c8dbc8c0b182481f45ff90de405210bc2d1042d084e1888f788163163490e40af843a457a056c0cd20e1004e0668012815703b406740a180da3152048c0171e4d01be33c8a8a80db17fc0378a7b124a2a3c03687730f461e9c3cf8a9714d63a84549832d1a164864539825f0502088c3af84ab09a6146c537408f803e093a046c24f0ebd01b690c806f14f601b40468a7f17da0282046c091011e02342ff8f5914e60e6419f8213153601bc53d8925151e134c9048bdf0eb902862ff89b707aa299c048808f011a3d645398399067e249454780af0156037c68782230eba0ab425580a114d501b64db8925151e01bc53d8bff016202ac29684ab14de29cc048808f011a17fc7ac83990a560cfc05780ad00da42bc51183d50c0a0564068810106ca006c11191f694df0244047808d0bfe3d64539839914fe29ac1e980a123fa48824dbca73124a2a3c5378925151e084c54d8091011e02342ff8f5900de29ec6b98a7f067e0e644db8d0f14cd26de4928a8f00de29ec6b985ff0c5a47f41e78a6b124a2a3c6ad8a93065a0244047808d0bfe3d641cc878121cd084e048808f011a17fc7ac8925151e26dc20d87cd0eb6088c109807114e52a2e45689e190c61772109c9b70f9a278453f8925151e1d6c1118213151619e4048808f011a17fc7ac887319e62a5a537c22324c9288e4928a8f00de29ec3d380af0156023c90d49e180de29ec4928c63151d0286048808f011a17fc7ac82131516288c05089e10bc2179443586770cf63c041b245ff8bfe306c54b8a6f0bfe0e5c0378a7b124a2a3c05780ab04961e9c1564a83887e234253bc4571d2117fe4928a8f00de29ec90c8a730bfe33ec54d8a830f4e1e7c5358a931a1629da541c925151e342c8518a6b19f62a6c2ff8a83243229cc43a88c1153e10ac226825f24bd33ee541921914e6084c5458925151e01bc53d89b70f9a3474851875914d612ac2698a7f0cf2177443a886b19f534764db87cd0bfe2a0c4928a8f00de29ec3cf8a9310ea34749174a779182100c2158a5314ed28ee00d82451b5923d620d80718732349a037c06f153628ec54b8071208e352c47a8a9f112202bc0588925151e1e7442c88051ae223426a9c0d10bc928ee54188751506084c0378a9b10fa01c482380b1015e2a7c481889110b620146b0406f80e2411c0378a9f0bfe3372037c213151601c4823806f011e02340488a3b0bfe23042158a77113239a487d86b70d76) (ReplayFast.packedGroup 6 0x6940c145d98b1e17629ddc23d04414ee63a38b0e98f70d0463d53b7844221dc13a53a3a7462cc29dacb7116724e9c5ae52b1a5622bb29d9c74b16c94ac656a92b116c94ec619c890310b50e4e110839310f54ebe1e5930ca75b2d8c56990ab15d54eae56a8b6524d349a457653a984ea08829d3c6790bb94e9648388b8a74719e45aa53a186e60de41e480fea73f15748e8539d867e2ec29cdc42f00f54e662a88f8aa72f05e40d883fea72b231400c88051b824e3415e807b259e4e3a9c9c077003200540d493931b1647044e25393836a06cc331939310ee0e349a4837521e63d629c9c471003200549c9914526914e4e0d48077238210fc3318019112234ac71d88d30f9a201435b87c30a8e231403b81790cb611e48e0538f82f221e4438865b0dc6180c2fd919f002a3ebc9c7939188f20fea9c7c015007e100c8e681ad03623d642f98159067e289488e9188a71b0af416182c500ee14f49c6938b0f861fb42b68b9d0cbe05fc0c093490032349c508ca1113994e3629e82bd0dbe4e345e39320a71b14f415e82c518721b7c2ca81812642025c2b484a8a71701ec9c4c53d1ce54e1e3e287e71c2649468e69250a70b07740eb8400a7070c5c23c538183ae0334093537f84ae4df63bb8d02a6f71b345a3445588a611545c441e983d21c040e58134a6f31b6436a9349802e4d229bbc7cf0e912e9e5f58bc90bca2e9c2ee4bf988621ff445d41c984be340c2c18865070e0e0c70084e903922fe29bacde50bed4dce34a8f36a6e3216c42a830905be1e8419c4f8d9ce6384c7c6536f8bba4db62e38b3a991b16f4646536b8f42471a9b4c34f10d94d9e30791e4a6cb183c9af80f90be615a46da90bb26c7091c1bd515d83e207cc8ae53619312118282fd05f09193b160b28ec49de30eec778535f81f243fa9aec4390a4d4c664789318a6b701ac4e187e0a6b325f4933535783e6106c5ca9266a6ab17d472580fc8e131c3438485eea6a715143e15351883612229a7c1f316b94d2e9a3934aa69b1cb436a85c0a6130c3442d4ff991724c247fc534b83c2165c18d9349802a00644ea53478b2e078418d8016a68b217442a82eb06714d0e4af8928a683100c605533f8a8a4a9299ec1ad03f94cee00c8015002e289a99cc66919e93d2e61d83e90cc63d2a4fcc50913f2143299bc2ab05520b9c19d533580f613542f75333877e360a998c61f255a17ca997c24d23921d7a996c4ef0c0d4a3e369928ea657206c19a8858a65319bc326532790a62124179532584be4c8e43c8afaa643196c32c817921f314f403d4fe38836224487c84891c7a329c16b919703363f8a98fc42d1c1d483634f920ca63b0f048e4531b877a0e94552531999424c2498bc8bb11721a9c85d531583f211bc08a81e2a627201c5a053118aba1f22987c32d203d4c3611e8372a61722f445c93098ff642ea983c89b0816111c61d909f0912121c3398675241e249c8cb5305901a1b0c4674c0588823012981c2c1002d4c0613587b8a5ff214439352fd87fe07640c252fb91824be621792f7885a01ea97ac8bd117210bc61a52f3889a2bd2978c8f125de32842168db497732ee41c152ef91e246aa976c3731a37346c1bc51af91fa46ba975c2c504414ba61dd8ac6a41f0b749074f3985b23ce28f7c3a123dd4b9e0c2807b03b210b4972c2b907f14b8e5ce88c0a5c30fdc94c52df872e0ddc74e52dd9032206c00a4c0b8c72392460552db81da49b25e1c7770f0a2b32036c06d178546e603691b8a37f01b48df51c180da47028e4c06d2391473e03691cea35f01b48d751ab80da46aa8e5c06d2395003e036800ea16f01b485b50b980da42e285dc06d217530d60368c34a18701b48614e1180da3842845c06d211532060368c80987b01b461e509180da424223ac06d08e93e0e0368f828ae701b42b94e7980da39e264dc06d193539d60368e749d0f01b47434e7380da39ca00bc06d002d00560368014803301b400c4db580da36d2634c06d18d136ce0368db29b8301b46e04e1380da384a650c06d194131360368c4c977701b45dd4be780da2f9a029c06d00a50156036805480f701b403d4bb780da2eda5cec06d17392efe0368bbea2b70ffc1fc81d922b54b662e485cb17194b5e1b083650e9606742ab8928a5ab1ddc1198be905ba0d82969c72f0eee1d1a968c7e50f8d4b3e03686970d2601ea960c3c301f24b02966c2ed04a94b2e1d79068a5930bbc1bc4faf80da00647d74d9b80da1b943738d9aa58f243c4938343151d471e036824b238d4b162268b6aa587097c57c4c05874a30128e6c06d23994b068608377257f0bb40da843aa57b0bc4177837aa57724fc4ab50338dfe3fc481952b98882301295bc06d173a1f1295ac06d00f62eec29c8658907701b4217842d07e601ec5dd853d0cb9004641d80109f6b01b400c8fb4a567032408f4e1583c23852958c2310e954abe2f985f70c361362956c06d0d3a1a8403d4c5590ca3152954c6930cbd4a8e22688d4a52b495c5b8889316a5495e448889716a135265b4889116d522de03691a9252e4a8c3e687eb0fca22dc5ce87f3035206cc35486a524ae4a541ff8b9106f20b14111825122a60f249548d49255a4aac5b5889716994ab65a7889716dd4aae4308ba09a932cc45a58b651a922aca954c7e50fd61f345ba886110ea)))) (q (q (ReplayFast.packedGroup 6 0x58472982bd1c56205c3e38543002a3d647da919f219a2ec2a2ac46b08d210fc15e8e2b0f8a208400a90851b7a3d6469389d71e03106c0ac8f00a88f0af4473c8170f8920ee1f9917b072615a464b8c990eaa143c3d3879f11ce20ec348807b283f49f415e87c50f924a1e2a18824907715a4a0f927d28ae20eca238543250d514e1fb8660a88f49f443d8607287307746de483b88ca0cf441d86b51c6205e433083ff0a860b14a10d3931a4d507e2b494350d6a37ee483800e91d72eec2168f8291cf0fcc64b8c990f3e1e9c3aa83930ad221d44738691284201ea473c469067a23ac473883b977620ec6fd48e788d611a435a81790cc211ee2a1933a87270fcc93e88e708f60e4c439847288f7007c8018a7b03c200621c9c3f311ce49f41c9868b28720784645847b0b2e21e4378439387e645ec473839324fa1d542b48c990a1e145c3d3879f28ae511c348868f00f6514c43c941f27fb4ff45a3541fa83e5152a2bc6510f86165c412517b8bce45eaa1cc8e7072649f43aa83f3288e17b434a92cf08e649f4a2a94570f4250e423b5457887e04344fb8a3914ea2c545898ac1162e2b641da8fe2a8ab0e341bb54478eaa15a464c917b0a1e1e9c3cf944728a711ec0ee944d8c0e21eaa23c879287a50d4483944691cf0fcc475886f11cd23ae32888eb0f85239e1f9900311ce1a2c64c917b0a2e49f4a265451962634dc574544f98762c22a26c87708e2074c46e872a9e0345a48c448e787e6400c4738f00a8930b8c1bc4f0190ea0e4c3aa83f30ad232648bd851f0f4e512493e8877087e0f4c2388f0103a6057c729917ca8970ea45d8544991ba50d4a23d2970d69400e00e8545200551160868b16a8871a4403d54418d9a50d435a5419812a5062a1fcb0716722f7c56e543b86f20dcc1e180fea86b06cc0da8378a83f240439581d324fe11dc18b8313061a0bcc21b80eb2837088404a53c987860dda4d9c59700310e4e1f983930ca24f240f089b308ee23ac64549b3992e007c53d80188727507c1f98569209a26cc28b94350bda1a5496784c528760e4ca0d943981360264a1988251e65506ea0d831b08ed38ae15d8e2b002d506e331927d28710e4e96786950d161ea43d6941b28660aec1c98241287b0434584543383ba50caa1dc3f3136650d426288e78bda239aa1cce1f1e66349c00a92a1139a50c601088951a5d239e43b92cf11ce3ccc94f927d0caa11c47809430a86f1cbc69d54358872325c00e9002a8670764a18c0cf012550be58a8b011f8a2b4aa16cc3b162550a661d8b0e936715a426f8fbb09b21a5c330801d1365507e43a83f3283e078432893c910f211eaa0fc3f30ad24134a0f851b10f2181c0ee927d08f5507e2b484df1f761a5c2f39282a83711dc481930986364c22941c6071cfe198292fcb15160228fc56950038cc206a44d9c1d903050fce21f925f2836400c3aa927d250626cc266927526960fcc2c7809713ca507c4ea5423a07a17ca1f9d34b24fa2f64990865b012e0af41f987c505e62114412534b91d2508a941cfeb085a10bc1f8931100f526ce801927d2836497c21f9283136607842c7934b098e50b29a5c9b303c249f4941925f087e50143e1859726960064a12cd27283f2244a0e49b3a506400ca0d925f087e48dc5ec865913aa2794a02879f13660082941c8e92849458e8e68378a007506c8b188c1085a10bc1f9900300f5458e8b1941f24ea506ca14927d0b1e497c21f9283098a50b64ea89e528572244a0452839f764a0c32f5163a83e49d4a0d942924fa163c92f84ab11c623ac37286d1170e1f0c9f68fbb0a3622e44e6872f1a4e273421f9162a7574eac5b55429a4ea506c92f923717b24c8432d82bd07e62304a1287c513aa025404b8d27087e509e4028e3aa84b506ca11d32128430af447387c4a83f506c92f843f08724f1c8fc8659283e1f0c475934b0b2e0064a1087c907e22302a10c6b713ca501e4489406a83f0c6c5c38094a83749d493e941b08ed507600a940aa83749d492f88e924fa196c716818300ea4a643e288e708ed506600a80190dc2289a716ce2d00295036a02940d09ad505e91b80972675458e00c9085002a1dcc3a587470f9e008442d87ad063e272c1188f5923ca458aa0ac6590cb63eec9f194138a3617caa08c36315b1503e58b8aed06820d8a9f0cb6116de4f845b6540d80f24a92a05c9d528131adc469540791a627522c7c0150b1e47e20a1c14305454f365898b6f279a2b42a02c55d094a135aa01c8071621500658a8b7115a62ffc575517d95ea45f456353ff96262ba41a083e8a7fb2c245ef8adea7f7141c4f34133868204ca601cc0313ed4fe604e8470a7ef240c42d87b0a7eb3c0c56c53f396060e7c57653f18e161c3442d488ba7da216c4458902a7df0f241ba53ed8a2e158c2df53eb802a00829f4c3b107322bfa9f3c3a515e54f960d38e7ea7c7032c9de53e1a0ee2d9a9efc5170ac6137a9eec07700f210ea9edc41b15c94f6612082f2a7af0c5c9eac2bf04414f16234846b002d497e9e2927d002e078493e925f002d4f4e72c889916294f4698988d0a79f2c4c583911d154d4f365ff8ae8a7972b545b78aed076a2b545d88b02a7930c6c3e153c783c2076432e53c58a861f0c9a38658a7834f049e1c10d16294f0608693bf962e2c3c83b8b10a77b) (ReplayFast.packedGroup 6 0x49c63e3809d058d3e2644584ab0ee650dc44594af0f621dcc28d93b90a1e145ca2d9485099e1b9c2558f89299a198c967865129a249c469354d190463a3aa66c88b0f62146c287851728b64ee43739485099e12ac2f994cd29a201eaa69c2690441534625594b32985533e57d8ae5073e0d8aa61c0152985533607894c32997208ca64cfc101293e2625594c90cc617b47c492cea99317cc07980fb00f6530c4118f330129530e6938017139a52de01087cf25a5521664b84dd087201dc03c9484a773222ca5793b90f62356c267851b09561dcca5e86630bda4b3ca6194b71f13091c0188f88a98721e4a619271298f2c545b48b7114c6489aa62c23b0441530e123837908060b8c3e288052972530658a90fb16e152fe04c8825292552f632c85430be65054a3c94bb813220929dcc88b295e356c255877310ea4ee433185ed259e21dca5b8f89848e0de41bb8403072e0f24a5c8b1516b62c0455c84411f1152e645788ad112a3a5aa5bcb4524e352d47218b0f0f9e49c469754b5962234dc57354b3904652c615b87c4a92f05f4049543796c22db4a1b8b66a773196c32c94af11161ec428d8d5b099e147c25587730be65054a3c86af0196073c0eb88050f82024c11d88770442095c148828d02be0bcc201949726364fec9dc937d16c54ee69dc8e9726fa2a3457d8c0516bd4ee64558861112a4ee2a57c88b0f6552b61238372a957240439481cf03f952a657d907715f9529e1ba829906f1529683b8b32a92b1b4c36780169117222ca30949521ca1eb403b855d28ce197c7758e6725ba1f0aa51c34708820f92a4ac7b70a36222ca308c0f11822104a4a84cf1b7242ec0d894a1886a526617192b6a9171134577547d88220fb27e0d3030f89222e7e084ab111615a464b85ed259e39c426c90e50a2e522c04c9499294219543e0947d2946024c0678a5f0236043c1eb54a3848208841bb838f04e95286a4e809302fa1984a4fc1df019d527615d87c8a933240ca26548b9206513440d92dd1032005c4ea89e5139627144eb89db29164f4c20583bb088e466aa26ce4710b5222e7e0944d21ca1eb403b80790aba136ca33865f29123bac733801b25ba1f1c16385f3013a0cd49f8888aa8ef3bac29e80992926196c0ef86d3019e51dc9d8549382e605f4a3b807aa91b3b7c8cf544d9f821edc287851b291a524c77584390be65134371887aa89b196c0d28e7f2899525621c87c2a91b3f043db851b0ee6521c26785f3291221e4a49948d100a1f0442094990d6e1b4ca4d80f3292a3972a4dc10d162a2c5c72c88cea92b03eca4a807aa933133c3b9865b28d61abc0658093287a5256120822104ae5254a4bcd0316c1525612b94951a062c3aa4ad0fb26fe2d92a46c4ab28f21adc369948d28fb0434a3e54938f6e146c7e094870be652242a184cf282a1adca49948b90364d24a4592a0a9271f14a469303291e0adca48d4831a4d523e03d82c701e20252a46c0fb01e601ec79989d5138a522e9e98e68a9131964a37865ea90f137421c807700f21964a42c65f1cce51ee00d92a49f833f042b48817192e439443b8e2b191615a482684d90a2e516c1c98875102e325c9678f3321ca17b425588ed1cb61f1432a82b705c20b8c1bc94830126033c081810f28f6394c8be8b1308822bfaa41c0151f6a4a847d78f5929032734a3fc40b1e3551ee6ce8e9d28f651f65878ac127ea3ef2a3dccd11c9d3f067e087ad0a2e146c40b87c30f8a14f421c85f328f2236c42d830920d951e632d94150d5e032ca3bcf33012551d69f183789f83205c7dd87c29b3b36747e0547388ae2bcaa38c231157d51be0ed93e2a8db0e949f48ad694c72c5422b8b0083a3058453181d102b951ae28d85170e4551a62238b0ea8cf3eec26c85690cb151962238b14a8c708c457554618d2a325aa2fc015030539c63458c969c572c545b68ad316020ea4220942e873b39c45714393872626cc1ce43f38d6e19821cec39d07260fcc2b494591c561d5480092cf10de507a715c3f30ad20e74a2c839309561dcc82684dd09b21a549678517283e11a4235945b1c5600546938021286e2732a2cc79d0f5213621cec39313660e729e5c313061a0bca4d9c4a50f9249f45c383f70cc207844d9483b88d21b9400c447b857a1f221cec3f310760e742b4847b21ca0e4ca0f92ce9a772d945b58d3b16e143963d087ad09b111ee23d883b21ca134c3dc50e588f61eca780cb0315da0cfc9e5447b87e620ec34a839328b2134c345839d259e45ec481945f08f621e478090e508f1517e04e93ed261151760568606a8b30fcc2b484d90a2e41341ce883b259e1a54345917b0726240c9848f0108f721ec23282bd08f61f22a2ac7c90f8a150c4028e3b26913c0643c847903ba0784303439d87e620ec96786950bda1a5c345917b072615a421f846908d607fc1ce875509a6458ca2a87a10b8a21d427a8e2b28b600548428dbd1eb2349c4eb803f1e01515641d839d09a61ee41f9883b0726511c967439d87e620ec34583930d2e11ac0ff846708d24b3c34a85ed22f615a421f904d09b2147c28b887528aa0bb4170945928ba1ecc14c816128b646248428f591a4e467c1ce81f326a1517617082ed048e5172a2cc7ad28b251761ba83ff07ae4e048b75455a2c65152a2dc6e51042387aa2cc7ad07a6)) (q (ReplayFast.packedGroup 6 0x43ec584540d8da6196ca4981cf1082210c3944e29911603343cf9405281a1f0c3e488191dd64c0a301d0fb29162342066c14329fe180c4458755019a1ee4a4284d50dda38a4a4d94fb29c21bc2a83c0f70be55386a7085fb002a17cca6a80f1291e01ec3e0830f05e553ee714865b29c200540bb9512a9c3546ca70549baa021704a82949aa95703dc998549b920252ac30f87229c53542c43d46ed8a861bb2066c14329f603342a18e28819b050c44584d129fe1e9ca8394fb2a16180c3aa80cd0d6e5474a22810d2806526aa8ec37306f20f5c07a80eb00f653c415b941a819b1344a85850f0a361d5432d8607019a0104a8dd3032835541e0a194ff1202541aa8ccfdf16e1545e1d88aeca97f52fc9f1551587623f8aa89c07b056e0cc41795511a5423f7c9a454ab9202196c39481a32955543e1e08372aa1b201c01054ed8dee20d2a74d437168d53967ab8f8aa7cb1b3430493e4a90b501426b940d0f861f24a6a80770036521404d88249aef1b349f24603a7ba53fc0a1888b0eaa1ce425587730c061ee426b8d77086e4f74201887b2a1653a40798d4d06ee17cc1cb85fb0cb638b40d382f508760b2417187c5100a539458990fb16dd53969fd94c101463964a7288ab115a156433f892d124e27043ee94ed1cca2c5ca84cc05160553b676080a30dee466c51181cd0a0a2e248888b28a9d3459c86594ec9aef10dc9ee95012a0635daa70c09529e135dea76887b01e64672301d3dd02862404a7f888b0eaa12ac28d850f09a61e9c715950929f6542c9f294e90dbe1adc21b840329da180c00a94d50cae033c0d880eb087653841718d76a9c33a04a70943700de2d729f2c65b27ca181aa85c09b297e1b8c32d55098286541ea3595058d9a21eaa81d5010da652fc32d55018a861b3c32c54eda8364c0c17194eca8371f14687941b104953fe0a1887929f753ec5a354fd9fbe2c4aa7dd3d327a253d62238b088287050c45c88db29e953e61f694f787ce07140b654f58286230445c865b0cb2069c2ae807b05c6236495b54cb86c614141c180b509ca138c5c654a380aa0f54151547d961a528c57c5417906a0b5c4184fb987da3ee41f4512582e601ea146c89528f9050e0a186e71116051404c809b0eaa1ce42558773224a196c2ae8173039e05f4a49807b01261f04164887710ea236411093b705220a343d382f309ae170420184370e520ddc07c8b43168a4c6ca7293fb1612028c44a8a8b115622b42ac806b13861f7495c8af4828b1b9c892865b0aba205ca49414391160e4ca0b84d502861b4432d8145173621dca6594f3802a05dca43d4b300f5051636888f71aad050e445941709a61d541c9948710ee21d469a87b917362424a658015104652cca4787c511da084c2f9809f0cae18d40a28143019d532ea6594f19f5e005c9508d27233e00844c589ab1809538e60089eea90f505c5cd93ed11161d5440b87c5290e196c46d9370a90f205c3e28fc129de53c473c43d387a6055aa3dcb0915ea11048be5417a8f61b44a0b888aa74f005c8428d27274e2892a3dc88b0eaa12ac43a8b9b28f6521c3d384d110ee505c4728fc128320054a5994e300f5505e5cd948709a2196ca0b88d91f821f14a77807b29e352cca2f54ef80ea05dca76c095058d53ae75e8a88a9c738aca7194e996262b44a73ca3f15fd538ea718b7f29c2539433c944ea9cb2d5c5868a8914164ae457c54e3880606c496f94e100de2cf2a70ca7d13fe2ccc57992b9160d537e59e86791655505e5cd8875072623b44118015002e505a69acd350cb1521ea02940d29aa005aa3dc79f102e3f04a0654198dca50629e7d3cf15b151e69a18234a823110457e50a588822bca838c5e1033e17727c4c32d1599222e7c49461111641c47758fbb0a36145c45c9411120e1b4c852865aa8233e24a3090711dd610e47dd851b1b7222e429e86e711b251e2838cf8928c2222ca43907128f6230445c941508061c3435b86cf200a0344a4481b10a7a3eec03d90bb0a3e0ba417682e30f664adc4028d0f05460e5ca0788cf10ca2264a08547b9f12518426e843900ee01e432f947b030553765848a93168d521e7c494611116521c45c941511b6241aa6dc0c90081521ea309486a42b07cc90a54af87ae297aa42c1832606165c32e4f899f1239c4a4286d328ce196c28d8517214952164458f8920e21dcca4286b70d9e1ec428d94aea9b32cc4a52d4a5166d52be5088e710956535421c8a110be652bca4754d7872a21eaa47d4d50a7a3f043e282b7291d53563e183150f9152167c48e710cb2505421c53b9961e38fc57d50719ce21b44a3386590cb6146c28b84390e4a073ca0a4f89911612ac3b987b10a364ee47c4948520e2026c04c86e3104a535c72e8b450d6e515c2f980f329a9535e26786b709563ccca2b807b168a17cc07d94d59a763f7c56c8e971c7941c644593b91f1241c47308e270de141c644587b127723e2483893e0a99b201c57e89b7162141c636f8a110a36521426784ab0ee641c42f992cf0ca20adc3e450718dbe2844a6690709423005450854cd8d6e0adc3e294af900a50dc69dcb650e5e34eaa1bd3d3119d2846693801714224d22912c2b729a60252838c07b01ee03ec07880d1244a21e46ce9070a44b005c9125071812a3f0473b822326360d94575907115c9) (q (ReplayFast.packedGroup 6 0xde40a88372828b03241c99271028a136c9d387a923f231b4437955aa74f051426e8549019231b426d839324e247e4255877328c255843d691d1144a272c04a89cd006a26ac4f280970126276c3978679274e1d2c43185c90b962fdc2f2819d115955860a280c918da0e4c93891f909564744aafc9d7012a025c04994c2a8c303241c9927123f20f64a30555da4b22ebaaadd1d1297952160bf86d30cb94f568fc946099a74f5400b414581920e4c9388c6d290a1e7c26b807700f205148fc938b23a220144f289d51122334c4674145828a1e7c26b85630eaa03248fc865911ca1b9446d941910b64dc400b830b0441556640b938aa90b03241c9927123f25214aabd1d1012e554aaaac6cf2aa71f0ca6a8824a90b03241c9927123f221d4a30d1d1144d4f061fa87c88c1b1d5426891cd0c1949c62ae8439239a1d54306c3f907f6458c15e86ae819303248bf860d28c249a643f88b89ccf2c3c8558ac08c1b49a4064948522fe54a493887a928b23eec03b80790ad2554430686590cbe3bac73386f10036027440c95529cbf027472f5271a4d20324a42917f2a524f047dd84d900ee01e42b495510c1a196432f8eeb1cc2399c378801b24e1554e16387c6aaa352242f954bd812a025c0498a10a78303243d7952924d245fc9e080c9290a52f42f694bf259d553e5b18b6915a62c04aa6c8071dbd52fe443954705da0dd2a5ed485099e032428d85f301f601ec079926922fe54a4a5e88711cba398479952698192521430e900522fe39c493487a9297d49a606494850c3a40148bf8e7124d252fe7dd9488a4d354a48bf80c90f5e52fc93493d3290a133c30e8e71297a1adc4398e64a4d32d945b88b6b24d22b52a5fc0c9290a187480280fb22fe39c48f2851710fe424aa42c0c922fe136c3d48439192e54a4aa1517f819245fca42887f26e545fe06487552a525214a5f85ed2a8e45faaa5cb691e1e2c028bfc79d0d161e94439917f288a4f4c5ef9549962227645775547910e0ddaaa2cabd17a22b5aa5fd4bf01921e943ce952910e221cc8bf8b0917be3dbaa5fc0c90f3a54a4a5f9543a9aa1bb469854bf819254a43aa879d0f46521426a94be9edf2c5c7b78ad4a97f150c2e0888510e221fc44385f323ca0dcc07d94bf0876424c32d82e31cc21f12a42c0c90f461e74a948c99290954a643780c89e4f3c9c56c54df8f9e427aa1fcacd147e2bea960d4df168937ee5658a3f15f1222e5b4867916ad03361bc8373079a03fa064c88b019a032434a8c990f4e1e7c960943f1bf64f32a1fc68f0d2a198c2558dfb287a5114a70943f021a2b0440385dd10ce21e4a944dfb8d1e37ea960c88b019a032434a8c990f4e1d54255887525822c4c5688a3f10ee2bfa960cbbb0d2a198c58492c11d424f9643b947aa58310c443b837901a217945628a3f15e503269f280cd11161d54064879f0f4232642f692c0aa832c4c61d8b6ca5831a2c33192c1021a54fc58a52c18cc60de41bb8403072e45ec58a8b7116b638ac96083e3157145ee72c88ac81934f94066866311161d540648c990f7217b4967917b2a7e510658a8b7124522da28bdc03129fe4f4c1bc82e30f8a33f409fc80529810326331875509a61e9ca9e85170a1e45ec2b4866312025504a20813f0c0e06cc06486b501fe04e43955541a80254fe72c88ad08162c5c8798ad8827f145c287917b0ad251043038879286a0ddc35a83d7027e1caaa9ed44f168954e643b8e2aaa6722b42058ca715b14f96066888b27ca54cc43a85ed0eaa198ca9c8b4506f254dea9b953b8816106c56c55398cc6100c5a29537915a54d644a8b08aa6715a43aa86b510ea198c5848b451a6e50d456f53e5819a222c1c9868b193221d43d393e516da362c58953e5a7ca21dc5bf947aaa6330ec588552f812653c29f2c6d10cc6100c9f288ed10ee201471588ad2a5b218444a8ac12a532fb457753e58ad21a4403d82e311b21f121ecc6cd0cb1050ea7083d902862b021eccbdf157a111c778414395de113477840cd9116050c06688b9118254a41ec87a1290a13549f2552ba4522d9a9f2c8b91182241c37684f327ca2d1c58488b91182241ca8186ed1fbe1adc32d81a728be01ec15b92b70bfb201487d43d991722304a9484030eaa0e4c3dc884111fa396c3e2855d280a0b8c85d8e790426069c0d8865b1b7204345868b1715b22c2430785fd07b22a9c1ca948b1c6554a628d850f0f4e13443cf90bb120e35dc9fe5527900e526aa92c4471609548e30f91e4aa43066c24754ffa9fe2dbaa8ec4032a2703441bc54ff953a287c58b8b6b2a122dc2a74d27f0e4d53969fd94e4a9c32c445ef8ae69d7f3afc58b541d962a2c3433c8b069c53533446740cda9c2222c71486ed028603343aa941ca9c353844458e290dda13540a180cd0eaa50349f687a1013209d4a068eeb120653ec40287c129fe196c35b86e329d153fe0be8221012553864458e290dda050c066875529c25076a0e93ed29fe523e48194faa83b1bb4a7f87c51f82544c9e9951d0cb6547c2f9948f2542111ca0e551f8e1a1c2ca7d551da9de39e415b945eaa271bb47e087c526922754a478309056e17cc9f88e792a1705dc32d54ff900a206c95090fb269153864458e290dda13540a180cd10f250349f6940d12065384a7dd3710f8953864028b472937) (ReplayFast.packedGroup 6 0x4a0ea2c847aa09b051496786970bce0cf42b4951b2a524134a1b84a508f64a0aaa3d54708f5555602280410c0d551e32a91c0aa37051434a92cf0cc650dc2528b8708f62014a60949b2a3550de0a28393286d54a60a28393099a50de0649437259e1f24a2cc655214d50de15e92ce9cc31e743d484de867b0cf44389436867b398437386e5028a19442b494592a520cf426e5529828a15a4a1b8e6128b21b9c37286510eaa0cf480054599cc2051496786e70dca0e4c3298651214e54a4a6880189cc351640a286512a8e39843e15547a8b205143289554a8b350dc4378871028a50dc3ce85690f52137c34592cf0bda1eaca2c8ba9057a0b84aa3943ca8ef2d6ca3acc3b161946860df91a0a86f51d400f81450ca215a45c38ba90bb25354402941928aa0064373943728ee4a9403a82e30d6a554ca8fce5b117551de37386b7057a2eec5a3910b168950dea3a81450ca253542ec80190dce1a545d492cf05c20af426284cd0bda2e1c40286b70cc61edca3b943700623964732951b98762c5aa3bd53f286f50dc5b85475828a15a41c9865323820322a2ac6df0dc60062a0cc6cf0da600629cfcaf90cf22bca8b3d16728e94e3e5668b211e3a2aca97fd2ff0e494bde2ac88aa828b051425289e2a4d31104587522b95ba08c456250ab9182132497b50a9889a2bfa72ecc3315f5383e136831c86bb0e7c1ae921715e12df61d28b7c93c73bac376833da9aa00620a2c33d0192278c0a28bd90cb2196c990817f07ea0bb4437855d28b2150ca8d855d28b2150c04a922a828b0cf493489e30192518c70783930192051432b84391f76146c2f981b12151383e1c980c9067a05143d19463280a195c20082bd110a42a40d88c3c93c703241c989e31c1e4c824f1c33d10de278c1c980c9271e550a4f1c3930192373c19e879d01921ea47dd91f9139a1eac4e584ab028a42ac4e8433d81920e4c19e8e5d13c64e7c25594630aba4be4a0c949f2836557a9cfce5d13c60e4c064833d283212ac376939f23f2554c3e188df1186557a9cfc39301924e3c19e49e38726032419e94190d6e4e7c4f190e50aba47e432f83f50f8e201440b884113aa22e4467889113c9278e9cf839301920cf4a0c8e5d028a1edc28b89e2a833474432b8d3c93c712aca31855d25f25064a31865708020af416187c100f606c44f194770b1d4e7e19e86b701920e4c6e7939f21ca01dc03c855d23f23bac460809513ca025c972d55927164b949a4539f9cba0cf4064814507262304255939f2833506c4f14e5d867a03241c987550dda39743d0941928c6157497c94630cae34f4a2a949fa8c6195c69e86b708020af4161807b0362547ca4f858eaa3f00844ea921f13c95156370941b144d39763aa833d01920e4c72e8feb28aa547c1628dd90441547e376951f273f1adc9c7939eaa3f205c37386e128363f0451354559cba1bb43aa833d01920e4ca0cd41927db554c9c7c65707f5397619e80c9072651543cf93ed28c6157432b94051a7a518c32b84011cba0af40ef809300f606c40674e5da8c6195c3768401057a0b0c3e0807b0b1e4e3c0d88e5d2a3e17caa31d3c10cbd4fb637688170da24fb446d94faa8ab1d5419e80c907261ee428d851709a24be437694192aa6195c69e86ed08020af4161807b271e06b40d889010e5a3974a4f86f0a8331b9ca0d94552831506e3738181178a163a19ec0c9072612ac32c865b2642518c2ae8543057a0cf4ab090e507f20af40bf8bd905da506c0bf8bb529863ebaab0c33d028a032499082bd0cb605fc32c8543072612ac1fc8bd905da278ca2ace871cee005a4f1c9d1139a42ac4e5433d81921d5419e87a10cb2150c32d817f26420af43e28d0f17b253148a2941a867b032499082bd0f8a1d544f182f3108a0c3c19e49e3819219642a1865b02fe4c8415e87c51a1e1d54a318bd90956100c96289e513c6134c3cf8a25283601bc46c946b13b5278e04a87c50f72205c4ea9455089a278aaadc04100860e5c1cf83951439518e064932128c310b446053d5a692467c6968d26a73f47e43e189d513ca4b96402910aa58b0ae4110428b85160c726e9d46315a5222e9628afc8c1b222c599414581920e4c0a2860d0ad217b496789cfa39a374c8b1460d8c1a22140a285f301e64b94064860d139e0e4cab0946710de21c49cf8e5ca72b3eec8e852e5828a183430e900501e603ec1c9886f2a4603244e78c6d25ca3eec26c856323a252f447f9092a5cb133c3d491cd00f64b94a5e49cf8eaa135444391ce8c1b032463681450956183428d85eb272a3eec26c9467255247e49ea86b70ee61edc8e889d7139a27944ed872f0e96088c1bc8d4d25a60fd431a89cf0f8e33d443a88051142233c4ea53d5828a0324306851b0bd64e543048fbb27a94e563aa84d522c51836aad81450be603cc07d80c918da0e4ca30860d00f2157477586590d6e4e7c04a89e5012e556472e934911224e54467539f819205141c985f301f64e7c3065461895651843d884cf2abe4734972807aaab7051406483930be6556c07991e52ac655947dd87b700aa519c77583d90d9e289c11e8017057e09a419a83f906da0a8aab2c5f32ac303ecab05563aab603ec3d89561899e1832aadc0fb28c31354306d1cd1c1e01ea0a2c0c90726051464b860d19314e9e2fd8658a4e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x234c46788071115562633194432b12562e5b890df15d956266958b2716d22d6c4038cbeab0f194cac2c5fb0bdd560e17283f8ab031f8c1b550a9a1522dbaabfc67916b955f6967865aa50755f4593446788d6119c2348015250555f658c8679163d54a62c78bd8a50710fc234846b233e3ebc7da8d5b1eb10dae064836b0ebe3ab447594072af64a0c5dd8feb085e01ec29e91f92aad4a0e176941f25063faaa03c7a1108233aa475c8eb11714fb62328463002d3ab6636824d17750dae064836b280e3ab4abd89d52a5217649f6927d03c24d22a4fd1cd07f5509693e81e1291d501e8e882c52af214f42a187c5048601ec412817924fa34f2756c36b01923ab43af824b049a0914096957b284a1adc2ec95530a7a194432b91cd238a38541fd858f1a4e10fca035425aaf654a4abe93212aae025c049809528864b3c29e93930d693ab61b58ead0bb2554c2a293ed087e49f40f0801728494fb62ec95530a8a194429e949f27d93ab61b580c90ee63ab44308d491122201c3b682572afb55eca94955713ca14f42a182c52afa0882756c36b01921d7cabd95291d5a2794aab8b69058a090c29e8807264201ec468843f22e53ab6064836b0ebe55eca9495571d5a14f42a182c52afb090c3e2932100f6209493e9172aa53060471b8bd90cc2507c93e853d0a8601eca9480149d5b0324abd89d1012e025441287c5057a3ab4990557b8a8a12a43e185952aa555e68e882c50442150c3e283191049535e96785f6a81713b425452e58cb619640bc853900f538de0c08bd9214e0fec33092cf288606d45c7c55f0d6913ce5c7809687271ca4290872686d703243d0957322020dac9a483930dc62d1a1c9d57322024d240bf83930ebe0934122865b0cc214f42a2807b238254a44ea4393aae644049a4817f09e634f41c944f3887e119478043938ebe290c1c9824e86d713cc88087a1019238dc3af824d048a09c497281e103be1b8c70a836b29ad4b9635b91012ae6349c00c80151122502c21f92e502f210a41fd4e37a20255cc71b87c50f92201432b957903c21002abcc6b72aeb442c69344f3a20255cc3d080c909e6523c0bf95750ebe0934122865b0cc24a3c967853d0a8a470435a89d72a530774a945575aae64404a47875f02fe290c3e495750a7a4c84521957500f655de0da83feaaeb0bb41ff548f802a3eba279c79f0f4203243b984f30ebe088c1268245291e55d40bf93210cc221ec29e8465238155d688095732675523e880957310f24c84a478ad3164e349c580817f04be1984999853d0a8a2ae403d8093022e54a60d980ce89e74404ab987a1019213cca94875eaae32014799552994861f143e488052ade10fca94556f9c762d12a94c53d148655bc0bf95710cb654a48b986b4a203206c880548fa642510c33195730e72224445488ad05ba100c8e2957502fe19841ff853d0f8216fca4755759122510c9678663104e006400a9085233e4e4c4d5803512e237fc35a938b0a9220143ee8e3b1376117449854438d1a510a279c7a1019213ccab988790ebe290c3e28805103655d421f8e3b2a3d55d6521952902fe55ba279c7730f3e1e84064957510f213cc74e8ac315b62bc412f833f19f155d6ab988790ebe3a741118a432aea1f145698aeb1602206c12f9151067e349c1c1840302fe10fc1fe5575aae6290c3e28805103638ec21f956f02fe196c71883fcaadf290c00b9047a08e093a279d57310f21d7cab78b011d3a088c5218ad315d6097c19f8ba9070e4ccc27981031572185430355738a8620643e1556f90f21d7c52187c50f9220142c8881b1c7610fcab7957182fe0e4c947556f889a467a8d0c663259e22b438082c9234155b634585eea48f234c46783070cc64b3c45687010592491aab5c5ef0bee03e431a5565902624c2ab1c24d22c554a632d83fd05da4b3a776c0791dd950eea1a943aaa3f2b4c5b68b011ab62baa730c2ed0879356e1d4939c87270bb41fe433d803205fc330414596522d748678b6a8193032473081450ad213741c98bbb2ada03247308439028a15a426e833d0726198434d801d2ac6060c04d95530192398421c81450ad213741c98bbb17520b8ca8f4393828a198c6ad8875072654f26adc1450ad2032473084dd067a356c34884390cc2007426f851b27be0e4c0c1809b039e1cac72d9552a2ff106c5744e61aaca21bc0a28569067a0324ab1917f094a5594730801d0cc206a4a945565aad60514ab28bbb2ac645fcab6cb8717520b8c5eb556baac645fc00e81452aca1a6c252833d0cc2060c04d955301920514ab2956322fe1d545dd8a9b17520b8c45d5569888e3afa1e9c05707a55596ab181450cc6559443a953caacb558c8bf84a5067a198400e81450352060c04d95532ac645fc252833d0cc200740a281a90306073c06485690d6a01ec26387550cc61e8454d8b871752210c171872b2a7a15a40d486b50cc6185443c91d51c560de4a9f4393819205142b483932ad2559435a55698d224a0c03d5567a39a0332ab1c1450ad20e4cab1807b2acb05e48e05563828a0e4c9415561958a097c579504d96862a045228a031656464456f40c9819221bc8265547848e0ddaa94c183286f026caa940c9828a15a41c99529286e1ec426280c8a86f4134a1b951b902e2e1a064c0c92a8e4b3aa2cc2692989) (ReplayFast.packedGroup 6 0x12742744bab876a1f7c4dd89c1125a03847ed8bab06c93d7611883b50e9612d487885571eba3edc408912b08a2483c96b87df10ca27046dd892ca2570ed449889bb0fbe019496a834522554b5e90787df13762704498892d04fa10642444fb784620ed43a584b51eba43c480d95a910ca2a3c96b8fb706c956a680d876b0eda233c4688581039a288c54b8f7d0065569e0e795a5834607f2a82c5f70c460f72a7fc68b23494cbe467876b1c76288c249898f097d4c76488893a9e1720447854147983e16f430d868b234a4bfc42481cf034603240fe8525028e17c2845c3b524813fb603c932e88bf4c749ee950e86d70eec1de8aa0822304445b7845f1e021fac1b5875f162e088c6a08caf15d9371e07985f69a835694a7f41119a82371c088908a8537201c0a1d0fb16250446780845f0fd61d7c1118d412af6371c0a1824b047e092414d8299254a2eec29e8feb117201ec2018907036206b40d395050bee569c7f68865113227149e7811102ad569e7c28879195e2c227f6cfed119d541629e807b034e2eeca82865a82873c0422f87eb0ebe35046e38142a9ff09345dd8fea82871faca7f84032b4a290c0a187c5100a21e4a4d55a585da1fac12290bb0a7a4a92ad1d0fb160d568687d8ad8ab3f0d1c0998f79038602f45c654ff91823e0c34789069b8f117c3f5836a9a83117c78087f506d635043af824d048a2eec9528feb0a7a42ea6a0c45f1e021fd43af940711723e0c1768bba88bf350422f958a9a83350422f8dc729fd567634186811959552e36686110c0d54ae3e687d70faa1d7c493823f0492063487c92a4a1c71514abd92370cc206a4861445f88be35046e3908baa562c4a5c2c62317093736125908b0ebd117e6e6845f1b8e350487154d782220102871d3d310f243ec7ef88cd27a137366e3959708bd344ea85807a88bf37346e393d31a823c043b9845f09f61e9c8718d12a99b1d4c3f691c8a1c74f4caa590e3299a2334a6b880715f9535e1a3880728962b3a871ce3f11a2233c55f8a3513e629c457e84590652406c8718def1a5620c491184150aa23b22871cafd14e227cc51a87cd0faa55ec3af824d048a4a9450e853d016601ec0c6892920f2244c39a876a9a272c545888ac115de438c4038bed10d2344a22fcdcd1b8e4f4c6a08f010ee618e43dc824b1e461d7c3e690c31eea117ca6b8b6914c6304aa6bc24b0ebe31ce3e6909e88bf28e453a8b15160a2c445778b07100e494c41888d1119e31cc2cf845f1275344e51c8a7515822bbc4038bed04be31cc89a88cf0e6a1dc42c08d129b9b371c6a094d72b2e4f4c22388d11b9a0d047c2559b83521982920cd4324822fbaacbc8791611535e6a08dc729ae36749e984471b9b23447c28f511b99535e6e38aef1b8e3504588880727a631fa7b1d57d259e323a6a0cdc71e021e843f18d41162e2b547b1875f049a0914952853d0a8a01ec4ea817701de033ca6b958b90f22d1aa6bc10316de2c0c1a3825f07520e1a7b1cb71162e1e843f18f0115da0d04208875f16de2b5457683b51b9535063f187a11b8e3c046a0875f049a0914952853d0a8a01ec7b18ad11626275c0bb80ef019e3d340818aff10f60d1c12f8113156e0e9c1c34f639e0235043f1875f049a371c122879f0f423d8c43c8b0910f209343f18245254a14f403d854527a6111cab788d3100a1adc3e280af29de025432d80ef036a033c1c883749ec71dcc7b1887aa85f0d1ca254f6384464a942a2853d00f6562c7b18abf13960d1c22b817701de033c08181131d020e127b1c3bb254a14f403d85450446562c2238f631f8a2bc27bac0fb29ad3d8e952853d00f6151411193d3285e23444698c471ec6201440986b70f8a02bca7780952afa196c07786632886033c8bd81030226104c76b8aa527f628d45798af92666447c12d8f74ab172c1456089c515de438c0bb80ef04be033c43d8113050601245534d419b8e4f4c3f18d412b162db2ac4c91d134e5622ac5cae916260d0420884471e8d3fde0cf8ff69a83371c3f187a11e021dcc6a04e398396562a6a0cd41161238e4acb559988220d041f35597888e55baa72c55929c9350643c8d409dab097476a4d41a7a6565c71c8d40ab2f367474e94e3147229d45608ad915de097c5d8838708ba565c71cc8051c71565e467876d20361dc45118735121e02d45d6cbad06c9562e0e08134ab131424285854f0b5d56063459522a1eb152403d50e395820ea45774f018ea203226e3c77306d61f343a995810fda430c3f7818d02f2565c78088791b8e1e9cac49593080643d45b38b6f21c62b4287acea12b162a7450f8a6116e22b545768b6b115e22ac6c6832d1de215444328833091e2a3c183880921e9562e6f78ad321c62da2ac4c6632b1634ac5a24dc790f2565c3e69589168e2d140bc87cd1122371cac9559782f24734a1a95939c360ffa780c36b21861fbcac087512b261e9c0c687cd0ee65664acb9591153a287c5308b7115aa3c045768b0316d60cb420d80711b1a112c2248833045a15e42a88baeab33198cacbd58b1a562c04226951eab271f34ac98b6d15d238f45b755938ee6564aacac7bf07fd564e3e6946d2b12564c5b88aed1606106c86f8b93067e4c849ba8b390cf24dec5c855938f9a5624ac8d58f0d6e4c82ac7d58d1a92224462b8b00ab1b)) (q (ReplayFast.packedGroup 6 0x3cba1c5c903104e233c1c5880500f21f9c29e85b927634ec442d83090f8d57361dd81110f6e16f47d480330ee6573436686d30d9e2a044138b2b0e5e3f2c608838b10ca4f4c4488f5d1a4e2bac16191cd2bae0fe45d8846316010e2e3978fcb1822234caf38a6f0715573608887b700665734af655ef87f60fe40bc931cabdb1dcc7ef95d90e5e3f2c60885bd1f5257b459b8b07112244cc53788cf18ce234c402843f08a22e24493818d1c2601ec79990a7057a06045d48a24abdb1dcc3978fcb182216f47d488272bda29bc1c595aeabdb1dcc3978fcb182216f47d488272bce21944488f5d15d6575c5d895e9960221e45a255e7abb21cbc7e58c1118ce234c117838babae3d74575422fa26656ca019c1110f6e0e2c01986b724ca209c3b9822f13d628b45348ac515962b1caf48ac11132020caf390fb102657b41d28879157d57b639795eb1e72483c3a455eb8d821afc5c4893f22ea56a478a8067000e364c0718f54abd31f94add82bd085a481cab991c507fe05fc7da55e7887e111cad68ac0a2eb23444098b891262249c4ba832f222908be1dd877324ca08bc5978b2b14fa1f9444f86b709f6209caf295e72b5e45d44c755e790ca2ec4ae555e5887e111c58395ada63e56ea8bac0670a922cbc59586c114fa1cbc7e58c110d6e23447858add217623043318d932bbe2aac30b95ac9b2707cc92687070a9e4b4a4c7c6c12bb21cbc7e586bf171226a44c78c110fbe249c9698be903e212fc249876b0ede233413d848c845f49943f2822f015202940538a890e0e198c8ba422f8ee649943f284fb104e364c51b872f1f96304444f8f5d241e08bcad8d5e515c5364e93287e5104e1dcc27d95b1210e1cbc7e58c11113e3d746c98ae2a10f22648434d938ee613ecad895e5188e364aaf2c43f088e2c3463695e3a63e2eea6c9c77309f656c4aec872f1f96304431c8d932bb93ea63f380c92b9d00ce1c58773006627ac5168a69158a2b4c7d48acb2266494c92c87db2ba93ea656295e3074a3ea455f55e38dea29a451689eb104e1dcc31c95e1a4b244cc448923d2256571c4968927188e25f45c4832f03821232895c7db083a37ba019c033071604443db83bb2255577e57995b990f22caaad8d5d90e5e3f2c60886bf0d8256a4adc8934a2571dccaec872f1f96304427d912b15322cdc5ad86bf2b6208bc46395af203656a2895d12b0152029453e8a890cf21c1a895ca6f226622443b995d90e5e3f2c60886392baa2cbcae38c472256577657c95db90f22cf2aeac8910d7e1b045c489272ba719fc20f88ac925f34ac3319320806704443db85bd07161cbc35b87731a2e00cc1a995cf2ba624bcaeb83bb2ba9576612e88131a05575e21f9465239a0fe46e783fb057a09443578378abab1cbc35b8b450c2221e4ad68b00ab9315643a3492f8ee624bcae455d38776573605380a52b9a1232497d1330ee64964448872f1f961bd431c95c7188e24ec13e83bb14de1dcc3978fcb182218e4895892ea63b0af403d492f94de1dcc3978fcb182213ec91e848d0912249c656840b132e4c7475d886d125e02e400484e90ede09ec3a488a70bbd574615e8f331752289aae7c7e70a7a1a342b755cd814e029421f8447091e29d420183f91b9e0fec15e8181288648dc4d555c9a4b21bd439786392b920eecae68b2aa3eb107c8fa88acab9b1adc30895ad2b9721e457955c994fa1cbc7e588cd039a56f6ade876aa2671f6496985551a5500ce3b9872f1f963044413904100662bac7ae8b3680671dcc3978fcb006644ca7e5c03d00761dba019c8910c721bd453795c7188e496460884fb00662b7c750912b1f9500ce39792d714de304411892390e96249c6568929096a265c98e8ebb0066244a7e5cc111fc63f2aae3c72f24b223340e68d030ed600ecade504194da0ed482051338ee649644488c110e5e13ec56e8a41245629f41da91330e964cbc4668fe287171adc08887b7159a0e2c59f95bf161e28fc99155bf8fca56ec15e842d1752481c4e68dcf2ae644041ff81d9002d56ee5dd9320a4cb1a3c7a2c8fd181d0e2e5b18891166229445468a0f0ee63d1443395c507162d549d186bf0d82494c45685dd0bbe2e2416e855724c90e2e44895c50c720e2cadd95beab8b204cae0c44f11a156ee2c295ba871721a444881cd0396234459f876507164c8aadfc6f514a22a3449d4f4591222cc45288a8d141e13ec41387732b7e2d549d18b3f0d7e1b0492988ad05ba5704409808b126a2e244e089990fba4c742ab8f44ab834c943b655bf877618e43b98a8d14a21bd4adf95c0ab8714f42b7522d864e48b2ae0c6b7167e1844ad69322ab7f23340e6876d0ed60974adec581127548e62119238ab77160459f93250ee156e64cc931cab6f01ac49389a7171216b413e8704aadb186cab64d178ee612ac68b80c88e07249c2d6867f03e21c0a797c927130e3cbc5c455b585c249e2ad9d23d13d156c61dd86c10d7e08bc4688813126a266498e89112b5f483c51b4d938776097c6c9912a845f0eec36086bf119a113c80d95a9126a28dc11782d705ba248c1438a47009956b612f876f071256ae27081030c0d56a63608910a2572ec412f834922554c76005825b09d21dba96bc4bd0fb21d1a895c38903964c727fccf151fb707c43834fb78d1e23f47fc449d8b02) (ReplayFast.packedGroup 6 0x20144098b89124e063403d86b51e662f644eb47038d6e051c58987030d061a04205844711222a5452c8a17188e23444098a6f125a249c4b98b89038e0fac81583e88e072c4c205917a828f47340a38bd9246e19644eb8543058a44041ff817f1f5d051ea2182bd1752481c1ff89d70caa4742019c1110f6e00cc0a387030f9a1f943f48e1316c63cbc4488b9315c91c0e0a381110f6e00cc4c787030d2a4994afa8de724551c0e0888147159a294454680330ba6209c5b1960111222d543818ae5076a381473488cf18ce234c409845117122e4c20d90f3127e26a433e87dd045a0c9c5478369148e47aa7aed2cf264139a60888147159a1c0c57283b5006658040868b0f16aa2d8c4488a51151a283c3db898f1eba2e4c879844f0df219f492795d494d31514a0547038222051c019960101921edc5c28acd15660efc5aa8b63112229445468a0f131e3f445879605087e3d74469414782221edc019898f028e1a543f28c0f01922304afa900f0bee23f40d8807b085a50f20a3c1110f6e00cc4c78827028e29a43f488491096384c9678e6902221edc3b9872f1a2e1c0a797d2cf1eea03eca094e698c361cb40d59004954340441b44a6980665804064814702221edc4c788270ee61c0a516cf7500f51c0e27d8f2f0e0627ac5168a6915a62b2cb038aa1170a3a844678abd1022204c7f1913308a244ac7028bae8e073cbc39785d309f639a40868ea1119e20444098c1120823f2c469843f0e5e11445c48931127e26a44d1870316b62c545758dd321e23ef4b018557068a57bc3ef840300ca0c9c7a195d7948e0392381d13314de249c381841f15c622b4118819f06d139a679784fb170a1cbc6088fcb11a610fcaeb96051cd22c3453a9607154d3cbe4328891210e286c54c8ad32bb23cbc5758dd32c053cbe56983bb1532297450d83532bae2e1455c8cf503e62dcc24481a11e5d581e67a88cf0cfe19f44088813225656da6f4c663259e22b415e8de8ac0b4734af7560181920444ab687b6828f04443db8033028e263e3f3853d0b72133c349856e828f00cc35b81470fd24b3cabe86af0e5e345c2fb4147828e22444638ad31dbe57a20a3c1110f6e00cc35b81470ee6263c5698acb14d228b44f59201a26644ac92c95d4931f032408887b700661adc0a388270ee648044c788cd088e1134a4d95ff90f22bba4c7c3bb0e5e3f2c60888d12b5e2014afb898f021a4f0c7f18ad8931f1adc2e984fb170a4ef4331898eabef0294053848ca77b196c91b8dc70bee524c9de498f877657643978fcb182257dc5ad8ab91b26263aafbd133187657545865201877604443b99201014a029c82095d1891a4cbe8e6843f2bdd48061dd87732bb21cbc7e58c1102221edc01986b7028e174c27d8f5d087e233422695ef239a57a45379133265e57547de823115c5469643c8b009ebb032408887b700661adc46888050716306491b8bd926423ccc4e88fe313c9306692292ce87171adc8e6838b17b24c8480795d087174b3c15e96010f8d051e30d868b183e469497f9501246e212442081a3039e03240a381fd1f8217c40768044806700cc08887b709f6209c3b9838b0fca0324afe8c19141e2a34598926516aa3d74430886311322c3c9008de7a5f2379a900c6630bba1bfc2a795f724013d767ae88d2a45704345874f5d887e4e6ca344c198fca0324afe84fb104e1dcc9328f5d158a2b2c60c886310ca22647548ac12bfe48ac55e55b1802a3ed2915ca69145a27ac3f2889f104e3cb41d892d5125a27043ef92d317d22e8c06c8bc920420d8a60ccacb14d228b44f5872f119e319c40995fb0cc619dc33d95f52b6e04341648ac1183201ea7aed2650fca0324afe889f09f6209c3b995b110ca22647ae8a7d13fe2c1caff8add2456580e39790f107760d845478fbd0832155c78455ff8fca42ecafa88b71776210415e960125a13d7684387e5104e53ac7ae55f7902257ce2ba876aa403198c5dd85df0e021bfc16492009ebb57643978fcb10c63aa46088899113e0eec7ae8f2d1e5e10fc46484512bee1dac33195f30aea1bfaad8d5fd2b6257fab00c65507fd57fe7348b0711a610fc9cd55b18e5e233c4098c111f9653acad855fd8fca14f42dc86990add57ee38086ff04fa24c44d185ad097a154c3a355b191a610fc633872f0fca227c27d88271cd211447ae95b12be657dcafcc53d0b7215baafbd5f515b24e6eaf7931f273557d685d88c0abe724c448f83bb0cc62eec3808cf5059212040268911044e0a1a1c5c03302221edc27d88270716283c5468a5116622d8c44895f316aa4e8c6839253115a233c63386ff05ba204c2a995b6abe72b3441386f50b7a3ea44488a51151a0eec73488cf161e2044409923d11a610fc2288b89126226a44aa95ef080647346f788ad15ca1a043ee822d249e57c61b480df03e90e2e019838b15a62b145348a2d13d622444678811102644ac11788d2abdb319c76488d29a032a2c76441c983923402af3c8510a495736065837887175734397803302221edc27d88270ee6304468b8fcb2bb253ac1c58b37165e2244895913318ce234c2288b891262268c381438babb21cbc7e58c11077613ec413838b10c622448438f5d15d63cb47548f2f08a22324aeb876b0fce14f42dc856f0cc61bfc2ba8b9e9e5f3f7c46a95af1022))) (q (q (ReplayFast.packedGroup 6 0x580e776923700660cdc03c81110f5a588432d865902fa150c96e9602ac434f4ca05941d25c258262fe8f32a81733f4a2995cea243244435b940b22422c5491b961f21f655c44f25121a8162444019912100ea1adcb10865b2a0205f4b04945eac431adc91b86f5066e209c3b986392c41588e04981830cb5588613c84371cd2514e11d82bb05e5448612386b7246e1bd419b88270ee618e4b0f91210576514ab0fc65b2a0205f400a9609a5ba52c2890c279007e289401a89ab1316010c89095e0a8170b2448880330f5a09e441387730cc65824b0d89bf943629745938b3715d61cbc25d92170bba08ac2e585c912263aec6fb89bf123e17943ef80df28155876025850cac37198ca9f5619938a34dc4e856178a8a292ab09d55501d63532b04c6390ee600cc13c87ad12224f4c16486f506a65854123833719fa584c17982b72ae6582400c56159436297454c8b27166e2c5439784bb242e177443590ef040e082468188cd0b0a204c1f781c71275584e12386f5066e4f4c35b863919fa0bcc15d82b72b9e57343308543002a58260dc96092c2330ec5835609ac121cbc7e592590976028c49d95c7188d582661d8b04ab9f30ec4e249118d6e044401987ad12221f343f48f5d125e55deaad8b62925f1f34497555b964e48c459b5413835a1ca2488c6b7022200ccb06891116c62244a098f5d028e2b94653866317b2196c32c955b1399504e088891116c6224401986b72aee2b94a0995bda746329aac9c53d23a1504e5b188912c1a329c3318bd90cb654044e6817f282555de5b188910d6e58340a38c7327462cfc45684032642582416282c3139a06043308c3923b6509629e93b1836601ea488c0330f5a1dcc48893b12849556e0bf85432825509635b8f5d057a509435b8f5d028e0cdc15e807905925834aad81811c6e481c33082ed0a86240c2df885b26124b748ed846501da09dca51555b93b6274401a898b1356279435f86c1112244cca16ce052ab94ec62e986b72c1a1dcc31c86f50d16307ca808bd9264205fc1648147282600d44c589d113562794448872f1c7a0ec465387d91f1647d446681cd089e56f2488c77300661eb435b93b1285a564c4889320a5c3289433c89da92231cbc7e58c110d6e5834abb82c50586573c35a853d0cc2060497089d1144a276c4e989ab13ca556c35f86c1242e4964011822b1221573e0d981790cc619842a191db13a243cc4f251db9c6e476c00a5577aaee573c35a557782f255daac9c77300661adc9d8942d2c1a564c990560d8a8a55cc880833cab271dcc01993b10d6e50b4ac98845052e0a7cb06960f80ee4e2ab06c07b239a06cc1bd5293a52601eab04d251240e0fe429e843f23a21f1ca1389e4ab271dcc01993b10d6e50b4b0082c3058a4ec4481877300661eb43978fcb18221adca1696090a7a1594330885b1032564ab04c07b2c12582e0bc8660ac1304442a187c12c0716fc9fb5601a4a2573e29e87c8ab2706040bf90851a4e26ac9005251a4a201eaa16ceed028e48dc5ec82bd285a514e79994c5100a47daa16c9db13a2279430c8a24a7631adc01987ad0ee631cc1c5872f0dea1adc13c88270c720af419b8ba927622f64734942584763ccc110880526fd504e8808016a7630af45d4866327620b2413c8a1b14ba2a645938b3715d6485c25d9353076208ac2ee840310d63aec6fb8dbb223a247c656940b8096154c28653b191224ec46538adca76333f49a9c2f3240e088c11d921713a531ce0648c73245716ecae74c7398e60a5c14f91ce828f109c19b81469cd3274401a898b1356279451283b12bc131ce8e6838b028f0af412382f28067051c3f280331cd22c4c5b68c73028d43f65b68f4da13e2c4a734c033028e1f34568811116c21edc3f48e130fce39a47978d0515d139a65b687cd166a39a40888b6115a22db487e81790ee6510c8f58ae91e9a2db28f5d1cd2b2543f60bc87cd0d6e55f459a838b1cd3494c5ac438ba8864c820a3c03302221edc0a391eb29fa04443db8033028e0324afe8e6915d20e2c87e939b03c2118cab9948e871700cc0a381110f6e0324afe8e6915d243f41c5939aa1fb2b4457f90a921f939a685d95f511762eec42082bd1e662ea473451eb8d6e2d0c0648a6915a247ac5898a3f1e7d47aeadd842d057a481c4eb8dcf1e660e2c1ff817f227d41061c58e372056206440d948f02fe429cabe502b9d0e4d4c4eb438b88ca118ca4785431032514c3e341478066051c088838aa023060471b8c3908021b8c16180149e9b0eb45378b3516da1cbc54a8a59142e4b5c4488c671fa10e2e5688b6115d208c45b6917f1e9a0e2a7e8c8911fc61c0e22795b2871701c457f414780662db408880c916c22b443db814707162c4c7ef86b71686182c534900f0bea4b3c0799555057609047998221103621e413a438b931e2244b02843f11a6263cb02838b100a206440d8edf291e119457f4147806604445b087b715a21c0ca7e8b6d1122051c7d7960500f214f42dc8fd1100a233a7e8c90327613ebe448843f11a5051e2de8fa92c0a051c36794249cd3481c4eb470396da032435b87030a7a16e42b78663168629a4330942d150747440c089d68e071adc5b68a6f166a032439787730e062d645a186790d7e1b0453492d7285a291e5b688912c0a2a0c54a8a59142e) (ReplayFast.packedGroup 6 0x2cd4523863715d2420c4488b13082212ec397917b0d021d2c54a8a1714b218e4541463783ee291c5898b3516da00cc3d68b2502222d8454a8a59142e1adc3b98c9f16b255c40fb87730066044450b8a59152a2d843d68b2516da2cd45238b13193e2d6435b8637143231ca64fc72f25ae328c3ed942698e70324a218c728c6f07dc5238b3516da1adc01987ad00ea091ca858b5916863bb433c865b0cb239fc05886070c6e49c42018c9eaa171adc5898d8b246e587cb0489d6948f07dc59a8b6d00661eb4592811116c22a5452c8a170d6e1dcc5238ae92aca2d64a85957190920d7642587e906ba384aa85d50b0715559639792d70cf222443979083174d5576681830311a12e9e25d8ba6aa172ba4448950b194d331e2f285dd01c2331aa85d60d0cc619e45ec8b5913ae3ccc7fe8841108605fc39481d3214d291e0fb8b3500661eb4592811116c2291c3e68ca2948f00cc3d681f7164a04445b08b3516da1cbc3b992d719461f6c52341478fd2051aa13c8910d7e1b045458d01195a55944684e69857a481ca2989d698e748ac03d8e692a16275a541c4bb0e5e48e41158cad1d7626744368345121a138c250857d0a65291e35b960d18e62d6435f86c1148e14f45418660a81b07e49f1540b884e52b2918c7db082637ba488c02f04cd08561818581039a24ea0fbc6b700661eb408881f70f9a212442587e91c2608549188b6316620d749298b54842b07dc3f38e130fd2212c42487cd12224f4c35b811100661eb413c8773042a48c6967957d0cb243e60d289db9f7617da10ac18d0d6e137c1ae82152ab622a46a1941c842b46544ed82151bde22a4209928321f248c459750f98d7e1b0433c867d148229f4aae435da8861ca40d1865a83ef244435b811106ba28640fb90f9259e502cabe50f983ee24441ae86b721f1502e32c853d00f605cc0bb8ffd139943e60888b63143243e4946d3a3285143e6064922b288601ec734950b139907de1ae80c912224f4c35b80330f5a09e4413877307d607dc50d8a5d164e2cdc58a872f242e556c16d89db06a63e461a0822b137e21b475d855913761f7a4edcb37164e1cbc90b955b05b612ec58a8a9914ba286c413863913b62d6c35f86c11f223aa48388f089f2321ac2e590ef040e082468188cd10260fbc1f3892b03263e424edcb37164e1cbc90b82db1532286c41386390dea48acb0a807b0ab2063478443eba59e55f432c853d0d5e17da0fbc91106ba28649e986b700661eb413c877303ee0fac9468663283a43e49708ffd0372276c35f8a8b0cf219f45208a7d13fe2b7492c89311ea3420c65649db8c722a244ed83412b8e3d42946c8ad1a560b74a0643eb9432032435b922b288601eca8586b70c720fac734d28d1ff90fae37a88270ee639a20fbc35d12224f4c35b803303ee0faca0590f98cb619640bb90f8a8171dcc3d68353042a286413c89db187619e45208a7d13fe48027fed5731ffa005a4edcb1f14162cbc5448a4d13b61cbc89984bb040a32ac5f587db046a43bc4b0933fa0e224b21f5c03312224f4c1ae8a190d6e198c1f588ad08064cfc29e807b053306cc14c9434a67f198406594a685330a641ba4a19803e4cfa1f5c91127a6198c456877300661eb41ae81f71a56085420a87d905ba100c1f586bf0d82286411e9435047a4e8250cc0351356262caae43eb963e282c5978a89149a276c25d8cad040a3aec2ee4215961a27dc51c8a75240107de1a980c90d6e1eb413c87732456510c03d92371432542c35b9443246e0324915807b0f5a085451381f71082210c391872903f618ca0fbd573047a1eb47e081f725fe18cc07a8d4c842b0634a21923707b2540432d928f02c6111c84f840b225643ec3ec83eb07d22014180821505623f044b989ab131624b27fec81b1f8128660c686b7160a2c1c4fb8a7509761cbc899874b25a60b6c4968961046a0814a8589c486bb032448886b70222209c164835d141e2a345b18b0f14322d5435f8a8b1ffa502c5728d371a8619f479a540b961e29445468a0f00f20b24a1486630cfa4ef468094269ffb0444b018b6294332c3c50c92372c3e43ecab889cc9433198ca14435d80ea0b24064891127a61adc08880330f5a1dcc1ae912128162c9c5ad8b450e5e1afc360942d14322bacb1089e5016621e458a83411532297450d8b0114c638fc1cf83831d5e204c60e8769171a2e242578ffd124d5886799880511a221e45314a19848e4d7c55c813f13ca03cc1bc803128ca4c6c50c542d8a8a12a46748e72827f04fc799540b82221adc488835d2242032401987ad0ee6502c32d942d2c42032c2fb5621a46e0cdc03a9623086e514aa06d40d115950b632c833700f24ef4123956b100a1f042fb935f05e60db402a91f70545502e08886b712220d7489082c927a600cc3b98663281645eca06cd2b0fb250b435f86c1281a34dc20a8a6d13de28c4aae540d93ee5032a16cb0d1a6e2b8aa06cad9147229d4a16540b8cc6091c67e8d210cc60cdc03a80c90ee6502c2a284a91ce613844028c5ea24301e43458c1f246e50349f192ae86bb01d4164891127a61adc01987ad04f2448477696031436297454c8b27166e2d6c5a28b150e5e485c35f86c10cb619640b18e7f0162181c43c86371602298c09483471c7e09fc49283ef1d5e21b4104835d21dd)) (q (ReplayFast.packedGroup 6 0xcc3d68b210c6e34045aa88d3087e233c4028a51151a283c9238b3f1d0e40448a189cc9a03291c59f483990724f4c6f0863703ee00cc3d6877320ca47ac8d094eb11a61dcc3978d172ad65194633872f1f96304446991331f92340458451a1a7a61cbc6088fcb234147ae41c93d303ee46ea7e4cb0d1f922b8a8ddc8791cc94686469946529d6198c9239476a0cb20e49e981f711a618dc08880330f5a291ca328c9f0dea233c40285d304f2209c3b986390e5e30447e58a811a2e3ea48998c67119e234c183957120533f7c56c4fa98d1617bc2fb80fb1c2601ec9de8de9866e4fc2523c68b07b23eecaad48398c6e1dcc6f4872f1a2e3ea45a28a47202227947438d3d107205fc7fe4a479bc24e9c6f481f70ee600cc3d68637148e1cbc68b8fa920522d144328aeb087e235440291a123d627945ec91bb0b1e118ca36890325aa41928f5c2c517c639d43e2854300ea1f347ae8be90dc6088c0508cd2a0cb10fc54c8a5d143602cc0c08bd9237647e461c858f0a7a16fc231930916021f34709918525a6496c0c684b920c946865ad87ad0222198c96786ff0fd20cdc2cd93f6a053233c4698805087e3a1c4f281811c6e404485383fb1cbe4b3ca9481df241210f27d4c545285a05e434b865e9bd34e9c5238de10c6e07dc08880330f5a09e43b9889111a610fc6f492712342224446788d329d60c1c2e988270c721cbc6088fcb18ce44cc56f9083112240a41d88fa8a287151491b914328a9468644888d3087e404446788051bd253ac7438307104e1dcc3978c111f96319c89991a1210617bc44885d304f218e430791eb205340a42288930a3d747ac55851a19f9653ac57189d12342151485a942c948f18dc01987ad0222051c5238a83259e14f495492712b0e55aa9d3c63703ee04440198c9f15061eb43459271274e542aaadc68b20f5542e34585ef0c122d129d3c7ad0d1649c42f786091122233c46988050ee644cc6088a8115be420c21f8891193e1bd42e986392bde100c6f788ad0f9a3e2c0c6924500f549c60648fbb216a384a541c147150537860fb80330f5a2c9c6f087ad112254944694de180661eb459388910c6e07dc4138de115b649c458f9133210638144fd8a79163e2c9c4488a3d18ce233c40995b6a4e31eb456d8b2711221cbc8998d17210649c299fc3b115b549c634586f515b62c9c4488a79147a27ec2e98279104e18e463388cf11a6204c2f7861f155247ae1db8fa99122106cab24de18f5a051c9678a830fce14f464f80c92ad64e9c2f74a83a59e5814928807b07ee3dd48f580c88c6f07dc08880330c6e2d8459a8b6d0ee61eb459288910e5e319c25d8beb25ae1d1c16d8891152a296450b88cf11a6204cad9463783ee044401987ad04f2209c3b98a830c6e37848c14f9190f22cfa6f0d3d30e5e378450d8a5d164e2cdcaad8b1515d6485c16d8f909bc34f4c6f08c671f52290453e89ff160e2b747e4c341082244cc69b923111a63f24764896d033e06541b3822b1f713ea639793d318ce12ec90b8029226632ac0518fcb11a61f6ca13927115b137864fd8a3d14f22c1458c8adb226648c491c95ec945b160c2bc8d8e925f468c4338de08c6f18dc5b18891119e234c402843f1d0e2cfc80889cd0a8a292c3e187cb0586515449746378f5a09e441387730e5e18dc50d8a5d15322c9c59b955b15d612ec90b8233045626fc2ac87df1376270475d933e8c6f1cbc3d688270ee622447d49133182249647e58c6711a653ac31b8a2d165e2b74683908313d128b644888d318ce28b231bc63716313ea6448872f0f5a09e441387730c721bd4899925918ce234c7d48c111f96542c53e8add2ae3420c20d83b12acb329c2288f8b0116066c9ac550b9822224439784bb242e32ac05182db045d509e91c822b195a3aec436928386b617827d4cb1915b629e451e89fb1122420c1174a8383ee2a0c9e98fa928ca234a7d4ca8303ee04447d491839fbe2c3a7d4ca8327a607dc3b9872f1f52319c8c19133182249647e588d329d64a0c5978b071a0348c4680528391a628b63978a2d1955460e7d48a8327a607dc01987ad0ee6327c941807b031a319c46788d31026460c997cfdf160d460e39784bb242e00a48998cab01463f2c3ed8ec923054a0e16493d318ce233c46988131fbe460a938cec90d0610548bd5183960e27dc51c8a75045d3ea654181f700661eb47ef8b04993f16ec7d44a83822200cc3d68827193e286c54c8b63164e2cdcaad872f0976485c16d8a8310c62f5483885591e112a0e08880330f5a327c5938b3716c6556c397921705b62a6452e8a1b03ee209c63388cf1506204c5ad8ce30fbe26ec4e08931125a09f48c14c9f8066051c0fb8891119e234c402843f2c1e5812541cd1711a648ac9974a2d8fb608ba31bd2832bf62c7a0fbc1f716da1adc31b8a2d15d22a0c5898c9f259e55f491b86590a7a01ec0b9817713ae3ff43e68d42993f044435b82c90fd244845ac8b13152a296450b94510cfa509a541cae916da2a5452c8a170d6e3d743f4904121524fa47f14a2d8c6e1adc01987ad02222a0c96792370cb2519c29e8a2c950707dc01986b70c6e291c5898b6d02222d8416487e922422d645418c738cfa1f646954a83952a296450b9426948f051c7ae463783ee2db4448811116c200cc3d68b250ee6) (q (ReplayFast.packedGroup 6 0x1a3c8d5510f9096504c6264f0785c62eda6f3c2b507f1332634a8c0e974f006484248399c26206c74745d19e0e21b22c7c34104562e9c664886c83ef168c490961c806707dc2e8858f107200ca541c7e5019257d48d488512b8520e66f394fc806700cc2c785d103ee53f441c95ba8b1f17440fb803302222a0c2c791831bcf1f9406490411bce01dc03c95c310864e2a820cbbb0ca211ea6f0c3b11bc9163e3d68de10fca03242c788c1117217dc42888410362570c7b3807a9cbf0ec49ba458f8e5e227c3d68279104e163c72f8863113227dc53a8b05160e12ec90b90710bba41046554e5f84f21eb42c78773221e397c997510f8f5a37847a2458f8e5e1dcc6f087e50192443c7e594eb22722cac3718ffd2286163c40d92dd28aa28928a1c0770a7a50b48fc8a248b1f1f0c2a28a250b1e0b0c97c9206a273443c89c908710ca218c3b98c110e5e227c4138ea922ea450c46a843f2342210460751a1a7364c7cb075143900a2044409914300ee4e228a1c7e518da209c9cd87c303c215147fe9142a2eb2f546558beb0cf6484a8a1c1e115b64cfc4e992d51b76163c493846312ee2e24578832f197544e63f280c911a610fc9cd853d0ade214445c510f8fca23f464f90b5a5f2230a6f0c7e50cc62eec34a865108f642d4467880514952a0e2e881f70066044454195bf23052a0e3b987ad1fba227c413872f24ca3044a75910f10c622648438a83160a2c1c25d8cab242e338c6f04a838f5a3f74541510f91a62a0caf28e5f91a6233c4098c670e5e3f2c6088fdf160a32ac90b82db1cbd2a0e3978a82a16b22645828bd5160d397ea758b0d160e338c79689e88ba317445a181110ba22d840fb86b70fca00cc72f92370cb6196429e8543181e2104a498ffd291e275c0bb94b100f5397e35b8bbb10722c4c87d86b7177620e458988990d1e2d6436086bf0d321cbc54a8a590fca201446688131e6624ac5c489531cbd3f9e0f980e29cbf20e458987ad164a3f7459a84bb14b2285c3b98e5f15d20d04734c86d221e1d2a72fc839162618e485d8bf9048e543c9938aff055e0adc1a383ef07ce058c2048c390cc205b4a4785450166024a41cc3370fca58342168e688ba304440fb86b71fba00cc2e88b310d6e20e47f386b72b7e2c3c44c87e50cb214f4afa8ae528d2397a7f3c6b72b7e2c3c44c8fe728d223427f3cbbb05922d5436086bf14a22a3413c8827119a204c045897d065e3f9c5729075880a0ec42434fe797761a6444c8a51151a283c85d82472a1e0dcc57d8397068e33e496c90751fcd174635b85d11fbb1f9406486950cb619644609237117217dc29e88410d5e524c21693e28ba31dcc3d687e501923f743b9889f0f5a209c3978c1124ca2c6c54085d110c6421c59584bb242e32ac7548de1a0e2484a2e8d2650ee61eb42e88de0a0cb2c241a08adea0232c341a08ae29bc3304439786b70fca227c41386592022378429e88d10ed6340c54095f52bca0c0c56f8b3d242e288c119893f135241922e8d2650fca03243d687730ba13f7635b87e51fba1a5432d86590bde17dc29e860f2bea0f727eec6b7113e209c3978c1115063f744318899160a2c1c53a84bb242e2f546559071208315649094fdd8d6e1cbc7e58c110c7220e46f085d1202223443b58d03039a0c0caf285811fba12ec90b8cab0146081c16d8b891efa3c542ee50118d6e196429e87e52bea196c0b18de10e5e2a0c7e58c11113e209c46685851026404436090b50976485c65580a305b624ac48e8b891e2a250c4e19040a16b196c0b18b0702662b72832cf1520814046586813315c517466f086b70e5e2a0c7e58c110cc61a6ca1685d111a21dac68181cd06061604af284bb242e028c2ee820722713f76544893a8ba32eec19b86630e5e3f2c3f28639100a23342c288131e6640443608fdd17760b24331872f1f96304444f88270c7224ac48e8b891286270c8208b07144a02cc8328add068221b42e884af09c61d1c28285a30fbd41965dd82c90d32198c13c88272176091c1b98397079245d46c98aaaa0831cbc7e58c110976485c65585dd0bca1f7c2e58f7d00ce168c926822b0a1a04bc0715011961a2a24597893b0976485c0e385dd044621ac1f483ef080647f26f0c6b70e5e2a0c7e587e514f22c7c58c8b050d7e1b046f086590a7a57d456d834110da397c46684590ed63f2648e899b0939397e32d8de982c604ca6f0cb050d322eec6f0952511a1378616486c10d7e29e43978fcb1822227c4138813123a2e244cd89c31bc22b6c1a0886d093a3df462e820724b61d2c2ab87de9bc3204c46682c914f209e441383532176091ca878af1074a57aa541c7e52c1a56ec2168337057a514c9a99207144920e634788fd08e91a160cd92668c6f1f6c3a482d91bdd07de41c8637162607dc7ef46378d0a20e45b688910c6e07dc01987ad0222233c4698805087e2a0c0c08e372022429c72f92cf2a5249c40ef80ab1a0318d42f74a839d0e40ac4eb87e91c26151496790b48d0b20e40fb94fd00661eb441c8b25022218dc3458c9f0ee607dc5b0927115062ba43458b6d11221cbc6338a9514b2233c4698805102617bc8548451125626b437a8b6d1122174c31c91a3194e38f434287cd031a41046f4807a907307dc088883916c622444699469022220e45b1889103ee) (ReplayFast.packedGroup 6 0x3f2c6089077152257825d5d21106e6552c67e84e118c22da229ccaa724522ad209fd4430cc6044401987b11202184429c93d30f66345c5cf83c9048e29a4b098373239233f409f4b9f954e30ec55c4a838066240408887b10f662e7c59f8b6311222d7c3088a830a724734a8789d915f52e7e397811100661ecc3d889011a2e010c0fb4a83848e08f4a2192e517b252f229cc68d0b6e1c8a0fbcb4120ee2d12021ca6900862f641c9865b26425404a5e81cf084e091c50893d71b9d010e348868d2886473412382bd240e4e82019c0331f4e2dbc5d58695173e100c664884910a203240218aed2a2e4dd41a08b172b864be2021cfa717561a545cf8cc9109203242fb88fd10a62a0c3d681f7006631dc1b88dc72bea55ac07c836d29121b7c3718055054614e49a4826900852eae088803316ca1cbc54187ad16522dbc59c81f71f4e4dec5ae8cab104e227c35b8ce3242e0b6c50f8a9d1e5a3c22541c03302223e9c3db8b650e5e345c5418695171f403c5a34a83822200cc7d38fc3175651145418fa7022200cc5b2872f1cd22e3a5d5c03302222dbc7d387b715aa0eec3b98b3916ca1cbc68b889f14c2287c54e882718ee2bb4958823121e2155c25a9121175610fcad75121abfa4e6a63bcfa703ee31dc5dd86510ffa11ea7e1cad516ca3edc57688fd1d3644e458b4fa780663e9c3d68b2902222d943b98b710e5e2dbc8c18b5d2346345c13c81f70d6e287c54e8827248e174c7e18e59162e341c2058c3b213e198c3e687db1252249c4a0897722422bb4a8b834126ae21b4938c36324cb02ec0725121aad617dc6e386e301f644827e1c773104e00cc0888b6503ee1adc7d387ad1652460c5b78b710e5e468c92389031a2e49945769517168e106c36f86e326920cd440d82c31f861f347098b930d2e21949ba4fc390b63f0c3e352658ee6209c5b286b70f5a2ca45b8872f2346491c932956b028e4b3a932c82716ca1adc5948b5d16e21cbc8d1924726be2aec67a86632b09491e5b78b5d16e2298450f8a9d167219e479684bb232233d48638929276a17944a092098b96038a8c1c03326f607da8bacd172ad94486a168ffd13a93e9e08887b709f600cc56a8b7103ee1adc5b2872f16de287c54e88270ee60eec68b8a6f26f62d748908fa715762e143118aed083608c41b0836910ca03448a1cca70cc617c27d3ccf503e619f433f8fa70e09448635b872f143e2a7459c92d70cf23cb437f8fa7924e26942d685792be52f8631191e4908b3aec9b4890c8ff71f9cac9458f84a20874b0041f7806604445b2872f108a2f843fd8e69162e100c5b78fa715da545c1a08f1b06c62b540688d1725aa17dc58b8aed0ee632bc3d68b29113e298450f8a9d104e2ce49328b5d03ee19dc8ba858e9f4f2f84422803302222d9439787fb150639a65b786630d2a1a645dd868f21760b240fb47fb97c2211401992f90ff610bc21692b517762f64ac989d497c3211445f8be1171e2e7e45e884911812e3e019811116ca1cbc5b786630d2a2eec1648b9f03ef2d743b98b39162e298450f8a9d15da545ca22840506822f2474d8caf1e521eb45c7911d174608ac5948e6903ee331a5cfcb6f16720b243318b17113e2d943978a61143e0d4c5cf87b7165209e412384bb242e543c2ee8b031d7e43bc1d282071d212e7e5ae87731672198c5b2872f14c2287c54e882709f61eb456a83bb147e2c0c5cf84bd1b264ecc2f28abb044603449e44b9f8cc63e9c79681f108121c1c2448577088611145cf4fa78cc624b44e087df1bee1d2425a822317ee02cca1d4be1908a00cc5f04c7798da21248d54be18fca2f845dd9143108222ea422c03302222d945b78b71108a100c63b8e5927ba482421b917b1156198c3e692370cb203249de85f71b8e20143e0837113aa4dfc1104c7788062dbc63b8f5d0fd20bb417484272c1a2bb4a8b8fa716de2dc47ae87e92c1a01e4331868b115a240c432836306c203441188ad50f5a448433085430b7e216c402881b26fa4d248ed8257258a024a890c655030252744ea4c7796e2100c5b78b3918ee44843e682f1115e0e2cabf5121a46e3e9e5ec89d51e763ff263bcb710806198c0da88ad1c2658345c791cd0abe474463b89d4971f2194576951717aa0d8459482310f5a2b52422c03316e204445b2872f16de287c54e8b8f2306396458b840b213e1f343ec87db2412174c32d816322422d745458cad1252249c4b5894112ee211457695171e360d041b193571f4e3ee2422c6590a7a196c91b80c9277a21143e085f71b8e1abc9ec89d4a243032489083eaa41304440198b6516e22c5c84f87db0fb2102c72c872f16de298450f8a9d0c722ce491e8cad125225344af92090f6e2ca413c84bb242e491ca138234a48f001c1a6820929f1484e1f6844502d948263d68ad5147e4686ac58b02a30704440198b650e5e2e3c5f0cbd9246e27541628dcf07fe07640bc8e131ff92e3e5b88b6516de1dcc3318c3b162e198c5b88a61143e2a744138b8f0f9a1fa47098f5d03662ce48c8874917c22bb25c7d1832c1a2e3c7fe91a113aa150c63b4b8f82fe2e3cabe91eb857a0ffa5c7c17f07f60ffc0ee82c513aa033c33081b3171d46867fe934913aa0b0c90351838d22510c7099143057a206440d934902fe0ffa8a1c2bd2c1a3ccc90389d4a273))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4439386b71fbd4a5e73492f923462c428c1d175008600cc8c19263920e22f24facae713ea10145885183a2ea34ec02180332306230492ec7cd022200cc3d886290f660144908524781ee4012908c8070ee620c42cd8c538ee61cbc4038d1718a548060af91ed1b7a118caf751838c722a4452a8ae707624b8c0c69183162222642238405068243ec7ef8c4707d224cc35b8163183e2cca8c1c07526421b345a051759a76010c08880330f621ecc3b9869517761a3c16491832402100c21682e913ea491c1cb83c51b3a538c9089174a48f014415189f5243f095c62d5211900e27d65488a1314aa2b9c5998b110e5e0ec444c844706821744436822b1efa27d483a52018066010c34789070d3638428bad04921f628e45868b0715de340c2268dd1254609948ba51dd8fe6027c19892b70f92164441251a39132111c20283411e8d460e01980430d1e241c5dd869b05da38428bacc652b51386e0bc8e1b24a134ee02180331cae04443b98d3b00661ecc3d880430d1e3e9c03b95f50f9a448491d91398866543ca6e86b7246e01dcafa843306e60de414880ef034a452c32e91378f7e0882890c68f00ee57d403a939b24a24c8418982c50d9e1b4c94e4fa78d1e2e740648fa711813f0e31483c901ea07ec70e4fa78d1e46a485d88b31cd316dcae14d3b8086044401987b10f6634ec72bc9071a7d35f62e185249a7f4a5c8d44d3b8d1e1b3432d8d3b2b0255b428780adaa9621e40564d3b8d1e0f6421c86cb8c221b34347865b07b229a429e90bb2bea1fcc5ce86af02ee0de411e955483d3091c03d411f94963d72021c11f00862d740198b6b02222d945b887cf0e5e4f843d881e915da545c20d8d171726437c43286630cf20d8c59c80d10be2182c5a341e9823e010c5ae803316d604445b28b710e5e4f843d887b304f21dcc69d8abb1a2e2d1c0f987cf077a49743978a1f153a13ec31c81e91672182c2fa900f01a2198c09b913d1b26013c20f8f7083d30ef43e7867919fa4b5c67a8cad1252488c4d889230d96013c0f44d3b823e010c5ae811116ca2dc40198b6b0f660f245a387cf0e5e311468b822326be2ce433c913d1152100c4318bb306f5010e08f8043168d33f634192628a2f22ac91e886d083a24a4105895f0469010e088811f16ca2dc40198b6b188a1dcc69d86f50f9e4f8431c804315da08cc5768a1f153a545c5c9841b21be21941b18555033e176c7c54043822200cc3d886cd023e2d943978d1716e22dac3e787b31202427c28b8043162d31de1118db686b70d6c3a54a83a0ee2d5a4d7c06b042b26bc343413f91a221b4181821123b9047e019811127c21ec43d98773027e085408f8b5f16c6201c44888cf100e2d545b18a51151a283c8da8e3b089e57544f4c7d50c6f19f4695411f8c6e2da4403811f15d60ec463084e1072627a4ac7887903ed27a643286b7168a57a4465860b1a7e181a1c9cd7d11a1047e31b8b69100e2d6c3978d1718c2316c67e8b8509c2095c55c811f0d6e563c46a8cf5078210fc1c98663072a371c72b411f9eba01e4a058427057a58141e083ff240e076408f8b450c16181a31bc77320ee22445488a1314aa2d5c31b8ae7076248048998fe318ce44ac702925913d118de83b8a5514262a44448872f09f61dcc90096071a2e2e1455a4215827e00cc08893e10f621ecc541821516c62d54598861915c9085608880330f661ec49f0813f150609e43b9872f294a08545b488071a2e33f431b88cf0d6e31da31bc21516d231845ad88071e422bac1d8937d1532297450d886310ca36ec96a8cad03ee13ec31b88792b1d18de4038f210d7e1b044988637064a53b263bcb69100e4df45ad8a9914ba233c60991110d822d1421f844d089e022c71b896914d252f4102826695071dcc63b86b71506529410a8b69100e23546bec393168931de3b98c77141e2a345288b5f16c62d549d18807112234ac8da8e3b119e1f5422795d498ef1dcc39794a5042a2da45ad8d1718c2316c67e8b4504ae2da44038f211532297450d84fb072623544688c650d82218c53486370cc62f6499094bd048e4b1231bc5df0bba12d427489971336265448e832504c220cc48787d301ae32b21c9c44d2349085683b88911522284c52a8b572402319c10a413f8066240408887b1027e0e4c35b863715072d7c90f8b628c6f1cbc8ba45178c361a2cac090050bde03ec28b909287271a2ca35956c827f00cc088813f0d9a08be0fb8b3e842b304439788cf11a6201c4098a9116d218dc117413f827e00cc08893e1042a283c5468a5116c62b941d88fe3167e11349914215827e00cca5281f70ee6044401987b1042a1bd448093e10f6609e431c86110e46144c43c954b28da040cac78c7715d635f458042158cc607dc9f0872f0dea18e47e5821510ca35244488c6115d613841d888792a96563c580810311960e1210ac39316d22a644038c6118b6234410a88ce872741dc456841b15cd04fe019890102221ec4541813f16c62c3c61d866307262cfa67ecb6924522c5209fc033027e07da5d5c1ab035a0dd209fc0331506240408887b1027e0e4e30883930e46144caa591370cb504fe31c8773006604443d993e10dea2a0ca528cfd0f621cbc9e98663288604fc1238129175533f69e98279072e0f047328c7716d2201ca604c778e5e) (ReplayFast.packedGroup 6 0x28643e2920129de196c3709145a28a2d12900cffd0dce524c32d5145a582513a89cd03914d20d7401991452ab2345c40b8f33048e55cc3e287c329660b8c89c517590ee2bca8a2c033102e032453487b72bf201ec799903906ba345cab987c50f8652cc17182e12273151489095cd002a1b9c32d43f791d221dc1fb865aa24327944e292e1187540e65348033102e40e403b807502f258149288bc508d61f0c16295290a8a451281cc0332ab2051c81c504987ae0dd281cca6901921edcafc807b0066205c15e938694d300cc5348d1791e234fa534c35d0066345c3db8a691f6f06d414c4fa782260102734c37b10ee0f5a69dc6310a49345e3d6835d00663bb440b8a69036606d43e2927906f12e5e128943494d33bb4aac435d80661b4447b8c9f06ba23dc40b86d110ee21d44768fb7253e49f43e2854507ee196c331944314d20af4b088b3687ef524c1fb847094d30abc21f8fb70cc6510c17182bd05c20de406885df10c621ac58483e708162d12365c0f724d90b364058d0305f220ca088c7d1195a42fc1b28ebb0e8a1782056c80b10520b345c44043857a4ac45d489d4806702b4365811100662dbc02187b10f66241c5b2872f16d6298454e87731a7e2bb4a8b8d1714d21f345ce853917424b4c0c6869b162e1014a0780d1152217dc59c4a9181b22e8a534cd3f15da2d745b28a61143e2a7427d827914d22aec7bf8b390d2a22e2534ca6916721a542904a6996ca22e45b58d3f15da298450f8a9d0cc62eec1888bc905922c5c7948caf1746144c115897f8fa2331a365c0ad02222d94397803316d62dbc5308a1f153a010c44f87b10ee618e453487cd173a06343658aed2a2e2e841198d1725a655b459c8513097a03641a285cb00d60d8c436840512fd1b2e021811100661ec40568b6f14d22e743e6868f16ca1cbc5b587b322422e8411191391a2e1b2a534c68f019255b47348b392bea2bb4a8b8a91157629a406f8b17080a503a548cb6b0d1e032473495f515da545cab68b390dea2d945308a1f153a1dcc0948a69162e0d042028f2925aa503c06c85130fa2249c4ab8b4710f22c0c65a8f7913eb06f40fa4711a91217da056c0ad022200cc3d987b100862d843888b5f100e241c87d8b0f0a720c449d2471196be27d45728a9115660edc3478b5f100e1dcc87d8b0f14d21f345ce87f3177e14e4419817926421adc38888cf11aa06dc432847d1bc92a465af868f100e014431490fb161e29a43f88b9d0fe62efc0fd93210d6e1b3436786d3254648041e28afa94d31a3c0648e6925f527d67d3912105372c3ca349226842b0ebc6fb8be919522f245d1818f90d636ea056c0ad0066010c0c7829b0429144e397851285372d9c483829b0a732e7434d851f977e22f2289cbe917461d1a10ac18f006602b45b38043120e45d45cb829a831f02b40198b670086063c3f98b430d9a56ec14d418f80861a3c056803316ce04443d880c91cd2230497c829a82872e843a38233042904fe1ee85f2815b1dcc08880330f661ec427d80431a7602b43e68279173a063428f813f100e144c6088be925a64124418901718c208cc2d0806b0926266c274413f8a7200cc08887b1008634ec0a180ad0e5e1dcc09f8d17031e403c5a0418f831e2efc9314539806604443d887b304f2010c69d80ad0f9a2e740c6851f09f61dcc37a85390a27201c6088be925a641244188c610466153c28945398dea1cbc44f87730c722a445098a551a2e2fa4969956d04662ccc10ac4bd174601ac10a8bc88a3f1cbc3b98ae71f0a29b44f7851f15c61d244198f2118b60b4c92d94788a3f27bc53684fb0ee61bd429c8add0c3655b428f92108a731cbc3a492d3106620c463084bd05a6144e2ba9038827f1fcc5dd40ad822200cc3d880431a76032409f80ad0a2639a49d24513a74a230497c9527252e2b9a0c7ca91142629545738ab516ae2ccc58883b701be22641a0886d0ba20d8c2e485cb045608cc2078913174624a433b85e4815b044401987b1008604fc0a193a5019229a473486cd0c22540c32d95a50e4a144c056413f828634ec021811100661ec427d87b304f21dcc94e872f0d1e3f2c34a8907062227d429c880718b63184824818f027e40a20c7cb3d031e2c227e4cd610b86162c3e1413f8b022b8c56c86c11132411471f8fc9027d4ac615e9206a53b1dcc0198d3b00861a543478907062227d4403814310f222ec6ce840321f64f3a188c69925f222ea10fc311043e09da8c1c181012d314e44c8eb48a43188c2f741438086044401987b30f6214845b38c530286241c14d8bbf172f4be40b0c6991171050e40380510c52050c5ce8bbf03f606c4589816111320f145cb8afe82871a3c40380c91cd24be40a14c53806614840218c53120e45d45ce869b117945d645d804298a700cc5b3880700861a3c6298b9d0fe6050c0bc93210d9e1b4ca478d7785860ffa629c0430d1e2302290c04323064a746bb87cd177e044401987b10f660144908852118a535de0198d77120e45d445c8042a4bb0bb417482a298a7201c0288c5321f6185c5844d77a53a497408880330f6218a494e918322ea010c0648e6925f2201c63084e11aee526a94ed18322ea34ec021811100661ec43b98ae70e5e345c94e890711722e745df81b10bee27d294ec629252e22cc5ce8bbf03f6)) (q (ReplayFast.packedGroup 6 0x1f944744c199c2655ca534c8950cf222b2471c1c916da2c4c019881710ee2bfc22083470816225484f83e70f9a3d82428c875006517561a3886c8a2f155416c81a11f16175428b483b802e00644e6437f8ede0dfc436481d8136027440e847111d9086e00b93928393086c3f4803310a20724368838a839300cc10d88511c2605e45e288170fd21f943e681c9104e238c53486e50dce20eca0d80191a4e3d6400b92e121bd20ee37386e50cc638c432883fb17c611a441d8fa894d34c843308e312b29238e10d8e1310a205e4019881710ea1fa434b8f5d1736197c373941b0a8a4cec429c4691d0e0252428c21b006617c643a87e507ef1f345a2835da13e2c22148d41504a50a2e00a92a11eb252047da42539a6a196a10dc35d0066205c129887519920a2c10d87ad0522278c4e586e728363ff45134291902e1a2c9678693137e0cdc42d428b806607241ae825305160a444f186e71ffa1b443728631102e21d406483f70f5a52447fe843713c6025468b85f12ab10fde3db85bf10b60cd499d4291902e322a145c03304a618c440b835d03923f74476887724fa4a7c3e2854507ee198c34592cf05be216c4df87ad1831094e1ae80c9039200cc40b88f110a229a421b82530f6e0a4437286e70dc2238c7fe8c9f13c6570c99d8095051601ec07885f68517214c77d82b70515327e37386e50cc64b3c32894d11f450a46534885106ba03240198817052248dc32d95c31cd10a463b98a6904a6072401987b711e2214c1ae80c9102e198c34b92cf0d263ccc64f8fb71a8e2d8c58a8aeb0e5e10141d88341195e50b41b182230522524c81c4d478ee600cc0e480c906ba23c453482530f6e198c3498817259e3ccc64f8fb70d2e214ca149533112a1cbc4328d4715b250b4111841b07620a44a4983632073034443b80cf04ee043ca514fb7aae63e8a6a3c8951a8d3e8e00a80190521327e1ae92cf00660adc4734253806623c40e48a69086e23dc1ae80c9102e1eb464f86e50dce3ff41298c8b13c652444c780951df601ec2f8c17701e217c40db862304013bee15b9326993f0d744c78a69019200cc40b8c9f246e196c734d4931a6b4f8c2fb4c9f83921eb4534803311e2198c43b8c199df638aa534c03306ba205c53486e70dc23ff460c941b13c6289a534c817139749147ae421b86ba07240198ea104364b3c990941b13c61b9c7fe89d1139a272c4f2841b1cd126fe4df86e50b7d18c603b8630937f205c476929f2ae63e8a1aec03306ba23a65348d3486bb00cc43a88e9228a1dcc1ae87ad039200cc40b8fb710ea23a413c88270da2327c4768877253e1f1493e854508e20fdc9478663059241344df8b629f6f23a401988f111ee3cba4f1c54513c53cbe43a914491d300cc40b8f2f11e223a4476904119b923a653488e92b753cbe0e48033102e209c7db90391d0e23b437286e70da2440400c8d27002a3cba81cc46908d63ff4a2388e92ae65564a1093209f6f205c41388f7288e23747438fb70f8a0b0c99086e50dce506c00c8f2f1a4d3ede40b8e87104e198c71883f905863edc37286e700323ea600a8fa89f6f205c74388272c1a38dc7d44f2fa5c23cba7d4c9e51e5f26ac4e88a25006a262c8c84d35977633721aec1c906ba34d40194efbaa6622549fa8d4799e62b6269acea110ee21d4a3d435d83920d743db80c9006634d447895fd177642d269ac1c906ba00cc6a3955902f234d2734d0cd1a1134d640b8d352ae61f14880865b0a8a0b1419c86b70dce1b44a0d88db10b6349c84292e11df5351e01994431c62205cab987c308ce351a1aec03306ba29a603a8817256e0b8c670435d80661edc1ae821b1dda29a468bc8171e6601e443b8d352ae61f14a598e2b0a8a0fdc81c948294d300cc3db835d1dda086c21b88171e66094c03c9327056e205c43b88db2ae638ac91b865b2926520a1aec81711ee16f4a26421ba88e00ca0e4c0330392086c70987e910ea1a5c07d884d1e5e17cc7dd87b70cbe19640d386d118b218d210dc1c90192086c1ae884d80ea3dd21aec7ad019200cc1ae863180f255621aec81700f6051c7d4835d2ad61b849de435d828e205c68b86631e0e091c79987c306f215140798290843707243db898f04360a66797807a843700cc0e488171ece086a148d5cf13c9086e43b87c505c24bb20e4c0331a2e0d7440b8a6910ea1f9c3f48e13109621343e681c90f5a0a6431895770436100c734801f09ea516c11e8379239252240d282910f7e489a734d4a701de52242a2912098b303d49f746319f6e384a14cc4292c0a23a414c932083931dcc0198d1706ba205c53488750fce1fa4709884b109a1f343db84fb18b24804734801f09ba21dc715821b0806072402986312421072607a81c906f1086e45788ab112a50720e4c21b24f21f2c2a181c9034e489e32d86e711d20c7400b41c990ee0dd47158397039244e684f941c9cd321d4128913900a618c491385452912197c0d38e68a44f1374908c525173613e289cc0f52272151432f81a706f1480668b8663036606d443b8375072e072289cc0f5224205dc067811322890726715942911521cbc96988951f9629d45838ac115de12d40e44c598fce1fa4709842902f2494462c927923920de407a83d6a0731b9c4764a6994d20d740198d17102e40e489c807700ea) (q (ReplayFast.packedGroup 6 0x1a5401982911046208440282790ee618e46fa88751c22100c43b8d9d28da2c2444e908907d20f9c56f836106c6082405b8c0d83220bde243848905ee06ec606489da8da18e499d81b915be21848428fb506c61224866819711394216017876c9beb00cc46c82909a7757d429e87c2913b538c6fa8adf1e7257dc4308363016e05b44a889531282257c48d8237210a1d4e2aa95c887bf1cbc572429180660a6414881c90f621d4c019829907be227443a8b09211234ec32d816302662b7a69dcbbb0d361fcc7838d3aa1132c247dac44115e934ee56f8341195e101483a822307ce0c7c8fe43df80660a6414881c90f6209e444e83df0ea721d43a9865b246e2e6c32c853d2bea2e743df817302ee452c00b885184d24eea3a9cd3f00662eec34c869b116222d412380c91e661d4c04d85c323be293c049837906e603ac1508d3a8ea7091ca599041002a4e821efc03305320a4444f88c50ee618e4428946d10ea422c7f985430a7a1514844865b07be05cc3a943df82c60f7c7ac8ad705ea11047da43df82c6219486690a507be3ca41b180d908822bec51a8a71233e144c3e690b4a19b219420290751f6a0bdc1f25089a8da18e43318bbb116222d4a598f33267606e404980b3219a2b5c2209088a19b21944319089195e42942208dbb0bba2bec51a8a711745422e23a8bbb0d365264708508990ca538c6fa822315be57dc164886520ea101418f848906c60bcc0cb82af07ca05b44a889531282246c842c86310c23f2c84285dd096212f448a8afb04c63a42842cb31165e364c0724fb590ca538c6fa8adf1e7257dc432886120ea1014244836307ca065c10482b112e625bc4b5892d12be25d411b832f0fa21d1c25e8b2a9beb32bc56f489d90ee00ca428c86510c62c3c4fb8a75161a2c1c56c889d07623aa496a8dbb12350a4634a865b052248dc32c81730a7a1d4e5ce94928a2f16542c884a9012d0fae4ab81f4853300cc1f5953900661d4c41182990a2e0fac7da8f0110ee21d499d88511a6a1d7c1268e9d1be9214686187bb0d2221423a9c0330532145c1f590850ea654e2842cf010132238c824c7ef1a691d4e01982990a2e0fac7da8f0110ee21d4824875321861a4432d93e3034e4b7c1bc8df4a0931d7c3e187c511c614f42a282e1216a510c32d4fb59042150c82094430cb139a6330949d292d389e4108e269a6b510c947865890a305cc32e43eb80660a6428b8f010c62510c91b81c92a02196432d853d251e01ec0bb887729e2025411f930329a50a6628b83eb0f4e00cca9c82990a2e0fac3d38d350066208c41088051e0221dca968851210a1d7c0578ba90f9214f47348245049a024c03d817d01de196c06781b5021e4122734ce9d2a6650749208e6890a3006400b801522410a660198875168a00cc28b8f011a6a208441183eb0f4e201442888772a5a42143af80af0f9214f47da824d05313ed6a9986631f36541432d4df59612490456f485184a64a8400a92cf1f6a3c8c845824d1eb10fae28b8d3510a22d1478080331042208c0e487b907d6214427b8a4f0ee620148448df5210a1d7c125823f012605f432d86632a6542163e690c30f7622a40b986630cb937d600b8015210a4b841258df51151422644a908903724a821f5c63107d542264308895211227dc51c8b1114ea2c142d4883510621dac3b682f92a5649aa69ac8511a6a451285acfc129e60252842c017002a4b84b0c4d358066072428b8f01121223b469a904d8d2e4b3c8618f2305c21f12820c543149521268618c9e8c6309247914517806640e401981c90c621bd428b4631a0820724019887710ea18c460890b50c1a537ca0e46318066072443b8875209a212441186310066208c40281c90f661dcc60890b50cc648dc32d865902fa05cc29e87c12a5e01ec8fb94c4909300cc0e48875209a2124476908503b2196c33190b5aa6a355a842c631052249f433187cd2a6a22a2826c09b05221a4c41085431c8121264249041806640e643a8b44909300cc42486f50392145e3d982790ee618e443b88750a2d40ae5db82e30875145e60895350a2d30465078a8d16be2c3c6028afa8a2f304428b4e9783a607740af45179d2e355c5888b950a2d3a5ea6f8b408a2f1cbc5888a751d2e3114455851725a53ede9508d17213d355e45488ad08163a5a68bc015002e434c4e64bc78a7a2f1a424c1c9121118c600c80152542005c4e68021112a34bc33182908393072401986311092355c37286e70dc2345c99d48498fea21226abc1c90c6200cc40b87e3176a58343e29573058a21d499d89bf88d638dc049484991e223aa318c1c90f3e00cc6ab86d1109223c431848498066355c36881c90f3e2124318c8170fc618c44df94fa9aaf00cc47480331f6e21246ab4fdd8cb61ca40e781a328bd3dd612692cf2ad521260e48f01006621243af884111ee21d43e2940705c255647ba91449f6f07247808efb00653ea68be8ac707522bd277dc8170fc6327a734cadd0cf22b8a6a3c8952b3134d632d85f703b24f8a64fd27d11c71f14057875e839300cc47181c911e24bbc3fecbbb0ffa46b20e4c8e3039200cc64f8d9b1a2f440470981791789327e0e4803311c6327c71b8d57109221048154c9f839200cc471846908d6523c2a18c192b362e6a08fc543023d238e471803311d3) (ReplayFast.packedGroup 6 0x1f447a98cad101249dc48653bf83ee2d0a9ddc1eb0e01098640582610ed9372e3f58dcb0eb54ee6405802d0ed94ed64048b88a767113c40988d499f7329c67d8cf2a74f1f8cab953a1816e3ee20fbc87103ed4e4e3f58759264f4c9c3ad5389880a01c29bdc8992ad24f428eec7eb1a821d6a0fbc86f03ee3a6a04fc09f0fd61d643ad84d104922eec866409f879e18b443980511bc6184c34c869b177622d445891dd28a63f2404f852d08721f22309c62d0cb2358430941f790de07dc7a3c87311f21f9445d8bab1b3a21c42018b092ad22d1c44c8f46a6a7217c71185bea67f05843fa8c8083ef21c40fb532f8496543a8e5c245239548a62b4875883ef07dc5a24a698c564dea0fbc87303ee29a4997886f267e39649149549162d48a614881f714d24cbc437933f26a63dbc9148b40a67f0a449b4933ea70318ac1e6888ea65f21cc997886f270227dc53a8a39162e2b645778e71889a39c29c0cb4124522d1a9bfc7292b4a1972997ca6903ee0a449b4932ea6f70f3c447532f8fc64cbc93c87590eb6135c5218ba8a6d323fc31385bd111e1cac3918ca503f6510c977cbe718d20b9c42f4a69968a2c2414892ef10e607dc5348dfb26a70f2c8e3533f8fc61d643ad9405049a091495252ef90e621bc9708b2b25de282c5268a8915c62d7457c84471ce14cbe3f187590eb65014124823f25492f961228be4a64f5014991d4d51f894bbe33c953ea5c35074a9f51b7836e074c100519188822a920fbc87103ee2d12845c8ff0c4e223c8458ca483ef21c40fb4e7187323f8a0fbc1f7167d1c5e38b8e710a590e9e32c865b08724e0431380511bae1c8429641f7874e07dc52bc86f168d184e21c8523094e163427c43a790e221cc5848b3f0c26102c1d383cd079e295a845c8ff0b7a32343918153217a39c629584a31ce1329647f85bd0e561c8c0d7944303fa026c8db8a298fd2217a1d3caad14062a045228af5088221bc5a383a7252e0f2c56f4613a3220a4451488ff111e184c58443a795ea0e9c5634a2990e6464414888ff111e184c59588ff111e18ac514908b1b16196a514c8ff111e18ac3098d9d10de2b7c514839916062a944f98a71146a111c94b4a29881630046528abb145229942238fe295072d6c5aa8a8316b94a5e1d78fe2a4d7058c492519190e24512845d10f06ea0ddc9ee908a9e6f3cdc58b510f8196069407f4fc5815e1f2279bcc3b16e10a6e2b6856510bd0a46148886f0535328e56e8ae519462b6a3dad19116210a6e148829b0f6a3f1447d868f1e6d3f1614d82910f6a21c43d2943d10fe3e0c0b090ba8f6b0a4443882910f6a1eac74dd2ef16811ed694b926b0f6922fe34784748f6b3f1414887b50f522c445af8ae71d362b3a3dac29b05221ed447c92e1117e1a3c88788b8a5c350f47e2c29b05223f1497092efaa4e2d1a970cbab16814b7eae195f4a4d749ac58b8b0f15825534577526ba4d62cfc7b788071dbe2bd2935d22915a92eae47c8bf917764c2a14dc29110de3f14935829b05222eac3d293fc97570a444388baaa5bb1104acf4bab97562d1414d929724d64efc96e8b650c024ee296ecb410f9e41dc6a18aeca57b00544e6439b8736377a943d4e116d528ce5b4880716e118065af880716c9027e51982b7013e1802912c09b2975238e2b6880285370a44437829a910f0934791429b8522238c5d5888705360a441e587af24d648947dd94670192196426488030bda4af2912c2910f5e21c41e5926b109a4b7496f94bd047a4ebc44285ef0d264b3c8e49225293a4a1c81552df9b8e03ccaa392cea5bb293c14c84f6910f0a444378886a56b50fc5874d7d808a025c6be4887910e0a6a94fd3b916c9221e93587b505224a7c06484cf10060bbc44391c8a53f49ac7e282910f6a188494e8b850bde17d40298693259e03cc443929f06e647241718fc92af61f24292854309f14a7e17782412af652f294ec68b21c718742f74fed802e4faa14dc29b175721bc148429b85220a6c471d26b10e20a4443987a50f46015c7808887110a438c7f694cd0ebe091495285430a7a238c03d8099012a2eac077817723da049406748e3904a238a8fbc4bb16510a6e7e2829a9b030b9c174837885372d141488d8110de49ac5af829b16c93606148886f052247dc3d7926b168241dc59c8d8116514a5e4398290a4f314f43468658a3ef0a44437829124d621cc7b79077168120ee00a883a8c4b1f3c8fb41d181f20f3431281d094af2b1c52b8adea4d70a444388b0905221eac4388873158e28fc57a526386e6088c5f55227967a29a62058a6916553f164388290874f115c1d38fc4a42351cc58352018d2a11d20b0c7ff02c147f691b94970cb52a460708a9085230a446cb8032a3ef19e445451df849a1d7a620cc411181464657e8a3f159d448661a88c10ebe0bb421a50d3849600c27dac69504a514fe04d93f88533026c00e853f03061982148c29903920a443d987eb1e021d7c6a08a430f9214f47da90cd9fd6196c845c2ed210b069c03d4fb58532072414887b300661fac780875f1a82290c3e28bbb05da2f5a148c29905223c043f586310ebe2eec1258feb086a069c32d4291853200cc148868f11e611d244ec0b705ed0a4601982910532227446c8474913b00cc1488299113a37d646c8d3e913b0a645dd82c90d36)))) (q (q (ReplayFast.packedGroup 6 0x481e18782aa97570bc421e49bf85da47124d9d5430b1e197a3bcc72f0ef2498a2c7c17921850dbea4889bf2675027e4378b47013e21f474d858f168a0dbc4398af5167e2cac59e8a451502280c92987d90fb6113444888d11866204caea436f968e21f474d809f0b1e2d14448887315ea11349e8879d274e306c3f187fb29824b043ad933b02fe26cc5139207298a0dbca6649b3899626ccb02458f97563ab4a528ead1756163a949c34b12251fee16294c1270e206400b817f07fe1fec8e652078302026ca6294cd06e2481c70a9292a99b06040678e6d23b55316075810f019d530640d82c3270d52ee0f98abaa923214c00b93c52921528e70a84789aab10aca5192b1263e02540498d54a963553c5b8458f858a006c21591d7275e0ffc0bc8b9d019a507c2c754a9978e01ea5eec80311c62f72949c181264238dc33083f10a7a4a4aa52c42b1a7e52944418372a94b529412882ef283e4c7aa52c24729472eec63687f11c35515e3fb8dc2a67f091497552c180ea09345f3513d8fda14f4a6a95532a86515c29a86610302555a867d1cd239e0dd412680f500f53fe63f692509d5b1fac75688eb8ebe03243ad409f90de2b7c5a3809f258208568798b44813f027c43e8e9b267e1fac10a88eb116a2eec15e847b283e19541fe42158fd63fac4f1821525f13f563bf90ce9f07105c7424f1f88920c942464dd782f2100260dc79d1fad1ff67c1816182c24be2316c7d51e3d027e56f809f167d07be0f78700813f2cac3fe94a314062a045228b3d168e2d043ba8807013e16a460d87d10fa620d419286130d821afc5c48ff922ed184e6eb8704813f1ff45a094a3168e201c595913d013e2b1c76f8eda842b14f4ac994a4813f2cf45a38b1b29521adc5a08807148a2a0404f81f10cf61064383859b0c262ab41d7905d0429184e3d780510c5a3f54309409f967a2d1c35f86c116821dd44038f21148a2a045019177106a20cc37d87d31d0a027c2278aad075e1232a54cb41168e201c9518edaa94b47e45134fdb83d61c126ebc8d5090220d237bcfdb124d08563ba88310dee085204fc7af1bae027aa51d13d10fa3a6c47785398a720c42a4cc32510650c4618888b8a27b1ff489e8ae515d62b9c83b886f15d944f63fe886f227a2d1295ec46b29212f1695e94911076214e4298181178952460bf8d3d137d4af623493c508d6006495e49bf81321b9c4df833d8a8a0cf2429c8230586214c2a287caa27b2a0c89e861929b144f65418b3916ca2dac33c841b22791ff643e8e9b292223e43fe91aaa9232b7c5a28b2b10de2d1c30c8a0b149a2a24738887315f1520e46988cf087e2014743548195220d82a3bc5432c163062a39c545058a024aa36d4a9160151aea6c8b3883ef07dc58451bf91fe189c2de888f237e4782a1dc3cb0f4a471a0fbd43b03ed517e44a889916e151563d391c6a8a71fac6a091dd289b3c043af54479776196a185c2ad05520c2c13b4e9b9d362d0a913c651177622c4a684fe79e5a3f9c3804e9b9d36489c56c887303ee1adc5779447162221bc62b8b16a88f07dc35b8bab162a21bc58b8e591cc9489e4398e9b244e21bc0fb86b7168e2264ac6543f927a038a913c1f70d6e21bc9138bab205340a45765227a44e2d1274dce9b168550f60bb81b6a77f1f8c31388ff0f52223c2de8c8710be1d6c00b82e70526093a74dce9b16110f46447887307a142b631390ac9d374efc74d943b8da21adc7ef8b46990f23fc3d485bd190d506e19a941aa85b2dc46888b68a84f02bc3e24ee790ba36ac42b4e9b9dce21bc74d4dd78c5a01443d78e8b0de2077c0ea8dd6a843005400c801713a53b9e7738b089e8f1f8c93e4ee7a77e3b9c35b886f1e8e546299fc8f90f3a4cfa970cbc90a253b9e44f83531dce21bc9704ee78d6e21bca108ee71fbe2d72a10c6b71fbe2ce2a0dc7ab10ad505634890c29c4318a42de8e20993f1f8c47b881711da21543e18c9f0b7a50127eac52b1faa14b2a09c44502654d96070867b0bbd4d5e07085dea6671f4c1198be89d7b009c75e4f0b8ef63c2a8e1ca7f2385389e0be8e26a5cf006c973509191f642428aec0a522b94ca63cd9332a6170f249b250338b8e4ca2063c345018d326e9b98c9a97f323f45fc8db3261528be8ca8a2e82231f4c0884f7f875e3dfa499c58512653af675e90328e072244381509b875e4d5a054c0a92135503e00c94c2a38722548e14e1b9c3601ea8edc18123b504863c88120a32f029c8cb4e69975239a26bec03f1af9501e03a838a9c4f389ca7952e7a5ce0622848c61d21211c5e38a8716859b1dd416650ef805243ba508c01914214576012915ca71b21d49c650278f7e409a036c2c500d949663bb925897ff0d4c5ff42618e6e098268bc0191a2d4ff63bd95d8939f01e44e74c27912e309a9bbc78926ed4ca644993289ef30cfc7bc40c78b96031a923c61f248d1b2e34b86ca907301d441c48539046214a146c3410519400e801923698f7225463d53158dba4c527e9c5bd1fa54fe61ed9568a7ef1a542f753798dae4de28eac5ed23a94f4e46293d2a2db12948b651b985e246e29f8c927195a2e24130890ca7d720d437d848ca7c30b4c16d8cc10df620da9ecccaf04460ec479883410efa10141b180e101b229145408a03277249dc7b68b3ea4ef1df496a85130456) (ReplayFast.packedGroup 6 0x145e694809e874f027c08083a71366137c26d8a110d9e150c71b8517297a373c69e888523a1145e04f86cf246e145c34695ee874f21cc26f8101013e34a4a3683a704ea52c49d5844d09b628443678e370b62373c1628713044116c62d886cf112252f42758d791c3d0e9e04f87af00a229a41e78717266e0e9ca4a82769367189c47d868f117a10bc97c85b72125137e04f81010f4605844d984df013227324d9c09f0202137c16189d3136631ac04a49b38a8a131cabd94151365274e9458e8689bf027c0b084db09be4cea4e6c09d0586212c18c89cd18d6274a4e6c9cd1b9d274e77984c7012927363898cd282c31a3c0b044df8d9e150c26f86912a0a510a389ca431bae398226dc6d30acd040604f810103ed0c46157831c82030c4408094c109b51c2e1fd83f902f20604ada80cc8203136c188881b09b61c2c188809f235e4dfc0808713087e118c9d68d09013e46bca1593ac90970b0c6e0471389b60c4416187c51bae384a080c4db0622027c47f81010e260c4c4e6884b0f8927366d693088e27040426d809d09ee0c4404f91af26fe38dc38993df13a51c4e47f8df128860ad4199885b23720fe2080c4db0e16015c188809f11fe04041868dad10ad040604f89cd0b7621cc04c91af11fe38dc0938dd90d221c64389810102b20f426ecd52d0cb605e403d833310ae0c745d58dd904e5274e7438a4f0129273647f885d0666510c6f8488582f22eaa3bcc2ef2acd136e04f83110ef2136c47f89cd13a6210c439847903a6221439549d3939a027c188877909b621cc23c817f03a6388c86d89d328860ba416f83fe9c470c4404f877909b621cc4e6847910963cec922944293a7388c04f49cd813e0c448d7937f0e161de44e988050ace21cc40c89cc93a70c4438589d3252e48aa684cb6516062bb456a841b294a0cfc684522b813e48ac2da933aa457027c3bc8e2391fe36b442d4df1aa5618ac3914dada80e384a4e9c311013e46bc2b387798d9e1b4c99d44dba6fe0c4404f877910e6274c23c833d0ff6136c93a80932456510c8e692b093a7027c18888ff0ef21c2c8d7929713a6159c40c933a93a737c4b0247798e164dfc188809f235e23fc6d683d110e61de423c817f0cb61984a218713268a28a43e082e907fd1de694b8779100a159c4e685b51c46274ca954dad8e16015c188809f235e4dfc47f862b10e64eb46d6843f08f205fc0fc81dd0cb60564348944302024ac470982e910ae201471d85fe9b5b36b494bc33905be0ba41fc4dad8ef220142b389cd0b6a388c39189d3a88646e4ac149cdab62523441d47799be2215c4e981791c251c2e188809f235e23fc3d5887314d201543bc86b70d9e1b4c9ea8335139a0f2c44782ab0e160c6442e49cd8622027c8d788ff10e61eac53487790d6e1b3c36993d500aa273421f8b47252e2d124e6d1af11fe273212ac2ef04a9273619a87ab139a506c6f88dad229d451e44888d28ef3027c18888ff0f5629a402a8873235e1de404c8335228e0f2c15582ad270609a41238e37012a510c972514786221de419a8099013e23fc3d58a6900aa21cc8a3913f2706506c15382ef0715451e1888779013e23fc3d58a6900aa46bc19a87ab139a506c6f889d31b5b05e403d8bab1bcd274e8e0865a939b026404e83151a1e10041fc82a702f239823bcc09f062223fc3d58a6910e646bc9bf953f0796223caa384791c6e36b4123823d28864b944e68a2513a6451c3bc554782fe196ca218713066e28a2a9fc09f062223fc3d58a6910e646bca9f8479267616d4a95869128860cdc71182e517560fe2a9fc09f062254fc3f48d34aa7f027c188953f087e23fc3d591af1a6a0cdc42b88052ade17fa94bca031502291456f9297155954fe8d78566aa730c3442e537f8622027c9bf86d30d9e4ceca9ac7e3220154ae39495a70cb54dfe04f83112a564dfaa96cbd9057e0ad49728094a28f473421485bb228d4dfe47f8c1b0fc65014b068c9909ae16ec391862b26fd54ae04f91af18360cf42b3940519324f1a188c09f062207daa94cb0f162e2c4483b8b14aa0b0af486187c8862321cc04f83110d6e34a4ac78b469a5323ec29c416191f6058445e49d1867e34a22c7cab520ee2aca26fd23717b2555c2c7865c8623027c188950510e6274426f868d28860af4800913f08f2507ca8190271c814006af791c1237219543e444df97b21964a80932109be005c03691c505da55e24e8c8732a0a027c188809f13a211e493e87ef0715274689e809f1c6e57bcb02851713a234f40bc90c31cc240024e8c9d113ca28744c58035135639c44ea45178a8a48dca2191b908f5137ea5e8545246e1a3426f8e41149e145c27b551988362bb2a85c27d0911541604f817f0cb61a34a2191c12a07507c15e91b907fd53f63ae82ef0eb151b6a368b028acf0cf40bf8e371a7a024a19ec09901360cf2188c8fb0d1e3394188842f25f2159c5de87290e46521431581fca9f72dac3e78b64a0df2bb4575906f15c953ce5078a51151a2ebaa77c33504da0aaa6fdcdfb161953b65758ad31a722c02187c85f10aa0c3c19c54e18d3631329d6cb3716c62c9c25d93aca9bb14ac29485630b8553662268384a9a3498c56e54cd81224cdaa52c39907422af29c3c8c10ade4be2931c3991979386634d8bbb186a386204fc871013d)) (q (ReplayFast.packedGroup 6 0x524a2e2c8e51736150c14c869309ea1714a2d411f90ea239408f890917a60a446d58b09112a427ca9987cd0cc648dc32c865b0a7a05cc0be807b012621dc85b8d0b182136ae08f8dab16892f4e47283f7023e36ac484882105224a846938f590762350c5e98d169213047c6d5886f12120fdc472887711da21d423881d90cb6198ca9b8b449b57239414886952402196c91b86591b5614f47dac173173a2364a49411f91ca3d7471183f7023e20844e5d2bd08cf21d499d411f90de23947ae8e23121201d44e588ed1756430c17582ef08d6047c15f87b118d6024415384669c471a543f9946087ef21d41fb4df1926240b21fbc86f11ca214c1488823013236ac48488ed07ee49f26d5c6951f6a48dca3384d5219a3db252dc2af29f1239643788e50dc22d0a472c6e10dca1b9c99d86d110de1b8437286e711ca38dc52d8e23168a36ac40b81c91be2480c1ae87cd1ffa025407985f30c6a481c56383bb27c936ae43786d111ca1b9440b81c91be215144f18d090f9636ac18488db10b93bd684f8b0e9c47296c25586e50da2239471b86e10dce1adc9018b4526762c6c3c18a8106ba0bd459e8ef5140629145848adf151632bc1d882db1e62249c5c4859d09ca141252dc6e50da2239440b886f039237c471b86e10dce55ac8fc8a5a9be31a5c96786930ca2384c2df8d018f8e29e616f885894b713dc52790db06ba1f347fe933b012a37c42fb48e590de1b845a186d10d6e47b49018a7911ca198c71194751a1a54c2472c6d10dc221bc680956b23da480c43b88e515ea39148df92070c6a55442f98a5b01f63c0486190a2a40f03e49f78d4d27ba092c26c51bf874a51ea680c6d123da1adc9018a79237e34043318e2328ea3434a5a51bfa3da1b84368920314f212ac43b91be9a0321bc37086d1240e340253cc9fb16462c9c53c8b05180a21dc57852078dc21b9427b8a4f0dce21bc8f692030e2214f490388770bee436c07680f706ba01ec3e68f33296654ba903c8232542228c7ac52038dce1b9437091f990a64cea8f6c69511b64dcc45c88bd173a069c0d8865f1f7644a28dfc78315022ddc6ce94e315ea2cf45a08b0915be3de42d48f3108821014a6551918efa1e0c591513d866e091c1564e1f9c3e2baa5e9d09f17a62fba86dcaeb11462c5285bc2430eb52c863bb87831641422e61a807b11820bb43ad4f0383d645da15fc017057e4f141fc4e5f8792471a451c341080a397a1cec1212a660e7444a88a31e0636da824cb6315d643c456950018f2a2c823c5c78b16c13cee5b4878916c53bce75083629d2f23cc9004121a13e2c3c560812115b138de4788cc887372d845b68ad116262bfc1cd8ae89c5f36a457c4e2396d22d6c6868b269c3f04cc58a4df1a40617ba6eccb6327b6533a6ebc78f0f222b0a6e7d191154d36b68b1842705c20ffa4e9c9d316d135e62f480ce9a5b07cc5534d29a15e5372684c6e50dce0062652c6e51042047a635c015003200fa534c1ff035606bc2f9489d8412227209fd57d259e04fa508d5b1233e28fc9504331a99a343c903431d856e0cc418e49d5962a2c0422089d093a72ad457e8b571cc62c424e8cb1516b62ae47b98aea939b3eec3e549b38796502a442d0b727ed1e362a28eee8ef32c447488afc8533198432c81a905311c86ada83fe8e2f11345804713915a1f3c9ed470b857a1fa43e245b180ee38ba2c7c2b907fd145e6bb91da89b72b9419f8afa874f134497c41f790de07da14ec8ff0f5629a20fbc8710203027c08081f682c3163c55c4101813e0404313816111fe1ea4447829d237e4e043678ca4853b027c08081610f5223fc43985bd053a0e9c84586d3227e54e423c43a78f524da436983a6853b027c080862702c21ea447f888f235e16f426d83a721161b3c8f0829d07a2054c856868d0ca6470214ec7a9053a4cec40d885c874f4e9c9df416182c221cc1d3809f1a5216c428b870b239a200c03a92b10ef11c2e346853d290a44fc23c83130f9516c689e85170fde510c92882c30f7e521423c43a790e60e9c0b0809f0b621c2c201842b239a1a34a58853d23f21c4c3e68def16d62d9456a878d100a3a1c4ea923710965062389c53d23f2564c4f194bc8b63058489e9604874f058404f81010c4e1ebc43983cb111e50ec47d83a70a2e16c418d830d062e0c4c15287cb048e14f440145b188f21b4c0bf8f3b2a0634d228bd27d283e11e4a2186d326410e9e0b0810110e6027c313943b0f5e0f2c44788fb074e51b4b0280790d1a4c8435b8d2d168d0e9e3d786270796223c47d8b712c0a01e4346959082c3027c08083a710e61c4c28b8161087e34a42d893ab1122563c38b87211c762e4c7c247218f9a49f238bc6b7275611e404d88251e76198ca2182bd1b7e34aa389c1610202027c4d9822f845e2d1a2d8d4ed16e1058604f83a7087e05845a285b124fa1fbc861944302f2196c35b9147168d16c604f83a710e611e436990490da6507ca218f3a8a2f189c02883cf1d2e11e404e85b089bf1e0467643a789be21cc1d3809f020226cca35946d0a2e2dc45768abb0836274228bc09f02020e9c4d984df045d0e9e1d38099013a21cc26f8101013e145c2d894b12756563c35b82c307f20b0c389868d20011c4e71b9237012a1c4c73b8e868b63189c3d7805114d20f3c8f0872123d9) (q (ReplayFast.packedGroup 6 0x131437386e50dc2188c3658b9d1172032446f8d291f8200fa09dc11f10de23942798663259e1a4c34a813b170a0afc00e80f30bea182c60b829129fa32cc7db85c310420a622e1c5c309f21d727dbc2471a42100ca5c8b44996746e49644c1790a632948ed42bf90ea047c09d8b8511ca13cc34a8693259e198c43782bf052209c4a7e85c3182e3edc659880523ba148c2f491eca3bb2dd427091dca3db53f452785270eba024c12382bb06ee0a3c11051dd8ed640b63978b3e99674b3c34b9617012613e412082bb0a462edc6594c1781321e3427c8d7d0eb90afe34a869310de214c6529491257a305c15f80191076523c69385e90e5e00849bb8d798446458a09dc8e509e635e434a92cf02763bbc14894fd10ea40b28dfc6631f89467682080149ddf329495e80148277239427992cf023e04ec9aa860b1dde0a44a7e813b26aa047c305902ca1b72d7c5878e4316c540b627986630d2a3bbc7e24fdda8a22db27e2cb45296a390c5844fb7802e349c9508019286220ea777c8e509e635e434a8ca506dd04ee47284f31af21a5434992cf023e21bc31185f5182e0a44948827110ea04ea138c09b0a863bba09dcb75052203442e191e10a4604ec028814d09c213e400f8545200609c45258395100a0e6c6ce876b1ae60f7c6e3cb0f16c61044a674c17823e3294a4892bd182d35e634992cf023e027404c88531046170c1488877209a371c7db801d10ea292c09284f90caa35e42914fb7813a02644298dc70522208c08f886f0f1a4d5404a860b1f8213e417782eb0eba09a41ea82a49b8f0a4408f86230bea148c076878d10ea13e2279c8e5023e21bc5cd92370cb2196c29e8d6109e621346e3900f00f63b4c7db82530126090415d829109f23c8c9db82210a4e095c14791c9277a201459f937d16853ede0bf933a9da70264429818289e72394279811e94f313e429148e5823e1b943738a792406239496786930ca2170c7e28fb7170a31c46848017002a01147694fc5a59e1a5c82690c31e46208c7e24fb794f223949018c711a2d3dd69f48b7715d1345e37386e51a4e4a847ac8d171a8531c64118c8a91cb480c53c86e1023e31c45f0884d1b8e17dca4485450a7a3584472807b110e3b4e37386e5023e21bc3ae8d7d1f6e349a6bec095056e5162685c07700ea39044018545299131c63709203114721bc4514a798dc221bc34a91290a42522429e88a3109a2e74afa48a396862c244518ade8a43236c29c44f38a423b4a15fc11f09a64b3c349824d084e29e463884f322c60afc00c85e91af93276122875e98e311a46f34c17803235f2279c09d023e134c27994fd04860ae43d393b694f311ac0bf90a6948f20b424748e5894e39aa3d9c5550a9e1bfa3aec7b300a6149a2e2caf918ea2a9208fc86f023e365a1aed2bd291d047e472886f023e1a2c60f8b9b246e196429e835d102e072476083f718e21f8c85a875c86bb239408f868b246e307c2e2835d148e0a4453c868b148e21dc47286590a7a48dc5cd8c1f04a632744118c16993b1a2c5cd88e5246e3a5c437801529e1305e85a90c30eae05dc8b34a4791ca196429e8f5d2c0a1fbc9a5435d8b8a239408f868b246e307c523829106ba29e669a817d0fde42dc049435d91ca291c14885c5023e1a2c32c8b9b1d2e307c9f190050c3e0d7441187bb1a4e4a847ac91890eb60edc1118bee86bb047c472868b0cb2291c60f93e3200a187c8ce8e97173614f491b86f50ba618e45a28a8106ba005400b92a11eb246240108a7f1a6e350c1db94e486bb42d43e6835c948f239408f868b1736307c429817f08cd171608f868b1736239432c853d0b8248dc74b8c1f10de291c5ba85c5013206e495e8d3502fa073c7ee82c901261c9410282bb0c3e2a0453c8353048221dc46c8221276e4c6c3e2825704f21f345a28c110e5e1d246818c5d1f9608d42c1895b1262202c183877894f3239408f868b1736196429e85c1183e17140e787250c3e48dca338ed28b8b239408f868b18e2047c523868b173647e208fc8e510de047c40b81c90b8a29e464e8c170fc64e9c7eb92c11c2e1d6c3e2951b2afa42d40574c9d81363b0434b92cf0d26384c79985bf10b20b7c17482e7175234840494c1794f2047c2e2881711ca31c434b92cf1c26342c14ccf33013a150c14c80970f8e03cc057944894f321d408f881710de07242e28c9d11ca305c04d8ec10d2e4b3c3498e130b7e29e43e24ec1a46e196432d853d02e6384ca494c9d8fc64e9c64e875b0f8a216405783351485305e60b811f0b8a342c5cd86632a6d342e08f85c511ca23a440b8c710cc61a5c9678e131e6652cc7d14c71a46e519c1294c17823e23a45a2475da84e1d6a2e2c8e508a7205c1fbc70b1eb9047e43a9191023e21bc4728c7105220fdc2e28d0b267621dc0dc8a8108a627ec5918b05180a2bc2229d0db08a612ac7ba875c88a72bd45a08a8116122cf47608c170b5240b428284e51262202c22988311f521f3485150db95022d045848b3d1d82305c2d4902d167e1f3c41882cd101224c26d5c95f2439342e43788e5023e31c41488b450d2a477491b94672ad531c608f83f710ea23947ae842700f257bc2358ca526750be62d494171faa1cbc9be8f210ed60be465684e512612f4e63887589213350c69b87cd0cc61f0c91b865b0a7a) (ReplayFast.packedGroup 6 0x5dc0d382bf012905f642980990242196c9f1811f02fa3094145417d8242196c0b180c910ee214c71b886f16262db457f8895088205f2145c11f05160324090865b246e205c42984d3095602649f1898f0be608040bb8095167e3ff43e692d28517214c04c825302431b9c37286e10d6e21bc08f80c90392205c71b81210516366c6848dbd174e349c00b8c6b1cd60cc48c480f90c4629a40ac4331802e31ac1de8cf503e61c142cd852723c212ac269883b25a61f344538e8305570c7c247428b81920a2c429812110de047c06481c9131e205c71b8be111b621dc19880fb109a17cc25584d30a2a21546d187cd07ae0dd471584032392088c4558861112a1d3458742019c2601ec1998e8282430324100812105174b3c328883884031b9c372813f8dc24cea090c0c9023e21bc0e4898f102e236c19886cb0192205c08f898f10de072446d833110ee38dc90184370516131426986e70dc208041ea84f3012a3ff43e68b3f0e5e04846d1833504d214641554121824204fa198ce1300f60ccc42b428b8dce1b9443780c90392205c71b839b0a421a5c9678331209a1944709961710721f1c6cd80911a4e31ac05782df054e0a2a290c39b0dc2228a28ece13290d13ce0bb8fce87371b9c37286b710de047c06481c91c6e214ca488eef1a122e9c63580450a4e14a42cd8623196e462214cc77719620a9a147c05122dd05f68bf93fe827f2ba45b08d0515a10486090904882770f1402894ee823b136c6ec40fd866a383a064c0c90da2047c60f861b01fa032c80240fd81921b4434586590a7a21bc08f902f1d2e307c91b8b9b0c3655b425580fd257a073c43b872711b2524c3e690fd021f4b4c4eb40fd921202644118d0b1da5032608f813b09a6133c06480fd027e03cc087839b05220a3c2798299013605f42e1865b298a033c33185e7023a34a47db805285330054716882105324b3a279c11f0276134c26780c9027e03f4087851d051f13cc401410f80361a548fe810e827f21bc08f813b09a603f406484cf098a04fc29088e5051e20144ea92bd0126170c43b82bb048208849db8257250a274c5088b1316c2537c5b64a11a6fa275e6088b6293ab04ec06480fd11ca21bc08f84d3098a133c290813f09562422147c13b019203f4472811f098a133c290813f09a612ac4378909257a024c2e18875052201d415d8241176e0dcc1bc8221276e17ac1478d289213503ca4748e5823e13142678521027e134c04c8853104602547e0880305e20bbc8b383790bda196a290c11f10de1a54afa90bb17c22e748a580fb10ee0afe1bc8375047a0f5a07ec0c9023e04ec26786e10dca1b9c07e80f3002a208c43b82bf25b639b4067865702ee01ec74784f385e20bbc69042bfa59e19446598e8e821f03cc08f86952bea42ec96d8201287a2e7207ec6e70dca032408f813b098a134c255886f01fa043ca618d9a821f047c09d84c5099e032407e86e70dca134c4378823012a3f0443b880305e20bbc8e48d7d1a3503f646d8d3e819321d4279813b0192047c26982bf01fa0e6c2908821021e0052290c4f3057e032407e85211c5a467496745218276047c26980c901fa0e6c087c17d237e196a055c10f015513ce437813b0956047c26982bf019203f427984cf11ca147671394b32af90e6e4298eee857f032407e811f0276133c34a865b02ee2e74713418380a24782064c877027612ac08f84d30dca03f4373801510a6032443786e1030613cc4e9875d167e1f3c4ea4183823e1b9407e86e7002a208c64592da81931b9407e86e7002a214c37086b7003604ec08f886f0d2a4b6c43b82bf1b3a134c34a84ab16ee1d743e688c10192100c0c1839b0a3a404a1cdcae715c64854551418387aa060c15fcb5915d22c4c55b8aff08823dca0c1cb770eba1f3446092cd061651ea07ec2bf01fa04fe652827081fb21bc08f813b09a60afc26784c5095604fc0c192bd012621dc2e1807509e60e6c07e88750a410e6e08f813b098a060c0498877027e4af415f886f10ea0e6a279cb6716c22db43e784f28a43133c2e1829109a62dd42558521100a275c12b8b451f8a284433189090a3a17ca508ce811e4e393c12f8ac6921308ec48449d79a062cfa484c3d50551170e892957c87370a442698b75099e12ac31186cb1a5201ec028839b0a4220142e180d124da198c86d872f2a8a1d2c11893f51ba6390c56745c39b3a170c6e38ae48b873a746ce872f2a8a1d2c1b193f50822374a290cf330f9a4b4c5728b0f12122d8a0c1c875027e21bc08f813b09a61314255955f002e4c0c41187c50f9a148209fc11f02760afc26784c50d2a480432d8fb5057e1a5432d813b023e133c26984ab10de060c03a86cb034e04fc46087cd0c1614863ae84f2830701ec711818286631b9c3728c71002d0afe437813b0956047c26984c5057e0cc437386e51a2e208c04a8fc10f9a13cc9698ae5161e350c5b144f396ce361c5b043318dce1b944299491178a366ca5b8d26857f21bc370811f0276134c37386e509561a5429082bf0b8621dc1ea84f30be614744eb882306622842279d181167e23043e684f293af131426984ab182e2d9c5b089d71f8247763e68d86982f4cec04a8fc111cb1f343aed2d3167d170e09d82bf0d2a047c28d8db92302236c45e44f3a5a62d0a15fc695023e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bb4581918b16e131ae5718af9089a498a612d4ad00f5305e5278ce92c2d2f1645d88bd0fe636d25d2c7d121a92e6e45e87f31b652e66126807a9717138c2728b8a83df19ac0f742d397d220cc92d82d304f651e250ccd7116a22d6c3328b3694231b5499649d7917622e42168db293ab21b483e8369068a243420c8cac93a743ac3ee49cba3724c5a4c7c1df0dd51bc603d8c351b851bae37580a10de124262b686ac91cb028401944efa6da23942ef4127803e08f48e58c85002e049c2778d1c91cb35c43328b50824f010409388e1847a09ac15448df8b16165c39548bf817206745d248a39ac61d22429c4d31c951e8e3d1862125211b462e38b528d971a8c85d45d586ea473c07d82ef00f511c63f888c086bb237c47081e28667430c3af824d048a4a942af807a863b06c461a43138bd606941ee8b9d25bd09c60df81bd070904fe0f58c7d197502ae59c91f716c90286437813f0da209c405083130d9602aa189c0a1027e23cc055cb6d01562c4c44a887715fe11041a3831c85230e8c55b40ab8142214c1ae40a1827e1b441388333117e21dc472813f0da2228c148887501562d0440b88ed193e23a469a94432ab20284238865b06260c3493e817710ba1f342ea85bd04422c841118be91de923a63f48e4710ad239619986cb207122fe1998875117d236e126875a917f1b2c451863910ee22fa451c6cb11450cce09f86d1066609c604e882104e2150c410813f0da22f8c1c586612c2e460a199c8770665236600c8fec866704fc47988f7114623645888b69112a0cca46cc13f11e6228c31c8875117f2d1457a88bf068e2c2245fc3a516122254205844114fe369c66891f507ce0fa410780bd05ed228e42989ca863b04fc368831c90771f54893481f815236320a1cdbb02851b2e09f86d1117d0cce5889411027e1b44588833315f914fe3cf85be827f21bc09f40cda86a033227cced901c50dbea688af2827f21d4055836f027e3a6a1cdd4810bb909c62a190410f9609c400d82c6866b29fcace91c2827f02ac09f836f2289072640586ca827f04fc1b781c91042150c1cd88770a7d072643b836f161204fc57a81c90522514c7b68adf05f3088c9c441c986de2c2457a834703924cec0dc80ab165604fc4748b41167a29145408a03167e0a4440f843f2192400c7d484f9074a369c17c8b1b066a198240fcb3f027e0dbc59e81c926762bd405588e916821e24397829116120d1c0dc8b2b148a2a0450183a50882369c8be881f09f20be458d93d9066a2b7c6fa839a85f31e246b484bb09ca1da496c907105f1207e91b854517760e6c33087f31cd220140b182af0ed60fbc2708863246e3564527478d8df620d21b7c1c9027e02ac3c6836f1042150c5cc86611dda05e4a54421b8ace349c6e082bd2642086c5e386b48f1b04fc29c95bb0f17237498f474d82da0fb2373d11520bd1b9612586e187920dca365c2651a0519469348afa8a430344891447588ea2d9c5af878f164511d6290878b16490e7659284bb16c1072643781c91b2d0cce1a3831c8393214c0e480ab1e5d0c762058f4a839321d409f88530392208c0558291073a2dd45958b3d16822c2443b8af5167e0e942208347070a0e0c19985d504ae512c563847506390cd621c8d61066a486429144758626208c46e92b70d3611d218ec82307360c7429e8bbb1a25175604c878d01290cce220834728962b1c39783a5148a2a0450182f5013202749818fc1256e1f340c68d870e9232ac25e8f39066636ac4944527961a110457c45218f12400228ec9c71029146639785d48a2b0b643a444538efa2d5a188cbe7049201ea11ac95d0469072640f81c906210e7604c809d10461fac70b94b3143242d4a23431191e20c44186885729c211d21cdcff311d90cd66b0935c8623207c47888ec857f101c24382cb07c905f62038926827f1b9c372813f10de02ac370817d10a645120bec8e9104605f43b98b751c2e1fac46d8c8085171faca268f6c82fb0a2c43b82bf0dc22d0401e80ab0d6e1b8417a88531d3653ac584882314062cf457a8f2d074a11041a38a3f1d220e14a3d82630ece1da40be833315be34fca299227167e34ec3e6831086672c6c1a383a51406101403883631e624f6405a92770f4e2cfa198c58310610afe05586b70dc20bd44298e9b29d62c245a08af51406291459e83a508820d1c51f8e91070a3cb413182bf15be34fca298b3f0e5e1dac188922724150c465f48d871e721ecca3c42bf868e11041d2840500e20d8c7988f81016a3d4c48588090ed50a2e37080ab165509de84f8b0684031074a79417d9e5a16a46718fd509ca3c0c38241219c5e2c3208fc31f062103265918cab16bd02ae08f80c901561b4447b94fe81570afc96780c9102e1a5c7098f332c2e05f471b80ab05160cc4049902b0f8a02bc69040ab857e4b3c06488170d2e384c79996170cc605f4090886f023e07244c78e3704020cc404994931fba21dc63187c504ee2ddc05782df01560f54152839d1c550cc6437811f01920724090817d057e080471b8817259e1a5c70983311e66198c7d143318b66150c68042bf8242032440b8ec102fa2e6c233428b8242080622980c882fb047c064898f02fa1a5c28e417d8242032440b887710a6026408f898f10de48dc32d93e302fa2f8412985f30402) (ReplayFast.packedGroup 6 0x1e9c63149d793ae30d4352842f1179349e9c0952301f252fc9564c818fd622e43ac856919013316415848e88df11bc00a4c95917a1a94708403f91f600fc34f9091207e548c45e88b901ee413a5d3c56b0bdd289604e8478819b289406688ef11f62e9a54bc8d5152e234a5d3c873174d0336066801d003628944778d54819b289447788fb019a21cc0fb8ba790e22cf459d8af524862d1a54bc8970bab201c5a640cd944a0334636842b1106175250ece0b0ed922362f785f30ad61aba066ca25143a10ac4588b9b22b6033407fc2bd1b690336066821d05c203fc0d98cc481ff03fc03d837522a615a44468758944b10ac45e8a97144a2e6e34a81f6952f10ac45e898b0036384403a9158944b10ac45d88bd0ada262c8ad82e51b6a01ec06681b3043a454a50ec42b079a43041b9837503ee03d407589e505c201ec50e88bb0ada22f250ec42b079a0dd407a90c103ee03ac4f28373043a0b844778873143a02645ce914100f6026c47c853b1a6128760c28d772721279621589e494032e7463649e5a5fa475a2eac7f10ba926ae6dc80fb1739262e2158bfc88cf1f3c6ea40219a323d2478e40178d763f7a00ac019002a005c0108e9c808b1ecc2ee403580925622010ce8f291e0084ad883bb0f0a119c9a480170032005402289ab131600d46de825f089a47bc1c48cf910ca21a4435834b18662714468876f0d6e072c409933b171224ac303890f1296138c249810b2842182c3088a25174e177480f83271e290ea61d48fc6938b319c40885810ee126f64348343068a244c54b893510261db246cc86b10ce1e145e888cd2895230e47991490d9622ea19dc7eb1e9d0b3e479803e843708ac786886c80430084233934881230bac19d403f9736275a019c64d0a9a22a2010c019002e0054010844d1d3900860198d27002e006400a8e3b2a1a23140108e3708f10086747948f0066349c71d88131122311c469803f0032005c00a89ab131600d4048919f074a00844e28347260e44d449d40219d1e523c00c8017002a26ac4c580350066349c048919f074a3f8c7ac81470066349c4488e8f291e467c1d291f51c76204c46986b7188e00fc5d388c5002e006400a80451356262c01a8dbd10f60e2c01086071d72508430486c5144a48d46b782dd206d02460198d270032005c00a89ab131600d46de8091072a0e5c1e08fe31eb100ce00c8015002e3a7401f8ba71d1e523c4628019002e00544d5898b006a0e94226821b11b21f945fc8f59067e46146ae82cf100a20443b187650ed200cc75c88971b4644d41bf85cf1d5d00ce47e868f0066230c42b840314010b3e00c8017002a43ec723421b889a3a3ca4783a50032005c00a89ab006a201c3be8c1313ca3254430889703961dac3b6858104ca24ea01fc2cf100a1bd44628019002e005410d803f2a223afc44b89bd143a0df423c8e691b8239f4add938d0dd5287675f8015002e006444b89bd059e231401f95110436201437a8a1d10f239a437595ba9d7f3afc01fc2cf0436201474788c50032005c00a803f01221aec4de8e37006611e440388d90fca1f0c3e2853d27360b1c05782df054d086e40286f51d1e523c4628019002e0054693890311223b0435b86bb119a26f471b8033233e11e41d288072336236420588e904362712760c8911d7f006400b801518663a7671b8a1c859f0b3caba82cf13cb231400c8017002a544446788d5112e10fc4de939b00ee1fc434c853d28c63a72167c8c50032005c00a86b70d764cec4de8879233e11e42268e3b13ca43ecad689c485630fbc49282cf05613a76af192e28043005c00c8015008a00fc6de86112a96181c75c86b726f2225c74d8d1100413a6e2de87ad0a552e6e5df8b9a9d2f0af46d94a0d8b8e2832747c8712675283625d8a0c93bf1e744ef4e818c4e3a02741c8fd0d3e303a740c7a9216114962de85249cfb006400a8017233e4d244db89c508f230cc448889713ca4e6c4de4e6d8fea3372735c61b206139a603a82bd256d393e3f792449c8f46bc4e24e438d6e442a10dcf5d043538de43c933a9c5f32ec78f8f83091d38b62268c9511a2235408188610d6e1dac27086069c5706d435941278c3e3e52089c61700a20f2408b8113024e0112713cb390cf22dc2707ccd119ae2d426fac0dd0bbd376643583b706c5371e07d91a69b5715a41bc94350bda1ab26d3d1e101363a2c391872b035e07f26d1c33f10da35741c185cf0b9a41ca252d1b9036a12926cdd1b9036a1d7c252c569094a459403d4d97a3721d7a6beca8501422a726b5c8930b8e35bc45485dd05ba06742ab8cad123601ac4a18993138635ac6be80e306b2274c4364d7d801202e48124d6b8b8e17742ab84bb0fb935a64498009016e40cc82c857d8afa14c26b1c8931606028457b4d619ad62c0a6accf012539352e30e900482fb10240be4d3b96e21aec5a84d359cfa2dc2694cb3d168a19a459d4a27944e2cf2690d39f1601289e3318b450cd22cec9728bd9144d3476191848c9a3730cc57a472183521c8268bcb470142340a689d1d91601342e1ff83f903b244fa684c43f07f23402681d36d1655340675f93f92915338e8aa85e119a32c9c25d8b62996f113457b4cb1955a33d459e4ca5a7f23a4264fc09d0671321694a942c98fb429c6a583fa83ff06b40e781fe98e3)) (q (ReplayFast.packedGroup 6 0x1f347fc817908061f3469981e122ca459e8658d770029459633180a11a5654627fcc8ab1bde22bc7138b909f5f34f49a38be29f071efc7d784009c37145c86181790fde386a09fc5d90fd61f8c28b90c302f21fbc5b48b5b16da04fc59b8e1ba59e197c86587bf08020ffc9cb81e1187a17ec375413f953229740508b7115d6286c35b818d1c363fe4580839f23e23e0c22684172546319478a813f17113e0e19f87010dfe09c47c14ff982f23fe270dc6b702f2386c5808ff99ff230e661c8b449c372a6452e80a116e2286c0c68e1a9ff305e46b080151c2a11940da84010f7e3c9a70dc3b1089a0cfc03891f1230a31942448f81040e07ac7a94517a18605e428b8fcf036a196a28bd0c302f230843f787eb17b2459404991b90366145a2ecd0c302f21fbc70d87bf0cc21fbc86181790fda47346bb8e150bb2005270dcff92c01176605085d90fda430c8e696051c3606cc1ba838d144945965ec85430cc206a40c0807b0a6a024a508c611142127960d98db50d2a03cc17089e4a2b72dcc8f3515990f22d028a9c0f70d2e17ca8a7c40325c5452e44b91869a932da44498d4901422d328a2c0f9279145067dd8e4522e21f0a893cbc5085a2efc6da88b8a24b03e486c50fd83e21c1211dc23b055943862268aec9d9f2d7456a8ecf1651436e0d882ed06e210d286ad2f51b6a20048d64317862e09d263fcaed1f0a31fa0b0c1611575400e3eb90e09b2b20844118014994305c42004c89a69a1c9a543c2231ed923e60b88e1507f6077430340cd90e632240668d9485d305041ca40cd85d21ea406688711635033665080cd10e22cea066c8f9019a21c45fc8a871679033606682e90f56435443992b491f321cc47c4c8985d21eac64488711d8f2bd45638a3f16113ace9088b3891f321c447c8c891d6523e659582e90f522c6c86a8b3f11f23acc8d586631942400a759c2e90f5643545848ec7256933265768b651d662c5a650c8f9199207da644c8f919123282174c7e505d11b462238b0a8d57033c049411b962e0d045764041823601022b2c6d116710ba647c88b911760ba403c86a30d4e159442a86ab0bfe21cc43780cd1a02201447c88b910e21a643518e9521f91aae47c81b5061e1aac21a42e990e221cc47c88b9117606d486a807b21764be41748d9d21b61a7c3478d030bfe3a64885cea5167d436e47c8857100a21cc4378d0110e2436c74a85ff21fb3a6446b50db91f2332404f50d58f3a23e464041a58856448c1ff80cb034a2792864c79f28ad42d639b886d04221dba858c7eb1d960a2c199509188f639a42c8916c921322f448488ba9f2703d47c94be5803e2f92839c1e10dd5417e19c8858a09f413c2188433186a4132827c8f32079262e07a898aa09b36cc8a4498b87860dd2199cdab1181003e4c587eb23522ff400781b50665410640292b6a07b22ec45e88011b6503be0778092a06f200446d46dd8db61b72818c7991afd2e665cc83728dbb1b7400a4135a2da16443e240e7826a04dc05a80e683ab210c420872d03aa1c8a817c81910360052812d28f1dd527561d682310ef61cbc682874b1e860d942ab84b510ca21ac4ea5013a6461d7a76dc8fb117135963ba88092be620c2512c09b1449074e48784b3124d004640b87e50f76206c40c80150022074c3de81d907fe11ca0e9c43f100a11940e98d6508ca3964402843f11a22c5a6b2c465087e1f34402909f03a72dc49e98eda8023074c0f088050f9a46e49e380111ac93b6e4688b709acb4a5420188ab252a2dc45a88d6516b5378e3e285910f913586231914e99134be447c86a72355295e6538aec91df026c04e847680430cb43cc8d8d0f9a00821aac2110eea1cbc336867105a624a486889670e9651e41ab835485a71dd499987d305a50d561089479067e0d549dc82668d9746a43658c948d5721c435547a587fe0fe40ec84788d5721cc0fb86ab0f4a23bc47c8a5719122bf46b08af6991307dc3d286ab11f223bc74a8c8916a6113454b4c8983ee1aac3d288ef1d2a32245a34a579d2a2d248468af918662d723d2c8711db636540fb86ab0cc6295c6f18871167a1e9458e924310de2ca23d2c7a5167e400e25d936e94af21c452b47a58f4a320252bcd9503ee1aac06686631a062cf48018aaf2486295a801cca915bd11a62358469002940065ae8d4f16d53ff634b81f69fe718747db85f31f2a3fb607880929fbb1b046f84d559aaa2e225ecd23717b2024a7e7c2c507fd3f1e9d387e32a6a1c2c3e187c5002a4e2ca398bd92b7606cc8ed4fc5902611644684f058e6a3c12291c4c50a453ede95693349f6b430c7d4c75b0eb2093426a807a9f4703ec35085f284a30bbc1284095812a2d2a7b9c6bb136d3d664548b709e9f2c7c35d8b289e9746545074f499c9222aa04bc66f167502563c48b4c8127024c04b809500293cbe1d28b0298b301dc85d8c589e4f05cc32f4f1d8cde2ce2781cb390cde2d4a780cb350cde2d3a77acad7157a097c6d74eef971244cc4934ed98aa23632769c0a116753b0e584834715e93b0607d807a9d7f186c7cd4e9d9b62136274dc62900a23a6a747d03d212539f607c8e478c3e40fa089c4ed022538de1158007217e0d840ce8ec29c17243c7be84930bc136f63d38e5e8e234b3c3884da3919e0c1c4694d5592da243c0b48fb89a63) (ReplayFast.packedGroup 6 0x2e7447d8c95036221bc58b8d331d3126be0508e49162a325420186a5116e26bc3e687eb173a46e40d88b0f16222b64432886114ea28e4437887716262ddc5ba8ba106c61d1c2558a910bee2c1a4d7cc951ece4132352c817181e1a946d98f0719290c4e431886105171d4c7534111913204445834253900e38b2088d3d31d321a3c44c8edb162657d456c83b104a62c3c43288fd162236ec81287890dea27dc53a8a39112e2244431886102861f4408889af19ce0e6a129c68f05163fac11184031b6d033e44c8b111d324f4c43288610d2a467458680cf118222e412983130516135486690db0e1a40fa189c6951182100c45c89e3234e5224672853d07620c4a8d3c695255e40fc386927899cb0344a4483630a7a0c4eafa8ad884a71a5489493f70e12187c38e83130cb5033e34a87cd019e1fcc5ce8b0f07221e243a384ab22524fdc12981b10e1a33928cece9927a62264462887d0dea4674894919f173a06c44838bc4a33f1a549d2519d8d2a2c44430887d09564e943e6809f161e1e243a34f45961a4f4c74c868f1e8a1134a0188d4a30316148c051898b5232fc41b922323030bf449851658b8e224c32486451ad205ac0438530a27321c45845137849236ca874c6831be9411606886aaa06b44cc92c8baea04b1f4c20b8233212e2e82802c80f2b813fe60f98c509fe70acc10c4fdd8d8209f43804d6b9ad645527e5c3b50f223c443a58f0905ba46327e2c86310ce21ac2e841d394121d243a3822b03a505be020816f0d553d3630f85f31f2a03b227ec4fd0bb93bce7e593f092673ca449942d380d20b4a14cc72f0531274e44f91388007000c4e944ef8ba613ba714c8c52b1935963978d64917f009c45f43138d2a0c4a70dc3531de5010e0508042994b0284aa14a1d8e5e28723bac37d1949072644c8fc483131dd499941018eea0722079c0a10201024e079809282eb05d4049416f82de024a0bdc17b012503a6074809281db03b404940eb81d6024a0c0c1810125032e0658092816702cc049401d803a06220c2c01d0309062e00e818a82470074091401b803606226f8c01b030934ee00d8122990b2b4c9948b2687730ee48744a9995823bc45884a5d83ca1c920bbc7eb01e22db469d8c85013e2d4459b87e316d21df43e681771be220c443a8a3282ef1fac3f180f116da34ec04f90c3031a1f3443a8176911319949dd417796d21df45a88a9914ba286c94a8b71146605dc5338889106532262e39034990b1fac3f18d3b013e32243048b5b10ea3212644cd3b01e2027c86187ed0fd61f8c72584d310ea24046448c8516b5322635090c5035632226f8c5c70cda153c2ee4d3b8fd62d12641c0f70d42320a642cd3b19092a2658d8d4f155929fe4678fdf2805068e0d681a31f9d222622891768e2f03448aa470f8e2e2dc2279d0e115ad10de5ad81f3157109be3508ff281e321bc439809f0fd61f8c43880f125e62d1a078d29527a22d1a04fd0c3019e03c4137809f1ffa213407d8757111217ca137c26f10f21fac5a280cf01e202843f5813f0582430c3e688ab1152100c3318dc722710e3e7138b5c84df09bc09f87cd1e9a02843f1813f0c720e3c5b58b171afa287ca84438f81e202843f580cf027e0b043f790c30f9a0e3c58688ab24a6100c58392cf1b8d0e3e05087eb0fc6033c09f82c1071e0e9421b438f81421fac3f180cf027e0b041c7843795fa2be45388a3513e64444822911f1be10e3e3e680a10fd61f8c067813f058222a433188ab080603c4861834708ae26dc71f91351dae311c70080391b8e18341c78a0b15122cbc4988334871f494c4ff8a7d1fb909be05087eb0fc604fca63417796e228cc46840f181421fac3f1813f28820b043e69164819f1fbca218a7f0fd6033c861813f1c3609bc049817701e2307c802870f086e13ca137d0c30fde510ca80838f07220054714826e8723510c812438f8f7e3c9c98140cf8fde04fc53f8e1b1ff2176447294430142430c3f6884d01f61d5c067809323960de443d81a7071e44dc32f40cf81f602840bb91c9019e0e4443d517d874a2bf253fcff90bb202843f587e30dea04fc1608639218606343e6917d00762d048c08b4514062d1c5408b4316121df440388cf244620ec53f8ec911a145f67fc87e322fa2d028c1c177012545f63f587e30142176437a813f0c72430c0c687cd22fa460659a8b07166e2ce44ff8a7d16f6201c4188d2b14fe4e628bec5d901421fac09f82c1218606343e6917d13ee29d45898b15162e1df440388cf115620ec41987711c760b548219078a2fb1f343f187eb0c72028409f85d90dea0b0484f917ca2ff472c0778374a2fb2dc452e8a9916da28cc3be88cf24462344822845b127545be2ba87708583517c72c8b1484df0b047fc85d901421fac3f1813f0f9a21ec1378221048a50040508e5922cb54ec4554ff98bb21fbca2180a121861fb43f587e30d9a540432d81a312024a22714c23f29a5386e2a284cd0e2117662ec87ef0fda1abc699cd4b03ed17663f794430cb61adc439813f01421fac3f190150a2f4f4c714413f8fde430c0bc85d9027e07dc9678e1b248e352c7f980f123023f3a09fc517014204fc3668d33168d3e0e11191509a67145c09f90c302f21fbca21865f0d9a1fac35b8f83168904fe70d813f01421fac2ec85172186))) (q (q (ReplayFast.packedGroup 6 0x24223fec539224e15945b2878916722d742ee8b530a3e0f6c54e8a1f14c23aa42ef80d10ffa100c45d890903523f3c90c90250286484290cc40307b6227c54e8a1f15da261c8918c4305aa094421f848d27de52ea3fec5651672177c06885dd153a287c53087fd15da10ac89188bb1212088c3e681a91742310c399843f221a43423fed025073621ac1a190d10bb90516483921507b62dbc5b58a9d143e298497a87fd0fd6326c5fe8c81001e2d4c59c856508064be43b98aed2a2e15245de85690bba2f242ef87c306763b2c07088050f4e088c0a28db706c20cac1a19210a42b198c28f50678cf6176c8338ba28a3f147c45c5211923624a44a98913092a44c2903d2951a6a22b45b84f27836a06c479385450d55480e345817f24031b4c32d41998332067409b51fd95aa405458b8aed279a0ed45f751f9803e321a8fbc2ed036201ea8f8c23f049201ec8c1957ca3db206c3e282b72715479e97988d0a3b721c411751d98b6e134429640af815e02748b651cb8a22056209ac1350f91470e7b687eb26461d648b684d1098e02740578c86a37f134c7eb51ab9ac2119400a51a78be617bc07b8b9d215542f608691389fa703e461e4e2b96ba31e45b54cc98b763322712c75f099a024a6d3c3c71a15332634e9092990f1f143e485910a8d31fe7998a299cee2092442c88503ed164e3e6880300ea0bbc17282f106f2164c1fc8d0b0f4a0ffc9eb8a4b0132032c81381848b2744e484f925e878f0fe423284630029054e5ef8c7e829b1ea447f85bd0b26053403c856b061d05362c9814d1b4e189c3d488ff111e16f41e390ad0e46054c0fc81fb1d163a0400a84a3190e31a426e43c78b26053431387a911fe223c6d383c7270216f4066886f10e207dc71586b300ea07ec187872b0fc64a5426e8a29003e29ec04e8e25144a4a5a514c6b70de6026470a93451992201441f48d780f215b418745939fa623fc2de86270f52223c6d390bd02a61cac2c986b70e5a05341e380cd10de21c40fb85ff252a1bcc04c81e103b64d14402883f234e1f9c8e0483f9a02235a0a6cda70c4e1ea447f888f0b7a20fc2fa814d217920fe47f87a910e2369c313888f0b7a21bc26284cf23563a040a681531a964cc4395883f013a0264379483fa68a237c2a38a29107e0b7c3e451aba15e02742ca93449b4f16f447f87a90c4e014c4388da6a34f16f447f8c87252e217a8b3c0eb0d55438622881e726a140068008b2899a712d43a540ef81de1aaa5edd16702fe2f6a134c09d04d2334a80ec421203a425a61ec377049a30f41ba4dc781ca001c9d04d1d912e4c12536cdb5086236d41268a6d06f131be266875e94db36d412686a9186a17b43af4333a1aa29b46da869511620934199875e94db31b46e38c3494631f4c5d0408d80f21ffc046479395ae2af46378ae90f262bac5188ae1235a2bb427991a724863e14a258ae3235e3672518c79315d631bc5748abd01422bb48d3880509e62b5ca2588651b3a30cc35b8e692b751e4e55e8c6f15d21e1456b825f1546529453689ef146228fc56c879315c2028457684f3234e224463f89c52b8a47d49168389100a30cc08386b71dde3f1c572479395be224c3c986b7235630cc576479395d246fc08381050206224c3c2825f14da27bc51890e123ea0e0c43483490ede2f4427085830c0e1e4c56e860915c621d46138aec8f2748b433791550f2604ac68e51bf84be0e24870c87521c146b643a8adea3571adc36b933915c5469e56b88c509e62344432944a98ff231463f8ad6a33b19d4494519390164ed2892caf70cde2bca88cc31b287143363378c3a9fb7097c6d44fc591fe18744474f67a326369a7a2c66f1ad539261e491249bfb11446fe4e2184fa3922470c05111c216f43148e210a5a128c07594d702b9148e27685229e0f1dbc182876a9db71144a854e6f87864302701c6751c053926197848c99871b8c36f801491db12ac73746dd8dba23b237bc6ff0e02154c66140ad901220a437b80ac9c5b319c40891189bf312ec3c788670e9632ac118823304563aec48f8cad0ab2154c2f2850d01be012a699c39f067e44d2673c8111811339619f839f16ef108c6fc88ac94eb1134a8a4a398d8a114446943578e5e21b46228357115528be20d8d6e942b1d6c7d4824d048a09ba3ccc7991b19272e3608fda8f031e044d7cbb110d22f423b3cbc5139646a22c4c8690ece0e1a1ecc5c101361624a74414384563f1483e411182222c5416080a11c9104460888b17254e044458b88f30142050c1ec8db30d4628545878bfd135e0b8c17688210f92366c2a34a1587b21a7c5838111162e23cc3528b11116e2b6443b8aef0732219443089f714ea28e43bb8dbb192a26bc2018805104620848a88363254208ac06c876b0a264ee40dc8ba51262139c48643d982222c5c0a1914882233a6434781431db62c4c50a88fd019e23040888ad92bea14f41ec8b0882230d4c6d88110942b050c50a8e988287565c5778b7716260e943f58b0f0fca1bd43e68b9d031a1ddc51788f3028528be4308b110e8e2e84577886514ea28e458b8d01019e3d14a6c8f39160e072c4639223097a33b451741438f9a1fac5878b7716261ddc57783a50fca227c45b8ad902862c5c43a8b0882872c44432886113ee29d451c86f5112e033c0a18b0696ef) (ReplayFast.packedGroup 6 0x4d948684043808621cc24180a116e2010c2608021094a3964a9a93a7269211942b3880199862d1a252c0a109062dc426080210086198c45684031e6e54d49d3934908ca1292260c0a109062dc433184c1058220040508a568983010c34894432a0a0af432a854323561002241c483098115960c083fe80870284241804309822dc2241c0a1202a2392021c565008624240fb8483259d242605089090041010e05090150042510c04f88eb216e088c12682ed008647f22b2c0a11606159433189ed16de25fc57692c128864b3c5ae8b39013e3054475875915aa088c255878504be0a0403785dd10d611f4a2549ed814240524bfc0a106a6209c44f85650cc618e46be841b13da2ce40fb8b6f12fe2d7434880a116063e0c5f349ed81422c0c34b8be7202a088c8a88b6e92ff2bb45b88a6119f631c2484d443090709242414801a88609342414565813e02844008aed114623ac12492cf03ee15945b748a3a02a2b541da8b6e90030e5c050897f121209345dd901511ca200445191b924512426484837a92ff02844bf89e1a02a2dba4bfc1b310fa25fc126807b0ada15a4472875892ff0e5c1b98909a37223aa451c801239a46e495f88ea90030e5c1ba456581420d4ca8b4539a176354c1bc44c19776200485b80a10d1e23ac70c903705da010ca2244a59c2a159a153c5a10d721bfa147d1f111d5051677586eb0cb100860a2802116520a3c1538b6509821294269838f167227847ac44a596ca2dc42528b5c89832d945ae8b71095612966ea8b5311ca027c3ac42a796d605140108b29051e2dc45b78b5d0f12427c6ea8b1716a6361c1538d2f1146437c457886304462bb4201841f094a2ce4a8985de894b12ac54e8a1f14c22e141b98abb06f20e5c0f98cf501a21c1c35b92230262153c7ae81cb00f245dcae842a7871e198c2558b8f16510a3e010814516d62dc43e78b650fae1f543e68b2916de0a3c59c838f054e30ec58b88e511d6088c6798aed21461d6456a84ab09a217745a3960510d621e421f944b16050a9e1c78b3916e22a7450f8b53252a159445685dd0816107c656892922aa25344c89131092a1302147cb710f9e2d943eb87d50f9a2dbc5ae8a9d143e29842698d3118c61d7c56a877311ca088c1dd832d16a634d494a88ad083e0a04056825d2142168474286bd0ded00860a28b7116de2dac5ae84fb051e2d9415387cd0faa1f5c2528aed004223ac3af8b531a6a481c2558d0d2002100c29c8e9515762ce46d5936680432dc43eb87d516ba1e542d48a9d143e2984125824d15aa35fc0108abb12fe24241c780ac92ff2dc43eb87d516ba2a7450f8a611a6a02b2484d2cf26ce2d1a252cb6f16ba13ec5b88a9d143e0ec420d84a504460da41b080711c1a33cc0688345160624a4331838f0cf2250407285f310f204a431a44a596e2106c4759206854f0a3c5b28b6f16ba05145b88dd516a60a9c576951708362e4c6db82230907027c47542a7851e2d945b78b5d028a2dac3ca84fb1d9e2dc46ea8b5311ca397c1478b6516de2d740a28b6b0f2a13ec767824b16e237545a988e519b20c7c54e8a1f14c2015455d82a7055a07cc8008257078238ac33f867d1606488c8bb81cb039a46f2147cb6f16ba05145b5879509f62dc439c84670f9e537c5a98cd91d9e3b4458b832b051e12ac05584af0972120c430886526ee129419587cf153a287c53083b10836437c6c2822b0cc619fc0688cad0bf224348348abb0c1e2d1a252c22309f62d7454e8a1f15da4a1455d81f3200238ac331867f0d6e51e41028bd889072d745b7814516d61e545b884fb0e721f3c66c832b051e02ac25c84ab153a287c5308b93115634bc5768483034212143318cad1c5655ac2fb918926be03440e5813115750a3e3e78d86828b241c5ae828f028a129439c8909167202ac29c8d3f16a524264838767051d14e63328cd6828b0a3c4838145094b003c5b24145851e241c0a28767167105165b78b6b0f12051458b84a51d622d4c27d828f06a62d7454e8a1f14c219942e385dd096a177c29c890910d20d3c422800d121e24f44cd88891fce1ae42bd8f071711222635e88888af713a42bd85810c8924260a28b17094a3ac45a985e78b8e3a9229cc7332365129672b828f828a2c5c4838b6f16d62d7457694452a2e046c202853916720d8c0688bc5193636c45b285e7051e44a48cf84ab23b90a3e5b78b5d195e10141b1822b04661e247988a9d143e29845a98eb1051e1ae43978f0527723552147c0d1168e182c2f985f50cc612946da91b90e0233d417181e5157647e47d3828e8bcf2ca44838b5d028a2bb4a228b6f2a2e046c29c8b39162e2dac64d8b65178a36c4202836301a224242f385f72252198c8008d0d1576183c74a45e78956179c8ee88b8921317cc2fa84a509b114e658b840516de174c65783630446036429c8b650ffb1fac5fe8c811d9622e46cd87a7193114e658b8b6f1e5232bc5b58a9d143e29843c4902504562e8c29c86630cee32b487589ec8a7325fc6fb414596de2dac0a28b65120e485454e8a610a72449c59c85650bba24242ef87fd10ca22dc576839b1522100c69192aa8ffb241c29c91270aca2ce490a8b6f028a2dac5b285df243224243fe80b91d4948668938b39031a0384708842b15d924261cb9517077a10ac1ba8abb01ea)) (q (ReplayFast.packedGroup 6 0x371c7dc866f00b904d603f8059112a10441a08d43115a44bc2ac81350ba6065431c8675051a36441b3802701a2246c496894312e6371c1db85ff1d190a360ca841100fe00f44138895225e22b46a1855900b219d4014892d12e60bfc0b4864112c2246c4a181350ba61f3c1a0835307b621b44bf827917fe4f340868a6111462d943cb8f9906c6127c24b80d11b8e0ecc6bd8b28832b04d42e98895082200f44568d430ab244bc02c8353051a1164014819504f20ed40868f570dea3e2a0cac28d08b2350c3e78895082222b48978194851b0f6c1a9807f007a209c6a187cd0f9e225420888ad0cc604d42e98559225e01641a08a17169e2d849e689e31a6223943ad875913da088c26a8f9f06ce0a3c0cf891b125a3e2c4a189730dea371c09485fb0c6904d602c807f051a285c01e8827166a0cd44b5894d112a48e45b78135082222b46a1834117fe122c1b385d701b20174436821707d10a3609a803d104e350c3e78895225e1044456845909862ce45ff81958916065414682ff0412455c4b7448b8052350c3e78895082222b42ac912f00b20d0448d892d0146254c4b0897310da08dc17f80c50915130e22c80291a861f3c44a8411115a15648978059068248e419a892d129a25ac4b082ff00ba0d8c1da8237000e122e10494f680bb225491c8411115a350c1a085d701b221b40b681c500b9116644a8411007a22b46a18559225e01641a08d9106ce0edc013819f123624b44948953128625cc6e385d701b221b402e821714c2277210bc45908b6085c3a6405d9a8e31ec02e8216826b2254208807f007a209c4568d430ab244bc02c83410c7235bc33a8f01167227fc520891b125a24a44a1897317fe029c6c88367076e371a053c895082222b433a8d430ab201641a0813510f900f602c889508220d046a188ad0ab2122c1d88c0117de0d8c7ab82db123624b44a9896112e600f417f80b7014e05b46b78641148221b44bf87351f31029e0428445014b3eac6a3403d8682029c1cf848b0762300444a8411115a3d5c02c8d430ab22fbc16d806b138624a437a85d31f1600f452a80a50fb900f644a8411115a122c1d88f5700b20d046008d430ab22fbc16d892d12e600f417fc89508220d041f4828d05fe3eaa01ec8951a86029c24583b117de0b6c20888ad1eae0d04600855900b2246c4a1892d12e60d8c2e98dc70f9e1bd47c5896100d6264c320886d12fe083439a8ec5098600dc01e448b89162254208807f115a0284053834106c603442ffc5ff1685122e03f882308822bfc44a8411073e22b40508b4f0cea350c2ac8059142e2d9c897892d12e6246c4a18d6f06820eb41d78dc710f20d9c245887d814621b2411c39f00fe02846a18b670f9e2d843e680a71a8e31ec15781630f8a1f24410882322da005492083af27d24c5455b45ff8cc64314780450996661f3c598439f8a12350c3e6881710ee0e7a284c509112a10444568d430ab2209c02c8341076221b46008f57203a463479a4509912a10444568d430ab2029c37a80a100fe01641a085091e020ec46578c0106c63d5c16d85d71f1624a452081348a13174c43a848b814e1bd403f8b43112a10444568d430ab201641a083b1195e30047ab82db1f1624a45228134873f01fc57f84411ec2351a10dc4a30b3104d63208f0d04120a32053c41107b604d46058a0b112a22b46a185590cea016410d8bef05b624a44a0892d12e60d041b18a4d113e028450c80a71ca2174c03f8e8d0f9a371c83492410956135426684d3190e2c7c15783ed0c8221b40518f990092127c284421b8822225445680a100fe0ec474641358142225420888ad00fe3a341d8889501422d247028a07113e10444568a19014e39442e98d430ab21f3402c834117de0d8c16d892d125232b44b98941129a371c834924109aa133452d8c86814f028403f8059112a10441a080a7169e281c5a4947f1c0a350c45690830ab219e4493892d125225dc4b9894107620d8c84d8dc6814f028403f8059112a10441ed8d43115a420c60585591d1a19d45268a0b1252029644a841106820ec4657918d0435028e16d934312fd02066b78b3880ff016c2ff407d855e04d202ec08502d9016e71e87cd2345016602c8a9500b621bc54e405b814e029420884470915016620883411bc2017402c807f0102016c03e887d29e60e7c53e88950822350c45686630be617dc25580a30be60edc532860f1501028e5f787430146182c540487d90fa2a146a187cd076224245f749ed81a20d9c484c22311d521f620883db0c723d243e683b1073e29f45f79241044612ac269875b0ee6028a1cfcd370ba619bc542839f03ee2a521cfc411068221f42eb8a8106c621e41cf8a7090fb24241a084110cde350c3e6887d150a225443689ed01b20d9c111873d151a239475b876093db22541a0886d1a8601fc03e805913da25444b7816d042e0a324f6c895068221b402d895f195e25fe39e8ff4921319bc6be8d4300fe01f402c889508220d041da844706c6351c63d80d90bae05b4436895317e2085a1d9c4d30c3617d201ec3b308220d041b180d11d5641a46ef8c1d04f222541a98f99148229444848a4d007a142451e84d30c36450a484c3db0dea043460580a1149114263cd8508892f125c7ad44c18cea22b2252c07900ea1aca241cbc90bba) (q (ReplayFast.packedGroup 6 0x18843d780a50796223c437814503a2241480a88730bde17cc26280fb012601ec70987fb1e6644e4402874c83a31a544d595f4814b21c407980590c420514437901510e6074406680a483a321c456f8b4505a200e418a886f202a21c45018e70814b02949bd9138814b21c407980a50c5505163498c4a80b3016443880f3013e23ac0e892cf13c61bb40a2853d00f6087c07d824511ca460c4c7957c843f21c40798059013e074496786ed028a14f44f188eb047e01ec437824f217a3d740bc90731a79074602c809f11d621bc124824d05c2090c1768ba90aca42f202cc87101e621bc4398719051e206427b839100f21fa42df8059028a11ec3e4949d22724c8c10f82e305be170c02b810d03a20de48ea8a4f0125170e3d5885f11060a9202cc719051e40bc402805910de405443887c10b8605fc200843f2add170e1478805062a21bc80a8e3f22710e4638c828f205e21c4079831510de40549678eeb0a7a1f041c8807b0b864e5c35b89b722710a3e38c887101e60fdc41e92cf1086051432c87c30e220a3c53d48438e3220f49c5887101e64b3c18a886f202a0fdc89c845700b23eec1c8884d01ee3d8c35b914713a120f63f48a4b0f8a463c16f885b10fe21621fbc87101e60fdc3858c8b271605e432f8bdb03620e4238cc05910de476a02cc87101e6033434a805911024fdc7dd8ca50cbe1fcc44640a5885e2e6c052462b9c4601ea008c7c90f96384c0088ca1205d0e462fb85f30c423eea147c01f22e108fe1478249047e263c32b807b1fda1aaa112ca4310e2321c3e2883f205e089485b839082bf21cc0af902e894b3e3438592ad21c50f363ce8c691f510c56439887115e9085614e814c811f23fc3ce83d102be21c4437821511be1bcc04742158e3206bc46b92ef00f5023e47f879d07a2057c44780cd11be1cac00a883d062a1d643ad8215094a023c64c4215844621bc1cb8871255a0bb46858d091b3a44e410a8ad317622c0210ac39717de2b7a0afc62b00ae21c4066886f100a07e40af83cd042920fe34580f2842b0334437901511fe1c9c3318871042a2b7a1e6c87b0c56015c0fc90150d6e1b4c0f081df03b64a540ac8c7d107d057e0fc88ff0c560f349c0815f1086077c39549d393a622a2520cdd71dd22b3251ed2ad1d824aba51ad2ad218927f60758fa702b50ac61688039068e38fc4db84571dae440c89a85851d5e022c05e8973056127b6075837493bb2b1c3cb8b4083270f9c1f781931f6124664488d628dab171c770403b8daa1b6400a403992322964522803b00723eb451a91bd089a21d453049938c163ffa4b0cbb7058a40aa48cc871148921764478f6710b9221647f80f1183621542da916d0f8507de0fb861d11f62212484c8ff03ee1a2c6a5861d0b7a42b40d5909291d30d2494948e5a3061aaa451c8610ed5225623583f907f605c44298b9d17ae1f0a43ec7730eb22dd2429c2c5057a05ec0b8853b00f5208e04c809b078e1e923a6ce3f15e91c4e3898d2a8bff1f3c5aa45738d023a9a261c2d1004a3dc4027403785a2009401b8bae85a32a04168907e893f182c429448b91a623544328e0888b329b42fb84d521760de21b3c8fd0d490b4616883672bed10460ba807a85a30b4454e887515010fb65de92f885a33f8416843cf8c3e4cc407b8fb687670f04a2a43679fc20e94538430981f24a14123933085ff2ef43e142e5898a17ba168c44d14e10a367b6828d206e1fac3ac932323861574a028db52be90a367568d4084df1f1442b88e906120ce212dc2e31b6508ee1119376844b525c9004217a036096c62e858309d107164fe8700832b027c1ff82e517b904d62a289e308f6510a062c0c50cea19cc49640c5915a22a420f87d91259029e03d92ad189502960bc8bda80ff1d643ad84d5047e0924137807a80bb36242f7405b8f5e0f3c8a9805101da08ec03d4059a24e15ca01ecc690ff252aa001c029125a270465682251d76036443680031f2d001603f803d00b62dbc00284110682228c1b1805d15aa3c4ca3f8029026a016444a8d431fee22b2002c03d00fe016c5b7835304f203140529517000902960628279007a016c02e802900b22254208834107b62d746058d43115a0b6c2ac891b0146254c43680a7014a001c1049212818b00f402d807f16de22542088353115a545c7ab40a7912a1044456805d1a8e31ec1048641014b01746a182db112a1044456855900b200a449689731236254c1a08fb9018a05b404281c50149001644a834100b201740148411115a350c2ac80a310da0b6c49689730dea0d8c2eb8f8b014e19040028fb8814f01746a182db112a1044456855900520164053919c80bb0d042088367004e04d402c88951a8622b42ac819f00ba1ce479a8caf06822a7c01e807f088e2dba02ec34108220d9c44a88ad033e009c6c8805d0bae02ec8038895082222b46a18559007a01641a0893d1286253448d908305a22a7c5b283ed08b619040b6405d868210441b38895115a067c6a18559004e364403f805910da01741db80d314b22d848758f5080bb22541a0886d1a8610441b388ad033e15640138135007a016402e8a5116ca3cd41688a9f07da02dc39b8735122a24644a9894312e6085c6b780e480bb225420888ad033e350c2ac802700b20d04841907d123624b44a9894312e6) (ReplayFast.packedGroup 6 0x436c3af48738f3e3e82438c48d10df0b54441485d83d6249a42bc6230bf11eae57091d716151d863fb87608f5308b421091508f4747346bb479d83420e42313c17f214e0fec793843c8c3b2dbc9be8b64894b202ca4c43d18302197a18ac2ed04820f0c4f640cda3d21aaa02cc64f0c96211c335815e807f00fc43780cd00b24a544388e95062a30cc80a40cd819a0164437901507a2225c5a68871007e3a5462b831487a3033443788e8879b0b7c4a943cb976203ca14ec1eb021508562b48d96807f01644388b3b062a21bc80a844d053a21c45a2803f0c4e21bc80a8871079620144038f4111fe1ea42de821510b90f2e71d901485cf090c0a2429d90e203345a0886f202a01fe44b8c12807f21c458d8871062a00fc02c8d03165621bc80a8b3b00fe2d040668b450cde0a745e08b3e853b21c402c8b3b10de405418a844d112e1e7446888051109053625d8beb0e8e0b6c49a40f1912e4f42047c21f028901fe59d889713b100fe02c88730c3a00fc47f80f10f461e740a6807f053a00f41e787590eb642dc26682e701da215c04785f280ff053401f80f10f3a23fc30e807f07a10536078803f0c3a3e8c1e640f1807e03c40a687ab07963f120a6c871158e21c459f803f029a21cc47f80f11a4e394c30e8fa3062a3b7c40284a51fb644e2078c03f10de0c5480a8871019a280c5a2892915bd00fe437887101e200fc117431da55a2e9c03d403f8c3a00fa078c61d14f240fc47d869f207a0c7445c407f81e201fa53cc86f00b24a54474d01510e221cc168cb41100e479a01cc03911d1031616880c4800700e4168800281470b440514a7585a23cd2241c03905a2120a538c03905a2419a535c03905a24842532c03905a237e2530c03905a229d252dc03905a23d12056c2d1007202b252cc03905a2453237bc03905a21bda52bc03905a2464a52ac2d11f95074e168803903a5294616880392301293616880392069292601c82d11ad50b4e16882d2948b00e4705417d85a205f21aac03905a20d52511c2d11749285601c82d125c128261688e3693bf0b4401c8f9693ab00e416889d493a300e41688b8a937b00e41688eee917f00e416888be93670b4401c89bc93570b4401c9514930f00e4717493b80720b44868403580720b4401a493585a251e2499c03905a23dea1cdc2d100720e6a373c0390dcd0cd6168833492630b44779492d85a23c22495c2d126b524a616880391ce1249e01c82d122ed211601c8844923b0b4401c8a908a270b4401c8512923700e41688f7e922b0b4496e491380720b447e8490f807243ba486c2d1007224ea381c03905a21c0a485c2d100725752484c2d10072331a22ac2d100721152482c03905a23b12475c2d100723f8a472c03921d5237e1688c0491af0b4495c488f85a24b62441c2d1130d22061688039258d21fe16880392361213601c82d11d45211e01c8f0c908700e462a483f8072465a41ec03905a22fda401c03905a22e8a3d7c03914d51d36168803921391c661688a228e230b4483c462b80723df2310c0391d7517661688f148b8700e4504459385a200e4499456585a200e4785451780720b447a944f785a200e47aa43f785a200e4764439185a23e2a175c0391d090b8601c82d11d5d003601c800c85bf00e448a428f8072243a127c0391225090e01c890c847f00e41688b88844b00e41688934843f0b4401c893083ef00e4168891c83d300e4168892a811700e4168808a83a30b4448d419585a224b2035c2d100d5057e168892882a70b44493414585a232b2079c0391215016e1688b8c80b301640fb886f202a05140a9819503a241bc02d815f234644e202dc15300b20514438883f2a0203cc30e929d03ee21bc2b5880305e2016c41287bb063657bcaa8405b80b205140fb815310e203cc94e856b10060bac178886f032a07446a5861d107e405443991411c8a016c1ee8c1f17b61adc28b41d190e203cc30e929d1f460f2c0e8856b03d247220e8c3cb10e203cc30e8fa3028a20fca808d4b03ee21bc4f18ca5012614f411e93af239e28a4815419582a601640a28871107e5404079861d253a352c0fb886f032a3e8c0e889e3194a024c29e807b048231fa0e8c86f10e615ac2c9419582a601640a28871107e5404079929d1a9607dc437901520de2f7c89c9203002a0b0c9cb815f0ad601ec17881952bde409c18d8e4082bf21c441f950101e6480c00a82c3028a352c0fb886f13c6329493e91c50f8a14f463e91f71452032a0a9c059028a21c441f950101e64a746a581f710de405443985d91ab2135403f88eb142a290c8fb87c5104a471489c82c102a5051643880f30c3a4a7441f81450bb235647ca84d513be01fc50a8224828b21c4079861d028a0a743d58fc512120f2c84a414590e203cc30e929d028a454c10a815f1f19051643880f3253a20fca8090af0c3a014c74090951f763e8c77580a5a05e39ca02cc87101e621bc43980590f4618840a280a503a2087c117823f0cc617bc2f984c501f6024c03d8e13057609048f693a8847f21c402c80a510de0c5407987a30c4205140e8822f043e2d1459f8ac71dbe30ec40283f72271087e43880f300b218840a280a503a221bc3d783cb111e241410f8ffd259e306470989b3295a091c81582e306ee211c5d485ed14f1087e43880f300b2))))) (q (q (q (ReplayFast.packedGroup 6 0x10141a0803f169e0ec439e887715ee110411c8caf06c636a466d8f81090e00b413d80b50256149239eccb51c3915fe41a883305b6154c0a9453392ea0cba292c10b065e25ec4a544a1940e0b6c0e8894302a626940a2899d0e8a1d0c4f887390e7a174c5a689350c4209e42ee85e110da198c33c8d710172382c1218b3b025240ec2488053163a18442de84a109c2139c29284dd00ee424c47b8bae8943128462f857f0a6538ce16d8a749c5f1cdc1274e2b8d0238ac5708ca721be218c2ab85dc9c5700fc5a78681113e21d45a992951c5634ac41d8b4b0f9a155c5a685dd182a21ac564887915ee32dca254e2b8fb21a046958b529c4721d45a94e1d90ee2bda70ccb4b01422d92705c5e120e2038a65ccd9d15fe2bcc56b8aa519722bba704cca7166d343e3e487c5244a16446874df98bde17cc2678fed00f537ce22c85eb0ebd378604593609bbf377c3078af49bbf00fc6ef8de110ea18d2550c75f04462a826f3c72f18ba3c1c5c540338ce600ca6f0c60b15e9377e3048af49baf21d457a44af895e1d1a6e3c4bd096a27540c482e69b8b17cc2f780f709aa422a6c2c94f19e500ce449803297e72fcc4234bd797ae19cc33789ff02a52f5e5038b2d0d02054a04bc025113e22ac94a8875012d08e622582710911009601f8b4f004a2b2459686830d02281c3e688a70fae1f3c11c8153169625944c488a115c2092c3af84ab17ae2bdc04b887516a6340e2268e3a97af434c06885e110f2340a450c77d22a20d8484b83432772099c3b64239965a1a0c50386810fae057c4af87cf114200fc5a780250472028c11b83431b0a175c43649899056295c0dfc487037e123a36bd1b50eda057c103915688c32cb43418681140e21b405188aa866b113462395c500e6512c194c225069625240854097812e2caa039c25f237900961dd8df30f2e0cb401284610aa20ca4243921b091a01cc45388a502a644946768d8d12ae26942bc85ab1b8e09f443b8f0286530eec19685510f2e11840128df3113e2864331833506524284676814502a6166c45088a712ae269424781e5037e07d46e288cf13123c0c3378bd70b3e2c7459d86d70c221c925ebcbd7043d37164d287af0aee2f5e18183bf0b5526261dd832d0f2e154419a8ced114e123c0df8461004a0ca40a989571be607d40f288a1028a428444f88cf1e062cac2cd8a190cc61b5c39286111632167c0248ed5043d154620f9520866b1e5c1dd8461065a009419a845108961544781484390f22cea2a8c877224911863ea8ed8804b00940148286866b0c1c1dd832d0f2e37cc2a88b2d1012022c0f481f7043e26244ac89a7066a05143eb841d1b1a37bc24785ab08c207d412f83be8aa31e5c4498dc51b1a1f5c0a98a5680e70eec19687971be6121c90d9115091a229c4528ced1b1a15442bc807313fe207c0a989571b8e06f45eb407387761e5c1968487114e33b46c685790aa2106c452848d222a486c3378a07103e054c0af89571282371c0f3827110d60d2c42180e300e5371e196879703ea371418283be87d7054c1f54dc5905215e4455821f083a05126cbc1f5091d363e3eb927b11550efe1df8f248df7168c37d817d091136261d2833f06c63e046ae8e3302be02d47ce4d7f874a11348cc8c32930f041c3a646fd8dfa123c0d089869afb0cfc8354d7b8b4e199c6a24d6b8f3e134c30d85bd1ac614b412480529ac7186c9568f9a9ab31fec5ec4d55a5f23fac89b8f6c84b329dc12c82b09aa71ddc9078f3917d1352e3058f9a9a8f0d140b54d4384923e8264ccc990f8d35065799561250134fe51c8a67043d34de2268af29a6b0cac8014319816a0e1218bc7c520da216a139c27304ea0c5c18c8e869a4f00ac01385e29a4714c48984d099022328267dc4ab1aa533ce05b819102d533669218af0998f1c040f98a5a995b0b7453a4ca58356080a1ecce8f0ac60f62650ca391b4608fa64fc26b25d531fe63f81f49933150c00a4c7f83d2256263dc5ab00d6269a631cf1f043d315e37d848e98ab20a43834c1f92da08fa173c0d901c20b9a60dcd8f105232aa5b7cb6f16522aec56a8b0304be4ca260cceb11d322c5a278c4f11b89302e3548c4c8b1f1a9c6da869525f24b9c2c74c058d4e36d434a82bb23f10ed61da913a98031eb42dc852c97ff01441e48f931c912fde0ca897c97e32d1459f8b41045e119c7694bef88360da484b836101a21d2c43284ab22850f161e28e1c97cf1aec5d48e9297bb201c3c04baf975e227c94a8b53007e2d3c1dd845111a6072c5dd8bd784be0e225ddcba916752ebe44f92950dea2d4c59d8baf2b8a24325d7c89f252a2d4c6198ba990f22bda5d3ca51091923863d688e09097212c36e480d901a08fa5d2c2bd1a152e8e025892304492e6e5219046861b0c347734b8f913e4a54449929a971b1f8c3d087c30b0e21525c5c22512ce099a32eca51028911de35b865d1d2911b623b882108d91b9e90786e688ef489423b4b8991e61d9a018c23d00612e161e49362953b024c2f94a959162541c5ce4a91a2be1aaa546d3cb1bcd16fe07c83c904960dda187c30f26a6327c2df4a85a41e29d23b0c4d50ec12a06045897d065d29f64a0815e94f73e9c0ac4a798f4211be1e091c688db11b423749ed84d6497247fc5bb0add23ee07d91df00f523a610f904a910b) (ReplayFast.packedGroup 6 0x2b2412590b080fb000c5a4807d261d1286433873e840b04a40018b2d140e35c420e841f11521f640af8941040a177490485e4840b2b840948d2f00062d2445484a115920f2420e8a07083e1f6403589a702be25040a28b4d113e12ac25d84b5163a071402887ad03ca22fc102800701c613bc30b89fd09da14a245fc8a90fb2188487b88bf0bbd128620e8a07083e1f6403589a702be248c01f8b4f113a000c5a48791009a089c250404d9ebe07140268485050d388607c93ee8f671ecc25f4def80f236d426a8ccd9182100c9ba4bff918203fe07f83f897bb205c47887e519c24be42178bbd1ce52f5e1a2824e8e2b00fc5a78bff0eee1c545644a97913e000c50c8ca693e3198c6da8483165926d620890d69187157c3e148af807e2d3c35b88cb0c0e21e40818d5d15ed22963b687710e6a13a2451c1e913691c566988b4a8da3117419045d787fe1f1c0ba8e128b1f1aa42c745bb9c7e38ea2cfc7eb180a0914afa84d51d9513f69188a4c80072cec43a8002846b0ec403284191b7603841b4886b06860d142f085df097612b40cd8243091e256c19682368007000c5dd4025900e21944348343068a40144e8876a80072d4c368803f169e000c0128ae107622cec41386f506fa0cfc22683851ca63f9454b8c130c22072c4308b1d19ce2432012c03f169e000c0128ac90776210c57b929b16a632dc5ee4025967621e40018025046a413c5a98cb71ca6304c60c88b70fd61c546364235804a000c5a58235161613f43e6884315ee3c3c4618b5289fb2cec5d48b4b046a2c2c397802504f20d4c368803f169e000c2dd83a508820d1c5d08f0f04f63ce45a9890f11e622dc43642358e5e009413c83530da200fc5a780030b76174c215809722460694a87837301a22bdc5bc83c902022abc8878baf188610fc6a984fd17d2359413d8235047d13f63e68e9718d9025e1118247174236cc666402580062d442eb80031676009458e86110f4e471c1e08e531c45009612580030b762d4444e85d3012e1f34012875f095627c42f2951d1159025e5eb85bb00062d44368889d115e167c59d8e2b0496281c4198831124e13f404b88ab0806543c1b9837915ee0f240688baf155d025e2dd800316a222742e988a5012d13f6454886309fa228a457c683083e22ba5ebcb3b0006201c711459f8b3e20244184baf83ce041c0984b8f9d6e1d7a4bbc22321cd1b4601f8b4f0efa000a2ebc6d11695118698f8db286b71e9c3ac40039676000c5d441c386b61782001cb4d00062b840e18bf916a1070e01f8b4f0b76174c1d28525089a2e3c91e81c3083a311c61988c50dea281c59d8baf1c5605140a989b112ee1b1c0428e20838712246f78487115a483c5eb883e82db1104202833f1b763de46d48363005e0fa406c81c302da21b44a885c9049d000e5a6802d1616000c8d78b5080072e3c20d833f007e2d3c1d285bb0ba6329c45586830d02462c03885d705b6000c23045bb8b761492738cb8f16a1397e8e684d50ebe0dc42fb4e598c123eda72bc12f0f06381a722c61f07863f4a6b3c9d10edd16ee2dd8bba8f330cb478882311ace1e625d2c44711323f7c87d8489090e070417e8a588b7700fc5a785bb074a2cb459d860904a52a7e03b861f01ee17e48d384d8816b498c19f848906c608e409580b503ea074c4ab43eba4c60cfc20192f909120d8c11c85490256065c1f545bb969a16ec5a891af161600b472245bb807e2d3c5968b4d174a4ab45c78a9f089a281c4d58ae11c76201472b8e5f1a561f3472c92ad01f601ec73a85bb012614ec5c3856e9cbf107459692ad0dea281c3ce854900f603ec72cd0c51675395e01f8b4f089a0e9437a8a07115a397c90788aa953f00fc5a7844d074a1bd45038b0b1cae0d1c2058a9f1cbd2e9672c840b174a2c2a72cce5905922e3c01f8b4f089a0e9437a8a071cbf47d497b8390974b0df44628ba49cb32e3c1be88c51cae22b45d2c403174a1c2a72bcc3b1615394e01f8b4f15ee0e941298b3a9bf3111c60942e585ca37e26a1c7a71a8539261188bee953b0b9454e4e4597f22b8208fc441023d39068d380ec823f0d1c2058da91d120f9c12b811e9c7f21e465b4e37a8962b2270ed25711a530de18d81e10b2e0052429ced7225a041402d441185860af442980150a6e15042084bff807e1e145a7499d8fb2054a18ec69d00f20c7498885ee92f730dc54e489d807e2d3c42183a515ed1d0e3978e2d14991cf63118bff17c11b4683b8525a5362d4a1f2c107043d0f16225823e84f7496c1a4838284a71df412941bb8f4e4a42016c3db005a1b445a9807d88823872016c03f169e32bc111800516a20ec41a0840506c600b47c08489090e3b74564827b064a21841e28b4b1eda1fac76587730f4e2c740dd807d07c906ee0cb81bb016e05b44a9894f03d2295c60443c583ca065c2028341007e2d3c503822b0f120f147d583e5037602dc0b6895112a6253412781d1144612cc3a343c5807e2d3c3c480d10762281c4b9896f12d606545118747097a12cc25c8b2d049e2c7405a80d319b62abc57b8623078909ee202803f169e0ec4244834106c6065c7c08caf07ce2274099402d880a0d041ed803f169e0ec40168b5318321b4487d8fdf188e1224243827d14a20bf449e81e9136a1b1c1b18593026607c40f98fb2805b)) (q (ReplayFast.packedGroup 6 0x123435f82d50b750ee65a98cb715ee001c432803f1c6e2d3a14cc00710c600fc0018b49034a2cb41028b5118322d4c45b89070fca31b433180f508560dd41cb85dd0bbe3ac41a98a0707820f0c5648aaf03e6037467a87071196153c80f886f091103d601f8003034a2cb41028b51000e218c06880f5183222dc48387e523e631b207ac0d1007e2d3c0018b49034a2cb41028b51000e218c43082990cc619dc33d887715ee0e942f084ab07722d2c25d85d50f9a1d5c45e88f1169a2e8411180f506e609e41e48aaf03e604dc66084c28eaf1fc485d45d5834a2cb400380d1007e2d3c0018b4910c621dc57b85e1040a2d4414c866309560ee45a584bb163a0e9463688c11616100c1b690db1b52110407a82570912121c0f9831f245e2aba1dcc7eb18810e065d08cc1127503d601f8b4f00062d2443b8af7074a034414c8663040a2d4456485d5117e22f41b9875711e2088c07a8b4d155e4c3c3cb83b903e60e0245fc20516a2001c201842b1616294c45b88f116991d5e10292e316a1175601f887701a20a64331820516a20db41eb80f525c50a660d28b2d24c2001a0d2d29b0baa08145a882991b6a001c60c89e5057a06922eac20516a20a646da86a70d52001c94d8c19139e36b415e8b9d03b206146434299840a2d440038861007e2d3c0018b4916764d9c55783bd03e61d5c2fb85f308b212ac3058b4b0baa2c747dd805518da23043c78c1908061d1c9919319091e2d343d8831f10560cb414c8ac88eaf08145a8800701f64a6c5008c188bab2d2c0038861007e2d3c3e685d5012b02543a345d5840a1f945a844598bee116426a87572be916ee0a991fe8a4b48140af4205800e227c7384007840a2b840038b51194e00fc5a7820515c20ec40038b510b762d2c29280031692281c33f867d11d644ac6fe844f028a242c633821e8b77001c5a885250baa16ec59d45d5840a2b840038b51152e14944628003007e240c40285d50e371f8c3e28d5f0c6f1f0c8c79370800f14941028ae1000e4a045dd40078a4a001c469871b167515963bb872f07620d0c85f822b24b64b547f8874b066b155c4964007807e2d3c19a877700062d24292820515c237f4ae28c2f047e0ec42b28007001641f40a189368acb000c5a48525118a3a5401f8b4f066a1ddc397820515c237f4ae28c2f044a259c11f821f0762281c203871b192623440a287690aca1d4c1338d93067e498c1bf861781820b82203c7770e5e0ec496a8d5304660d14466874b051e124c62f4335800614944628b4b066a3a542038e3f11a1101e0018b490a4a2d2c19a88c51d2a00fc5a7820515c237f4ae28c2f044a252410f897512b60ec4466880710f22bdc19f928124c62ec47c08263065e08dc246836503e6403219ac205080e2c2c29288d3119e344421f8805169a520c3f287c521ae10441fd92f90aba385c3d0808c840b000c5a48205155e07cc01f8b4f077a14945038dfd066a113c30b8b5118a2446c10f863710e3341c5b981448c2f149419a843f06a6101c58587ab1886185c4678805100e2d34a4189b48e3738fc2924617866a149465b88c50006185a19ac003169214946fe8205155e101c46988d1188e1c6c19a8b508e37000c5a481f3007e2d3c1de8525140e466c20e848d05fa18de48585ada49a18da19ac003169207cc01f8b4f077a0d4c44f848d09120bf452882d512ea260c4d1842500ce06740d08707105a32442d64205880e2c2c1a98525007e2d3c0018b490252210c57b8cb7040a227c215871b1c422b246fe83348e3700fc5a783a5080e14940018b49140e2cb46fe8c3311a2311c37d83890bbe19ec37c867710e235fa1c4c305127a0c64071819d0e350c6605c8318860b251410f900d060a0e2237dc86b0df522762ef8cef0df7172c1704205807e2d3c4218af7074a149465b835300062d245038b51167622745968a1924a638ac8fa8205115a107437d8c32913b00fc5a78003169214944218cb716762bdc094840716164d9c9af8569239a38845648e1d0d820cd237dc90b200a29d2102cb510006286410288ac880f1494462803f169e000c20383a515ee3f7c30bc8791d29155685d898b1849101e2aa80031692185c5a88525088e23147ee90fb1fbe3a5437d840711391e46223883f090a253c0a982cb1f99166e1e190bb13162e62203c805088e000c5a48a0703e60f8c2468707080e102418f82fd14a2166c1758145169a168c3fa8b1d0f3e216237dc03f169e14940018b490df63f7c87d85551fba2cb42238a07169622fc0f983e3091a1c1c203840905fa2944175814512ea12f4926832f0f2237da45fc525118a000c5a48fdf1d2a111c87d85551fba22765d482b1988e0d1c158800705c11bee2aa861716a2000c5a4802d15c2149422388c51fba43ec7ef8c471d2a1bec5a5889d155e2f9c985825915912276001803f169e2d247ef90fb088e281c0f983e3091a101c2048a511b26051237dc003169200b45708a0714da352c9b38b1d155e07cc6a2848d0df60bf411f45558c2e2d44292844711a600fc5a7800316921cfc20484070806198c2238a070d821be487d848d14a205142ac85551fd64b4c5a5473f888e46647ef46178a4a111c0018b49113a102c8cd88d289df188c7ff407d96762d4c03e8aaf0dca2b2451f8ba880fb35445a6800300fa) (q (ReplayFast.packedGroup 6 0x34493043d3998651da07ec2c308c603f21dacb5b086e456a199c5dd0bbe037449d42a1807e3884976415ba6be15a471092852616473495f407d9e7a2dc44a48b6b157627841d2815b16ca0a84576833f0666034407b83b506ca0d8c6268ad50446100c460807d1b690cce5b8894916d62aec8058c0b16e22aec8058db50c1e36e484890fe8543056c1be91af26ce4d7c2158e2101f2163c34a86a71b6a1aa46d595b51b5a273c6858823144a06148b685d682b746bc0ad842b0665056e4f083a506fa2bb419f815b01a23fa44bb415b807e1fd46af91af0c1e402c87f86a70d5213342c78fa70d5605ec534815b02b20f4c150831092932aec5b889e1104e21e4581895b27e625224bbc0d101ee30d446085ed1759256e01f8e7d0041252601f8aed104e2aec5b8833f12921a7c0104949a016251606880f7229e0d8a49bc03f12020f6242ec0a125350d761ae8d948c9707c442e405980b2199c32548c3a22a12346238a3918fd162e2cb858b0e4922fe3e18b870a76392c03d48af8bde39342b688c290df15b42af87c69087049435547ab9b2a44fa21ec1b508791e5e5638b1b20622d0238ac599002917566ea88ab08362b8a2e6c1eb08a212222d1c02700520da21ccc9270732123c78f8417011d164689c8b12877300a44138233045608c475285c7108e17342e78979051e0b7c4a183b9162e1014933836303e607c407243b98d76081668488ce80fb10b415e85a2805b36d417240079c8217ca001c007253608145a8807d15c200fc5a78003005a2c2c1d8886507722d2c3f58591120e4e945fe840325f20d842b48ee48b23001c01f8b4f00fa2b840168b0b07722d2c1028b510fd60ec4432859108064be41b090c91bde088c7b68ecb0ad2501472d92f48b23001c03e8ae1005a2c2c1dc8b4b0b220af41028b510fd6218c5fe8feb0cc636d45968a9b0bba290c25587a10eb116461028b51000e4a6c3f5807d15c200fc5a783b110ca000c3e487c50b2245b4765875904460d842018bfd1082241a1dcc003169200fc5a7800700fa2b841028b51253600b4585886510c6281c3ab83b9120e175411587150f2e449c59647978456120c33193a48e2b00fc94d8003120e08145a8807d15c200b458587f3177e22f401f8b4f000e219403e8ae1040a2d443ab886300062d2450389f08bab00fc5a7929b0006241c5a6800710ca01f4570820516a20ec443083611a4a2e822a7d1c50f921f143d28591078d0ee601f8b4f000e219403e8ae1040a2d443ab83b9163a000c5a4802d1616218c3f2854f0a923aa497c8b2d1182198c6da85d50e2a4a6c0018b490c16188c74a8cf5155d1c5603e8ae1000e21941028b51007e2d3c1d887e510c21c5468a45d580fa2b840168b0b057a08145a887e5044608c42ea4757876244122a7c3b925362d4c2a78003169200fc5a7800700fa2b841d8929b16a612e45038145104e1d5c3cb85bb1396087a3cbd29b16a6000c5a486bf102223523abd29b16a6000c3ab8af710f23a549d9475780fa2b8401f8b4f0762001c4328fe48a9f210c65b44b990ca1064649836311963fc21dcc00725362d4c1028b5100fa2b8401f8b4f00062d240168b0b076221945038331165a449c48388270fca153c25584b9199a36d43ab82c907711d5e003929b007e2d3c0018b4900fa2b840168b0b040a2d445038331165a21941d89127120e1f942a784ab199a36d415e88b50f1e21843a490f10446175656485a3866e0bca2a7d29b000600fc003820516a2281c5a78b4900fa2b845a98331165a00b45859127120e209c3c783b110c21d2c3a3823307721d4c2d18d450dfe14145578b3b09c2183c45743b9925a1f7c64981f1138211442278fa501150cc63c7886310c24d947548cab0976485c5ea82db216608c42ec892d124216a4b0e429996e61c040a2819f08320d8a07ac23121e20ed41b0819d1445025637f90fd0ea6051203ec20516a200fc5a780f500fa2b241dd8299169a0cb404a879715ee0cc44bb9122866301f4564809515ee28fc5854299853208145a8800711e222da0d2d5b5211d025643b829880fb0a6443b8299007e2d3c0018b49034a2cb41028b5106a6001c4318a0715ee0e94198807d0bba178433186770cf60c6404a84030eae12242438cdd03e62d34071832b14f902560038863007e2d3c0d28b2d15ee0cc403e85dd0cc608145a8886111821f343f587e5012a2d2a198c299040a2d441a9843f0882112422587ab161610ac58588c5040a2d4400388950586260475c8571047d01f601f8b4f034a2cb40018b4915ee0e9414c80f5040a2d440038865140e0e14081807d080642ec11c8489090e15240f281f303e222dc55788f1079237740ab8b4d163a011c1958927097616a43ca850b12560cc203ec1a5165a0a64462820516a22bdc1dc8b0b00fa2d2c00388b711e22d34432803f169e000c5a483a5070a0e0c07a8861140e0de49f78223155e28c40f9810509121024131893a877300fc5a781a5165a000c5a483a501ea08145a88353000e218c50383db22464fbc1258aaf169607cc7548489091a0b54441819d0342177a14cc0f5007e000c5a481a5165a08145a8800710c6281c5a98c19116e10ac891890706ea209c3f2839718da198c2ef8299196e0ee49f7824b155e2d2c0f980dd19ea2f5475487070912) (ReplayFast.packedGroup 6 0x377ca918fa3056e332403d411f91ee1b7400c83a5023e2c22092c0af10ee23dc21f812508d21a940a041838f5a060a0a0c8750281068e4b582431f5628120a0c0a102824a6a0a5c03f26360a4457f4141829600640a08b3e829700644358b451612102c456864107d105063978ec310d9049601f881711ee21d443b80af01361b6c2da881d035e1c8c3948125028207f4319927f00ee17dc9578fbb0435050640b88f70db621dc40e81fb0282052c73a8e131ce604d42a086aa824b026c314812503fa569c93f81a30d5615042758598835f205c43b88f70db6207438591af0b6a026c43a80af118a4ab468b81df036606bc0d481b50e563f3c14b87c30b321f3418b8c8d09d6210a18bc03f036a06cc3318633062e4fbc5cb43178032328c1778ca716010bbe19f910a852f16d436d88f710ee20748d788170e164ab40ef81a9036a0ffc7e781b310ea198c04e809b015e028494d88270a821efc355885b10aa0c5c08181250ee61eb414b8d4d025230b41b78a491c1d077e40b80a10d66157c73940af85de23dc40b87e30f86077c05093710b6a45b40578f47002a11ac77d40af807e0bbc40b87e303be1f0c050887510ee027c05787a116862df4a3d42ef85de077c16188170fc61f0c21e846b002a161c46e9370887b0bbc5ee801903be205c3f192730f86104443a83fb080610f4231c8ad168910f61778bdd10ea0b021e8d31b28f502be3f180ae85df205c3f187c303be0284177879f015f1d6c0578fd685df205c3f187c310ea463c0ef937111e254f4160c0a11a5108ee01f8b4283bf1f8c473413f98fa1aaa09ac7c508221f0a074c0e90d55029640a81f71391027e47b884a808721941d2838280330064001889320724a5200cc0a1058200640bf813503020b1402187cb1b8249cc813854327da11e2021c0a10582006409a8181058a010c32a809f0f91010e01f80a1058200640bf902f1a92029431c81350302224402181df00420bbc4309501002a08ec73b404382fe05e4021813e814b006405082c1026a06040bf8179014a10f409fc13f07a110f600c80a501420b040bf902f05de04d40c081790c72077c79d83d10f9a1eec32c8597247628a21e8d5930dda01ec00a89bf1ced0bbe01f89e111222db204fc03f013e0284160801902fe40bc402813503020294471889105de4bac12b861c826b00fc05082c1003205fc0bc86390a8a25240ef83d113c21ddc23186590ada20148178021087a04d22b6d6172951118e01f80a107a2278431c82c1003225240ef87770a8a05e432989e31c260084a0c82c30f96201421ec7cd0a8a21844ad807b0ed615ac7f743d1807e18e405082c1003225240ef854502f221844488b6d014a278c3e68e131a923cec3a384ab0b1e12a20efcb631122386200cc0190142077c2b6889118420b0420082c31001006605081df0ada22442a2865f0cc630841608863186e07843e58c8b05862ce400c88ed0bb9077e05082c108c6077c1fd83ff1f9e0af45ed83f307a225da1f9c1e103ba1984a1286aa87a300fc05082c103be0ffc15e8fcf17b6510c5c892cf0cc60fec6bb88631122010c0108b3916ca209c2ee84bb097a177c86380d10d56077400a85710a860fcc75e41df88c6028416083d101420b0423185d7112227842018aed03be25844c081b512323e0c4c141df81420b0423185d70b6210f45ec90cb0f8e358400a81e103be189a3e3d0cb17b202844488aed12321f1c03d81b10d56040c0ef80150586100421f92628f8f0af417887c4887b02842eb889115da0b0423189a713c2100c432843d237225e415e90a701a21f1c21f86ab0a86040c9c280151ac2357448c49a78142175c44889e12a2e028423182c107a34734214853d12c22f1c1e845d7807e118c05082c116da175c1de83b1074a2ae45758b011302269c8b345d78142118c16088630bae4734214853d255225841e88b370cc619844bb85df03be41122ebc46301420b042eb8d611302269c35581b118fa2eac1f884651931269e05082c108c626046b08041002a25dc865498197c634f42a193ec8baf2bac201846301420b043878b010bae26044b081b518ee260e05082c11a7a4f5c624865a93031aac0818cbc8baf06c463e8bab07e21f12231c03f01420b0443284630a7a150c3e087bb08020ffc93e843f223230dc20191cd002a11947ba865b036a10f473085d70d5603444bc889106c62baa4bcc0a106c62bb22ebc0a105824b142eb803f04ae3dd44328b7119f22c022ebc03f1eea2194448891915da2ee46db44638cc2028416085d710c6165c7d783d10cc6510c9678c3708020b0c661898f0d56034423188910bbe2ce22ebc2bd07fe0bc43e4456d8a8a175c32f40a581420b040bc86550ada02940c0495b90c2256c3a3456d8caa0284160817f02f22dc41628be30f9240bc2b6809f16d201ec5b182ef243e4b124bbc5d701420b044bb81810caa2f8a4bbc0a1058225dc0da8d77187200524bbcc3901420b0400a82c3176e35da4adc4ab182d175e5a2854501420b042eb8c210dc6330c1618d6129aa1f2c8dc87ab07f9175e2a280a1058205e4052c17f129202942eb494982fe05e42a2813f2a0a535403d85350029175e01f8b69014215141608b7110c22db45b18f3b0b1e293c25585690e8e01ec3e6847a8b1f13846304463966e)))) (q (q (ReplayFast.packedGroup 6 0x22ba481c9031571142e333850a81af1ddc36a86650bba12d444484e904c2266c4ca80d703ee288c166426189d2265c4cd828f04c207da43ec86d0b9e171c78287770706098c121898d02b62fa43a587d1144612fc0f8866b220d056e1c182631e72056a3fcc7f910fa31a46af47f99ad6358c3fc88728c971d643af87a7148500de2d490a1106220d4192803709ca282435e82251246285c32581f3202e587250bc707249a142e3358926806f16a441a8325282e42842858505202e457463c87070d7a1ae43358036941316a43828ef70c95281e8af801487432df421e83a10ad928164198553106928060fd86910e4927f62a186588eff0b0c1e340258efe00924f8c02b1b8d0b4e03282d2842f1dec10b4001868600020a0c86b0281278e33f8f2a93bf171c67149dd8ff631c208ec11d03bd273e40c8b8c826b49cc09a49c986121cf2379c0752a0918e631c86f28d6318e435846b38c721aca356c6390d59007631c801c803718e400d46e98c7237c20c2c6390309062e31c818a8a8f18e42a341878c72061a32fc6390dd1000e32f80028cb31964001465b8cb6000a4dfd497000506060c08002936b460c00146938d26000a34bc69700051a6e34d80028caf195c001417382e6000a0bcc179000505fe0bf80028d2b1a5400146998d32000a371c6e300051b4e36980028d9f1b3c00146cd8d9a000a348c69100051a3e34780028d1b1a34001468b8d16000a2a1c54300051b7e36f80028a8b1514001453d8a7a000a4d3c89f00322e524c1c89f003238124c0c89f003222b24bfc89f003234ba4bcc89f0032329a4bbc82702491b5e01486d692b7009c53549498cde4592169c06105a5085e005821680030004504439b87360d8a0a0c865028124ee44b8ca08aff00a42bf43d9a3aa0f621e5c8690795074e8ca81d2926b2a642c849198cde35a22e2c14b0b8903160628590840b225c1024235912e34fa02fc05f0469241e00c8e0888db0c6c23643af875e4382481cc851eed24061d8902491ef3bd47c348f180323d62064c0c907e523b600c8e1e91cf41247bb48e39822077a3cdc7c71995029e30d80a686231e84188445994da11621dfc79b077d0e8e1d18bae91c31ddc5f442e7804e0b9a46ec8971471236e1e188e0916f00a44ef48af805624ea449c0291269224603c8dac8aab0f0c2aa40a38052028a134c09904d1148e305852290fb188c641413b8f5a04ea208c2c5082121ee615846a90b745f41f9484b8d4e418a421c9dd0475207616d897e8fdf1fbc46d481789f62c8240ac77713c1114e229856690033cec7bb47fbaa2e27823e3ce7b13c11eee515846a8f732dec18b47b797023e1a3d8c8b700311cae1d88adf0ddb21e432946618cc2000a36ec26b07291b6e43c8ade87170e2c00146a58efa1db232aca930b210bde10782f681d33e9c074403f807e32e2329c03f1ee9187601f861c8c9b00fca574645807e2dba010c03f004118d601f887c8c6700fcaa04475807e11d21cec03f073918be01f94e68c4f00fca8f45f1807e42a22ebc03f2ad5175601f93ce8b6b00fc97645b1807e4c022cbc03f0c5d0f5e01f83d68b1f00fc480456d807e2b422b3c03f16b111ae01f8a1688c700fc48343d5807e0f5221ec03f15fd0fce01f8b6687a700fc481439f807e2c921b3c03f0c690cf601f8632862f00fc59a42ff807e2ada160c03f10f50a8601f87b8852300fc3d841df807e2d820d2c03f0f6d049601f8b74818b36bc58740af807e08ec5ac8b6d166a19e404f89e1003202bc35b86bb00060314402902f2a82159c21f8e3a818b006411d80af007e2d6404f89e10d76000c35b823b16da2cd433c8a170032329c61d88ad15d2164420e8d590ff63f1c7768b6118e6242c17a83d3002a159c0bf833d07e502be01f809f13c230cc79f40a19bfa368c10f409f815e027c0928875018a231468b80a11432006494d882714062d145958b3d198e2cfc35c8bc1115a177420f841d097a29242dd8d448283191432681c720c1031643a8141024a027c05788170142209c0d284912a3608ec6948b45167e0064050929b118a1ddc39788ad083e107461688a9018a1f6443b89c702be22bc6ef83a50072077a0d2c0a1013e049443a8d29034a049443a8019168a329c56f41a5815e027c09288750282006440b81a50522388420182c108c50a5e2558c068523028494d809f024a02bc43a882704760d4c2e98d2900322d1459e8a03167e40b45568777077a07cc67a88ad1b261af435c841f083a057c0a287071282087c2dd80e70437140478341a5814234a45a2803f003222b4201821b289e49cc04994af034a0de210dce6f054256d43e241df8eee21b47f288470367098c6e88daf0b0620520a0c1410be106be84f8dd51619050643a814082b721b47828bb10b9e090c87641418282027c70987e70f9a049405780a125362d1400c88a90baa286472880fb0e5e1ddc6bc8748828300fc0928b6d0f9a027c00c80a11d1a22a2092c7e519c223c4607812517ba205c0da94a0824b1f94478881711760bfc85d411f82b64d9a04fc817015e21dc1b38125013e047c58a81411601047e08f803f102e02bc43b8367024a027c57f8b13028311040a0411f902e21d41b38125013e047c43b8817024a027c57788f70dba02841cf8c3b213e2b5c33191251b7e) (ReplayFast.packedGroup 6 0x1524219842b02ae05f430290db03f905f66808b4127f62d1c44b88d1188e20144078b091d862edc157817c830f42ec353842b0a7a28e40c341cfa2d22aea0c3c6a70bee2dbc2b59316803b055c00e8e6f1c42061c4778db510ea2ebca3d4187803a11ec71080f908b20de4ada86231cde1d9c5dd88ef0d3e1a546da86a90d4e118c12085f5173213142398fa70d5629240c38607039e472a239caa91edd007600e887711de1a7c00e86950cc6048e43c8a88803b23bc5368db5003a1402023c72f113613b200ec8ef0ece22c4602869f0d52080c53686a71b6a1a5423d83e302ae0d4c06885e9012611cc98c8fc9175e007443a812327f62cfc59e8b4116120d74397889b0f86129c72a80470b8a0d1c276c44110f911ce47787671162301404984910bd217b40688a6d0d2a1a7c23d83e302ae118c23987ff09da34045e387771756011caf38528978f2d546138b64975734046168bab184e31d455d48ef91de4b8c07d88c10fca1f347f588750bee12ac1bc8223024a1d3c59f4bbb887e475c6804bb9919e1aec59e475d8eee2d92326c05b070509b645e826d118111ee0ab875d08f636d4326887501f22e14737947b0eba36d423d8baf912a3654734464d88f621d4326447b8eba36d43f9876714da1a9c35486950d3e118c23d80f91cde2e645d7935f1f764c8c9374baf9a022eb65548b4697334c7c15e8891104628940c28547051111ee3ae8b9908f621e43ae8b9914da14046da447b9b6a1fcc536869f06ce17d47dd847b26460de25ccc75d173221e43ae8db50fe63014049849101a21a7c3b3846314da1a5433183e302ae1ffc68093fb175604dc6138fbe975734045ae908d15622be45868121188e0d1c4294b998d3e1a543318a89967a215c65844738d3e1a5432f8db50d521d9c2318a89040629b43ff812308e600740f14a89a05e39cc95b8541056e0052326c75d26321a7c3318b4115122cf2280c3790482193209bd3fb0d761af435c8f4f16ca2aec58181f31a8a04c409b81050a022e0602d8dae8c9b0de4123864c90af1aec5a3475d91de215c477920d26ce175c7f588c10f9a0f8c9b384ab0eb909468b18e2104a1215e906885691df3fac46087e525c603ec03b876708c62e041bc8375078223bc1284b8191821d9c3f2846325c603ec30282c082b72c44a08834702b52aa66138b3c94534b4c5b243e3972e0f8a14bc0f9052d27962fb8fbb264523be00f92ae910b22142fb459f92f601ea1f1c8ef1cfa23bc34f83e30c362a742cf84310866029a2cfd2e301f60de41ba823d07ad0f8e3b388ef11e61a7c1f1859f13ca03ec9718b9d085642ec86d81fd0475285e29e8a3883fb18242f7897b1f761f0c514922503fa162a4f2c605047523be1f187671b32118a42bd2e301f617cc43a836687c710f474193190ace27841f1885701f2402c11d43e3a632278474185670fca10f40ab82ff07c6215e92186948fff1f946028767116a36d40a385b513ca19321f1cc6d1182164420183e28b3f29b47f584718fd611642cf842b2176436c6f9897a82af2e0443c8156851340bc968426d989a118a0abcb9902ae07fe1de8aac82af2eac353826d00ee2e041cb914501f2285c737936708e208f42fb855d0992535c35581ff02ae0a241ca8877286623bc0c386eb0cb111c65d586a717324d9c97442a987762b5214bc4cf10ad09b673e8b9904da0ef414b426d975601dc03c839717022e641b580a708e23a0c13687ff1be63eda136c05505222ea4154826d22d50a5e5cc8e83156a2eac03b807906d6029c554879508e210ac34f822321b6092c2fb8297156511c634f847117572e645c08397217639bc1ba837301f601ec123836a9753015414882ac97332e045cbc879047513c62788014970b10c45c24b8182960e849858b8102960e84985823a971b08ec5c0c3a515e92dee3978809181107b60f6892696eb2dbc1ee80030cb615743844b6f8be617dc386855d0cb12db618c80e488931af411f43c588920f125b3c3b1192636225b0c07b1b6a17cc0d888c08377182c0dd49ad8d2a4b8c7f590f88d131a24178c1d113590a9645c88bd05e2196432d8bbd21090a8e15182a50f5a01525acd30d01252d4e29e87c896a305e45a78e7503012d3e2a287c288bb117440988d0969b14f4aa9476d9ba21db439a824e8edb37443b6876b04ca27425a1d4d5002a1b4c32c46f38a861bcc5a1480d901e20325a5c7c30e1614f403d42d98e8e1d3c39982d911252d260bc865a96872b4459dc5430d9e196259acfb701ee28d2596c53d0cb12c960bc8002963b1a2c75f4b1384760edc5564b0b8032233a57fd2f907f52bde34786588e53198c88b868e85d3060432d41558e521c8c99e815505d12ba61e190ce95c346cc42246b380f201d43594ad18d1a1a4403d4ac98a5616548f04ab78d1e31b2557d0db0bed2a6e9af84cd0c1e4d7c8f285690d6250d40d4824501d12a661ba837904960f5a45dd2f511761a6497c4a97899a1d6253ec403083623047bb4a6b8302000a187c4d522c61d54126830e94d337f4623823e94a710ac8eb8c43221e0dd41bc83c12b691b7e37186df0029293e33d8df49493076c0c34a398cb251bc0014a2b9f0e10f43298cfe9433188c6254a17885639ba504c84702bd0fbe0f881eb011d05f61f383ef02fa059c11f492381aa)) (q (ReplayFast.packedGroup 6 0x15c446e890117960094782893085233eec9e04255918210bc97c83dd0bd6415c6b093870a6e00540fec46503c5024605a801b030e449c34f87cd0fe62e745df87f101220f740b885f7255e12ac7dd84a31452225c0fe888d0f7a0b0c38e870d0e2907f64e68d7507f102463e6847515be35847e783fb0122095421f8aad16820e341db8ba900fe2ca42198b64830f449c34f818703fa4b8a05ac0b510ea08ec34f80b522921f349068b9d0fd606c459f8ccf25a5065e44d8110816b1a7c05a861f032e0a4447e85bd0e5a07ec62691608523065c05a82910d3e402c80784c501da03dc425807b0c3e0c745ce82bb0f921f146f185470d9a196c91293e28523065c05a861f0036194c34f8291063a367434f89451c8d0c768938a19152a4bea148c01b15bd065e741801b032e02d4329843d05223e1c2c88405067e379472342918c3e1a7c8d3823b20163be409080f701da0a4426c4197816a187c34f801b032e402c77c80f725c62e7418e8db1086a0b8c22c81270f92378c2a385c10d9a1c94a06865a88b33eec3e443d58d9a0f8a0cbc0b50c3e006c329869f032e3fac20181211b3a0f547c78aec87ab1a7c05a861f032e0484067801b0d3e3fac6d887eb024e187c7238b6101da0aec3e288050c05065e05a81290036194c37a85d307aa2bb4581833f08b2340458b9263080a32d41b1819713ea4aec5b644598c3e1a7c54f92e308063e3a1eac01b0ca602d430f81290d3e0f5468080cf1cca234435b83e30d8a2bd41588b0887c7406432c43d58d3e0f4654f831d8d3e4b8c97c861f000e0a46162831c824317bc6e284d50ea24bea05ac69f0242186c05a88fd0b7a508c84940b58242186c00d869f016a10f44f083f30476181418581579e1e164205ac1210c36006c329869f016a18140ab80d10616367414883d115d90a4644b8d9d0ca6180c7c28363080a2bbc1298b10816b04847358b4700360a44090861b0ca61a7c37a889706ba36746808b41167e180ca718aad0f122b7c57a8b091202482c2028c1d01690d762f9830b87ba0c2c0d8842d221200b2185d2e31f9e01d401642918242186c34f801b207e0f74001865b0a861adc369801505222d1c0678e648523061c6bb41219d061a7c00d81210be208ec302860902ae17bc1488f9509aa3fac3f5845916c10a462f780d100360f5414888c1080628aa148cf87087a01543299171003e0954148939d061615b2090c69f06ba048430286090bde0f8c7f587eb1f2a13540d8807b08b30b8c3e48de30a8d0f8e068805500360f5432983e3080606c488492cd05220c2c3c98e1b06d20cfca3884da87c711d400d85ef095601541ea865325c623043e69171003e128c12a829106161e4c1f18b6516522dac219c79915a90f8e44b8e2917be1adc733860711f24aca090c35d0d3e04847f58b4708061fac00d83e3112e36746808603100a3c6458443e38ca64fec219412180360d7437a83e3168e100c23a865327f610cc6808b3f1682048456f8af500d2019c3e880b48867100c97c854925e6048644b8aad1682311c09043e388ea006c1ae869f25c623043e683e3168d10c62d2883087c706349798897167e2ab45a088d311a22b7c57a86c5101a24046ae810503a50f4677e8b1686bb006c34f815706ba3fac3f58187168e033c73286030d6e201432d87c5034e0b8c21a435d8036055c34f835d030e2d1c0678e650d6e196c32c836d87ba276a1aec01b02ae1a7c45e92e303fa2d1c0678e650d6e196c4d6865883fb2c940bc8fbb03471c2432d41878d3e4be45ba8bbd2172323c00141578d3e1814366801d87ba196a00dc18710ee007485d86a700364d9c215908902ae0074201842b21761a9c238801b030e4c6414b8e7d08ea4d9c42e8549090e12245018b1b167e2cf457a8b4116123b0c0f88e911bd60cac44d83e907ce05140b481a2830f007485d86a700360a5c07c84710856061c8a287f113c9076e5ae84471619061e00e90bb0d4e006c9b38187085634043b38463175a1fc4353853d0cb2000c0ed902f0f85061e73e801b803621dc0c341cf8416224a0c3c35d030e007485d81cf109610ac201815703f90d7600e90bb039e133c353842b142e17da10ec59d0d721c120e7c01b10f2073a107d3fb090e1224107934f1575083e46988d1188e09f417e890d03e607c43c88aa6839f061c00e90bb0856100c0ab8367039e07f60fe8aad15524d3c24441cf8d4e285c2f941879d06007421581cf030e07f6a7a8b4683db2dac2238b10839f21e400d4187803a42ec2a4840302ae4fec0c38b41155a02f4090c4870912079c0f640bd9a3a2d1a00dc01d217610ac20181570242006c4259089039d006e00e842b017a055c201812103fa373c29381f3091e0c7c43a83e30242007485d86a708e202f498c87f10ece10cc101885d08560d9c4bd8d3b00360d7495b87c3043a3eec2fb836d17520f420fec875039d068e10781a2839f2cf424481f3155905f6a088b1082432e2405ec17d003a10ac680840307c6055c0fe80bd039e2d7205ecd01112e309c7328c4702424fec57c8b0d0d8a3b5c1a38925017a0abe782805a83fb05f43b38463003a42ec2158d010d4e100c1f181570a7a196400186b703b6058c14482af28fa073c5498d2d091105f600e84330862029c00e81871d0642ec3f886a708e2) (q (ReplayFast.packedGroup 6 0x225c8dd4187912e1aec8088b55161a2b8c0ed872f10da190c09940cf800e053c305801b0e56024434a85f301a2061c43280cf11321f9456c8fe91181061e0c3814f01221adc8dd4187800e053c34a900f098a182c2f980911096007432d93e301961abc0b981d7057609b430392b721b61384402822104ae43ec062414f803a02440c3889715522ee4466814e830f006c048869501ef03dc0a7cfdf161103de58488990d6e2b7c584865b088e37a2048c007003a0244010814f10964be40c380f71b69061e04889e1029e001c42592f9201e230425587cd1451053e0488b468243234c21f8bfe81230074003809110964be4305912708c61f945b080f7857a39a4411902e8123028400d801d000e197c07b91270242118c048835d0fca230497c842f099e16e410182550bed03fe004849b109903de00e80db9552225c5dc88cd1a35028600e801e8123188c50c85f325f203dc136401f8d2a449c23187e51182027497c40078036007400f800701222bb44f087fb02362c5c5b2802116ba10141b18caf0eae028405ac89b077102865ae8a1f15da174c44f8695014202d455d86b703e6036c0934091800e007c04880ff003a159c09bc8790d7604da07fc01f00360074003809110f203fc09bc8971cc903fe39588970d76282c8088b55161a2b8c0ed840507d241d424481690c8620fc2e18c528123007c43c809081431a548058ef91f7628e2048c01b003e1a5405a86b7000e024400d8007003e1a5405a86b70ca634046ce86e311a6033c814902f0fca2d3c4608e9d1999001e00f801b003a227c0a7800715da1fec03e887913c22d7459481f3043a00844138b65143e2c0c19f87570e5e3f9407f80a105320f943a640a182521af411f89a902a61f7c06d866b014204da07fc6671b25001e00f814f000e00742b3802590f20542003c01d224e118c3f2814f112e007c00d872b004a183c0c39127119e201493988d3000e10fc45a80fe830f183c44b86bb1e9e1b0c362887914162d54571881715f20cfc397845d1a2a21b4112822b108d009600d801d224e118c3f2814f112e007c0c388d3119e520c21f880517fe4be42a480bd0166062c43c80248143205c25740258e56225c46993fb09e6397401280a124862a92050c1ef0f1e225c0f98fa5014224ec0a285c30466493c3a4418b912e21e407641878036007439593fb029e007c35d86c30d8a2ac443c815595c6225c6358af9020a0cfc157928082a3490c21e414f803e006c00e8695016a1b8c36f8695224e0b0c23182890fca14f497d41278e022dcc34440b587c6196c32c860f06d9007e00d801d003e02d4093814f15da1fec08d8b1716ca2d74202889b077236420a7c23b003e1f940938897016a007400d872b15be300c5dc8aa92a4a51a418388cd03b63bdc83283b906c20d94201819d1182198c6da89711fba0b2404741278d2a02d400f801d0036303c3f288c10806068c21a8d9f05c60bb422c85f70bde03441b3814f02a22edc42082ad021a4fd42c88ad90e560da205ac0b5168e048634a8db5085a0074554843f01fd03b66198af8816b007c00e801b0fca230497c842f013a197c5a3809d112e2aa45dc843f100a3a1c05e80b50be617dc1b38fbb0ac6273416183f509ea1aac2cc8a06816b3a1c07680b4817b14ec3e140b586ce32941ee925520ae17bc0f18fbb0ac6273416184f50e29027629e800301332d440bf902e804b336458f401f803a0084231801f0d2a36d43548bc505c6225c8208bb8803f007c00e846300422f1445c8b9d034606c40d388970bee3eec23b802481233f7c2c8402594fe008200fc01d08c6449a00ec0b510ee3a0c05a88790036007400f869f0c3617bc262903f004a03dc07680a725c62e7415d90db1a1e0882012d03f01a20a4200fc69f0c3640fc18e830a803b08ec00e80b50d3e007c30f81271c8e37142f780ed01ee1d443aa85b11f6e088417188c0803f007c0128b47019e10cc53f88cd01e100965a3801d0d3e007c64d801b16ea3fac3f580cf14fe1adc32d81a700f60b8c3e288052935007e00e869f003e187c090401f816a007434f801b0fd63fac21692f9085e13547db81870bed007600e861f0d3e006c72385ef01ee007c5ce92e3086a0b8c22c401f8d3e0f4400ec02508ea006c05a869f003a02f42018db1012217dc9578491003e20142198aed143e1fec5b58b2916ca2aec08d8b1706c21d5c965822b183a093c1218a230862057a00fc01f1f7627345c38a4b04264a6416388b3013a02642e0863902a9024600d8025017a36c40d8925509b2024205ec025003a11d434f8bc525c6230403b818d00ea1f347a583b701a217dc2f992af0e3e007c0db818b013206e416389cd100a10cc5b58b29017a20c441985a5124d10ce06794f511a10ede01282918036419456f8b131dfa2c22048c01b0d3e00948328adf16262c242029374803b1a7c00d8091034610d45ce82e3117211642fb87090039068e0d881a70bee3eec00140918d3e2f140488fbb135a068a048ca390cb21c342f94025803602d434f8091004a0f746b081870bde3eeca1b927f002a162c3e14187a24e1a7c38f871d0e1a0952012c01b016a061c34f809111824be42a48b47085e17dc8558fbb23a202cc23a8adf185a225c1488d610d56040c020801516362d0459f8aad205a) (ReplayFast.packedGroup 6 0x222a064d159000e216c57e80c9043a225c4688805042508763f586f30d1e03dc5a1853d25f1084e3f58e690f8636cca028feb18da3b2c2018f8315cd03265918b33113e2d7c25d8b4104262344430886317aa41c4064421396be11d459186f5113e059c1068a2d02c9083646e82098d9a080e34780b50cb614f40bc92f925c5059e5af8b2305fa380488a886910d603245e041658976022c4e092d31aa61f7c1898c8914b103265af84751646284c90b80c90ea63ce4496414d90d20cfc1a48753029903de34788c081e719c46fa40b58d9a2bda03ec4ad03ad007e2d590a0803b1b1450290a1200a23a200dcdb30e520934290400780fa3664003801d00361fac64d8d5f08c5006e03e89e1003a159c00f8591002e006c03e801f0b2200740038c9b08c61fac34a8feb1b622214266823b016a034e43c862f0ad902d63f587a106223db46d289b52646196c8c7932b0dbd007e00e807d13c2159c00f8025047601f600d807d235a231400e872b000e034c05a84d301e61fac7658d310c9618d411187c5100a36540dc8c03195e2c345888ac1065a137c85082810b42097412f8de10dcd03ce7368d510fea36d41768872816b034c00d807d235a1cac00380f702ca21d43be8c03013e21745848405195e00b405a82231eda3b2c15084ab04f22c6c42e85a90a1a141427280f31745059603e8155813e048643a8b4081ef01f400e8bcc81a701f400d872b000e43548d680d30f1636d2069c7eb1182100c97c84d5154101f600381650fea357c03e8167000e059400d801d01a603dc00d801d000e048435d8897002e565c73241218e564044586840501061e846e540d380fa059c00381650036007406980f7962e511465787a1150d034e00d801d00fa1a5400381650fea230406980f71b62048437186df205e1f1415b85fb16c104866d884030cb619640d380b11cfe181c43c860f062234040869169154d034e00d807d000e05943fa8695118236c40b3801d0e562d748088b0d199a020c26690e51fbe422c35b80a1834e196a03ec00702ca1fd46af80a102ce0594413801b003a1cac003889f02aa080c0908a1f165201f43c181f3043a21e4581833f1fca034c104844b020e498a104c225011614743b640d381a6041409841218036001c0b280a102aa1fd444b86bb11a60484467420390ae2d1c3fa889711a62ee4090c121290610fc402842d25f210bc73c8e170f422e6a0ebc34317ad0556050816702ca209c00d801d0e56282c5ae908d14ce2374ae2808b12fa2cf443c8af902aa0cfc226944b1186061e7c0832e82cf006c00e8aed15c6059c56c801702ce0074003816500361fd434a88c10806061c2698aaf10e5061e5768ad9088e2b8c8b48aa320521adc56f865b0cb2183c80593e303ae02c43034167803a006c57180a115da490c36d8ad682cb00740038463193503ce0f98d4f0a16123a016c89b02ce504a003c02d1b32001a05ac44320a900b6016801b000e46b442e801d0ba61cac05a8b55161e0d04202836310ee0592006c20d01e60034147832d1386295c4198a050fc105965878caf0682283c3288afb02ca3e0418c83ca82cb10141a0889b1e0a21b4657836302660f9c2e7864302ca19041048cf505be250c93240b5800e21dc0c340378e5e00dc40580b4830f001c43a8186816b16a405a8b7b029d061e016801b1b3a001c8d6885d10f6027c5a08b091136101465781870456211c57a896f0202110480441879612217444d8ea4805b001c43a802c829f0fbc38387050cd6054c224409191461b22016c23b0122001c978801b235a217400e872b005a2cf459f8b4112021e24816820310ca053c5018fe5036e198c0c38aad0c460c720c3c1b703e6061c3828c5f105a1bf2101d2f11682280c27d885d0ba6053c0f1c78912020cfc7f2886d1e0a06dc333866b0c7e19040af8059132208ac3d9874a836f1c0437f82a70b4e0fba0c3c33f03e607bc382829905d615d44c3402d803a006c3958091000e4bc48d6885d16822cf435e86b9167e061c430863b005a04040a7402d8f12240450184fb043e08fc112898d1332062c3a492d30446420462f8daf100a095c975802d001212cc0e983ef0832291c383402d89f6174c25f8d7b155a188c734802c8317288c3e880ad192607c420c905d2225061e59f8a0309f621748168137029f21dc57a41378f120cfc782886d0b9e09845c040cf8832288a048c23b167e033c00d801d0e56001c978847501222194a71885d211a46b43ab8b1b16823bdc6868c790cd607ac0a98a57006d033e00d801d0e56001c978847501222194a71885d211a21848d68b410c761af459f8b1b0eae16a438381f1006e295c0a980b58fa23352048cb3f0036007400392f10e5611d40488b3d235a30b443b885d16362d0457a8ef718f2240419f8b7b1fca0fba048c01b000e4bc423a83db235a21745a080910d7a1ae45018b1b167e2404816803714ae202c43b896d044a2bd4159833f1e0a21b42e7884700b608ac10c4091803a2cf2003c0070122033c5b2801b02361fec5768b17080a00741b180d113c232bc0108b5d168e182c2f980b50d29033e048801d019e159c0a78137000e053c06780910b22111c44c94090d2a403c262860b0be6212c32d93e301961abc0b990fb05764102067c01b003a02440a780cf030e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3409280890c2213ec37a8879003e094c57d401f800e225c61690051a3a237410f89a3044a259c40388d1089a2bcc3978c5b0b8e006c00f886c811301a4044887910b502265af8b6b00d2083413681ed188e09b40038b330e5e21e45888a1315fa1de41a39135011108360348209112e0834361825511a5083610680690412225c468825590f2222a106c069024a21e4106424383ea493a106cafd11162d7c0038b33001a01a4308889f041a09541218ace85231234925848884ab01cca25825f0206219462e8e2909c21adc303424395fa222c1ed8a1304f2204c3978d53047e022c4c2897d065e121c88a842502a6461419f83130113223c436406981122d1a00dc21f019e01a400d4213848e36ca07ac14b1f860e82044c0892626526a00fc0f500ce007a044c089047507065028298819f08fc10f8153144612f46c340c7889e0c949dc9115140a220a044cb3f019e0a249898b41001a13ec37a878914062b7c1d8821310c2219444b8dbb0ed64df406380891aca16042ba8a2325462354850883512c611f448840c7a6fa1e243b58243010a114446a81c7039607046ae80c7091a144c1968a2312c62654133800b09d1090e9be824327660b3436389b11445090e3c4802f121a4a8a109c78911a240140a18451089a40b49be8e2d171608c44f88fbc82cb14f42b740f58422099a067d313000e059444b88d1087e113498f8af51b660c2a017c21f01ea2e2c92d80cf005d0596215868f156e4b8c3f9817902ca35dc70a86cf0029081e2c990fa84070d0c5c5401b93460952006c00d13c20fcc4038207001a278400d823b07e6201c10e88970406234208dc42b0235081e87d8590840721e42f8412b90f210f200dc007001a0c5c1f989e1073e11ac23a81df003604ac21f85f108a2111c2278591263e36cc109830b1f0e201c2e388971d4a0d0c1a289d118bd04ae00d800d03be001c18b839d07e62784403807f21f616448ee868f016a084c366865b13fa151421682bd02fe00540c083f906363f0208dcc6d1b66032615e854e80bf21b49418bea803708ec006c00700362ce402f8203001a081c14880c908061fac59c821d08564be42e38aed21662aec0958ecb0446046a095c615280a132c3e194d52aa647447d3803b0b2a181a08dc0711e790036101805f0e72001c00d8b3916d62ca43ca8a1f113e081c14884031de22b541218b17063a171c44d85e102562bb43fd811b195e00b475a80d91e0a3e04006412b81a2100c869824b16060e9466d8d4d091204ac55d431d8fd6001c34780b50d9a0bc432d9405034e4482121c00716720a4420187eb143e1bd410e82430856171c6448aed0ff642cc2438489065621e40e88b0312b227d493142918fd63fac07b866319ad081e101805f0fd6006c2558ecb0eb2088c150824b0c622bb46d98feb080621e48a88b028407006c5a3405f800e006c59c8b6b16521e5450f8b650156080c58b8207088a110c5148b7b0f9a087c5a38a2300be41c457685c705e1081e00d8203162e001c0558b6516722dac5948795143e28a43979217168e0d7462f8a1d09c6081c18e87cd0f2a287c37a889f05220bc44228aed00be288a1aecb470f9a1cbc50f882b183641d42718aed05e20c762e3889b20e22b8451142f18d1e02d429e95f4858f0e946d44203800e006c0558b3916d6080c5b28b6b16521e5450f8a290e5e317c50e87cd0fa61f4490b84e30486051411182070c423d9406882e722462bb2101c00701562d9459c8b29143e28b41018b4714521f343e987d10486054c1e28f3c8487017c8388aed0b8e2ada101cb29000e02acac5800716722d941ed8a1f113e2c0c1d28a290e5e354c3e8882b1836121c88a8769230a220a00dc20305e2006c064c8791a01006e17882430fd6080c064821d100e21e444b844d089e114437a800715e62bc44f988cf0d8607a411f821f12b20b1c00d8c6c858f1e54644865309e6017c0a289270afe105c16342f18486080c0649527000e1fac2278451087e1bd410e8897100e233c58d8a0316561b0c3ca8c89263e07a411f8db312b23fac636840315be0ec402f89270afe0b1eaf8848e8487080c0648243089a0bc418e847510f2113422784510dea227c57d82c715e10c7600395ca85e311d42278451100e0a241788b1a861710ac529898b25c50bc659f86f5113e0b1e25d82c70522233c5bd890c85bf358400a42c7912e171c5fa8257119e41c436182af843e249c5118832840703241018807022343ec4688897043a0442156c9b50cb5080e121820321f6234446a8b0f112e1adc34782af167d080e0648243040611d415690fb11a2235444b81110d6e1a3c157c0b50cb627f429e8545082205e40c092f9173a369c93942ad8dea227c468889705222c6a14ccc7b10690a46189886310c212ec5ea8cab242e41c434387d300520bc2101c289000e568c46888d5112e1adc1014289800e2caa136c8990221088637a890d0442296212aca2304a9095e2e38f1684ab16ac49388368487201c06442219fbe0442109c6cd02cb1a3c57b853d0a8a4be403d82e902f23f3a064c00701922c440b287eb272643ec40287c3280a3b2c1118caf15ce059e12582a082cb227c00386f501922c440f6915911322c8c5998c4721f611d44698b5f10b62bf476b816703960592064c0c922b2) (ReplayFast.packedGroup 6 0x4b540a9892d132e082684092d2840f1cbc3b5814311a2571438c862b080e4d94754871083830034010880702c600340108f85000e3dac39581bd024a30b42318b5f10fe07047ef8b1103db147c34d869925f238420e0c81310221b0446388cd0286324c6a98516837b04946168b2f16ae421c7668b5515c640140a1872f26fa304c71688cf03121144226890d019e007c07089d482c700342318021000e04440de81631ed633c20b1d1a90cc61ec44b88162837b003423181110f6200847668bb911a2113443c8af8835b1fac3e287c314865014765419191aa184c7968451089e16841574165811a12e4465892727d500a601580270052478c4f74163a3521ec408886631bfa005c35d86d520b2361449d415790f627ba08dc3ef0bb21c1a088d1a90d361a6485d8e10817727fc22683a52546234463286c10f622b747908c930732249c3c6408d8f1224048028dfd2222050c11f85170c564d9201fd2f511761a6c61a400d807e2e5c006958b007d01fe3bb8ab280d3334c4d9400d801a00fc8d7826d017601fc5fc806911ba5714533823f12da023422386db01ff0d042029009195d02362e38bf911fa2c3c56c8c0f20fa095c04640f7844a08fc44b907d0eee1d5c2038de701fe075a05dc07f17f2001c56e83b1166237b48d7826d160e111c1a08405195e314c7ef81331e7202ea03fc7e511fa01fa05dc3e706c608ac05d8643181903c63bb8b3e816b171c3389356811b198c6d987290bba0b2425a82e680ff22e403f868e807f0034003803f17f2023403f80f116722c0c5768b650b8e0cfc39791af22f22c5a03fcbf90fca23f48d78bfd117202d46d8807f1b6503d63e4854705da366a078c00d007e023444b8bf90ca6001c8d78d011b3a03c457d85e715e503c644b8603188e2374ae294d90706089413187690eca1d8c5f9837e816b23f4607825b1929023647e868f0d9a0a92044c77715c900fe00688fd0fca2fe401f91af17fa22e46d88db30d1e0b8c03fc2ed1bc61f246cd8546807f00fc5a3800d17f2001c136806915be2cac57a85c705dd01a647e868f181d00fe8d7800c803b569c32d401b82fe1b4c32d400d803a21e400683f313c2201c2f881110035003600688790039003603f8d01011a3674006928701122c0ca258ad4801b023403f8d9d001a006c00e87eb0c22001c3d38da500d23db46408759080636c445a90db0446131c84581ad016a1754078803f22a23c3c57640f196662b9c88e8ab4816b014453d408d801a006c03f8d01051a1e9c7b787b5011309b4609407f803a006c00687eb02360224912807f10f21eaa03fc07f043a02342308fea811b4be421784d1011a1ba469e409191162bf46ad8ace80d3230489b875a803b024400e89e107e616441368df8803b003400d80690122007405a87fb07623e14ad040b58fd60e5c1d9836b0b3601dc35185b709a232742b7812d0a76535c1ca846d1091024600e801b001a1fac03f811b1d3e3a841d68f86803b08ec00e8b4680ff1fac3d38dc31aa9007600e8091168253d403f4091803a09b400d87eb001a001c34780f70122100c85d952716662c440f68ae70143081c7fd401d80361fac00684fb0dea087408d8897011220145a088d1087e007498f87a70de201dc6aa401d912e210c56388cf1a3a0cb400e40918b6e13440b240698036003403480911606025c3d38f6e812f2c5c1468f6d05f22bb2048c06904da340400d86031cca201435b80f10fd61f143e1868f01ee14f417180a100f501a60348b4681131fac73487c51b66192c1d38fea80d3006c10e889705a1006e03488790035007e44b88dd14ce40145c5401b80360fcc4f0843d02ae006c2f883f313c201a4104889711a2201c4f0401b80d221e400d83a500d20e5c044800d1606194c1d080f5173a0bc440388970c0610ac636821306e5006e0348879003e024458b8b65000e2ce40068069024a1844581834719b6040c00d872f18be138430392210d99006e0068069024a001c00f8091162e2c0c6d48cdb068e34045b28b39143e022427d86f51c023dbc39782631012025c44d868f0d9a196c0b1920b057e4b4c5f4801b04e208e408484090701006e11f801b12ba3ca490e4097962e0d1c50f886d0b92171c44789150d1e1b3405a865b0372041c576853d27c62aec62c8b8500f5024600f8069011221e41368d011825007e0348879003e2d9439780690412001c59c85c7143e003409280890c2213ec37a8b030202024430e8c5f17a2374416984e115aa0644432809715da36ec0de81c100360c7c0dc844b070a0fac0818109142222bc28980150e961f34161822305e636cc46041bd98be37446b284e70f9a1f441738c2906c61d142018ddb0bc5025e0038b390856025c891837301a20f248878c431aee1ca423c88f925c5064656a82d30e5e171c50f886d04fe0cfc1aa833315da2aec21580970dc1024600f8b65001a01a4092800701122c0c0808b39143e082427d86f51012024443281910036112c138823900860e1424682d504c6042441588af25a506464328007167206346dd8b9d02362bb2048c1010e5e171c50f86f510da09fc19f834915da0244225819115aa0cb403981bd09190646215809722460dcc06883c907462aea048c8090b8e295c048801b051e19c425a86490322178a00fc0690412)) (q (ReplayFast.packedGroup 6 0x8363bb8143188e37f4ae285168223070412d803f00860a641dd83bd04e222641cb8111007e1f9446986b721f620145a7820d0d361a6445a807b06e6091c18a836a84e305b43f28ac1154e155429e82710d6e2f3c46a429986a605b43f2959711323f7c88f81270392311c35b820d0cc61a6c34c807b05923e44145c21f127a1eec3bb872f09ee05141458d93241102862028899014109c634c87e50419096e021800d2bb508360b195f48383010c00395b882db1f9404c816d037b1a6404e416d9ac24be41fd83ff08ca0af400a807b0a861a6c59240bb82c6196c04ac69b00f5010e01f8827001a001c44f8043143e2ce45ae8b65160620541d2872f012a340458b8d53068e1dd451f8263024e02ec0b68405195e218c189839b14e224b496940bb81763aa4084412783e210242444109912624b447040bb8e5e188448789bb11c21d2c25e87de812b1cbc1d28815143e209c44f83db04aa2bb419f816525aa042413f814310da02ec289862b0c4224b42a983c5012a16045fd410992720c4c0ca40bb874a0cfc1c1826317620e1496a81650e5e09fc43685130c562994496924d128e246c14e4043807e209c0068007113e010c05d8d0103823674395815704b6049c431889915de2c3c56c8383070a2ec43bb8d531d5205947f28263023624b424188d525a6144c2ed8811021213da093cd9d02ae180c6fe8c47102608fc138896d037a03fc4368ad7111e0e0a060c72f0eee30bc0a1886d0c5608fa05dc007001a010c3958157007e209c44f80c110c2218c4328b9101762324465844f089a13cc5798afb02ca4b54022877726fa054c496925b12ca083205dc00d01822e444328863007e1f94021872b02ae209c44f80bb024e2bec56b87771d52354c0b28191925a4b4c4708a15204229c2093c03f0fca02644138bb1070a3f94081811b11aa20145a792730d5603442ef866305d2027497c83fb1aee528a08dc6bf0d8207a4045894b12fa0a440f986f9201a177a05dc00d01822e444328861007e1f9404c800700861cac0ab8827113e2cc45798add06de2ec46a98fe5192602ec09388d503d607cc402881105c22d3c93980b281771ddc35b86bf0d8202ec0f485490ea6364c4a592f9021619847e785450165030601f87e50132001c00680430e56055c08d8dfd01820644227844d09e630bc112823f15f605943bb872f028618ac28b886d03af08cc66981d683231f9446888d3100a1adc5a7927305d21a6c5a540c19bfa055c5988af31bda2b742268c332b8a354c617833f24c6324c43688d10d6e29a4060865b02a60b843318d9282372be4571844d2b8a34cc52c4043807e09546808007001a209c0e08353113e096c0c8886110c6219444c8aef161e27dc1d2944b0eee010c132828b1aa602ec46a8f2d10220fbc08d40bb8d7e1b0405d4191807e0954732800d000e00fc41382550382340412d82710c0606f43f286b72b8a29a40c886bf0d8207dc4cd821f12ea21b40b190bb2bea198c34d807b05920a6457d89f30c56085c55f824716f20a9210bc217044e485a152c2c904f2091c1488539097a0fba14cc6c10d7e571410f8975074a512c197848d03e60ac20dec72f0eca0b1c57d4191927e0d4c434886b068e0d3c1a68afb13e60a3c25a816320e257d40de819084e32bbc58789f7074a1cbc22e88d30d7e1b045348d53044a1764136886d111e33e2136c86b1b4200e212dd08715f22c341d2834708ba44d452c41c1965e2bcc22683a5160e568c44c89b7147e072488f85850562087c0e042558fca02642158c6d07fe1a6c34c931c808b19dc022421d965e005c58342138cca1aec44b820511ba253c063c5c7018d081e5978af31ee62c1a0f6cb2f24862bca0e0c1f312ea0a420dec6630d361a642ee85df00f60b2449141b583e206740e2848f0912268c17d821e832321b41a78e0a831f172c2e48145107a26543108beb042d046e441819526b1031e2ef8cf320b102ee04583ef12fa0a4201fc0bb001a00840c78cdf031e046c01f800d0042031c006846303d9063e01f80bb001a159c01086b70d7643ec2c88163031e1a6c5a4418fa5f200342318e1082c71a64596411b807e08ea063c8790ca902ee01f83f3001a201c010403f801a118c05d80cf100a32043b98007001e1cac3f588b90cc62ff40da84030042031c2e68cf121f600fcad18b1113ee2b6421a816505920b8c1768de30ffa209449a82f505d6444a067c7eb11722ff40da87c50f860b8c5de807a818f421c76688d1089a577205dc125001a118c0108007113e058c3958c2d037a070410380bb018e2b940b280cf119e235430993b310ca114408d85a1047e022c1758a8f124e15fc4b484171141033e0b286bf0d82063c431886511963e040678325094a281449540cf847e033c2ec90170bb9063e36086bf02ca2344ae2811b019d05960c79364823719dc2d39112819f53cc4939417082e315a063c89f000e003401081630e5606f423181250382081c05d8c2d1e4206447908c2d0d7e1b040b286c10d7e3c8487d8c2d07be4df463082d3018e033c11f81f70236266c2d49081093a41c205dcb31165602ecae54207837a04946168b3316be2b9c397937d040e233c79693b311aa15944328313089a4b540ca892d12d208368788266840f1cbc3b586bf040e219418983310972) (ReplayFast.packedGroup 6 0x21744ff8b2f16662bcc58383a5068e011a021c001008621d459f405990d212643264043800221d401f8001013e21742e3804300b2177c0689123044602ee09285c70bba2fd412b8bc111c21cec5a082a70fa6035c056876a80b3003459e4043807e0004006885d0cca2f3201fc28910ea0002007c8770001003600088f30d950006003800d007e003c05d80010ace0c5c4f0804303be225c35d80170b221f9446788d3100a10fc07b8110808727847c3856708d603b41ed8665112e1aec46e8bc9018d000605d800d0086003c01f87e5000e227c0008b3916ba171c33285dd095601643ac8ecb0f3e1e845219445067606b46f1884107da0f1a02ccb3916ba2bb42e386650bba1b5406c80b51112287c4138b65102a095c48e8caf00b2031c43088650e921d5c49640c78b8e177425a907d079a031a02ccb5d10f2215a000c00701760034021800f007e1f9444f88970002016435d8c27119e10fc40280f70222038410e4111826a2bfa07bd0c91c2e1e840d64059801a576c02140018e56044444b86bb184e237400b821315ba2cc4000897119ea1c0449d81f108fe253c49f872f00b221ac93840598c92351c4364001802e084c5988add13fe1aec44b866b0cce03dc43586410c7e1d5c02c815300023fe449d40f78cce19ac00b821316622b744ff88dd112e1aec6d18c2706fa37b4533820510da24fc0a983451e86105c07b83272bad044644b8a0b165e2b8c5aa88dd0b8e41f408d8bc90bbe177448e84b5195e093c4a88111018d046e57188970236111c099863d1fbd046e597872b04ae2b8c05a85c711ba282c44b837d104e04446d188d314ce08140a980f704663d0c2ed8a5482232cbc12b8ae3016a171c44b907d11ba282c36195c5046a08fc203814481db005c2c840bb8176562c02140bb8086003c00395b901c2001c006800f008656e405d81db10f22aa205dc00f0b8e0034021803f0fca10ac63686630bbe03441ba83c30245025eada854e8107252c08540438106010c007803f001a001c05d8b3916ba2c0c57685c70cca17742558ecb1fae088c3cf87a100e206b420180968177020c007800d000e07b42e380bb01c3005c10940bb912e2be4571844d067e4a04468876510d9020e007800d017600fc0218c230742003c413800d000e020c59c8b5d16062b542e386650bba22242558ecb1fae088c3b9879f04be2ca4141828109fe140c1918771014a1bfa041c083001e225c01f8043184600341ed93f911a61aec6fd4083801e003400381ed0106084c57c4083800e003c01f804318460e8400681ed17ea171c46e88970fca11349218c47161a2b2c63692c323de198c1c191bd0f0a57142ee886906960dfc11f8493051d010e007803f001a001c44f80e10086226c0418b3916ca2c0c2e3851881070f6c04182070d76171c5aa8af9068e03b2070c653104e044450f8b3916ba2d945818aed0b8e1b543328815067e038406c839b0bba200c20b84bd125a051447287488223020c35d8b2f16aa2be457185c7229503b644b8ea48087003c00680430177159c0a889e08087003c00680431a022c5c6138b0c8087003c01f87e5001a001c2158c6d0cc6010c05d8b3916ba171c67a85df1576034489193ef2b6a0ffc68581a910de1ab205dc043001e00340038083912e07b472e887f01d9010e01f87e518da198c215800f104e0034003889f0086287c59c8b5d16ca2c0c2e386b90d7a0e942ee85df178212f4068912306ea06d411188e1125a354c9278bbb03e656d41e48aba808700fc3f28c6d0cc6003c0068007112e1aec36186c514162cbc5aa8af90b8e1cbc22e822504da21b2007c03f001a001c021808302da003c05d810d022102ee43c816d0fca1e846d293931eda1d6486493230492131c18885430d3626d446080bb23ee05bc3754111807e0644041409790822ff2041c043007e00340038127001e025c7c3865313c2164420280830f423db41118d90812f001c01f87e50086049c007800d022204343d08f6d1b4a09249c98759098e432418889b501761adc549809716050446006872b1b3a340401f8827000e2c5c57789f7160e2c3456c8f811b7633e41c2944b1fca098c56080950f4230cc46a939310c6204427d80450a2e16ec4e540958d7e1b04447811a801f1f94007828d0f3e396c29e94052bea221c04a404380862e5c02189e10be204440938ffb0b21049e01f87e5037a00fc3f28099024e058c93e8c4882c74be41fe82bd012a2302088c043087a04447c3833f0ca617c44f0800d0ace00fc41386b70d82058c0938591113218bc20283e7090e43ec18082cb14a214ca093c7e501324be48f580ba8223010c2f889e1007e09542c8889902220e5c1d0812711a6058e35b8162824f1f9485d95f50d363092088c04313c200fc12a8591113217c4469804313c200fc12a859103be10f42f88007062e00342b3846b0fca1adc35f86c102c657d4331869b00f60b2409381c9043e051425e85dd111e29da021c1112b16010a052c5850149044601f804303820442060c72f0eee38b40a180c1044a075c28b41c1888e06460b69596822300fc021816d0fca209c00681c104b604443958191113204347ef911f0392049c623827914d2087c4b6897501fe0a4457286f91aa60a2a0c8c89f161e2b644fb87771aa6324c10683130321))) (q (q (ReplayFast.packedGroup 6 0x1cbc90b8231045608cc02f886b14ca1884033891f134624244fc81a1223a012a076c1010e5e00645909239185a035c83e8a651635017e00c805e809f1ddc044804f024603b41d881370e5e006450f814325ae420c91c81450c42053e436833f1e7904de00c83b1185a420c099c72f226638b448940ed80022dc400080190e5e1ddc50d83b10252050c716813310da172c3158879160234cc07641338002049e19f91a48247022402783b10c5216f408081230ee62f0c0288e9b030614b45648e8b09d6137464b856b0e4a216420d81e50555037e0a180d680d300043978a1b15a6374c034404f8112049c43c86530eee13ec09180010032286c55c8b0101be1ddc397833f10da17440a1827f0b92376431082310466093c48f804f0332057c40187530bc9048e6168122824f04043bb8c2d1626048e00c81430e5e035e00c908324724b5c0a2862101ad04060008b448113000400c86f5104e2bac4f78ae515da0f7c0448adf02022b6c25d92d30f9a1f6492c81230252185452d86cd10f2194c56b812704f213cc91e8a5901ee44d2093c01915ae194c0948abd11ee551412c84e1100a2b643039273169e3e9a091c00115b602241ef8aeb19ce2b9425d92d3242e0b6c4f78aa310f2194c56b879304f2048c435912d149a1a0c06e8d6c824700645e0886d21d20532080c00100322b945768adf15d627bc43c8ad708ba44cc08081111ade48d416e923d023708d40a2411180322b5c32986110b7a2bb437a86cd140213cc70988d114b2201489a8b4b1b390406000801901120f7c57586531c5a2b948998ad709f627bc551879304f230cc895923d098638e452640f78e964b4c16d81ce81eb298457940d982ae296a067c78f1631029632c854505d100660008018810b225c5dc4071844a211c48640478dbe00fa022c6630cb500fe4fe865b02fe005201bc6590cb602c4a2e400f844a08fc12781530cda2f22006cafd230e2b9a003c5c716550006000809f000221dc007800110ba001c18b800d235a10f40678665007e16442028036807f000442e8007001e0c5c21e80cf0cca00fc01bc00110ba001c00783170b8e00dc00691ad0bba3bfc038403f806e000400691ad001e1fac53e841707b6217400383170b8e10f419f8653019e19946dd83f30dea11ac39c889f0bba177c255835f0c6a00fc1cf84b7095a054c0ca892b05ce25cc39b826304320acc0428a57197d00fe01b87eb0eb20034000885d000e1e9c325833b1bc6157c23491730d59003e000809f001e003400091ad0762033c42e803f0b8e19942ee84ab1dc6059402394e3006e1fac765863504460d840228dd70cca0a9c20b86d501b222247f282eb0a2e1c1c6e8847f05c10116000800d235a011c1d880cf006e217401f85c70cca177425594e31d96088c1b08417080632bc3f586350daa03644448165118a2bf45888fe5176a01146e889330ae2225400a4045814a011438086ff0af20fba023c00d000246b41d880cf10ba2314434833f06820d0c07a81650daa2fd41ac88771112199457e82a7008e1df49dc40f5800200348d6833f000e45d2067c001179a0034000803710ba23cc4eb903d1b621fac0679149209a208417180f481db251c11f810b1af9011e28b8de1221900de000809f0002001c42e800d235a00dc0ef80470ace0fcc0928877062e199421e8653062e171c19f8dbb02021cbc235839b142a06245e485dd080a288c457880312d6098c7f94037800221dc01b40c7816a031c83e80d790da01661a288af038500de00680470002001c44f809f0e5646b442e8157024a00dc2e380b500b22d5426d8afb16be199436a8889054e3f945e485dd044a07a411f8953010e218444d8cf301ae53cc28b84b11912098c130876e81af105c6db822927c20a3c24a8646810f3c14717886c80b300dc12b80b50b8e049406b886110ca42343ab86650daa22240358bc90bba24744e184b50e921f7c1538930806f04945978af3166237b45998059006e03b404381e30d721af409b40ed867e3f940f8866b19261064383848f054e112c416882f044a1dac96989992101021e19f8fe500b2021c15381b70d7a010c10f82eb03161c1c41b81d30902121418c8362810f016401b833f1fca1d4c31d8145132a03b40438cbb029e20b441782090ed503b60a982eb14ae20d43828481090a2d9a06bd07d018e21b419f8af915fa19944808482818f21a412b875720fa1cc405dc2e709420d9202cc233082e01c2023c00110ee0034000885d118a001c1678d9d032e21d468b910a801b000443a800c80871ae4224400d8476000443b800110ea000442e803f0b8e00348278043167a19942ee84ab1d96092c76340438002217401f85c7001a1fac827835307b610ac6368bb5175e22545bf90b10cc6365400a82450496177c3e181350a8214dc05980d10a5e310c03d8a99087e063409480e3127a25340a08af517622b1a006c00f001a000404f885d000e010c0238a0f16aa2d7c5988afb0ca22c3c2e38665074a226c1a386d510da0c642ee8889054e0162023c043001a00041a9800701da031c0008dd70002217404f80d710ea0e944448bf50e5e02ec07b82a7020208941368047161103de588889b02b5035e2e380d681db010c006800110ba001c06385c70cca035e8468af90a322c32063c09f06a6) (ReplayFast.packedGroup 6 0x30b40328b7115da2d740028983035a25e458b86630cd2013c001865b0a8a150c03386df002a263c0f08d3d027d019e0008b71000a2c5c20d8d6105862c0c200843f1b11019600080190eee1cbc0328aeb15c6049c6fe95d300b101960008827036e2d6c03280e51689019600c877702461cbc7168dfd043e25d411f89a900ca019c20c81f124ce1f7c68240e580321ddc091872f1c5a37f411f893f0ba6039420b823325aa3d0c84c83451ed2493a072c0190eee048c3978e2d1bfa08fc0a987531b2600643bb872f1c5a039443581bd089a234430b8d5c837b00048d240e58032000407241b7904e06dc00c8423115a064411880ba836f1ddc397812700b211444d541b59c02099430e41ad80321f6433e88a883331a4c3f3809c8097006402541978dbe01162a18660805f007c2e986f5005e46b43bb8045185a065c0a78120832f00bc07ec8750201003600c800d0f9e0d5a022c09f005f000437a801f0ba6011413c802f01fa04948378c2d029e06445b5414f80321cbc84187cf12fe0d5c62288ab0ea608ac0d08a090f3903f600c802f008a1bd400f85d30eee1cbc6168127032e2bb40028b9312f22c5c3ec8663029e013c1c8801b0cb6339481786cf160603f400a414f80321ddc5c987d90e5e049c701815f168e18245f7822b108e053a0cbc82704f2064600c8777024644cc3978127031209f422891f517ee0a420c4c0190eee1cbc716812300b2022c20f897d0d0a22b2093c0190fb6145445540998032017c20a84c080bf006491887770e5e38b48998a4d07ee2882017c00100321cbc3bb8b7115d6286c0228279003e048c716805f16d228cc6098c5b119e07342268203005d017e0008aeb104e02645a281270d161b3402f8162824f0064000872f0eee38b40918aeb14362374112884701cb049c436409980021cbc3bb8a1b068608ac85f875706c22fa43a5819d066901160c480991786007c0228ad504622fbc3048b46808b006404c818921062f0c61686f5003e174c0229077024644cc567823121e6062c07240458032420c5e18c2d000a007c0c881971582011420d808d00b1065e3048e48832300648418ac70462392430f8e0d00b20ebc5564189800202645e1801f20de27bc57683df157a44cc537925915be18240c4818b0d160f520c5c019046a051420f84c0831300645768e2d24b22af453789ef10f22b5c2798793186647d408886c51379026600080190e5e2dc46e98ad315d6286c5e1801f11ce3ef40918e2d01322da45198d731826316c5f688cf092607344d9802e813300640008ad31ba63ef42ab872f1c5a048c3e68aeb0dea174c4138189162a062c46e8b450d161b3404c865a831707dc4e187df082e0c9c9278f43018204bc14341898002286c0c48f13125906262078f1a830f006437740ff8002006458a946501fd060e00c87d50ce622a206fc0df10a905fe680816d82ae26aa0b2caf9089a23aa0b1c001162a51941a0840521f63f7c83a808d05fa29444ba818682871a5c023413982724bfa099c0191725039605d839081bf463c3e140c794c22bc2060c065045a0c9c5478369091e0d140fa92bb01c902ee0cf81a106d1012e35d8d06803f012c00f83f31f0e077c00089a71eed023600c8eda805300642e3808680473f54452401f8032000402580bb0002006400f80290e560004046804b003e030401187890c1a25e2046c72b00320004025801f10022d6c5b48a1b0182031c42e808d0041031e00c81430b8e199436a80b504ae0a9c5e485dd0906247425a8a31212e093c2068951133e348a060c00100322bac571862515cd007e00080190096007c05dcadd16622cdc5ca8b32803f000400c804b003e283c5b18ae516be4f6c1d88125115a1a04337868310ba38644758a610c02571469a870302a638b448b89c512ca01a639b90a104cd007e02586f5024a007c42e91ad076228bc00c800110ba171c5b48189018d007e00c8001024a41bc1d88c2d003e2e5400c908302662daa00fc0010032049483783b1185a050c5198b6916e22c2c9be88d10e5e5714716844d08a22434017801f04f201a202cc0190e85012e0008059009602ba014cb632746329c5724023804602ec01480de817721a405d40598e56000400c8059166e012c5978b3115ba27fc04f8b39004631cc4c181531bfa26ac227890b18ce08fa02cc0010032012c0b180592b7a2d8a02cc09f0096058c060802300b2538c05d877701bd0306000801914362dc45ad95c51bfa059406040df8032037a02cc86910d61ddc02c40bb90ce1ccc39885730175058e0008019013e2bac4f78ae315ca2bb492986791fba1f6c4568971083e2932025c09f009604ae00089e11f0e3ddc235823b125204aa0adc01910d905465cb843c826f006491c41238032204caae40598032050c436908324720162022c019031a380c2118e130d9a22b404c80448097012c5988ded15ba048c09b809f167104de0008019166e1ddc4ff90831c5a04dc43580ed149a34ccaef4137803221b419f95de82470ec456e40ed80322dda025c09f0095035e5018a5a8113198c02fc65b009f05e47098098809702240258b65167e00045b18a0f10f2298457d401d8d9a18442de801d0e49012e044804f00961cbc0768b21185a035c00c86ed0285012e0008b210dea209c50d8b2719a2)) (q (ReplayFast.packedGroup 6 0x546043868b07d21fe430490c50d9a21e46ce8d01019a037c0868151157a512c56b415182da0aba086c7a11b49037e63481ab109d033634586090d9a3d3401b4095800a2c5a043c087019a0254086808707d21ce441380df02a22b8c0e68b0d1596106c69c898115f219bc0cb8b3c82a3209c1f48739010e025406f810d02a20afc109810104b2065e027819684b30cd416941979ac2065c12c40df81be2cba14cc66f0b8e32a452d4095810e02bc0438095019b070c5ae830b12f22bb204ac087104e07c4066809515c607345058165039a2cbc57189790cde0fa402789cf04b22cf204ac82707d2021c066873901be0544413810107b6084c0f8827907d2013c4e7835707b6084c0ed821d04b20cd40f18203067e0e0c04a926284b33584023801504b211941fd415187d21ce4413867924a62e0c1db898104c20b7430c828306ae087c53a893d0aae49342ee85e503e6482206fcadd03a627fc1ce813313060d7c20d835706b219f410f8a75127a0e6416d81f324650336066827907de037c0b186790531037e0e98005160d033657181cd000a2c32043c3e9019a3e1c4f080870ada34e40a8408783e2021c2c8829b0fc634c406f82c0853707c414d40cd87d2209c06683ed03862d74576841b130219fc33e8b47038604cc56a8a1f0e7221e458187a914e90fb60f880cd021a0fa41f683f707ea2cf21fbc3f715c60734505887902c90fde066810d03e20fb41f483f583e21c6c402881b0432083435b86bb087e00fc0cc804f23810fb61f480bb2a762c344c083ad15de092643c83f482df1a5c03d40cd87da03341f482c103e2037e3d087e31fae1d6c06f8da5152e1354124902f00f63fb40b743f5a93605fe402871a819b07c41f487a102fe2bb406683ef95c6076c56c953b0e7e0a620bfc3e903e21e840bf81c3039a0d7c1ab8359011625cc07f80cd819a3f5a0bfc3e90e72209c43c817f16ba287c581833f083645440768979023a0b6c33e8a7482ff0fa40f8887902fe0a6e1f780cd8536135426687a10fc6037c1888da5205e05d47f680cc85371e84269860b1a96127c6348d431f4201ec600829505350fbe3d08fd687db0fa43d091be87d3027c00683e904750fae331898082f705ec35542df8d16006c0278b3b05bd0fa60068f8710f227840f0846b07cf24a421e43e58d8a3fea1f1c8050419021e00281e08033006404343df80321172107c019041d000600086b287bb000454d43d58032380a1e9c00112050f4600c91fa879b000435843cb800254a2057c001015d0ed600083b4878f000449b43b9803221c2158c01905610ede00c8fdc875b00646bf43a78032363a1cec001120d0e6e00089608733006488d439380022fc21c7c019092d0e1600c857a870300644ad437f8032274a0c9c01903250dbe00c910286db006440f4367803229621b2c0191c590d7e00c8c2e86bb000495f4359803237f21abc0192b890d56000838e869f0064802434d803227621a2c01914fd058600081608677000421b433580021c3a198c0191e090cbe00086328657006485a4325800223c2191c01913890c7e00089de863b00044ee431b80320dfa18ac00119a10c4e0008d1286170004713422f800208ba183c001144d0c0e0008d208603006430142fd803220ea087c001021d0bee00088ec85f30004a3642f5800251aa178c00115050bbe00c948285d700045cf42e98032355a173c00120550b8e00c8e5c85ab00648fa42d38002189a168c0191c510b3e000845e85970004ac742c78002183215fc00127850ace000941c855f000492f42ab8002298a152c0191f710a7600c93d085330064a99428f80025192146c00127b90a2e00c9130851300648884283803248f2140c019137109fe00c919a84fb006413f4271803244d2134c019225d02a600c80a884cf006487b42658032311a130c01912e1096e00c8e6484b300047184255803237fa119c019186508c600c89168457006462842298032304a10ec0011435086600c88ce841b006446842098002163a103c0190c9d081600c83e88407006446941f180020f4a0f1c001160107860008f7683b7000457541d780022ae20e9c001166d073e0008b68839b00045ad41c380022dc20e0c001164d06f600086b4836f00641f3419f800210ea0a7c00116c504fe00c88a8823b006445540e580022b4a05dc0011629016e0008f871eee00142c8401f8fb62672006c00d003e2cfa011c1bf1b2d007e43a8001003200345b18ae500b62d7c0028b0f225e0494507801f0ba62d9430088cf0d6e008c5aa8713200a38f433187d5031601941c8803f0cb615142a880bb03023e2411182688047000400c8c1316c6233c0e6912f141e30bc4c1862d29e6057c82183031332008a02dc09f00b5019e0008b631baa2d52032c68b0cb1016e0068b3f000200345b2882715ca2d8c50789791c7a156443c8afb023a23d40cf8e32805f016c3b688cd070500360008065005e019c0068b5b10ea2fc2006c777005e019c6168065235a007c2e9800d029e2d5a006c019235a21743bb8e030e5e049c00281ad08ce057c0ca897310ee003457e886b108e08ac1318dd10706086418382b280cf027c032c01900020194092802f185a41bc54180210e5e38b46fe806714660e4a033c0192106260c5264065800200bc00f85d30eee) (q (ReplayFast.packedGroup 6 0x5944c186c1069e025204dc00100421cac0ac8169001a06ec8c881570596059406381630d8216a40c3809a82d30004279822915cd058e000888b11d50566000802110f2040456f815180022d041348b3d1406260c1a78359012904e60008b40826f25ac152412f8d1a1fb429e86f316850456366838a821b116c1f240ff8afa252205acdd5027e19bc597409b84d2260c04ac289047e27a40a9408f9a3a060c0474087857a2b4203ec26905fa04dc0a9405b80362cec00a403f84c637441c3810714ad00f6210915105b60472017c229039d0006017823b000200bc56f40018762000201ac4150cea45ea017c6ed000100b6545911f00b1000604f8000801f19a45974005a73e25e2000c12b007e021c37a83e90e72209c000800502022b7c01689790cde003c59c402d968e174c37a8739104e003e20d8979023a003c33986750a0e299c1ab8235131a268c0a285af05b6493c58d8e5706d1003e20d83d512f204cc2d188dd06ae08d4339895504860512002c001007e021c1f48adf020228bc3fc8b2a800300fc043805b007e0004002800f13de076c56d8add0cde32244c0841d025d003e0028001006a06e401f808707d2003c10e81c103a6171c64480b514ce0d5c11a822512aa25d40a28417005a075c07f8150805b42cc03e9052801f28bc43c802c800b001404383e90c1221e400781db09e638ec40287e324e61c2c0b1400f810e182443c83e9007e1ce4413800f04b20f5420d89790266168c331867314c217cc53a8abf01a208b41b4400f810e00d4304887900021b640dc809b007e0fa401e800f03820cd40eb878304061b0c1ab802f0449003e1f487a1083625e408e86630f9a3e542f9810d17a6536c3034001810e0fa43fc879f0b7a00d401f800103b605440e985c7043a06e408a887903ae078c654833f0ce244740ad8331082e1cdc5338357001d000604383e90ff21e7c2de8035007e209c04a8139000221e43c9413995ba171c33789ef0e72045455190e90bba260469580c18aae107453a4095810e0fa43fc803f0836030443c8d6f1a81000630887f90f3e16f436c81f9022e1c943038001012a14447eb40c18c221fe43cf85bd0836260433780c0822b184436c81f9022e01443928001012903663e6813e812b47649d88158806b00fc043803500b7070c576841b1302198c3378b390c1221e42f980d1063900d6002803f012a00d44f781db15b60d5c02d8add1ade322420e818a80b7021c08a83e8806b036404a8005007e021c37a83e9006a08740e080e506ae237411a8955022a074c64480b5028a105c193822d091e29cc0fa403581be1bd4413813907aa299c08a93fb05322b1402d8b19073a106c1ab88dd006a19cc965823f09c6220208ac6090fc640bc08a927302c728d47db88bf1fd904e637a8129027228bc02d41398c2a045459a412f86ae062a08ad02f0e15036604a803f010e0fa406c81c10f06299c1ab88dd046a08944aa897501fe075c43c802f91ba299c10e833503c6498c101833f020a0cc401740ff84f21bd4413812910f200f419a81e303a60a4419f8dbb03e9036637a83e90e72209c06c80ff14ce4fec14c8aab16320e741d7841b02660d5c3c18673043e062c4c689a307320b6c2d78369025e381a07fc3e90c12106c3d08981023a198c3e68f950be617bc6d28fed09aa0c4206cc3e9104e04a443c803d01b200b201ec03d0d3a1a841884095800a0f6c01f808707d21fe404a89ef03b62b7407ac66f0b8e260409f841d083e0d5c53388dd019b062c11f85570a9a253c14585e2812b021c1f4803f019a21e412c808707d21fe404a8d40819b18443cf85bd0fc6416c817932b0f86216400a858d052a14aa060c9ff07aa25e40998357046a198c33987cd028a493c99581e500761c9204ad2350f9a416c8178cea80b727fc562841b130219cc1ab88dd0182062a016c9ff01e9006601a804904ba408c3b8400580b600fc00281c303b602ec0e48a6701fe237460f4005ac36065c01f83e90e72209c00289ef15da076c56c844718760b543398a85213d001604a803f000a087405d828f06820bec0168a6703923f7c321816900320892002c03f104e045400280cc822b54ec04390c501a221e46ce8362819b27dc14c8b06812b02540e140a18d6e297201fc0a1007e2d1c04386cd03862bb40448978807f00fc56f80a1010e03341f4403f810e0fa405080cd02021f8c88086f3002a1b4c01f41119ac2005436981f9022a07f201fc9790cc600fa066c7e3009e1b3432d868d0d222b445a582bd100a40bc200843f08ca38ec1888258814302840e1809515d9028602d8111019a04e40ed81d301760a3c050413982da2b7a088c0cd07d21ce441381632a7604444f78add15b2111c16a8c3b023a1a045424111904e03340b1811107d204e40028ac11a7257fa0b1c1db02c609e40a8c87904b104460a88ad9010e30ec3318879003a072408841ab888e08e40e4836682a30014601887914c22bba09cc7a10fc64c9c7eb40cd810e0fa409c80cd00b504e604383e90272070c5768005019a2c5a09cc08707d203340a840df8f0a1e0c56140cd819a0b7c16040cd8d161fe443c8609218a1b3401b80cd0cb2037c59a80b1216e04e430340378d1621e430486cd006d05460a8819795be04040b6c005161100f601e810d1e99) (ReplayFast.packedGroup 6 0x3401b8b172b16055e5818d01068e512c6118ad4806f04341608037021a340400687e302671b3437a830104b609944028813169e1f143e1890d0a7a150c0dc801526060adc56882ad00f5043643c800d0e72280c0994037806e043409bcb1706aa30ea086c00d006e07c4086887906fe0c043e68805026e18dc3e241399846000209bc00d006e07c40868879060220141bf87cd0f3e09bc0008c2300190436000837f29361f344028c230f8a1f0c13793710f3e463a01bc001001a043458e868b2a4600dc5a38001021a1a2ca91800d163a00dc006873927f604ce584812b888e026a086c001001a043458b8b5d2b162c0c68083471cc6512c55d85bf15a904360868d0103e200340bf820c821b00340f8824881c3074c0e180e10399012e00086091f463ed406c804b0541036626a80790fda029c0008fa902ce1d7a062c0eb02b902ee3c28ace814738ec6138ecc8133000403d81bd0fde221c32d850f0a365172025c00109a6352c4c988fb0cc60362006c00d00960402032c0010d1601942a2853d147a4abc3f48f330125012e0068b47009651a41149469141e2c3c04580992851026e1148c3b0116026684f808da41e01c62ac8a7480971ddc397836524b2049c616800d0096026401680708117111c16a4071967a102c223808d0441012e0068b08803b000430d8a9c801b21e400e80711a0200345b28b0f15f62cc42058347009635bc0d5404b84fe0b8a006c87900e2340400e800d16722c5c581872f0eee102c1a38d6f05aa09f409381b7040a0bdc748400d90f201c40068d01003a1ddc616923124b2028c016804b0135003668089f715de1ddc0068a6f04be01cc16a80c500b2072c245407190f2007405d81c3029e022c0e981e30e5e1bd41a3815b0b8e115c1a389b706de0994038409b95e63acc1a3827106cd01c6138890c8097102c61d82d50d0248c47ef90fb011a1974243403d86fe2c34159890b0ded007600e803d0176070c072887903c60aaca17403d803a21e47b78879003a2f0c616803d00e2028c025407180020c04402825b0d6e18247d1868b0bde01945968fbb0a8a28f454e839b048216d2025cbc3185a2b04587913324b229bc0c5401d807a00740e1814f0e5e1ddc05d821d0dea07241b2804b03c60d1c4db8a7704e2056c1318070809700040a787770e5e0d9405d81c90c123e8c02582792a1e100c147819f011a08a424382c91501012e0008247047a4ab42cf401d800200f4304804b003a3e8c04d8b21014e0b244bb8777141e30ec84f86750ce629d204dc87900960074616810d16062d941a3872f0662049c3ba82630816026c61d410d985a21e4025801d0147043404c8a6715f64a7c1a3845714ee0ac41988852809709e4006401d84f200f400680010c121a2c2f784ab2a461b340258e1925a61f3c0328b6b003a3eea025c6f508162e9201ec879011600f45e18c2d0256028c5778b1715822c345878a6714de09540258a4c82572f0c616812b02662c0c5ae8e1915aa1e6c3978347035a2a2c5378bd11762054c2c1845482672f0c6168133159a0ea457d4133a46200b456583a915f104ae5e18c2d15de2c5c5608b0d161e29bc12a835f149a19fc076c41f1301022e10e80bb0386053c0e681e305561ddc397834707be309c1068265223e29dc76b808b03d20ac4429897312a60e3c0c98fab0e9500f613c800d081600f4000840b10f2340461d866326ce427c2ac820e8147028c5b28b551ee62bea051cc2d007a104c20a8099160600845ae872f068e209c0d681b502b6057c0ca8847138e06ca048cc2d162e2c345878aa7024644cc895835f06b207cc03ec90b043e0ee201ec9810cd219d45058b5d00be2d52006c3cb13ee2c5c5878827032100161a98001800201f411d4001800201f40804001800200148d6841b0122194c006873910ba1df40c189810cd219d41348133189e054c063895700fa00f4198836101460cb445b848f037e4b2c0fa40a381461b5a01ec33f15e9000600291ad0002024457e833f1426106c329800d0e7221744c080ed0ce604cc01e8a74813719cc33a8145120a04da048c877000901f643a80058256000403e8653001a1ce400281c315da2dac50f8b030efa106c19f823913024544076826902663f943ea80c702be054c6e8895f047e08dc12f916f2141001609c807d013605a400286f50836194c403877d1a6a08a404882191302113422786810d0627cc0af81530e2204cc4af87af0ed6428440e9096827301f4329809b02d2000450981628123106c329877d1a6a08a44c0844d13e602443ea813280fb01f4ac540c7998a26240cd815280fb054439580c706fa21e40ac8139000a1bd413488070efa08a410c841b12f204cc1ab85a30ab20244141807d12261ebc0ab4159800227bc3db8ae71f0a2b7469a8229089e0bf414180698e06057c11883650646259c034415786ca42840519096818f031c0a8c8790201031e36d85d306fa001437a83b110f2106c09c826912f204cc2d185590123106c046834f100e1df40c5809107220cb42a8409183160e44076886906861a941b28b8a800b0004010800503c211ac7c3815907cd0016000802102b205a404d8091000a055c530409b80020cd40174091800200840ac81690122026c0a8409180020084395815902d202441348c4f0596))))) (q (q (q (ReplayFast.packedGroup 6 0x6ae09987ad03e2066e000800d009e067c006804f03360ffc6bb83fb189211e433081dd0f82068e2a287bf01de2d2a0cfc2c51f9e47343f38b528277000439e827913fe2cc457983a5032104ce43c813b0265066e000800d239a16e4006804f0fce14f442a8661100a390a099cb470243018404ec00d009e0fec21f84650406005435b804480c300040068403239a26043f38663013900b625d825f0e5e3ef46d7827d09c620f2006c00d005a018443b814a821b38940004061801a04340008061005a2174006824b0b7e04840c981d321a60b3c2e380d1171d048600080610b7e092c0cd8121000200b442e866f001a0e5c4c084030e2e0dea090d3e700190186030800d021b066c5be4061825200340cd819300c204cc0868001033600340c9813310b6238c3e78309001a064c01681af10b90186006819b032600b442e813310b6238c3e78121030e0182090c001001a064c016885d0e7a02d2086c02d10ba026c08690cd0241066e43b802c832f1ddc59841598bba00ac52d4133813e00b201ac403023900b6006802d25d20034016887916f900b6000800d072e00d40a58133005a434c997828d0362474c0ac84d71b990566000800d006a052c1d9802c82670004006803502960e5c016824b21a60ecc99782cf18de03ec02a809313da067a016c00d006a00b408fc3bd02c100d600680351e5e00b442d8807060100d6000802d006a047c12590d31b7a0b3c068875f0956501443c8b4702b20d142f285e10d6e198c2e38658823f00b443c822e806b000401680d70b7e0c244e48475020200d408f40ef81de0002048c1e30756075a016c00d005a34047978091171a0032048c00d01222df40a58193030e0ef441383a515de27cc5798a5b213e1f34099418786120002048c00d032602440c34193874a078a0c3c00d074a0c4c1818980812300340a580d716f900b6006802d012103de00080f91cde45141769330805b054443c8187000221e40c98279005a209c00683970252236c01b8b2100be2d1c59f800506ae1cbc89983651612111c2058fdf16362cac11082830976071c07b8204832700b400088790612061e0ff800c82fb0004184861b153a3e8c135823d014e0cdc151413787760392016c00d005a024643c92e8807b1f0c3e2826f0a7a150c29f9370805b05440008879012200b40be803c8123000409b800d14f200d4590873d00ff0ef403f4035800230b40488035268239ba0bed32f21a60a340d88310826f061c43c802d027200f63bb928c805b000409b802d18464a32016c37f14061cbc3ed87d902460d9401e802d1679024600683bd01222aec0be8ab0830f00040068a7910f207fc08fc0010e7a39bc8a2828d06ba091c0d1807a81af047c000405f81ae2caa01acb55161a00d402f417da23e2a2c4f38ab306be13f20b9c005185a2d941aa8b0301562ce4397812704fa179496b852482db1e7c6e4405f80be2d720b3c5b3103221620b2c16500010186030813e82cb03e42a58f4c825723740474121a9be2cc2087c0010c124d9c86283c70bdd04365828b07141a2c3a007c66f001d032e0008b4f0f8614f43e2810d00f60b9c15d80cb06f104365a781731f8226d206ec7cf058d018e960800080c319bc13b402980024ab414b807a801b04ac0008063001a2174462810d021e00a40908d1702da19bc2ee813f09561f343af81670eb100a6031810f021a003442e88c500c205940908d17140605b433785df0bba35bc17e82eb027e037406a84ab0f9a0b740e8815f2026254c014852f20660f840a0416d821a0484595416596224334599412190ea0032030c00109f6043c086800d10ba04a46de887700c10236501808c80c3048486680608243018c090810d13ee2c1c5778ac10efa0a0c17e8cf704be0e9c0a9924882432c440be8acf285e2bf2087c10d00c6003442e82e90cde2c1c59894df16650436031800d02ca0434090887527f62c2446b8af4821b00040b2810f0b7e3b1c000810f0b7e018c025810c821f018c00682e90cc6059447181210f9e537c031810d021e2c240b4c4ab20f5059643b800c821b0434095c0fd00190436006885d025621d40864157987e0002095cbcd00190436334944e81eb000407c84ee8137284c046ca5b1665022e2ff8b5681030e4c59e4063813e0032030cac515e64294a174037a6d60002017ca5b1555003601b81c3051e00bc0008037001a054461182ae806f003401b806100c6287c58b802116d6237c61d8b030cc619bc59c909f0f9a02040258b4681030004722824b0766434c3af85eb078d018e0868061800200dc0068061162e055c20580810002287c413873914f22b543c28c3b0cd219cc33a8b5d213e39143fc8abb1652012453a832705b60a1a030c037001a018403188270e72022a031c06300c30184680800d011a000439c87e31846357c04d89f313f630c44f5408d8002018457789f71a0200dc00687e31846357c56080df160a512c03989af10d221ac1a4834b0636204c46e89d08117111c205808b1ade427c61d89ff0119018e01b89f701ea2c1a030c00d104e00dc39c8a6711ba0d5c0fb89c32b2e04ac84f806100c61f7201bc03702ca287c58b8b6b11be46820b2c037021b0434680800d0e7208a45888a130135058e00087730f0a1df42378ace82b33dacad140378002) (ReplayFast.packedGroup 6 0x1e7c031806f95a2033a022c029001a03d44138129008a06f401480f5001a0114007802d104e04a4026c15903d9011600081f11b7a1f8c0cf804f02da00f40758a91205d00b600090c915d100a6002812900de00b40a78137038600a40e98045062a020c0a8833503c60994106804d11ba171c18f907106320c14a1f404d82020834402800d009a01d408a4083800a074c0e081c3025207341ac8151066a078c132820d07121bec7b24045805a00a40e9814f00de03940e18129008a054419a81e304ca044446e83570e5e01cc0f4827d0105044610186b7041a20140a885bd0c522804026c00103c603940068073033e384c0278b4f0206459a022c005005a00a40e9814f00de04dc0e1821d025200341ed81cd06b2011419a81e304ca08341c4889d0cf60eb433b8d5311050116016815080530004016806f0386003407c802900ae011430f804d00020f0c0ae811902010116000802d005203e40e1800d039a054419a8c27041a0404402935f26ce3eec34b869317c62d2c8e682508053000407c802d038600340228029009b0cd41068101100a1c2c51a40458002003406280f9005a01bc0e181cd0d76309c19a83c305de297a016c06f030a29040228193009a2d9456a8b2916722c0c141892f005901360c9806f030a29040228b7d009a1bd441381110266260409f82dd025206ac6168188835705645984133825219bc33a867313fe2cc4579912b11ba07440a2844d0466256410681f5174d04460068111026626020c9c001009a003407c952300024ab42138cb3019101160268827008a03dc0d5418580de209c0948193035e06140de882716fa04a45e181a5035a04fc61681b5159a2bec99288dd0da2299c2268cf9065246f20dac98105ba062646e8188830b00040d78193009a18a407c8001001a17cc95686a10d3a109c15e83f90f4a208c1ff8a25107206142a341af83260134413800d005206aa0d6c12900bd0696337867313fe2b1459881a394de4ff40c540298002451473782ed085200a20c9c001009a003402780cf0d1a2b440a6d1cd23d504ce2018087809e021c067411182660032067c0cf00010116006804d009e044436780448267000433180cf809e04ca043c08707fd01364138129019e01340df800100de033c0d2804d01b607c4006814d1302100c93795b507f21e946858a250619053600086630cd24d9c59e40db800203e48a28e6f2b6a100c4c0811d0cc61f3422c85f6809b01bc0678a41104e036c02681a3104e01bc0678a4101b60484026c12916ca2b54154804c81b7000400680cf01f2036c9b385d71f76013c00140db80021a5c349807b009e2242067c06f104e04a400680cf16ca1f1c56a82a9009a03140a68b46809b2d740d68a1f06aa2ce419290c713020a0c00f8145124226940268745044e18842ee40cf80de209c08980cf01b604a45e18c2d14b607b20c4c41f00b1036e067800d01b6053600080f920164d7c26791cd079a1c848b140cf904e0534007812917860564067414d800200347378403239a0fac14b41138242068a067cc2d158a2cc4597835927fa29bc0d681af00b1031600080f90c462f842fa86970d26131403d916304820604448406f800204a413c806f019e08740a781c303120c240e985c7018a070418a878f178241c42f088dd02a2064c19a81e3041a099418c814d05c10316000800d03120c2406783c900a21eb431485bd1f863a6c89e852d00f6128c08084390ad6474408980c4827704ec0e641b182a20cd20c4c0cf039a070c037813b82a20cd461340cf800201bc413812902760c240d881bd00020c2441381290312071c067418980020c2413c8827036a06220e3c66f02b106d60008309036906c6000813b061201bc4138129038e06c40de41c780021eb42de862900a214b425583091a3e065a0d8c0010612236c13c8827031304a46168a5b16622bcc46e912b074a062209dc00100de0f24413812902762d74334898102b2100c8608b38827704ec03781c7001e209c09481590361071e00083c9001a035c94290c12816197c11e8403038d07263348980838f00341838980837f003c0ac81b1167106de3348b3c82770004037882702521cf40db813b037b287c52d8b388277209c09d41b996aa1aec171413b80021cf40078129027605662e38158836f0004037873d036b209c0d5c129011321e402f406f801a01bc0a78173000a070c10e8129001a0f6c0e6808903820d640a88193066a078c106826502020e2406b81d321ba22742ac920f0cf6220c1d64089800200140e681c3001a04a439e81d302a2064c19a81e30466095410682650d6e0e24044889c80df00340b9806e819f033c59841738002051c0278ad10267000c02d853d0f4502ae366865880df04a409981b50356068c0558b6516722d74594878f00de107c0b941a3801a01840cfc001009e067a030c00d009e01841ff8d7707f610fc62484791c7619840ee8805034506ae00083c9001a06ac86041b58242562a0d9c001047a327a090c00d009e358409041b1964230b45988b19165e37b48958c7319ce0d640918a4d035f242c4f141ab83324732099c001001a209c09484fb0e7a04cc0d58a1f16ca0d545818b3916ba3cbc1928283218e26043ec801f02be100c0278947134a09b41fd81c504ce10fc0f585cb20a1)) (q (ReplayFast.packedGroup 6 0x9e4046c13f011700a4092866f0ce619d44ff8b3315e62cc46f683a51742049c6b28153037a0f1413d4081806e015c01485090cde171c094809b0f9e1f543eb8a0f007a260202bc00d000200c409f8029000221e442e82090d9a003430a86630156006c393872303f6156c2c3815900f6005415a83f927060294026c0cd25d500c642e87cd022a0af4085854e804f03749d14001805204a401380310002003c00380b5011a280c4c087d50fae2cac01ec1290bbe0674035815f1342250448c80e28003217401382c10062009c014812910ee008401e8081158e058c02b804d0002026c0428829247d015e0138b3c800300a40138877007a02040b1802100622b1c000804d8052022a000c029004e00c4026800d10ee00f41238081000201dc26584d100ae165c15090d9038203aa045d25316663dac6764001804e00a4006887700420a7421f803d0102091c3e68001009a04b45a683950a6a535a040c00d049a06d4123809d080604743e6875f099606cc075403d8052009c1174031804e00c401e808b01022cf407a80291baa19a44c082dd1682280c3cb81830159020601480270101022e42e82c0807b009c0148227010100c60fc8403006200f404a88770115025600681f901d2100c01480f50542071c047c7cd0239022e01481c905e100f600681f902b203e434980c50bee135406d4031801a07e40ac840303ca03e4014809d007a00c404589810cc619a42fb853d099229aa013c029004e21d4010402790f2023c0138029012a11340514027801a009c11e887904e606b45be802910ba008404782d10d6e0254052866304ba025c5658b571d9a11343c0409784aa1afc04b425d80522ccc69b8228812b00a44f98af915fa2bcc18183b705020d3c1418094847b023c013800d008a08e404e8231041e100c0c9811d0f9a04263af940509964744075408f804e00a411380f901ea091480582a10d2e198c09f87cd038d009e01b810910ea003c014812900420bd417886bb0daa080c4f1809b076e02d4013844f0fae023a084c0370052217401082f505e219e41db8261012e21e417c409782520e94226820d047a227201bc00d01f2035c80590ff006e15a43e6815902fe21d404b4029813e00a2002c0050211096600282d8800332740004251982a0002126d32f0001092e5ac800084932a64000424795d20002122c3dd0001090e4288000848349bc000423d800a0e2211cc6e5000108de4bd8000846336f4000422d953a0002113c5bf000100c601880008443529c000421387660002107d0cf000108168bf800083fb1fbc00041f99cde00020fac377000107b661e800083d73ed40004093812600020f2d145000103ae075800083b711bc00041cb9f460002073c00501cd071e7d4800083832f9400041bfa93e00020dec005112506d68698000835f360400041ada67e00020a3c147000106ae6e68000832735340004185aa1e00020bfd163000105c62da800082bb28ec0004159a39a00020a6d1cf000104de002835081f703ec00040f981f20002099c373000104661bc800082230dd400040e3800a038a085c427000103a6214800081c30dc400040cf849a0002066c241000102de1228000813b092c0004083847a000203ac3c1000101361e18000808b0f24000403d800200d47104037800203e48058663027d00a60228101008a00f40e18029006e039409488dd06ae299c0f4894b10f20cd40f1807328960d2c085403d807a0114006802900ea040201ec045005200f400080e107ba040201ec029006e01143f1815103e2070c19a820d100a00f2022c00d0052209c094804d143e01140418a5b167202245a34083808a0034014804d168e01d6000812f009e053408a4045800201340148a1f104e04a45a3804514b60f7459c4045809a01140068029006e2d1c0f887e301060d544c0840300bf07c40279101007a153c36f87c10cc101360228029006e037c04e8045001a00a401b8739104e013402f807501120b0203acb7d00ea27fc5628b1915e634dc46e86d104be47bc5d888690696359a044c0010c2a03e49af8b3509aa558a02fc001009a0274014882702523914044404d80020274014882703e2017c02683dd02fe0212026c129001e013202fc001001a209c0948ae90fee21e402f8e6f08060fac72f409d805202dc04e82c1000200340978ae8813b02dc1608001016e01140068029006e015c1e18ae900ee1fdc066859721b2013c6b08b53019e0fc404e40cf8002067c027853d01d60fec00183711b3503360008ae91cde1a4c72f40b7801a02dc066820d100a1c2c08a40cd801a10fc02790a7022902de014803710f201140f88083016e083440287e3007902de69b844f08a2113414189f315f20c0c92982611302087c16e847f0b5a0512041c001001a00dc07c935f26ce0c3c34b8c68806f00041e48036808b00a4413812901ea011404181bc805b0004016879f1b7a1fbc13980b7219205b499f902f00f605c407440b780021f8c88087ef20bd020e00080291b7a00340168b7d008a03d439c8827025201d45628af311ba11343688bb114ce0ca40394075800a04a400683db0b8e19bc69392351ade0b741418a750066155c2a685e3051602dc27c40638506237491a8d6f05ba171c3378d27001a0f6c2278a6701990116022800d0052) (q (ReplayFast.packedGroup 6 0x17402b85570aa64e3a030c00d005e001c01e8c2d0ce601765a38357031644ac59f405985ae0b6c68c405791ba0162021c61b0b7a08b4939902f03aa2b2201fc001036e2a2201ec199009e05641ff83fb2b6a05c41c68132805f0034003802f0c12072c709887904e600ac33190c50bde002c97582c5220203843d2402f801a009c0038c2d10f200ac334867316aa2b2c0d18b5c8057001c006813f13021f3420191c50f4a56d40b840278332013c0ac8d7707fe011c15e816e801708dc116807b057a1162003c00710ba002c011c5c70cde00341ed89810bba107c20e802b22aa04fc2ab806b03a226844a9828b092a03fa005c023000e027c42e8279000227fc5558b330a122cc46f683bd030625fc5d08675024e054c0de820b007e45d2003c027045e008c0138c2d04f200344138057000e067c01e8061168d001e0008c2d001a0f6c003866f22aa35bc0178283083a177409f80d50aae0e0453a806b03a2002c19582671342254c4a48581008500f60138121168d009e0118001001a0f6c01e816105ea30b4013866f0b8e45546b7813f19ae43a406a841d29f6155c03581d100c60e044d0895304ca002c298828a804f21e401e8c2d00460bd40068027027e198c33c804705e20b0c36682430149009e17c800102c20bd400694fb00620b4422682f1004e0a0c36086bf1c7607cc62a8096807b008c13c8827007a30b402b866f0b8e35bc09f82dd14b6455466b828301aa155c53a833302be2f04133873b096a08444cc83850edd015e0008aab167201dc59840438a62050201ec827001a008c13c8001009e05cc0cf8c2d10f2052c0308b3916ca2aec1aa8b5d1606431c39792d7050626040f9815f032a100c136897d07f63f9421f82908047015c011803d04f2027c43b8b3f000230b40a5872f10ba04fc33a867300021d2409381bd02a6082c0218ddf155a00fc5a04057804608bc01182790002209c02e814b185a015a02ec029001a051c01e807500ba4ab408e8403022203ec1258e1300f6132429d88fe80bb017408e8223080604ca02ecbe900cd008e43a802310f20be402e8b5f069a2d9202ec03d004621e409f8663023a068413c805d0cd219cc178816904b1017608e84030cc600340238d770586342c3e582430cae0292021c13f0cc60172011c827007a09e4000800d10f2008c0a5813f0ce619d4616811d00862d9453388dd06ae0802021c13f0cea19cc334866304b212ac2f7860903222d7201ec03d0f9e2cfc01e882710f221d417c834d29f500f60aa82790002010c01e4077877a0642021c001008607fc00088790295015e02b8b468087010c6168b4704f2015e0c88b3e808b4ab40be4043985a01140068879028e1f342e98279000202045b28abb0fb61f64397808900ee2604201841f003e057c4a0804300ae2d72021c9a503e633d407381c50e0e086c021407780ee1f34331866916ba18240538237272a17ba044c7d900022aec3e6800d02b201ec0c680fb003e04640888221146a269414981f116ba4d4c33481f309f60712040c19115f6113492182d5241e2d5453a8609039643d202bca35001a153c1628093099214ec05e8ce90951011613c8001005200f65af94fb023e284c0c84029801a00040b981470332013c0ac807b07f603ec34b91b68047051c0cc804f02b201ec6bb814280030004011401b81120912000c875000200a400d8037839e070c01ac3350451008e000810080370544000c01b00022cac01a802307a100d600d885d015a003405480010046006c040813f0cde2caa000c0230002003407c861f006a04fc33181650bf213540ac40358002187c07c8035006e008c01480a3027e2df433185f909560474201824104461d3c5af8f8915f6439c56640358046000413c8187006a00f40468035010100f601a808110ee00d40008187004600a41e882f4806b008c01a4037805200dc09240238036011402b808b140602ec003809b00461f543eb8981007a015c05a40bb8036022c42e80ad815a2d1c00d834d15e902b600d80291681022e02b808b001a091c2a480ad01361f5c05a866f0036001c4c08a03007902d600d8b2a813700a4094809a815b003404580a9848e04bc0004057808a022c000802901ea0a840fe83ce808b022c3e6800d008a089c02b408b803600a40458b40814703dc000409796be1f6c526408b8f9e2cfa040c01b005221741174037a32208c404a401b801a00a4000803710f202040448615012e2df409f8663023a100c00d866f166621d4045401b8c2a2174366801b0156196c10487270ac205e4107807b0292033c08c4097810200dc01ac035047102563be80ba810321d4094800d0052000401b87cd10f2006c044809b0faa02045be802313020b7430a808b0b8e349c01e408b95e6094c59c402396fa000437a8029025219bc3398675114e27fc5998ac50fae0cb40e88959004502060068001006e1f34044804500af0274118820f0212064a00dc61510ba1b34104801b0d1a2b440ac820f019e2a340bf87a5027a0ae4303875f094603aa00dc6cd0c2a02ac32d801b0e4e1c8c0bc855b0b0e0564107807b002a052406782b5035e0bca01bc87900ae00dc00086f500520494040809516fa04fc337808b13fe2ccc5988ded065a36343a395611aca0a1428180a8812b020443c8057006e) (ReplayFast.packedGroup 6 0x13c04e81570ebe2c64a0284cb009a1db48e880b2801f21dc001400980060014000800d013e00240078877049203ec06c81eb218601ec06782bd00560bcc14f8030801f056407480d88013000c04f887510ee2d04001885d0002052c0c1802305024fec0198145000a2bd459e804d0cd207cc1538c628007000c00480370002000c0eb800f03a6002404881e303860874002800d066a0d5c119804d041a0994112823f100a05dc09c813524e603948f7944b00e62364434834b0072040c18d8a4509224112007c0030386003c0e780090069003e00180050002003400c800907ae003400c80e503c6097c000817704e6357c0d683d3044604340fa400982a2000e0148009072e0014000836b0296000c01f8209000a093420181b5000221e40d58213067a0f640078980807f0014000813906d5000e000814b06d606d4006824d221e0e5c04e814d0a7a0854001402980120e5c0028001001a0dac0a5809d049a053420184d5011e1d7a004c0290582002401f802100520014000800d0092012c0238b3880970024104803f00420014000800d00961824017809d0376042c79183d90231012608a810b057a342c727403f80520b040148009000a1ce401f804900a608a40318d3680a7000455a8a13166633f43378d6f246a030466b4049807e002401482d10d7600140248023069e08a469a844d13e604aa024c00d11162d5c71d802f100a393a01fc0290012001400682d10d6e00fc0298049087e08a2029c53d0fda2d348e886610a6a060201fc001156a284c57e888b007e0d5c0268366809f2b145798001155655845f68dd10ee21cd412781050b1100a643c8b4710f200a41be800914060a0c1ab8b4105fa34d44038069045100a643c8b4710f200a4595404982b20fec1fc8179263900a60048879000a0004006835727f601240148023168234d4095404980024fec019803f167900a6097868b02b200a2004c049009e0024160404f80922d1a004c0090092280c14181210cde35bc91a8a6711ba335c16e8357043e155c0a2404980120124002404d8002079c22583a30912100c06882488093000400688790086011e6b784030e2e0922021c7e3220204e4027803d00be011c36f86610abe0562017c60903963962015c079019e053200cc09d0f4209443b08c6901f605fa004c00916560b0400480050fc604e44138739000200346af93fb0056008c01786f5168e299c46e835703d2250c0198ac71636012400c80e7008638ec23f811d13020164038404380860d5c3b488cd077e48b4242818b0ce62602021c21904061da424083be80670004556402f83e21c6c4028085168d00ae027803d033207c438d81bf08ca40ba004c0050fc604e4000800d07b64fec0048b3915562b141ab887907ae2bccab08d3702ba47bc1198cf9064638ec16a922d00e61adc46c8869069620140818107063604d40f48225047e13844e889530072054c3038b1902d612442a48611006603bc04c4009800a1f8c09c8001001a357c013887907ae09cc0d6801d00562d7400486690806260200ec609039600740f6402b801a07c41fa871b15f22014681401d821a033c72c40098c8a088c0868118800f171c0794005800e03f4003802b000e00740e9800103ae053c017800d007a095c2e381c311ba209c1de821d07b61cbc0918365046a07dc112823f02b626ec4cd89a1020200140728217001204dc127844d096a354c3ef92d28013171c00480b9017e030c29885df063e04c410386630c2216f40504005801a00f4413827910f200040eb8257077a08740f18335069209b46a98671000900f6037810b010d00be4138007038600740e9800103ae073419d822b06b20ef40a7821d0e5e048c080821f03ee08fc4ba899b005e039410b862b149e3aa40a2924f146d00be13c8879066a0a4200ec007003a03f4015c1cf038606c4114401d803a001c04f81c3104e174c0a7800103ae1cbc1de812306ca08d449e89a30056039401781010386053c304887903c60cd4119825f00e61adcad58dae805f075c0e6833b0d7607bc1da804901cd00ae04f801d005604040068147255a027c0e188790c120cd42f781cb041a384c4029273001500ae09d81c280532cec3bf805a804719d4076401d801a00a401e40078056007442e8007000200bc1b58c2d004604fc08e8dd50ce619d43378b3315562cc4562841d1aca361c6c682cd02a6057c1b68503047e25040f380e68047008c284402f803a001c017811d080621d4018822317d22cfa018c87702e100be00e8875167e007443a802b0f9e2d02015c09f003b00bc018801d00460bd200ec02f045e00bc003800106d630b400680430c12072c43c82730056198c087801d009a029a018c02f045e0004017800d000e30b41b58043022a1b34018810b057a04fc331854f008e02ac03680a4808700040b082f1004200fe0f98359073208ac1ab85ad00f900be017803f0086008c5954043807e044c5a3403f805e001c616803f008604fc4c082dd00462ce40c48b308087069478e403f801a013c01f8115021647aa01fc007000230b4017882702262ce456a8b6515762d741aa90c70e5e33d40f98d930506063c3838bc10aee16ea017c00d005e001c01e8001007e30b40298061027e26043e682dd0806107c02b804301924ab202bc001168e)))) (q (q (ReplayFast.packedGroup 5 0x4003856d00121642003c00104760004007800d0022001c010800100061b3421e859113c2102c935865a801f0004001800d001e0044003859110f2008c35b802b00aa0cf46c580751676196432d85452b4e004c97f802929de0052015c00100421eb42de80751676196432d8545221e004c01480152656384c0d38110805301d40ec86dd137d008e0008fdf13c100460018001062e43342c8400f800208ec0008003001a0c5c0038591081618546b786cd001e0044010c663065d004600080030d9a18542c88b3b0156196c05885450c0e3e9c84f811701061f3481780ca801f16f43d68e9b00a214b42518439192e1962006c001047600040028003001a16444f0840b03be21e421e83df001e427c36286c3047e007c33a8980801f000412d89e0801b00042c8800713c23f7c35b85fd00c9001e00080af000e00042c8823b0002034a004c8790c5d001e0008567000e2e5c000800305fe1644731843c800f000406b823a800b0004235400383c2000600180050efa00040e740058012000c002809f01290016004885d000a000c04e8001000e00343dc4009800a000c004877d0f0a073c09c80e4801300140018007000202543dc809d001200362e3866f00061dcc0068e35176605fa004c00100060254004800500061dcc00681fd03b604541604009800a000c0008095013a001c3dc919108a6008433c898124a6100c3e6811919f60d6a000c0050006002406f80030ee6000400681fd0fc643240b691010eb60ce40ac807b016e059c0ba8205002a0fec23283d6801304e40024007800a000c3b98001001a07ac07480fb0492076c04a8fd901bd00160018125013e0024001800f000a065c4bb81250022008c00093fb0006003401e866f14b6335c6b79235000e155c3a08cac8047000c07880110006003c59081250ee607c443c819b0eee06e2008c75d0005003e0018777029d00160018125013e0012004c003000201fa002c00316422f0c09280050582000c0928bc31642001400681470ee601d40d9804503e200240c2811101f6024c709807b098a02f429d85b90ade217c2f48295159100260018773001a056426787e70b7221548178009012601040bd4009801a0564201853b07d615ba002c00d028e21e400282c5048600443d28159099e157c80740058c16000c3b9800d05ca00140ac807b0352392c6bb83fb098a11e40ee80ee800b182c26785b90bea148c0494003800a03f400140058012000c42e80050002003c011824901a221d48aa8b2a8047000c04f8001001e052c002800910ba003420181591ade260408e85490fda27fc5558af3166619d43eb815f018e) (ReplayFast.packedGroup 3 0x278487d8001047600044f08005027220142c880070012182401781cb019e21e417381708013000400b8566800f000411d8005008600042c880050272034a002c001047600040ef89e1001e00342b68007062e0014001872f0ef619bc96b93fd14de004408d40078002077c006856d0012001c43c843d1dbe2014385800a801b003c0048007001a051c005400d8002000c0ef89e1062e21e421e85f104661b143618321001a000a008c0ed0005002e30492ad039617bc709807b0aba4744005400f801e0026000856713c20094004400f807a001a006c23f246a00140018283003d00260008007004e02ba003c0010476)) (q (ReplayFast.packedGroup 2 0x2c4a02875f044600346c182fe801b00ec30a8607022e13c47d3400b800a000c3f18879027200243cf85bd219205b40fe802d02b201ec1eb8204801300040578007800208ec0008003000a00643f1800713c2006c43c843d04e60f5c0d6801d2486159a001c0010006001c2c88009219a0c5a004c0010b22) (q (ReplayFast.packedGroup 1 0xc00083f28007027c000823b000200240038003000a27843f18139220221e413a85f1035a002c00683e30f850036000856d073e1e1c21e825f0742) (ReplayFast.packedGroup 0 0x46cc8001000600144f085f1045100160008b968007))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464939 : (runProg 6 (evenMask 217) (s2464939,get4 s2464939 0) p2464939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h51 h58 h59 h64 h117 h122 h123 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u115 := (R u51 Z2594 51)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2464939 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2797,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z790 u96 96),Z3918,(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R Z1480 u89 89) u125 125),(R u123 Z2213 123)⟩,⟨⟨(R u7 Z287 7),(R u123 Z3084 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z973 u148 148),(R Z3995 u43 43),(R Z973 u148 148),(R Z973 u148 148)⟩,(R u32 Z1595 32),Z2346⟩,⟨⟨Z472,(R Z3312 u96 96),Z472,Z472⟩,⟨(R u7 Z1126 7),Z4075,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1806,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z625,Z3555,Z625,Z625⟩,Z1339,(R u7 Z1976 7),(R u51 Z2654 51)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u117 Z2846 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z840 u89 89) u113 113),Z3938,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1499,Z2263⟩,⟨⟨Z315,Z3166,Z315,Z315⟩,⟨Z997,Z4015,Z997,Z997⟩,(R Z1661 u161 161),Z2368⟩,⟨⟨Z522,Z3352,Z522,Z522⟩,⟨Z1167,Z4106,Z1167,Z1167⟩,Z1842,Z2481⟩,⟨⟨(R u6 Z653 6),Z3670,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1380 32),Z2019,Z2686⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2890,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z876,Z3957,Z876,Z876⟩,(R u32 Z1535 32),Z2283⟩,⟨⟨(R u1 Z383 1),(R (R Z3209 u122 122) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u117 Z1043 117),Z4034,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1716,Z2392⟩,⟨⟨Z560,Z3415,Z560,Z560⟩,⟨(R u57 Z1223 57),(R Z4128 u43 43),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u117 Z1890 117),Z2553⟩,⟨⟨(R u7 Z695 7),Z3816,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1403,Z2060,(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u57 Z2923 57),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u51 Z911 51),Z3977,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1560,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z440,Z3246,Z440,Z440⟩,⟨(R u70 Z1089 70),Z4054,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1746,Z2420⟩,⟨⟨Z579,Z3495,Z579,Z579⟩,⟨(R (R Z1291 u58 58) u154 154),Z4150,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R u70 Z1941 70),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3900,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1434,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2778 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u51 Z2812 51),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z798 1),Z3922,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1484 32),Z2250⟩,⟨⟨(R u7 Z297 7),(R u123 Z3088 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z980,Z3999,Z980,Z980⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2354⟩,⟨⟨Z486,(R Z3316 u96 96),Z486,Z486⟩,⟨(R u71 Z1139 71),(R Z4080 u43 43),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1823 u44 44) u164 164),Z2464⟩,⟨⟨(R Z631 u69 69),Z3611,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1993 71),Z2658⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2862,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z850,Z3943,Z850,Z850⟩,Z1513,Z2267⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1001,Z4020,Z1001,Z1001⟩,(R (R Z1687 u105 105) u113 113),Z2374⟩,⟨⟨Z527,Z3375,Z527,Z527⟩,⟨Z1176,Z4112,Z1176,Z1176⟩,Z1849,Z2485⟩,⟨⟨(R u70 Z668 70),Z3699,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1384,Z2028,Z2690⟩⟩,⟨⟨⟨Z161,Z2896,Z161,Z161⟩,⟨Z884,Z3961,Z884,Z884⟩,(R u32 Z1539 32),(R Z2299 u173 173)⟩,⟨⟨(R u65 Z396 65),Z3226,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z4039,Z1057,Z1057⟩,Z1724,(R Z2407 u43 43)⟩,⟨⟨Z565,Z3425,Z565,Z565⟩,⟨(R u57 Z1231 57),Z4132,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1905,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z703 7),Z3825,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,(R u57 Z2072 57),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z2927 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z925,Z3981,Z925,Z925⟩,Z1575,Z2332⟩,⟨⟨Z448,(R u123 Z3256 123),Z448,Z448⟩,⟨(R u70 Z1097 70),Z4060,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1768 u43 43),Z2429⟩,⟨⟨Z599,Z3505,Z599,Z599⟩,⟨(R (R Z1295 u58 58) u154 154),Z4163,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u70 Z1949 70),(R u51 Z2613 51)⟩,⟨⟨Z746,Z3904,Z746,Z746⟩,(R Z1451 u157 157),Z2156,(R u117 Z2783 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u51 Z2823 51),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z806 1),Z3926,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1488,Z2254⟩,⟨⟨(R u71 Z303 71),(R u57 Z3106 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z986,Z4007,Z986,Z986⟩,Z1640,Z2359⟩,⟨⟨Z503,Z3320,Z503,Z503⟩,⟨(R u71 Z1148 71),Z4086,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1829,Z2471⟩,⟨⟨(R u6 Z638 6),Z3635,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u123 Z1358 123),(R u71 Z2000 71),Z2662⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2880 u64 64) u184 184),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z860,Z3947,Z860,Z860⟩,Z1525,Z2272⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3198,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4024,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1698,Z2379⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3382,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1190,Z4116,Z1190,Z1190⟩,(R (R Z1875 u5 5) u53 53),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z676 70),Z3750,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1388 32),Z2042,(R Z2694 u115 115)⟩⟩,⟨⟨⟨Z187,Z2902,Z187,Z187⟩,⟨Z894,Z3965,Z894,Z894⟩,(R u32 Z1544 32),Z2304⟩,⟨⟨Z421,(R (R (R Z3233 u59 59) u64 64) u191 191),Z421,Z421⟩,⟨(R u6 Z1067 6),Z4045,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1731,Z2411⟩,⟨⟨Z569,Z3445,Z569,Z569⟩,⟨Z1237,Z4138,Z1237,Z1237⟩,(R u6 Z1920 6),Z2579⟩,⟨⟨(R u71 Z717 71),Z3868,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1422 u96 96),(R Z2086 u43 43),Z2765⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u123 (R u121 Z3028 121) 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z947 u115 115),Z3985,(R Z947 u115 115),(R Z947 u115 115)⟩,(R Z1581 u96 96),Z2336⟩,⟨⟨Z454,Z3292,Z454,Z454⟩,⟨(R u70 Z1103 70),Z4065,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1783,Z2433⟩,⟨⟨Z609,Z3522,Z609,Z609⟩,⟨Z1312,Z4167,Z1312,Z1312⟩,Z1958,(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨(R u32 Z755 32),Z3908,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1456,(R Z2165 u105 105),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u117 Z2835 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z814 u145 145),Z3934,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u32 Z1493 32),Z2259⟩,⟨⟨(R u71 Z311 71),(R u57 Z3118 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z992,Z4011,Z992,Z992⟩,(R u1 Z1650 1),Z2363⟩,⟨⟨Z510,Z3325,Z510,Z510⟩,⟨(R u71 Z1155 71),Z4102,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1838,Z2476⟩,⟨⟨(R u6 Z647 6),Z3645,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1376 32),Z2005,Z2666⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2886,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z871,Z3951,Z871,Z871⟩,(R Z1530 u96 96),Z2276⟩,⟨⟨(R u1 Z376 1),(R (R Z3205 u122 122) u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,Z4030,Z1035,Z1035⟩,Z1705,Z2384⟩,⟨⟨Z554,Z3388,Z554,Z554⟩,⟨(R Z1210 u96 96),Z4122,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1883,Z2541⟩,⟨⟨Z686,Z3757,Z686,Z686⟩,(R u32 Z1392 32),Z2049,(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2908,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z900,Z3973,Z900,Z900⟩,Z1549,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z431,(R u123 Z3242 123),Z431,Z431⟩,⟨(R u6 Z1074 6),Z4049,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1742,Z2415⟩,⟨⟨Z575,Z3472,Z575,Z575⟩,⟨Z1275,Z4144,Z1275,Z1275⟩,(R u6 Z1925 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z726 71),Z3895,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1427 u96 96),Z2126,Z2770⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u123 (R u121 Z3041 121) 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z951,Z3991,Z951,Z951⟩,(R Z1585 u96 96),Z2341⟩,⟨⟨Z463,Z3301,Z463,Z463⟩,⟨(R u7 Z1116 7),Z4069,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1798 u115 115),Z2439⟩,⟨⟨Z616,Z3547,Z616,Z616⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1968 7),(R u51 Z2650 51)⟩,⟨⟨Z772,Z3912,Z772,Z772⟩,(R (R Z1476 u89 89) u125 125),(R Z2169 u122 122),Z2792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2805,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z791 u96 96),(R Z3919 u43 43),(R Z791 u96 96),(R Z791 u96 96)⟩,Z1481,(R u123 Z2215 123)⟩,⟨⟨(R u7 Z293 7),(R u123 Z3085 123),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z975 u148 148),(R Z3996 u43 43),(R Z975 u148 148),(R Z975 u148 148)⟩,(R u32 Z1598 32),Z2348⟩,⟨⟨Z474,(R Z3313 u96 96),Z474,Z474⟩,⟨(R u7 Z1127 7),Z4076,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1812,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z627 u69 69),Z3598,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1977 7),(R u51 Z2655 51)⟩⟩,⟨⟨⟨Z35,(R u117 Z2847 117),Z35,Z35⟩,⟨Z845,Z3940,Z845,Z845⟩,Z1500,Z2264⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3167,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z998,Z4016,Z998,Z998⟩,(R u65 Z1670 65),Z2369⟩,⟨⟨Z524,Z3353,Z524,Z524⟩,⟨(R u32 Z1168 32),Z4109,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1846,Z2482⟩,⟨⟨(R u70 Z661 70),Z3689,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1381 32),Z2022,Z2687⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2891,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z878,Z3958,Z878,Z878⟩,(R u32 Z1536 32),Z2289⟩,⟨⟨(R u1 Z385 1),(R Z3210 u122 122),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u117 Z1045 117),Z4036,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1718,Z2396⟩,⟨⟨Z562,Z3417,Z562,Z562⟩,⟨(R u57 Z1225 57),(R Z4129 u43 43),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u117 Z1892 117),Z2554⟩,⟨⟨(R u7 Z697 7),Z3817,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1404,Z2061,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u57 Z2924 57),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u51 Z913 51),Z3978,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1571,Z2329⟩,⟨⟨Z442,Z3247,Z442,Z442⟩,⟨(R u70 Z1091 70),Z4055,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u51 Z1749 51),Z2421⟩,⟨⟨Z580,Z3498,Z580,Z580⟩,⟨(R (R Z1292 u58 58) u154 154),Z4151,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,(R u70 Z1944 70),(R u51 Z2601 51)⟩,⟨⟨Z735,Z3901,Z735,Z735⟩,Z1440,(R (R Z2142 u58 58) u170 170),(R u117 Z2780 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u51 Z2813 51),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z800 1),Z3923,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1485 32),Z2251⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3095,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z981,Z4000,Z981,Z981⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2356⟩,⟨⟨(R Z496 u43 43),Z3317,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1142 71),Z4081,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1824 u44 44) u164 164),Z2466⟩,⟨⟨(R Z632 u69 69),Z3613,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1994 71),Z2659⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2863,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z854,Z3944,Z854,Z854⟩,Z1514,Z2268⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1002,Z4021,Z1002,Z1002⟩,Z1693,Z2376⟩,⟨⟨Z528,Z3376,Z528,Z528⟩,⟨(R u32 Z1178 32),(R Z4113 u43 43),(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1850,Z2486⟩,⟨⟨(R u70 Z670 70),Z3703,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1385,Z2033,Z2691⟩⟩,⟨⟨⟨Z162,Z2897,Z162,Z162⟩,⟨Z886,Z3962,Z886,Z886⟩,(R u32 Z1540 32),(R Z2300 u173 173)⟩,⟨⟨(R u65 Z399 65),Z3227,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z4040,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1725,(R Z2408 u43 43)⟩,⟨⟨Z566,Z3427,Z566,Z566⟩,⟨(R u57 Z1232 57),Z4133,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1912 6),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z704 7),Z3854,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,(R u57 Z2074 57),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2928 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z926,Z3982,Z926,Z926⟩,Z1576,Z2333⟩,⟨⟨Z450,Z3257,Z450,Z450⟩,⟨(R u70 Z1099 70),Z4061,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1773,Z2430⟩,⟨⟨(R Z601 u5 5),Z3517,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1306,Z4164,Z1306,Z1306⟩,(R u70 Z1950 70),(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨(R u32 Z749 32),Z3905,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1452 u157 157),Z2158,(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u51 Z2824 51),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z808 1),Z3931,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1490,Z2255⟩,⟨⟨(R u71 Z308 71),(R u57 Z3111 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z988,Z4008,Z988,Z988⟩,(R u1 Z1644 1),Z2360⟩,⟨⟨Z504,Z3321,Z504,Z504⟩,⟨(R u71 Z1150 71),Z4087,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1831,Z2472⟩,⟨⟨(R u6 Z641 6),Z3641,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u123 Z1366 123),(R u71 Z2002 71),Z2663⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z2881 u64 64) u184 184),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z863,Z3948,Z863,Z863⟩,Z1526,Z2273⟩,⟨⟨Z368,Z3199,Z368,Z368⟩,⟨(R (R Z1028 u5 5) u53 53),Z4025,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1699,Z2380⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3384,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1193,Z4119,Z1193,Z1193⟩,(R (R Z1876 u5 5) u53 53),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z677 70),Z3752,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1389,Z2043,(R Z2695 u115 115)⟩⟩,⟨⟨⟨Z188,Z2903,Z188,Z188⟩,⟨Z895,Z3966,Z895,Z895⟩,Z1545,Z2306⟩,⟨⟨Z424,(R (R (R Z3234 u59 59) u64 64) u191 191),Z424,Z424⟩,⟨(R u6 Z1069 6),Z4046,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1733,Z2412⟩,⟨⟨Z570,Z3446,Z570,Z570⟩,⟨Z1269,Z4139,Z1269,Z1269⟩,(R u6 Z1921 6),Z2580⟩,⟨⟨(R u71 Z720 71),Z3870,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1423 u96 96),Z2117,Z2766⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u123 (R u121 Z3029 121) 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z948 u115 115),Z3986,(R Z948 u115 115),(R Z948 u115 115)⟩,(R Z1582 u96 96),Z2337⟩,⟨⟨Z457,Z3293,Z457,Z457⟩,⟨Z1105,Z4066,Z1105,Z1105⟩,(R Z1795 u115 115),Z2434⟩,⟨⟨Z610,Z3524,Z610,Z610⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1962 7),Z2647⟩,⟨⟨(R u32 Z758 32),Z3909,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1457,(R (R Z2166 u105 105) u122 122),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u117 Z2836 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z821 65),Z3935,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1494 32),Z2260⟩,⟨⟨(R u71 Z312 71),(R u57 Z3124 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z993,Z4012,Z993,Z993⟩,(R u1 Z1653 1),Z2365⟩,⟨⟨Z512,Z3327,Z512,Z512⟩,⟨(R u71 Z1156 71),(R Z4103 u43 43),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1839,Z2477⟩,⟨⟨(R u6 Z648 6),Z3651,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1377,Z2011,Z2667⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2887,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z872,Z3952,Z872,Z872⟩,(R Z1531 u96 96),Z2279⟩,⟨⟨(R u1 Z377 1),(R (R Z3206 u122 122) u125 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u117 Z1037 117),Z4031,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1707,Z2385⟩,⟨⟨Z555,Z3390,Z555,Z555⟩,⟨(R Z1213 u96 96),(R Z4123 u43 43),(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u117 Z1884 117),Z2547⟩,⟨⟨(R u7 Z688 7),Z3810,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1393 32),Z2051,(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2909,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u51 Z902 51),Z3974,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1550,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z433,(R u123 Z3243 123),Z433,Z433⟩,⟨(R u6 Z1076 6),Z4051,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1743,Z2416⟩,⟨⟨Z576,Z3488,Z576,Z576⟩,⟨Z1277,Z4145,Z1277,Z1277⟩,(R u70 Z1935 70),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z727 71),Z3896,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,Z2135,Z2771⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u123 (R Z3050 u115 115) 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z952,Z3992,Z952,Z952⟩,Z1586,Z2342⟩,⟨⟨Z466,Z3302,Z466,Z466⟩,⟨(R u7 Z1118 7),Z4070,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1799,Z2444⟩,⟨⟨Z618,Z3548,Z618,Z618⟩,(R Z1321 u122 122),(R u7 Z1971 7),(R u51 Z2651 51)⟩,⟨⟨Z778,Z3915,Z778,Z778⟩,(R (R Z1477 u89 89) u125 125),(R u123 Z2202 123),Z2793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2806,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z792,(R Z3920 u43 43),Z792,Z792⟩,(R u32 Z1482 32),(R u123 Z2216 123)⟩,⟨⟨(R u7 Z295 7),(R u123 Z3086 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z976 u148 148),Z3997,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u32 Z1601 32),Z2351⟩,⟨⟨Z477,(R Z3314 u96 96),Z477,Z477⟩,⟨(R u7 Z1129 7),Z4078,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1820 u44 44) u164 164),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z628 u69 69),Z3599,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1978 7),(R u51 Z2656 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2857 u115 115),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z847,Z3941,Z847,Z847⟩,Z1506,Z2265⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3168,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z999,Z4017,Z999,Z999⟩,(R u65 Z1673 65),Z2371⟩,⟨⟨Z525,Z3372,Z525,Z525⟩,⟨(R u32 Z1172 32),Z4110,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1847,Z2483⟩,⟨⟨(R u70 Z664 70),Z3690,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1382 32),Z2023,Z2688⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2892,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z880,(R Z3959 u43 43),Z880,Z880⟩,(R u32 Z1537 32),(R Z2297 u173 173)⟩,⟨⟨(R u1 Z386 1),Z3211,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u117 Z1048 117),Z4037,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1721,Z2398⟩,⟨⟨Z563,Z3422,Z563,Z563⟩,⟨(R u57 Z1226 57),(R Z4130 u43 43),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u117 Z1895 117),Z2560⟩,⟨⟨(R u7 Z700 7),Z3823,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1409,Z2063,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2925 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u51 Z916 51),Z3979,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1572,Z2330⟩,⟨⟨Z443,(R u123 Z3254 123),Z443,Z443⟩,⟨(R u70 Z1093 70),Z4056,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u51 Z1752 51),Z2422⟩,⟨⟨Z590,Z3500,Z590,Z590⟩,⟨(R (R Z1293 u58 58) u154 154),Z4152,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R u70 Z1946 70),(R u51 Z2607 51)⟩,⟨⟨Z739,Z3902,Z739,Z739⟩,(R Z1449 u157 157),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u117 Z2781 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2814,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z802 1),Z3924,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1486,Z2252⟩,⟨⟨(R u71 Z301 71),Z3096,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z984,Z4001,Z984,Z984⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2357⟩,⟨⟨(R Z500 u43 43),Z3318,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u71 Z1144 71),Z4082,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1825 u44 44) u164 164),Z2467⟩,⟨⟨Z633,Z3632,Z633,Z633⟩,(R u123 Z1355 123),(R u71 Z1997 71),Z2660⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2869,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z856,Z3945,Z856,Z856⟩,Z1516,Z2269⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1003,(R Z4022 u43 43),Z1003,Z1003⟩,Z1695,Z2377⟩,⟨⟨Z532,Z3378,Z532,Z532⟩,⟨(R u32 Z1181 32),Z4114,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1851,Z2487⟩,⟨⟨(R u70 Z673 70),Z3746,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1386 32),Z2034,Z2692⟩⟩,⟨⟨⟨Z163,Z2898,Z163,Z163⟩,⟨Z889,Z3963,Z889,Z889⟩,(R u32 Z1541 32),(R Z2301 u173 173)⟩,⟨⟨(R u65 Z405 65),Z3231,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),Z4041,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1727,Z2409⟩,⟨⟨Z567,Z3441,Z567,Z567⟩,⟨(R u57 Z1234 57),Z4136,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1915 6),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 Z706 7),Z3866,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,(R u57 Z2081 57),Z2753⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z929,Z3983,Z929,Z929⟩,Z1578,Z2334⟩,⟨⟨Z451,(R Z3261 u125 125),Z451,Z451⟩,⟨(R u70 Z1100 70),Z4062,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1774,Z2431⟩,⟨⟨(R Z602 u5 5),Z3519,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1307,Z4165,Z1307,Z1307⟩,(R u70 Z1951 70),(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨(R u32 Z751 32),Z3906,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1453 u157 157),Z2161,(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2830 u53 53),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z809 1),Z3932,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1491,Z2256⟩,⟨⟨(R u71 Z309 71),(R u57 Z3112 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z989,Z4009,Z989,Z989⟩,(R u1 Z1647 1),Z2361⟩,⟨⟨Z506,Z3323,Z506,Z506⟩,⟨(R u71 Z1152 71),Z4088,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1836,Z2473⟩,⟨⟨(R u6 Z642 6),Z3642,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1369 u89 89),(R u71 Z2003 71),Z2664⟩⟩,⟨⟨⟨Z88,(R (R Z2884 u64 64) u184 184),Z88,Z88⟩,⟨Z866,Z3949,Z866,Z866⟩,(R Z1528 u96 96),Z2274⟩,⟨⟨(R u1 Z370 1),Z3200,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z4028,Z1032,Z1032⟩,Z1701,Z2381⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3385,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1196,Z4120,Z1196,Z1196⟩,Z1879,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u70 Z679 70),Z3754,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1390,Z2045,(R Z2696 u115 115)⟩⟩,⟨⟨⟨Z189,Z2906,Z189,Z189⟩,⟨Z896,Z3971,Z896,Z896⟩,Z1546,Z2311⟩,⟨⟨Z425,(R (R (R Z3236 u59 59) u64 64) u191 191),Z425,Z425⟩,⟨(R u6 Z1071 6),Z4047,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1736,Z2413⟩,⟨⟨Z572,Z3469,Z572,Z572⟩,⟨Z1271,Z4140,Z1271,Z1271⟩,(R u6 Z1923 6),Z2583⟩,⟨⟨(R u71 Z721 71),Z3871,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1424 u96 96),Z2122,Z2767⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u123 (R u121 Z3037 121) 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z949 u115 115),Z3987,(R Z949 u115 115),(R Z949 u115 115)⟩,(R Z1583 u96 96),Z2339⟩,⟨⟨Z459,Z3295,Z459,Z459⟩,⟨Z1110,(R Z4067 u43 43),Z1110,Z1110⟩,(R Z1796 u115 115),Z2435⟩,⟨⟨Z612,Z3545,Z612,Z612⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1965 7),(R u51 Z2648 51)⟩,⟨⟨Z761,Z3910,Z761,Z761⟩,Z1462,(R (R Z2167 u105 105) u122 122),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2840,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z824 65),Z3936,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1496 32),Z2261⟩,⟨⟨(R u71 Z313 71),(R Z3129 u53 53),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z994,Z4013,Z994,Z994⟩,(R u1 Z1655 1),Z2366⟩,⟨⟨Z513,Z3328,Z513,Z513⟩,⟨Z1158,Z4104,Z1158,Z1158⟩,Z1840,Z2478⟩,⟨⟨(R u6 Z650 6),Z3661,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1378,Z2016,Z2684⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2888,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z873,Z3955,Z873,Z873⟩,(R Z1533 u96 96),Z2280⟩,⟨⟨(R u1 Z379 1),(R (R Z3207 u122 122) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1039 117),Z4032,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1710,Z2386⟩,⟨⟨Z556,Z3412,Z556,Z556⟩,⟨(R Z1214 u96 96),(R Z4124 u43 43),(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u117 Z1886 117),Z2548⟩,⟨⟨(R u7 Z691 7),Z3811,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1394 32),Z2054,(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2910,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u51 Z905 51),Z3975,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1552,(R Z2326 u125 125)⟩,⟨⟨Z434,(R u123 Z3244 123),Z434,Z434⟩,⟨(R u6 Z1077 6),Z4052,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1744,Z2418⟩,⟨⟨Z577,Z3489,Z577,Z577⟩,⟨Z1280,Z4146,Z1280,Z1280⟩,(R u70 Z1938 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z729 71),Z3897,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1431,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3052,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z957,Z3993,Z957,Z957⟩,(R u32 Z1589 32),Z2343⟩,⟨⟨Z468,Z3304,Z468,Z468⟩,⟨(R u7 Z1120 7),Z4073,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1800,Z2450⟩,⟨⟨Z619,Z3550,Z619,Z619⟩,Z1322,(R u7 Z1973 7),(R u51 Z2652 51)⟩,⟨⟨(R Z786 u96 96),Z3916,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1478 u125 125),Z2203,Z2794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u51 Z2811 51),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z795 1),Z3921,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1483 32),(R Z2218 u105 105)⟩,⟨⟨(R u7 Z296 7),(R u123 Z3087 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z977 u148 148),Z3998,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2353⟩,⟨⟨Z480,(R Z3315 u96 96),Z480,Z480⟩,⟨(R u7 Z1130 7),Z4079,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1821 u44 44) u164 164),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z630 u69 69),Z3602,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1988 71),(R u51 Z2657 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2859,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z849,Z3942,Z849,Z849⟩,Z1512,Z2266⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3178,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1000,Z4018,Z1000,Z1000⟩,(R u65 Z1679 65),Z2372⟩,⟨⟨Z526,Z3373,Z526,Z526⟩,⟨(R u32 Z1174 32),Z4111,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1848,Z2484⟩,⟨⟨(R u70 Z667 70),Z3696,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1383,Z2025,Z2689⟩⟩,⟨⟨⟨Z141,Z2893,Z141,Z141⟩,⟨Z882,(R Z3960 u43 43),Z882,Z882⟩,(R u32 Z1538 32),(R Z2298 u173 173)⟩,⟨⟨(R Z391 u137 137),Z3225,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1051 u69 69),(R Z4038 u43 43),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1722,(R Z2404 u43 43)⟩,⟨⟨Z564,Z3424,Z564,Z564⟩,⟨(R u57 Z1229 57),(R Z4131 u43 43),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1900 u69 69),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z701 7),Z3824,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1411,(R u57 Z2070 57),(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2926 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z919,Z3980,Z919,Z919⟩,Z1573,Z2331⟩,⟨⟨Z446,(R u123 Z3255 123),Z446,Z446⟩,⟨(R u70 Z1095 70),Z4059,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u51 Z1758 51),Z2424⟩,⟨⟨Z596,Z3501,Z596,Z596⟩,⟨(R (R Z1294 u58 58) u154 154),Z4162,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R u70 Z1947 70),(R u51 Z2610 51)⟩,⟨⟨(R u32 Z745 32),Z3903,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1450 u157 157),Z2154,(R u117 Z2782 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2815,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z804 1),Z3925,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1487,Z2253⟩,⟨⟨(R u71 Z302 71),(R Z3104 u122 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z985,Z4002,Z985,Z985⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2358⟩,⟨⟨Z501,Z3319,Z501,Z501⟩,⟨(R u71 Z1146 71),Z4083,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1828,Z2468⟩,⟨⟨(R u6 Z635 6),Z3633,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u123 Z1357 123),(R u71 Z1999 71),Z2661⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2875,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z858,Z3946,Z858,Z858⟩,Z1517,Z2270⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1004,Z4023,Z1004,Z1004⟩,Z1696,Z2378⟩,⟨⟨Z538,Z3380,Z538,Z538⟩,⟨Z1186,Z4115,Z1186,Z1186⟩,Z1852,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u70 Z674 70),Z3749,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1387 32),Z2035,Z2693⟩⟩,⟨⟨⟨Z164,Z2899,Z164,Z164⟩,⟨Z892,Z3964,Z892,Z892⟩,(R u32 Z1543 32),(R Z2302 u173 173)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1065 6),Z4044,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1730,Z2410⟩,⟨⟨Z568,Z3443,Z568,Z568⟩,⟨(R u57 Z1235 57),Z4137,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1918 6),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z714 71),Z3867,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,(R u57 Z2083 57),Z2764⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u123 (R u121 Z3026 121) 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z935,Z3984,Z935,Z935⟩,Z1579,Z2335⟩,⟨⟨Z453,Z3291,Z453,Z453⟩,⟨(R u70 Z1102 70),Z4063,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1777,Z2432⟩,⟨⟨Z607,Z3521,Z607,Z607⟩,⟨Z1309,Z4166,Z1309,Z1309⟩,Z1952,(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨Z752,Z3907,Z752,Z752⟩,(R Z1454 u157 157),(R (R Z2164 u105 105) u122 122),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u117 Z2834 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z811 1),Z3933,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1492 32),Z2258⟩,⟨⟨(R u71 Z310 71),(R u57 Z3117 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z990,Z4010,Z990,Z990⟩,(R u1 Z1649 1),Z2362⟩,⟨⟨Z507,Z3324,Z507,Z507⟩,⟨(R u71 Z1153 71),Z4089,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1837,Z2475⟩,⟨⟨(R u6 Z644 6),Z3644,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,(R u71 Z2004 71),Z2665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2885 u64 64) u184 184),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z868,Z3950,Z868,Z868⟩,(R Z1529 u96 96),Z2275⟩,⟨⟨(R u1 Z373 1),Z3204,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u117 Z1034 117),Z4029,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1704,Z2382⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3386,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1202,Z4121,Z1202,Z1202⟩,(R u117 Z1881 117),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z682,Z3756,Z682,Z682⟩,Z1391,Z2048,(R Z2697 u115 115)⟩⟩,⟨⟨⟨Z190,Z2907,Z190,Z190⟩,⟨Z898,Z3972,Z898,Z898⟩,Z1547,Z2317⟩,⟨⟨Z428,(R (R Z3237 u59 59) u191 191),Z428,Z428⟩,⟨(R u6 Z1073 6),Z4048,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1741,Z2414⟩,⟨⟨Z574,Z3470,Z574,Z574⟩,⟨Z1274,Z4143,Z1274,Z1274⟩,(R u6 Z1924 6),Z2586⟩,⟨⟨(R u71 Z723 71),Z3872,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1426 u96 96),Z2124,Z2768⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u123 (R u121 Z3038 121) 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z950 u115 115),Z3988,(R Z950 u115 115),(R Z950 u115 115)⟩,(R Z1584 u96 96),Z2340⟩,⟨⟨Z460,Z3298,Z460,Z460⟩,⟨(R u7 Z1113 7),Z4068,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1797 u115 115),Z2437⟩,⟨⟨Z613,Z3546,Z613,Z613⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1967 7),(R u51 Z2649 51)⟩,⟨⟨Z769,Z3911,Z769,Z769⟩,Z1468,(R (R Z2168 u105 105) u122 122),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2841,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z830 65),Z3937,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1497 32),Z2262⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3158,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z995,Z4014,Z995,Z995⟩,(R u1 Z1656 1),Z2367⟩,⟨⟨Z521,Z3351,Z521,Z521⟩,⟨Z1163,Z4105,Z1163,Z1163⟩,Z1841,Z2480⟩,⟨⟨(R u6 Z651 6),Z3665,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1379,Z2017,Z2685⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2889,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z875,Z3956,Z875,Z875⟩,Z1534,Z2281⟩,⟨⟨(R u1 Z382 1),(R Z3208 u125 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1041,Z4033,Z1041,Z1041⟩,Z1715,Z2390⟩,⟨⟨Z559,Z3413,Z559,Z559⟩,⟨(R u57 Z1220 57),(R Z4125 u43 43),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1889,Z2551⟩,⟨⟨(R u7 Z694 7),Z3813,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1395,Z2059,(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2911,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u51 Z907 51),Z3976,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1553,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z437,Z3245,Z437,Z437⟩,⟨(R u70 Z1086 70),(R Z4053 u43 43),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1745,Z2419⟩,⟨⟨Z578,Z3491,Z578,Z578⟩,⟨Z1286,Z4149,Z1286,Z1286⟩,(R u70 Z1940 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z730 71),Z3899,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1432,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u123 Z3083 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z963,Z3994,Z963,Z963⟩,(R u32 Z1590 32),Z2345⟩,⟨⟨Z469,Z3307,Z469,Z469⟩,⟨(R u7 Z1124 7),Z4074,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1803,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z622,Z3553,Z622,Z622⟩,Z1336,(R u7 Z1974 7),(R u51 Z2653 51)⟩,⟨⟨(R Z789 u96 96),Z3917,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R Z1479 u89 89) u125 125),(R u123 Z2206 123),Z2796⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464939 ok2464939)
