import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16912523388) (lf 286739) (lf 286739)) (lf 56628003266595) (lf 97926090784102505085681668) (lf 1062977070777794724)) (node (node (lf 1302673) (lf 1032209) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 7315497035) (lf 139104396091565)) (node (node (lf 252215324504653832) (lf 15705047104) (lf 252215324504653832) (lf 252215324504653832)) (lf 1368215) (lf 50583239688212) (lf 139104060407996)) (node (node (lf 14966595743) (lf 1917054) (lf 14966595743) (lf 14966595743)) (lf 106115557138589) (lf 139103322218701) (lf 3178821))) (node (node (node (lf 172037) (lf 1106006) (lf 172037) (lf 172037)) (lf 97318121824421) (lf 8412670172896167501956) (lf 62129454227529)) (node (node (lf 1319057) (lf 102265856147496) (lf 1319057) (lf 1319057)) (lf 8781505959783715651750) (lf 15906480325) (lf 132507192090831)) (node (node (lf 7969822190145161576584) (lf 14227783764) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953526441) (lf 123709622493337) (lf 3187075)) (node (lf 53330676293657) (lf 96114251527134608856825886) (lf 52232909938767) (lf 3342685))) (node (node (node (lf 40134926082057) (lf 10200743953) (lf 40134926082057) (lf 40134926082057)) (lf 102816082665643) (lf 468418346611163204) (lf 131407546245323)) (node (node (lf 46731190542357) (lf 109963242962996) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833321) (lf 14966972615) (lf 132507192074417)) (node (node (lf 981871590655615122) (lf 983126) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466222637210) (lf 120960977551514) (lf 3162383)) (node (lf 11208532131) (lf 292768064398032928) (lf 53332622934048) (lf 1089553))) (node (node (node (lf 1417361) (lf 14630469649) (lf 1417361) (lf 1417361)) (lf 7315267629) (lf 8560262142083443753096) (lf 13429734148748914294828)) (node (node (lf 7822230220957683957892) (lf 119859250413626) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447589) (lf 123709085573321) (lf 1040475)) (node (node (lf 14832378013) (lf 138553498501216) (lf 14832378013) (lf 14832378013)) (lf 68723839311901) (lf 105180088500219139439820828) (lf 3277089)) (node (lf 125905424130211) (lf 9445602263833815416992) (lf 9445746396616225063072) (lf 704517)))) (node (node (node (node (lf 1204357) (lf 1105937) (lf 1204357) (lf 1204357)) (lf 11745435815) (lf 125907571876035) (lf 57181517430822)) (node (node (lf 1433735) (lf 102264782405656) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 6241755205) (lf 9298226494919463764140)) (node (node (lf 119307280507029) (lf 12885934144) (lf 119307280507029) (lf 119307280507029)) (lf 35737953542169) (lf 120960776315076) (lf 8523604031)) (node (node (lf 12819095703) (lf 16912449656) (lf 12819095703) (lf 12819095703)) (lf 139100905971885) (lf 8265136760400524181660) (lf 3211591))) (node (node (node (lf 1220741) (lf 15301927012) (lf 1220741) (lf 1220741)) (lf 128104984289445) (lf 47834058006599) (lf 66528037642313)) (node (node (lf 1543675923) (lf 11274993704) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 5436465223) (lf 131957436039342)) (node (node (lf 10404369013426501156891) (lf 14227914836) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115288703129) (lf 123159866671256) (lf 3326211)) (node (lf 123705863954585) (lf 106115691405471) (lf 69825364418591) (lf 3195245))) (node (node (node (lf 110512261243017) (lf 12080021521) (lf 110512261243017) (lf 110512261243017)) (lf 129205167038635) (lf 128106595147973) (lf 130857723322538)) (node (node (lf 83418980732527781374738436) (lf 123157382692916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8855234388183685070992) (lf 1712209) (lf 141303419314385)) (node (node (lf 2214830101) (lf 125358956118106) (lf 2214830101) (lf 2214830101)) (lf 1548349) (lf 53332555817037) (lf 3293455)) (node (lf 1351717) (lf 106115691389105) (lf 123710025179345) (lf 11274616837))) (node (node (node (lf 1679493) (lf 15301640209) (lf 1679493) (lf 1679493)) (lf 11879686315) (lf 120410416455883) (lf 139104396091627)) (node (node (lf 47830836371475) (lf 15704997946) (lf 47830836371475) (lf 47830836371475)) (lf 846777897163456660) (lf 132505178579145) (lf 2072701)) (node (node (lf 8117414157133615939732) (lf 131956697071716) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95509714830349899919622172) (lf 123709890978005) (lf 3227943)) (node (lf 99517413531813) (lf 13356277955) (lf 59380608049188) (lf 15033475168)))) (node (node (node (node (lf 1335431) (lf 11275395112) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 117111747322053) (lf 57731273498697)) (node (node (lf 1695919) (lf 119856968712216) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 14027432139) (lf 62129856897103)) (node (node (lf 101715631349909) (lf 123158724870216) (lf 101715631349909) (lf 101715631349909)) (lf 66524279119897) (lf 120960574849172) (lf 141304224686273)) (node (lf 1318945) (lf 9298023808193998979228) (lf 53332690034767) (lf 3178833))) (node (node (node (lf 188423) (lf 1917063) (lf 188423) (lf 188423)) (lf 6789194545579406164104) (lf 56630687948871) (lf 132506789388489)) (node (node (lf 10403111059) (lf 11275124776) (lf 10403111059) (lf 10403111059)) (lf 91880723694654925561987088) (lf 7449731143) (lf 62129856716849)) (node (node (lf 102814874558611) (lf 138552693194836) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 6241869851) (lf 3227913)) (node (lf 123708011454621) (lf 12819325087) (lf 123710025195679) (lf 3342703))) (node (node (node (lf 368657) (lf 12885426193) (lf 368657) (lf 368657)) (lf 129205167022243) (lf 128107668906181) (lf 1941613)) (node (node (lf 117108525670547) (lf 131953475846196) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 62128917192783) (lf 9445818464107210014896)) (node (node (lf 6241361941) (lf 14630715482) (lf 6241361941) (lf 6241361941)) (lf 68723839311931) (lf 68725718605909) (lf 3227925)) (node (lf 55528894275619) (lf 106115557105825) (lf 141302345490593) (lf 12482723845))) (node (node (node (lf 918828892453732484) (lf 1916945) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686309) (lf 129207314784459) (lf 130307900350669)) (node (node (lf 10671562903) (lf 12483280954) (lf 10671562903) (lf 10671562903)) (lf 103366241058964) (lf 8855378520966094717072) (lf 68726725247036)) (node (node (lf 6375612447) (lf 1917030) (lf 6375612447) (lf 6375612447)) (lf 106115557187741) (lf 121510733455565) (lf 3211569)) (node (lf 6641602578041397330052) (lf 1613893) (lf 130307766132933) (lf 1089638)))) (node (node (node (node (lf 1597603) (lf 12886007872) (lf 1597603) (lf 1597603)) (lf 3837174995301750325284) (lf 7822338331541218279556) (lf 62129454243881)) (node (node (lf 270353) (lf 10201530392) (lf 270353) (lf 270353)) (lf 16040452267) (lf 14027432133) (lf 69826438291535)) (node (node (lf 119309428072601) (lf 131954818023496) (lf 119309428072601) (lf 119309428072601)) (lf 66524279021593) (lf 6308945942) (lf 141304157569216)) (node (lf 53330676293663) (lf 69823350956091) (lf 69825498701911) (lf 3342673))) (node (node (node (lf 1237127) (lf 16912449543) (lf 1237127) (lf 1237127)) (lf 8560118009301034107016) (lf 109964519030918) (lf 131957033566408)) (node (node (lf 46730922074131) (lf 138549740404776) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783081) (lf 16040730831) (lf 508967238012370992)) (node (node (lf 120407194820755) (lf 15301640278) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559963) (lf 122610245001371) (lf 3244301)) (node (lf 8265006124671624773776) (lf 35738356260897) (lf 53332690051153) (lf 3219847))) (node (node (node (lf 630813) (lf 14227767313) (lf 630813) (lf 630813)) (lf 1053944579064422562) (lf 7969930299079227113608) (lf 68727060930637)) (node (node (lf 117110136316053) (lf 105565599039546) (lf 117110136316053) (lf 117110136316053)) (lf 32989107363860) (lf 62128917192777) (lf 9445818463007429755056)) (node (node (lf 12684861595) (lf 15033221216) (lf 12684861595) (lf 12684861595)) (lf 35738221977645) (lf 53332555767837) (lf 3277079)) (node (lf 55528894341157) (lf 9445602264933595545776) (lf 8302034753247350751392) (lf 13422362629))) (node (node (node (lf 385055) (lf 983057) (lf 385055) (lf 385055)) (lf 15906218149) (lf 129207314768067) (lf 139104396091621)) (node (node (lf 13745439023113) (lf 119859653066816) (lf 13745439023113) (lf 13745439023113)) (lf 1515687) (lf 51132995510293) (lf 139104127525053)) (node (node (lf 6375858207) (lf 1032294) (lf 6375858207) (lf 6375858207)) (lf 139100906021045) (lf 139103053766813) (lf 3211583)) (node (lf 1368103) (lf 46734412161093) (lf 129757943210180) (lf 16107217008))))) (node (node (node (node (node (lf 548883) (lf 1032197) (lf 548883) (lf 548883)) (lf 10846892702916925472774) (lf 97926681079912863791333380) (lf 61029808136231)) (node (node (lf 1433745) (lf 1187966) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 5436448837) (lf 139104127590605)) (node (node (lf 252219172996694024) (lf 131954281152576) (lf 252219172996694024) (lf 252219172996694024)) (lf 104465954029718) (lf 121510599237829) (lf 1153060608667254972)) (node (node (lf 10671579287) (lf 16107110512) (lf 10671579287) (lf 10671579287)) (lf 139101174472885) (lf 139103322218653) (lf 3227973))) (node (node (node (lf 303109) (lf 14630838362) (lf 303109) (lf 303109)) (lf 92919941079177) (lf 1630279) (lf 62129454227497)) (node (node (lf 1450129) (lf 105564391079976) (lf 1450129) (lf 1450129)) (lf 1450033) (lf 15906611405) (lf 132507192090799)) (node (node (lf 7969822190145161560200) (lf 119860995244116) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953526425) (lf 119311307448473) (lf 3195139)) (node (lf 87045020344130017658339344) (lf 11732696719070832476190) (lf 69825364451415) (lf 3162463))) (node (node (node (lf 79790579942186610048679940) (lf 10201735192) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129204361732267) (lf 468414498119122952) (lf 130307900137643)) (node (node (lf 46732801155093) (lf 116560312827956) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607917) (lf 16040714439) (lf 141303419347177)) (node (node (lf 981886983952629915) (lf 16912449622) (lf 981886983952629915) (lf 981886983952629915)) (lf 855787295844155546) (lf 122060489179290) (lf 3211535)) (node (lf 11476967587) (lf 292766964886405152) (lf 53332622835744) (lf 1187973))) (node (node (node (lf 1679505) (lf 14630920282) (lf 1679505) (lf 1679505)) (lf 4094009381) (lf 1486237360290627659) (lf 13429788193594314162220)) (node (node (lf 1237015) (lf 123157785346106) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 132505178595529) (lf 1040443)) (node (node (lf 12684861589) (lf 15033417824) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 105181121531399715726983196) (lf 3227941)) (node (lf 99517413499043) (lf 1597507) (lf 1876069) (lf 1089622)))) (node (node (node (node (lf 1335429) (lf 1187975) (lf 1335429) (lf 1335429)) (lf 11745419427) (lf 117111747289283) (lf 1908841)) (node (node (lf 1695879) (lf 105563317338136) (lf 1695879) (lf 1695879)) (lf 7449600047) (lf 7315497029) (lf 9298240007367613317292)) (node (node (lf 88520954929289) (lf 116561655005256) (lf 88520954929289) (lf 88520954929289)) (lf 66524816023605) (lf 990910679573102740) (lf 69826438225983)) (node (node (lf 14966579351) (lf 1032312) (lf 14966579351) (lf 14966579351)) (lf 139100905971869) (lf 9298167940976408625308) (lf 3227975))) (node (node (node (lf 1351813) (lf 835591) (lf 1351813) (lf 1351813)) (lf 128105521160357) (lf 56630151028807) (lf 66528037642281)) (node (node (lf 14295127719955) (lf 119858042454056) (lf 14295127719955) (lf 14295127719955)) (lf 35737416605737) (lf 6376005711) (lf 1974385)) (node (node (lf 87421711769747) (lf 15705210964) (lf 87421711769747) (lf 87421711769747)) (lf 101716973658265) (lf 119311240331416) (lf 3350935)) (node (lf 123708011454623) (lf 12953575599) (lf 105784551419033653416149022) (lf 3309933))) (node (node (node (lf 7379382255801213173892) (lf 12080783412) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102816082649251) (lf 128107668906183) (lf 1071986469458493610)) (node (node (lf 86321931657363) (lf 125356405981236) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827497320592) (lf 53331750412365) (lf 141303419314353)) (node (node (lf 4093911069) (lf 14630568026) (lf 4093911069) (lf 4093911069)) (lf 35738222026805) (lf 68725987057755) (lf 3326223)) (node (lf 29139809902627) (lf 141300197744825) (lf 141302345490649) (lf 11275378728))) (node (node (node (lf 1417373) (lf 15302008932) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 129206509478091) (lf 132507057873101)) (node (node (lf 10256524826167014998022) (lf 131953878499386) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103366442524836) (lf 132506252353741) (lf 8389501021)) (node (node (lf 1302559) (lf 15301804132) (lf 1302559) (lf 1302559)) (lf 95509714816837451367415836) (lf 123709890977997) (lf 3309863)) (node (lf 125905692598437) (lf 13624713411) (lf 57181383196708) (lf 15301640197)))) (node (node (node (node (lf 1597575) (lf 12080701492) (lf 1597575) (lf 1597575)) (lf 22542605918217) (lf 125907840344261) (lf 57731273498665)) (node (node (lf 927837191354318982) (lf 125354526933016) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040468655) (lf 13758980293) (lf 62129856897071)) (node (node (lf 119307817394325) (lf 125357748158536) (lf 119307817394325) (lf 119307817394325)) (lf 35737953443865) (lf 990910679573102740) (lf 141304224555201)) (node (lf 53328528793629) (lf 1564735) (lf 69825498701915) (lf 3211601))) (node (node (node (lf 319495) (lf 16107044871) (lf 319495) (lf 319495)) (lf 8560118009301034123428) (lf 98530627489893313900199942) (lf 132506789388457)) (node (node (lf 84672462880915) (lf 15704850472) (lf 84672462880915) (lf 84672462880915)) (lf 91882494582086001678942224) (lf 7449862223) (lf 62129722499121)) (node (node (lf 120407060603027) (lf 14228111444) (lf 120407060603027) (lf 120407060603027)) (lf 4094124075) (lf 122610379350219) (lf 3326217)) (node (lf 123708011454617) (lf 864796144299262110) (lf 123160269275294) (lf 3252619))) (node (node (node (lf 630801) (lf 12886089792) (lf 630801) (lf 630801)) (lf 837765199746654370) (lf 128106595131529) (lf 68727060930661)) (node (node (lf 117110136283283) (lf 12080578612) (lf 117110136283283) (lf 117110136283283)) (lf 31339638464533) (lf 53331750395977) (lf 8892402629997261095088)) (node (node (lf 6241624093) (lf 138553095848026) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 51133398294557) (lf 3162391)) (node (lf 29140078370853) (lf 141300197728433) (lf 141302345441489) (lf 12483338298))) (node (node (node (lf 253969) (lf 1917073) (lf 253969) (lf 253969)) (lf 12685025453) (lf 120410416439491) (lf 130307900350637)) (node (node (lf 10671546515) (lf 109964048269376) (lf 10671546515) (lf 10671546515)) (lf 846777897163456660) (lf 8855446076609906966672) (lf 141304224653533)) (node (node (lf 6375596059) (lf 16107044966) (lf 6375596059) (lf 6375596059)) (lf 139101174472891) (lf 139103053766869) (lf 3309873)) (node (lf 8412490009117514285188) (lf 55530236715075) (lf 130307766132901) (lf 1916933)))) (node (node (node (node (lf 873787397950718084) (lf 13422878792) (lf 873787397950718084) (lf 873787397950718084)) (lf 3837174991453258285064) (lf 8412634141899923931268) (lf 66527500755017)) (node (node (lf 401425) (lf 138548666662936) (lf 401425) (lf 401425)) (lf 12819226791) (lf 14832771277) (lf 69826438291503)) (node (node (lf 6789122479188201341064) (lf 13422755912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953526453) (lf 5839044630) (lf 141304157438144)) (node (lf 35736342732825) (lf 69823350956079) (lf 53332690001951) (lf 3195229))) (node (node (node (lf 1368199) (lf 16912539772) (lf 1368199) (lf 1368199)) (lf 1400875) (lf 113263053914246) (lf 131957033566376)) (node (node (lf 46731190509587) (lf 11275321384) (lf 46731190509587) (lf 46731190509587)) (lf 132503030849705) (lf 13893198023) (lf 508966138500743216)) (node (node (lf 120409073901723) (lf 835670) (lf 120409073901723) (lf 120409073901723)) (lf 103916399583387) (lf 122060556427466) (lf 3260685)) (node (lf 1335331) (lf 35738356162593) (lf 53332690051105) (lf 3342715))) (node (node (node (lf 630829) (lf 14228267092) (lf 630829) (lf 630829)) (lf 1417261) (lf 8560226109437932765320) (lf 68727060930605)) (node (node (lf 117110136348821) (lf 109963645616186) (lf 117110136348821) (lf 117110136348821)) (lf 30789882642452) (lf 101553310987325458780586000) (lf 1040509)) (node (node (lf 14832345243) (lf 15705309280) (lf 14832345243) (lf 14832345243)) (lf 35738221977629) (lf 68725987057741) (lf 3162395)) (node (lf 88253503491431971867082756) (lf 9445602264933595545760) (lf 9445746397716005191840) (lf 13422862408))) (node (node (node (lf 647199) (lf 1187960) (lf 647199) (lf 647199)) (lf 15906349229) (lf 981897982156300482) (lf 132507057823949)) (node (node (lf 18143619768329) (lf 123158187999296) (lf 18143619768329) (lf 18143619768329)) (lf 12819161239) (lf 6174711876) (lf 140754468831452)) (node (node (lf 10805829787) (lf 16108044400) (lf 10805829787) (lf 10805829787)) (lf 139100906021037) (lf 123709890928845) (lf 3277119)) (node (lf 25841275035683) (lf 55530505183301) (lf 129757943210148) (lf 983045))))) (node (node (node (node (node (lf 548899) (lf 1089662) (lf 548899) (lf 548899)) (lf 96218610196643) (lf 112713432342723) (lf 60480119693382)) (node (node (lf 1695889) (lf 92369177608216) (lf 1695889) (lf 1695889)) (lf 7449485359) (lf 6241787981) (lf 139104127590573)) (node (node (lf 252219172996677640) (lf 12885884992) (lf 252219172996677640) (lf 252219172996677640)) (lf 1515577) (lf 119311307415701) (lf 8523735135)) (node (node (lf 12819095707) (lf 138554572243056) (lf 12819095707) (lf 12819095707)) (lf 139101174472877) (lf 139103053717709) (lf 3342661))) (node (node (node (lf 565253) (lf 15033491552) (lf 565253) (lf 565253)) (lf 128104447402149) (lf 47833655337027) (lf 66527500738633)) (node (node (lf 1712273) (lf 109962437656616) (lf 1712273) (lf 1712273)) (lf 35737416622121) (lf 8707854109071898132676) (lf 131957436268750)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 12416524441) (lf 123709622395033) (lf 3219847)) (node (lf 87046200935750735069642768) (lf 12953575611) (lf 52232909938719) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 11274616849) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102815948431523) (lf 468418346611163144) (lf 131407411765419)) (node (node (lf 46732801187861) (lf 12080300084) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607913) (lf 16040845519) (lf 132507057856721)) (node (node (lf 981886983952621714) (lf 1032278) (lf 981886983952621714) (lf 981886983952621714)) (lf 103366643761306) (lf 1810525) (lf 3244303)) (node (lf 11476983971) (lf 106115691421873) (lf 53332488618016) (lf 10200743941))) (node (node (node (lf 1286277) (lf 15033171985) (lf 1286277) (lf 1286277)) (lf 7315234853) (lf 1486237360290619458) (lf 13429788191944442740780)) (node (node (lf 47830433718291) (lf 125356808634426) (lf 47830433718291) (lf 47830433718291)) (lf 101716973625493) (lf 132506252353743) (lf 745531)) (node (node (lf 14832345237) (lf 15301656676) (lf 14832345237) (lf 14832345237)) (lf 68723570810909) (lf 105181121531399715726917660) (lf 3162407)) (node (lf 125905692565667) (lf 4765294659) (lf 59930162274341) (lf 14630469637)))) (node (node (node (node (lf 1597573) (lf 10201653272) (lf 1597573) (lf 1597573)) (lf 783718705347707014) (lf 125907840311491) (lf 62129454243941)) (node (node (lf 1433759) (lf 116558433779736) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 7315628109) (lf 1957999)) (node (node (lf 119307817394327) (lf 13422477384) (lf 119307817394327) (lf 119307817394327)) (lf 31339638497305) (lf 120960776315028) (lf 69826371108926)) (node (node (lf 14966841503) (lf 16912466044) (lf 14966841503) (lf 14966841503)) (lf 7084401006900703232156) (lf 1826911) (lf 3195211))) (node (node (node (lf 1613957) (lf 1106022) (lf 1613957) (lf 1613957)) (lf 128104447385737) (lf 56630687899719) (lf 62129453998121)) (node (node (lf 10134659219) (lf 123156577386536) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 7449747535) (lf 62129856946257)) (node (node (lf 102815008792731) (lf 131955623329876) (lf 102815008792731) (lf 102815008792731)) (lf 106115288604825) (lf 123159866572952) (lf 3178761)) (node (lf 106113677893785) (lf 12953575583) (lf 105785658228184424664121374) (lf 3342701))) (node (node (node (lf 7379454313395251101828) (lf 12482723857) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129204361715875) (lf 119311039013061) (lf 129758144315562)) (node (node (lf 99516071190675) (lf 12080431156) (lf 99516071190675) (lf 99516071190675)) (lf 8855301943827497287824) (lf 53331750412361) (lf 141303419117745)) (node (node (lf 6241394717) (lf 15705260122) (lf 6241394717) (lf 6241394717)) (lf 35738222026797) (lf 53332555816989) (lf 3178773)) (node (lf 55528088969251) (lf 141300197744801) (lf 141302345490641) (lf 12080021509))) (node (node (node (lf 1679517) (lf 835601) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 120410282221763) (lf 132507057873069)) (node (node (lf 10256777031044682629126) (lf 12483231802) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103366442524820) (lf 132506252353737) (lf 8389500989)) (node (node (lf 2214846487) (lf 138553766936676) (lf 2214846487) (lf 2214846487)) (lf 106115557187765) (lf 139103322218715) (lf 3195179)) (node (lf 125906229469349) (lf 13624729795) (lf 59380406452260) (lf 15301910628)))) (node (node (node (node (lf 1335443) (lf 12482723847) (lf 1335443) (lf 1335443)) (lf 26940786663433) (lf 125908377215173) (lf 66528037642343)) (node (node (lf 1187857) (lf 15704719384) (lf 1187857) (lf 1187857)) (lf 11745452199) (lf 14832738507) (lf 69826572574799)) (node (node (lf 119307280490633) (lf 13422608456) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023593) (lf 52232641372183) (lf 141303419248833)) (node (lf 35736342749209) (lf 35738356244527) (lf 53332690034719) (lf 3244369))) (node (node (node (lf 581639) (lf 16107233392) (lf 581639) (lf 581639)) (lf 8560118005452542083208) (lf 98531217785703672605851654) (lf 128108474212521)) (node (node (lf 1220629) (lf 131952670539816) (lf 1220629) (lf 1220629)) (lf 97318524526761) (lf 14027448523) (lf 508967238281003088)) (node (node (lf 120409073885339) (lf 14630469718) (lf 120409073885339) (lf 120409073885339)) (lf 279256166205571098) (lf 122610379350171) (lf 3178765)) (node (lf 7084274890716363292816) (lf 1581121) (lf 122610177917086) (lf 3162491))) (node (node (node (lf 368645) (lf 13422362641) (lf 368645) (lf 368645)) (lf 1053937981860438178) (lf 128107668971721) (lf 62129722662989)) (node (node (lf 99516339658901) (lf 138550545711156) (lf 99516339658901) (lf 99516339658901)) (lf 33538661720085) (lf 62127843418185) (lf 9445818464107209818288)) (node (node (lf 10805813403) (lf 14630764634) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 53332555767885) (lf 3211543)) (node (lf 55528357437477) (lf 141300197728417) (lf 141302345441441) (lf 12885426181))) (node (node (node (lf 385041) (lf 16107044881) (lf 385041) (lf 385041)) (lf 15906250925) (lf 129206509461699) (lf 139104127639757)) (node (node (lf 711652314142883974) (lf 116561118134336) (lf 711652314142883974) (lf 711652314142883974)) (lf 12819308695) (lf 8855446076609772716176) (lf 141304224653501)) (node (node (lf 4228112407) (lf 983142) (lf 4228112407) (lf 4228112407)) (lf 103916399665325) (lf 121510733455517) (lf 3277117)) (node (lf 8412526040113556504708) (lf 46734412128323) (lf 128108474179749) (lf 1917061)))) (node (node (node (node (lf 1089541) (lf 14228185172) (lf 1089541) (lf 1089541)) (lf 3837174995301750325256) (lf 8412670170696942895236) (lf 66527500754985)) (node (node (lf 663569) (lf 10201579544) (lf 663569) (lf 663569)) (lf 16040452263) (lf 15906513101) (lf 13503584177088541343790)) (node (node (lf 7969714099905612644488) (lf 138551887888456) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416622761) (lf 51682885550102) (lf 141303352131776)) (node (lf 53328528777241) (lf 69823350956063) (lf 69825498701903) (lf 3244381))) (node (node (node (lf 1630343) (lf 1032199) (lf 1630343) (lf 1630343)) (lf 25841543503907) (lf 1646665) (lf 128108407095464)) (node (node (lf 46732801122323) (lf 102266661453876) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607919) (lf 14966972619) (lf 141303419363561)) (node (node (lf 120409073868947) (lf 1917014) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 122060556427418) (lf 3293453)) (node (lf 2617548835) (lf 292768064666533936) (lf 53332689952801) (lf 1089543))) (node (node (node (lf 9887797121271134814212) (lf 704529) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288703013) (lf 8560262138234951729288) (lf 68726792429645)) (node (node (lf 6641530511650192507012) (lf 116560715481146) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 32988905898004) (lf 101553901283135817486237712) (lf 1024091)) (node (node (lf 10805813397) (lf 131956428636256) (lf 10805813397) (lf 10805813397)) (lf 68723839311925) (lf 68725987057693) (lf 3178785)) (node (lf 95119098552483) (lf 9445602264933595480224) (lf 9445746397716005126304) (lf 14227767301))) (node (node (node (lf 647215) (lf 16912449553) (lf 647215) (lf 647215)) (lf 8707709976289488486564) (lf 1053955576194228418) (lf 132507057823917)) (node (node (lf 18143619751945) (lf 125357211287616) (lf 18143619751945) (lf 18143619751945)) (lf 1564839) (lf 6174711828) (lf 140754468831420)) (node (node (lf 10805829783) (lf 1917048) (lf 10805829783) (lf 10805829783)) (lf 139100906021021) (lf 139103322218709) (lf 3309887)) (node (lf 56627600613411) (lf 55531042054213) (lf 127558718357668) (lf 1089656))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1187847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11342766243) (lf 117111478853827) (lf 60480119693350)) (node (node (lf 1302663) (lf 98966247473176) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 7315529805) (lf 8855504637150434525356)) (node (node (lf 88520954929301) (lf 138551351017536) (lf 88520954929301) (lf 88520954929301)) (lf 35737953542185) (lf 121510330671253) (lf 8523735103)) (node (node (lf 14966579355) (lf 16107159664) (lf 14966579355) (lf 14966579355)) (lf 139101174472861) (lf 139103053717661) (lf 3162439))) (node (node (node (lf 1122437) (lf 15301640199) (lf 1122437) (lf 1122437)) (lf 128104984289447) (lf 56629748359235) (lf 66527500738601)) (node (node (lf 1204243) (lf 116559507521576) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 1695823) (lf 131957436268718)) (node (node (lf 32437673615379) (lf 125358553464916) (lf 32437673615379) (lf 32437673615379)) (lf 106115288703145) (lf 123159866671304) (lf 3227907)) (node (lf 106113677910169) (lf 106115691405487) (lf 69825364418639) (lf 3178861))) (node (node (node (lf 79791760605864921497911300) (lf 11275477032) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204227498147) (lf 468418346611146760) (lf 130857723322570)) (node (node (lf 83417800140907063963435012) (lf 119858847760436) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7084346957107568115856) (lf 8781650092566125297862) (lf 141303419347153)) (node (node (lf 1286173) (lf 123159932829786) (lf 1286173) (lf 1286173)) (lf 104466155389082) (lf 53332555817045) (lf 3260687)) (node (lf 93469629776035) (lf 141300197744829) (lf 141302345490653) (lf 10201636888))) (node (node (node (lf 1417349) (lf 15033573472) (lf 1417349) (lf 1417349)) (lf 7315365933) (lf 113813212455107) (lf 132507057873125)) (node (node (lf 47830836387863) (lf 12483084346) (lf 47830836387863) (lf 47830836387863)) (lf 103915996881045) (lf 123709085556937) (lf 1702429936700833850)) (node (node (lf 14832607389) (lf 15705342052) (lf 14832607389) (lf 14832607389)) (lf 95507501207548606221221916) (lf 105181121517887267174711324) (lf 3211559)) (node (lf 125906229436579) (lf 40686628405315) (lf 59380608049220) (lf 14630821978)))) (node (node (node (node (lf 1204359) (lf 11274616839) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 125908377182403) (lf 66527500755045)) (node (node (lf 1695903) (lf 10201251864) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 3984911095072614334532) (lf 69826572574823)) (node (node (lf 88520954912905) (lf 119860189937736) (lf 88520954912905) (lf 88520954912905)) (lf 66524279119913) (lf 118761551593620) (lf 141304224686305)) (node (lf 8191210140627843104918) (lf 9298023808194401632412) (lf 53332690034775) (lf 3244363))) (node (node (node (lf 73735) (lf 1916935) (lf 73735) (lf 73735)) (lf 128105521225897) (lf 56630687883331) (lf 66527500509225)) (node (node (lf 10403094675) (lf 125355600674856) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 6375989319) (lf 62129856946225)) (node (node (lf 120407194837147) (lf 14228062292) (lf 120407194837147) (lf 120407194837147)) (lf 864792845361676440) (lf 1794139) (lf 3211529)) (node (lf 123705863938201) (lf 12819325103) (lf 123710025195727) (lf 3285391))) (node (node (node (lf 237585) (lf 12483436602) (lf 237585) (lf 237585)) (lf 129205167055019) (lf 128107132035269) (lf 130857655943338)) (node (node (lf 117108257235091) (lf 15704948788) (lf 117108257235091) (lf 117108257235091)) (lf 8855301943827363070096) (lf 62127843434569) (lf 9445818464107210014928)) (node (node (lf 4093878293) (lf 131956025983066) (lf 4093878293) (lf 4093878293)) (lf 35738222026781) (lf 51133398294605) (lf 3195157)) (node (lf 55528357404707) (lf 141300197728441) (lf 123710025113761) (lf 12080685108))) (node (node (node (lf 1679533) (lf 1187942) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 129206375243971) (lf 139104127639781)) (node (node (lf 10268893331) (lf 138550948364346) (lf 10268893331) (lf 10268893331)) (lf 101167217803412) (lf 8265082710607389065360) (lf 8389369917)) (node (node (lf 4228128799) (lf 15301853284) (lf 4228128799) (lf 4228128799)) (lf 106115557187757) (lf 123709890977949) (lf 3178801)) (node (lf 125906229502117) (lf 111063963566275) (lf 486445941139210276) (lf 835589)))) (node (node (node (node (lf 1597587) (lf 12483354682) (lf 1597587) (lf 1597587)) (lf 26940786647049) (lf 125908377247941) (lf 62129454243913)) (node (node (lf 139273) (lf 131951596797976) (lf 139273) (lf 139273)) (lf 12819226795) (lf 15906480331) (lf 69826572574767)) (node (node (lf 119309428007061) (lf 15705112648) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023577) (lf 6308945990) (lf 141304157569248)) (node (lf 53328528793625) (lf 35738356244511) (lf 53332690001999) (lf 3260753))) (node (node (node (lf 1122439) (lf 1106040) (lf 1122439) (lf 1122439)) (lf 8560118009301034123400) (lf 113812943986883) (lf 132506789159081)) (node (node (lf 29138736029715) (lf 11275272232) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783085) (lf 14966989007) (lf 508967238281003056)) (node (node (lf 102815008776339) (lf 15033172054) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559979) (lf 121510733373595) (lf 3195149)) (node (lf 8264866511433774596240) (lf 35738356260913) (lf 1843297) (lf 3187075))) (node (node (node (lf 368669) (lf 13422960712) (lf 368669) (lf 368669)) (lf 1053944579064430763) (lf 8560262142083443769540) (lf 62129722662957)) (node (node (lf 117108525703317) (lf 12080627764) (lf 117108525703317) (lf 117108525703317)) (lf 32989107363876) (lf 62128917192781) (lf 9445818464106941382832)) (node (node (lf 10537361557) (lf 125359358771296) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 68725987057749) (lf 3227927)) (node (lf 55528894308389) (lf 7121298999747529801888) (lf 9445746397716005191888) (lf 12885991488))) (node (node (node (lf 647185) (lf 16107315312) (lf 647185) (lf 647185)) (lf 12684992677) (lf 129207314800843) (lf 139104127639725)) (node (node (lf 1253401) (lf 12885606464) (lf 1253401) (lf 1253401)) (lf 1564857) (lf 1744981) (lf 141304224522429)) (node (node (lf 6375596055) (lf 16912449638) (lf 6375596055) (lf 6375596055)) (lf 103916399665309) (lf 139103053766861) (lf 3309885)) (node (lf 8412526040113757855876) (lf 55531042021443) (lf 130307497435301) (lf 16107044869)))) (node (node (node (node (lf 73733) (lf 704519) (lf 73733) (lf 73733)) (lf 3837174995301750308872) (lf 8412670172895966150788) (lf 66528037642341)) (node (node (lf 1187977) (lf 98967321215016) (lf 1187977) (lf 1187977)) (lf 16040583343) (lf 14832738501) (lf 13503584176538181550126)) (node (node (lf 7969822186296669536392) (lf 13422805064) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622745) (lf 123709622493385) (lf 3162371)) (node (lf 53330676293661) (lf 11732417495893935505438) (lf 69825498701855) (lf 3277149))) (node (node (node (lf 1122313) (lf 1106046) (lf 1122313) (lf 1122313)) (lf 1342104577880981547) (lf 44535120437257) (lf 131957033337000)) (node (node (lf 29139004497941) (lf 105565196386356) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 16040714443) (lf 132507192074449)) (node (node (lf 837756402579759250) (lf 16107044950) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466222637226) (lf 999920078253801626) (lf 3326221)) (node (lf 23092294615075) (lf 292768064666533920) (lf 53332622934096) (lf 1187845))) (node (node (node (lf 1286289) (lf 1187926) (lf 1286289) (lf 1286289)) (lf 4094042157) (lf 8560262142083443769480) (lf 68726792429613)) (node (node (lf 7822122132367603810436) (lf 12482953274) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 270246767524872212) (lf 114912858317001) (lf 1024059)) (node (node (lf 12684894365) (lf 15033368672) (lf 12684894365) (lf 12684894365)) (lf 68723839311917) (lf 68725718556701) (lf 3211553)) (node (lf 99517145063587) (lf 9445602264933327044768) (lf 9445746397715736690848) (lf 14228168788))) (node (node (node (lf 9961593105864873607174) (lf 16912621692) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 1679437) (lf 139104396091597)) (node (node (lf 252219172996694036) (lf 12885737536) (lf 252219172996694036) (lf 252219172996694036)) (lf 1564823) (lf 5704810516) (lf 140754468700348)) (node (node (lf 12819112095) (lf 16913350780) (lf 12819112095) (lf 12819112095)) (lf 106115557138605) (lf 123709890928797) (lf 3350935)) (node (lf 56628003282983) (lf 55531042086981) (lf 129757741613220) (lf 16912449541))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4288423d90de217c55d857310b615b4433887b10d6201c04a85450c1e2b8429480f7047a13f430289f10c12146c28b82890152166c3ac423d90be108c55d85730ada15144338ae10a4e14a4435885b014a027c571885309f60fc41ff845b09fa220c05a886b085e10c407b80a1013e166428c85bf0b82038c0548199033e046c11e83250c7508f621e8807012a1efc355863709ba211c3c887930f6e1ee438f87410e6e1d3c003807f00ba031c0fe81d1047a06fa571cabb0ae6217c2b6854510ce2b84294885b0142027c44185990a32038c27e80b50646046a570c85b1106166427d83f1156e145a56fc1f90c112b7615786ba956f029404f8423085a2ada56dc60d0bcd2b66333887295af0c841f04ad5865a0f5a569c4d903421712568c0a5013e202c042845f08c2101c21d4acf863a08e2566c04108852b2e30a886e959310b426c8440958f10fc10f4ac58c6228aa561c3f109f52b0633788728e8b1d1403f4abf885a146a4f5c3170622214c4f5884a957b038c08d4abb9576218a3acc07f0e8e1ebc3ac80ea95771b844414ab986360f5a549c017027a2a4a55bc45910ad2ad632985e695671aa43234ab18ca21bf254cc42315312abe05a83f10a1d2ab60eb85e8955719442f34aa981860b6a553c4d90b7d2a96347886e93d7028c05089ea9547021404088830b6616d4550c56d153f1b6c43f4a9d8342170217ac11d05ea048a54dc2af0d6d2a663468604952f0d243804a958ada1bfa549c47d0a852a4626c86b4951f136435d4a8d885a1822545c31b07c12a262a28510950f0fec2f34a858e1e1bea541c3f10a212a06328870094ff02d41774a7d833602fc07f47238f721c8a3a1c74300fd29ee131825d078529e605f82d894ef030c27f4a7583f2181a539c30b14e30d2c16b47358e6a0172537c3a507ad299e3128a6693670fc422d47218e4226ca536c42d0a2d29ae06184fc94d3030c16c4a6787fa179a532c3eb0926107a503c71114c627f433f8a0694c71bfc37e8587143d28a62758a2893fb0e1c4fe4a5f94be29862c086830df5297e50486fb0dfa160c4fe4a5d938611ea344c4a300e2160c3444a5b893e106252bc49f083d294e52986830d0a295a52cca530d0219fc52bc9cb00e229561c386fe94a71bec37e83851395294618680410209272e2bc89ca949f0cb40d98120949b0e0c1764a4b858a0f62524c58f0b81291e13b8070948b15dc3804a19832204822f6c7bf003a03dc3fd85ed060a0c4418b87cd0faa200c50c86e30db61b843e887ff0fca1fcc1bc8135027a0bb44d38a3f01bd27fe4fb87ea8bdb200c01180210dc61b6c37087d10ffe1f943f989ff004a008c1bc8a050fba15cc38086510cde17b43f54a4380fe0e7c3bdc7470f5e1dea4dcc9b90f3529062168604947f15cc38047a38f6e1e8a51ec2b907ad28ee1b682ea8e970c9c16283d68e5701fc395874a947313642e14a37827a150a51ac3a507b528ce1bc8700946304f41a34a2f8cf601c2516c3830dfd28ae20a85f8945319ec36c4a1f8cfe287a513c68f0c092896347860d0c0d288e14d80929443108c3024a1f8d0201c250ec57b14371044284475b8f6e1d6a50cca1b074a286250dca1b0ffe1b6c4014a1b941a28663e886e31005285e329860d0bd1285623383ee94270b141ef4a1186f20d02507c2e70bfd28361b983409417102c2844a098d0a01c2503c5850df52816012802109fd280e23c8542940315a429e49ff85b61f324fec38500e127ee2be850893f307b417549f7804a008c2f547698f661da24fac02300420b6a4f9c66f0df927c62188517096618123c5c7b30f1527be2d089ed8862145a4f5c31b07060f824f4c35705ad279e24f807093cb0ff42f549c3892a270a4f1c5fd0bf6128433e807093c3094432749df816a27760e482f093b711e4128801a937726ec4ad49d9892e15024e1c4970df5270605a84fc937726ec4b149bf839217fa4ddc9c312c226fc4e0824f04a2092443388250fd21b844dd894708f211dc238801b012601c409e857913af0d040c6853c93ab04f429e49d387520d024e8c3fd09f526fe4e0824f0492219c41287e9137e258c36d86e112c2251c09d81350126269c03886470aee131429d49cd8946191a4dfc9c1049226fc43387e90a82258c36d8961139a15e403849cf817a13f24d6c00703b226b24e6c5770a81272e2bb8070938327044b149c986fa269a4e0c9c110ce1fa436d896113920d144ddc6db12c20df44dd49c98c9a269c1be83449383219c3f489c102b2258c36d89bb12c2269c32649c78c92193c13d849700e1270643387e9137e04d419f89c10c92269c4e2c96113871b6c4b149c1830a219c41287e9053e024c25f89630c9a1b6c3708961128e04d44d349bf928e26f637089629377219c3f486db0dc225844a3837b08e201c24dcc7b90ebd1d0e3a189b780ba1c963928736936b1c8405e89b38e3e001a4d8c4790c9926be00389ad80ba1c7c3db87349357187c2f449a98e821edc3c849a78cee19d403849a586da0d024d1c43708e60fba4d0c00700fe1c8c3dc8742933f1d0c03f499d87d6191a4cdc3250241266606c850e932f07b42fe4995919a18544684993925218544964991932225ac4ba860d130526464c889650c2a25a24c8c60f0c3e25ca4c7c029015e055c09f808100e1) (ReplayFast.packedGroup 6 0x7c2410c1d50bd120763898a5e9037183451348198c1e27da00dc7f90035205e3f1881a90271f7c40c48118fae205a400c801102520363f4881090171ff44064809900a202a3f3c7f510111eee3ed87ba8f731f3c3dc47b78f8e1eda3dac7f10f691ece3f687b28f5f1f2c3d747a98fa61ea23d2c7e70f491f0e1d28a0c8f371f0c3cd477f8f821dfa049c02b161d012e1468a5a806f009c01b4047804e012a00fc097003d010e04b8042805f025c023401f805e007a021c02f0085011e01780468027004c04940118022024a007c00f0125006e41a801a9037208400d4819903a006a40bc8190035204e41d801a9023209400d480d906e006a405c83f00352026418801a8f77206c00d47b99026006a3dbc80d00351ed6416801a8f6720a400d47af9022006a3d4c81700351e96411801a8f37202c00d477f9012006a044c0890035021e043801a807b00f400d403b8076006a045c08b003500e601c801a80bb1dfc02e40078efe001a399c77f0e6501fe3d2807e8e771ebc39d47298f5e1ca23cbc7af0f2d1c9e3d987268ec71ecc3b147578f661d5a3a8c7b30ea11cc63d987308f1b1ee43d4476d8f721e6a3b2c7b90f191d4e3dc876c8dcf1edc37347498f6e1d923a3c7b70ea51b9e3da86e68e7f1eec373407f8e9201fa39dc74700fd017639f805c8e731ce402e47298e760172003c729000d1c9e393800687431a3c1d04a598e22296253ec30914f9136e3098aac8567026c15941a38132068a0d2c0990349032601080c88563026c15841db8046076a076c03101d903ae01880ea840700cc1014433806a10ca21ac0350869100e0128402880300942004045813a136a00fc01f0089010e00f804289bb027426e4047803e011a063c021018d2c3e1358b0e94b7028c5a44a57805a296a21dc02d14ad10e601e843a883b00f421c404d805a107201bc037009913d605284f489df029427744f3814a13ca278c0a509e1037601480dc81bf00a406f40e180520382164c0a305910b1e05182c6859b028c16642cf81460b3a0dac0a10369012e01b804a836f02840db40f5807203d220cc02d08310b2e05182ca83ef00ac0fb41b9814206e2106c03b0419107e016841e883700b420d4421805a10820fac02b03e907ce01581f283e300ac0f849db8142276a588c02916211d3e249874e94cb00b45324b4984d20b2a5a3c1a106120efa5a2c04902412d0e23b853a968311dc3264b3f8cd21bf2085c3a502152cf6024845e967711dc2634b398b1a176259bc04902452cd63218540966707ac2fd4b3188120fba597c4130c012cb60c38340965719ac33680709653194435b4b27934e1bf2592c249067d1d063a0807e9647127c2ff4b1f8992170a58dc0bf06ca0b6239ec05d0f4a1cf258bc54b12451dee3bd807e8e471c8c0034b158a8a14ea392c2b100ba1c943b84b1380ba100439c87838f661e0a588c0af02ae0382587c1c303e92c2e024811a961315143804b0784d60cfa1d0c6910d2601fc3bd83a0935313744d4807e95f3094419f4a8d869228a60e482d693270a8c0fc8230911b108c58f410b90b61f7c1908929124224bc499810b0c16264c307861b16220b14493890b1626223458b819110b61f7c49285c30992276c1a0837107aa2c524edc17b02aa06da446c2c5009206b411c8a2f03d62c3a119ca750605042e190810b060607e4490892904662a34485423392520c84085830303f224cc490885b0fbe2bfc303892d0d1a0b1431b8b1912562494581859904922c240c885c309921b5c36983d50cd60d040aa807082170c84497892901c60c04085860b1326183c30d8b11058a249c4858191046e27e4024803f11862234188810282170c04190885b0fbe2c1c11989db125a0b1431983df07b208dc0be815f06de042c0388a29036d08ce583830101c60c8449989211252207442d87df13b624b416283df07b205f40af836d06de01c4119890b15f216342cc85a3124a248c27581b30ad614ac2eb42338c6e08dc119804903ea005407a49db92520c8449989210d1e276c58d8a411215276e3478921103a1f7c585858d0b46276c4914b1b960e0c84499892112521f7c07780491616166449281b30a4a0f6c58d8122960f24cc5918b071259276e59289db12552c9640e885b125603d405883470a86093c23b8092964724cc494868f064224845858599124a1c4c5824b2187e22c7e2648458963b1adc0e482a304612c6e1b6837101c12c6638a84ed0dad2c4e42d87df0b322c4c4928b1783621c542768b15945e1b624fcc32106da27e24edc13b01e60d1c4ed85429627216c3ef858d0b32168c49289230e2a0f6c1b8836f00e213ac2b585dc962324a442d87df0c16264c307861d0c36249c453890b058a0f5c1b8836f145e2c3e0388b0d882617e2585c6070a3207e4071830296130f7c583c711160b1b6c4984b03868e0cfc0ac89c6945f19f45174b01856201fc3a0876e8f0f1edc3c34aff8d1e181a57ec06d00d61a1a57dc53d0a7609ec0ac89c300e12be6216851c95ef161c2c2807095eb16042c1807095e7165c2e18af18952145a577c06d00de0e32576c18d07652bae307860895d30bbc175816301bd2b9e33488b295cb07842fd4a238076288a571c029005a143a570c27307191d063db87408e9f0fac23e47378052058c50f471f8052)) (q (ReplayFast.packedGroup 6 0x494332833502f22f82186c6e313162b0c1868a198e2219e44848a73039228645c989810aee1d3250cc711121229cc0e486790662318457789810e9b17fc2fd86bd0c62267420c430d8e3a0ed44c389631176262c499830d113a30b45e1830f110622044018805128a14640718b890a8a26043378c31069227f41e782d71432072448f84130bfd0c36186834918c629aa076c6e31176262c187898d15862a0c3888909069620c44b780ed0b1a1c44484834b061e0b6405a8a73039219e44418963100a2dec2b9853b0a7a1444380849302b201c413689810e2224244418805138e1af45d240ed8dc6258c45d898b131a2b0c5418711121203b45c9834b061e227427b883d1006258c4a28a7305b2072c05a8c1118ca148c48f835301921d343908755884a145a1a9c19f02a21702076c30f0696220441e8803153a068453982d90b860efc41280b7090a0e541cb821706a6040c3aa899f15e603b2541c6e3131622ec1878ac30e3a263454186e311762e4c1878883100a319c2b9834913fa0b6420b80b50a212a0e4b781d705b602d45c98573150630fa633c57318c131962b9850c98c71514630cc31130130de61b81a498bf124c2a0430d861a29a262ec4150a1d2dce04e8b728cc31eac3304c5b8cbe26da62cc11f024205740dc4c578846145a1a9c30d06aa0d4a5d3c34b174d315621183ee98a72a0435b4c51897611f261dcc3b0a75313e33385f8989b17fc411864c9897208c2fd4c498ab2311e06284fc943310f426c80370a4e28642e14b898b8216fc0b681a309ae2e22622c39918870d2c5a34c41882a14b261fc30f1062189c5e58c3d86922a0261dc1870a8130e60d18c378e761d8261ac5c3090a1702619c157015e0372618c66f0e0129e633785fe86ab0d5453c4c2f93061a3c4ba4c2d861e2f625dccb73177130ae32f88209853148c6064c278b322312612c49109dd308e0d083be9843212c007801300221ee260fcbb70c0d2c5e2ab8b16983b05d40b78102983705e42cb899e9833184c2f545618ac21ca43cf4c1780221eba60ac0111015304e3a380ea982302a428c44cd899a170a607c4150c01303620a850886a70d4c4db4c0b881e1422561cac306622d42604c4b10a2d2b0e5618c078dc6235a602c3ff0e85300e468868f11993006060810497ff1bfc37e8685139502ee3a0899f178a13f427d83ff07ee1cd405d872297fb030405c873507ea1c8a5fdc5990a312b0e56186e312c52b0e5618bf98dc626325fbcbc514d52e760e2825295872e745c986e311762604561889d061a030c16c82db0692075c4f9896e95871b8c561898a97eb031405e87350e721c845f9c73103fa007c10d4ac38dc6260445d8bf3121220d4539896f039219bc37d85ff0a8a2b0a5f9c6e311760c3c1a98bd901ee220c4408803100a294c4b78b6b03ae20c42f489e50bd60b6c1a483ff09f2017439c87ad0e62198c00f821f05461acc19185c503220f825f8c59911512fbe04b809b043d2fb6142828904312fae3a0899f0e6a2f141ff850097d31d043a2899f0e6a2f141fa89cf0e4d0fd61fa84fa97cf0fc42ff4be58d1e23fa5f1cac110d52f8635b86b5054e2dca5efc2470c912f761a58bdb83320efa5ecc35517af031416c4b9d97261b8c45d898d126626042b986ff0df62e741a4866f060e20c44b74bd58026003c01d4bd38ce617fa5e8c041088d2f3e32a84d70d692f362cc89209797075c2f74afb8dfe2bec37d4b97972215dc2bc8b96979312f43a74b858a9e2e125e3c3f109fd2f162ac8555136d2f0e18783529783151c5354bb38aaa2eca5dfc66300ba1eb25dec86d10561d0a5ddc1d7155f17ac55782da9773068c2e24bb783fe07f44d04bb58e821e025d9c4d30b7d2ec633c86ce975f0abc1de435386a6074e0e982d6975b1e1c3c04a5d8cde297457b86fa94bb1a1437e827704da17fc324864d081e12fc52e4bab85b20d243814ba98a8e13f25d3c2af060e0ef25d2c5fb0bfa194433c8415130e247c5d1c62b17430abc5474b9f8ffa21ec5cc897c973b20144418981173224225cdc09d0132170a5cccb910b0e16145cbc9a713fa1bf2431c8630026003c00887a4972b100c003878497271b8c372895497231bec37f8387134d2e3e3ab8744971b194437d4b8b83462e263948760970f15545c2c3ff09f52e0e491858f12412e061a482d696ff2dfc18a830b113d2dfe451830f117d20d61a5883496fb1b8c37088e096f72dec5be89470b4624da5bec5930b3224d25bdc963128a163c4aa4b798486192a5bbc4b70982117a5bac25116052dce26b84d10e852dc622684510da52dbe06d838105d92db618c8041043d152e4b1854b12a92dae4b78627117528be517807116d3105c2ff4b6785320a740e34b6584a22cac3244b639656191a5b0c091097a193c414825296bf130425e83ee96bb130421c4b5b830e04fa5a5cb4b12f52d6604685b296af00ac01482ee96ab022c04385b296a71af4361864696a31b7c36d88f0969f062c07a4b4d8822116201bc09f006d2d2e32989669693143c0b2850890772a8c2b8883a961f09a43244a5f807200ec1814a5b80da04fa506c649107f17fc411c1c3104520ee2998575105201c241bc2ef05da09dc0f94835860e20c60eb82d6905b11e41f748298c8e09bc327482583420c4c1e1482384d6) (ReplayFast.packedGroup 6 0x10e407a86b90fd21324292845899bb0034004800b0d561ed43fa87ed00ce009c0158d471aa608c23e3c029004e16645358bfb0b8233743e34abd801a00240058abd1a89344e2a2871e957b2af401680290afa144255ec00d0012002c4058abd0f6e1f5c01680290fd21f8c68c88011a221e942c78a8995122a7255ecabd0fe131ce2c78518957b002c004800d09ee01940148027157a048c08f8c9902fa06e4639856915bf200436e87a4957b1fd43f68029004e148429187db0fc610b457581f915be2af264ec0e30a352b7e032810d037205fc18147fd801a002c004830510162d5c3dc87fd06161f5a3fec00d001600243da800d001600243fe881310160c145ab87b906221f1c18787cb0fea1fb4013802b0c1e32742918d130fb61f8c162842d15be08c264ec009001a002c3fe881310160c145ab87b9061e1f2c18887c7193a1fa40148027024632640c887e30a8a355c2e04d13801a002c004880b0fea1fb430780270056148c3ed86390fc610b456f8234993b148468947fd993a1ff266cc55709f5327618280290056353c64e87e9060a00a4006800b001200ac6a882e90f720c3c3e58cd9074a353266cc00d001600246a2800d0012002c3da8a4b0036355466c87e31aaf16644024d558fea1fb41818d5383f228944024d51801a002c0048d1910020dcc6a6c7d30dc6201264ec4f7060a00a4006800b001200ac3da8d4d102232743db83111a8535361828029005635326a7c7d71a9b0c2c6a1c2ef0f9d327664e85251a85352e29d8d49898a191a6a3c2910595351668c88009a871f6c01480270fc614ac293842d03662af655e851a9a830c741774d3f8ece080a636c28718d934f60de82d698db0a041de47f5801a00240058d19100231b43fa4d3b8b8a12ac26e4d39805200ac69bc37905e134d63e087bd003a182430384b1133e26dc699c3ff0bce34c624684fa9a5f154427e4d2d855e34ae26c86b883a70d640e94d2986b20b5c693c25d0779349605e80aa9a470d6c0cf83be9a43093c1a34d1f852a192268ec25506892f5e1ad8bd69a37169c2148516971b2e342f34d198db6201268bc6530de1345638886fc9a270cb464e4d11805a00a4687c5730a21343606187c1003a29ac27f81530912342e1b48d098e521dd2525c711149531ce004800d0016204c2908c72993b00a40138c9c9a0f1e2c21a43678e521dd41b34d05805e0402681c373067d340614982c897bb0e5c5ee4cd981c6336267fc31114d133f634a85a70e19052e1e0814b077933ee241848509f533e667a83bf19ef05340a484fc99eb054c0a784fc99e71ae41dd85c499e308241d5830299df0764676c35905ad33ae127864899d3003400580090a8a155c38f881299cf13e416d4ce585b617942804ce3833a17120b7c16f0e85336e013802b19b533863138aac99bf06340c3834299bb038c0c8811a99b70b1411c4cd98a321f8a66bc067004e00ac11a8239051e0b2a66ac2af0431334e157868f0d6d334637187d2999f19a43234ccd939e07640e88ccb818a33261ff83f7135d331e25e854086bf197c1af86f0998b19cc3388070998703641764cc1885e10c44d04cbf87120e2c03849e78dfa1bec1c4838b13cd291e37e86fb0bf6059c5234cbd86f60df457b807109421bea65dc3e9087132e61378344996f0d041368346996b05ec2ec4cb383da17ea658c2af0c561ae2657c181036932b64dd88e29957219c008800f101926b60e889ac99530ca451d4ca7895e05e44cf4425884a146a652c0b705b1328e31a804908b932862f985f50949327e0088013007132760d9812299370c3c4184c99805200b42894c9787e2142264ac09d012e111c42a4c938cd225f2648c0ad01b9323e16186d4991b1c3c37f4c8b8afa15a44a94c898d1e31e2643c0bd0e4d123e26a848e8cc31cf43304c2d817a30b2642c63f0bf5320e13d838c990311241f4841a98ff15a42864c7d8b061bfa637c79100892e465c8858318dd31ee1f880b509fd31e604e809b0d7128263418a0898ef2fbc0eb886898eb0fe42204c6d8cde00ac01685fe95472a8c6364c73805200b43ef857d0a252a8e05080a515461782638c517085a25ca637cb91164e0e1457a4c6d814202942ef4c6b806a00c428d4c69808a319e02e8798936b0b6c4da873498c70ffc32a8bca98970c3c1838904987f147c2b48c0c97cb2f944814c2d81d61462613c545152d301e18981a107812f9e32b86b697c307f43034bb9989619225d2c50916d70fac591c49308352b0e29e8a1998661442359c0ed180d0cce46481fb984e235a076c6df01d90496216844081db1b8c4c688bb110220f440189631586262c18780ed12662f0c616812512de2dac0eb8831106a0b6c1998909018602f44f285e90bd61c4424583f709f2261c39c87290e621c9c3b0801f037e087c0fd86b317721d362df81710b890496371898d131603b45618a1902490c36591874c824b1b8c4c680ed061a178c4b188bb131624cc6168bc31106220441e8803100a2b0c38e89870c5604942a286f3172613ec4c089cb07e22f4c41186490d1a0cd439e87ab0cca2f84541c59b12890cd626b848b0d6908ee0e48be6824b22ec4c3862b0b1a178c6168bc3131a220c440883d100620145c989810cde30c41a489fd08fe11c439e864d0c8e14fc3d5823b0d1a))) (q (q (ReplayFast.packedGroup 6 0xb464c87e30a3e1f6c2168aeb0c0a0a2409287a51a2220041ae8ca51a7a080c3b3876b0e4610944f88a6d02ee01fa092ca6d0b462012016c00d001600242b4857d15bd00a658f8458804f1f8c006800b00121ebc17487d70fea1fb40168027024a1fa401484f707ce1edc29481a110621eec1098517111a170a109c7e3024a355c3f44029801200340058813024a1fa43f187af05d21f5c03287fd0fea1fb410987a51a222004014831f0f7200ae0eb835d05ad00a6006800b00121ebc3eb80650ffa1f043de802900561edc19781a119d217141788a9d0dbe12ac1a485990b3620941df82a50ef60e8a109c00d001600243f487d7005a00a42c78a6d0f762b8c2918a890f6d0496006800b001204943d28213102600340058009005a00a4288857d0dba2002109c7f50fda1f8c006800b00121ebc30982e90fae1ff41f387b70436075c0e687cf101627c41fa821315d6181c10e8d2f100234e437287d2843b1fd43f686130f821ef400e80b919820a94145821d01fa0f02109c7f50fda07340ea87c10f7a00740ff8213133e1d0458a80c117fa153c4db421b8fea1fb4006800b00121ebc60c83f707fe184c1f387b70fc60ba43eb87fd0f821ef400e89f107ea118c30382ab04362fb427e899f0aa626da231c7e30fea1fb41fa800d001600243d7861313e21f043de801d176e0394375880487eb039c1fa421b8182086c10c80f90eca0fd62d2851887cf1fd43f6800d001600243d7861305d21f5c03287fd07cd04963fa87ed001a002c00487af0c260ba43eb80650ffa1c7c3ef812507cf0c7c40587b919c2075c60c89e50f9504963f187f50fda14bc2db800d001600243d7861305d21f5c3fe87b7101627c41f384630c0e1a3424080e716ae0fd40e685e90436086432880f905460abc3b284fd0ff2157c09286d50e1e2002240c7f50fda1ff417487d7001a002c00487af0c26202c2db852f0f6e118c15587e30c0e0f9c4f8851909021db40cd8d3516af1a6c40242ab8556075410c476d8fc61fd43f6800d001600243d7861305d21f5c3fe87c10f7a007407f8103018202e43b283c104320a2c0e68cc08ecb1fd43f687c10f7a007415582a5042e30142f544818b522012231c3e70fc61fd43f6800d001600243d7861313e20ba43eb87fd03fe07f41fa851908c606540bc8103042a0f02231c1ff03fa0fd43fa87ed0c261f043de801d133e33043b680b909fa13fc58a80ff07fe084c0cd856518b617a21fac7c10f7a00741fa43e78fc61fd43f6800d001600243d7861313e21f043de801d0a362bac07380e503fe2edc4cf83f707ce1d942f3848108c52c563fa87ed09fe0fdc30987c10f7a0074080810501ce03940cd8bb7043608740ea82a51a6920c6309842d07fa2b3238fc5690e3d1f2e2458bf48f8f075c16d42e9900a1fd43f6800d00160024032880b06361ee419087af19c2075c19187b7076a0ba21fac0e701ca3302174c7fd001a002c00486db0dc61b8416b88010f4a099c68683f480cb019440282e9074a3342174c00d0012002c402806505d21f2c3e387f88f970ba4006800900161ed43f1880500ca1b6c6aa880101c620c2363cb7b0a310ba6006800900161ed43fa87ed1016183c5ab87b90fc6201403287fd004e00ac68c88010d8e1f2c174801b144a1a3c6aa81f901c608c4375851905461e942cc86b70fd2194455ec56d0df51b1e3fa87ed03ae136c3288b810df90ba63fa87ed004e00ac36382c50fb608c421682e890631c4c5fd87e88f8f1c44366c6db10011b1e31b8cda80d301a410643f59a22204a034c29d1a3d0196006800b00121f5c40583f500ca006c66b80690f5d0ba60fc8aea80d31fd43f6802d004e00340058009100a1f8c3da868f103610b465884230f76019e264845a80cb019c032806916ae0e34174406980d20ba60058009001a00ac01482e90f720fd440587f50fda2af43ef802d004e20143f187b50c1e1b1c3f481250d9a1eec22d8461084610e45ae85250a2e12ec3db85a314d62c543d246cd8fea1fb455e87df001a002c004880b0f6a183c3f183f5004e00ac6a6842d0f962bac0fc8234824b1fd43f684c909da1f6c1fe81248d8f2af43ef800d001600243f187b5100a00ac01482e90f720fd401680270db616643e388010a2e29b42a284230f761bfc38086c708b501a61fa800d001600240338065005a009c015834916ae20143f187b50f720e44418868d0fce19a43248647066e093c034870f0fd216645fd851714da038c21187bb0606116c10686cd047101a60058009001a2d5c3dc83f5157a1f7c03486fb0d9e151425a87c708f615b43f448318fea1fb43fe800d00160024405860f07ea009c015860703f208d441887ae8dd7168c28c43f5805200ac1fa8d42884f1bac27d43f58ffa003400580090c161fd43f68abd0fbe1f5c3de801d19ba1fe46a787cb0c6e1f6c3da83fd0bce279413281d109fe02f406180c5084e121c24683f5088e1c843968042884f1f043de801d136e1cd439787210086109c2214d4f8c161fd43f6800d001600240eb8d4d0f6a30641ff8bf587ee1fd43f681d70f821ef400e82db03a6030c5fa4d4d8fea1fb40eb89e499bb1fd4355863b0d56003400580090c161fd4033802d004e00ac3da863919ba3554071830104620a8c16588050fc60244046868f17f6) (ReplayFast.packedGroup 6 0xe6c1cc839d109e21cc618834906f230841858d611ac6216c07b8807012a0b646ac852510be215c6168d1b171d358e2908d589ac3210c67f885b05b202d4286885f10de147c5368856957715b455d4d5f8c562a6a6adc883154a21ac0418081010a1c3443986e30dc21a34337884f10c619242b68c31067614f42e58d58954b35642e5871310a6201c04a885f154a0e6c1ce8d5b01ee1494290885710b6346c28c83fd0e8a13fc3ab8c1101d5356e6ad885e9abb10b440d4d5b908621cc28c851701ca214c1cc884f073a0e6c2f1823d100e025404180810f7e021437088630a7614f44378479027a33040dd879a95030de45404aa590ee2a943864d59944e217a6abc62513c935561328bbe832f065c2e04d538e2228b26a8c2610779353e32886af0e020d241de4d4d8cd22a126a2c5731575350e09e83449a7303bc08d4d3586ca0b5a697c14918cf319c26e4d1f8f261372688c58d0b1e3442689c34905bd33a630b8a90992f04f42a04c1f8b1a29b2568c54509f92a862b98c30944f21bc40380a5013e02543df8ce915422b445368857144e216c28c8517084610bc2188ab708be0fc431a863109fe211c43b8c110d1e1c340ba8c1e95a3325c11e8a9e944f2b44318841510ee2adc5134ce9814a027c042860b0c3632ec42b4aa18b32219c0408083010a168c43180a10b1a029455085d8992f21ac67488670b3221ac6748867010a02042d9860f0142027c0418c971086344c28680d91842146407181210a2e2adc1f885eb03ae0c944234ce999d22a8a64bc86b0102021443385b31a26143464b80f70c1e020c04080850bce19443708863153e346603080630e0214f44c783791865344e0418081010a216c28b8ab707e2299427d85471a2314ec4314d0d8b322a72682c0d90a1933a63078ce9153d32ee22f8cbb08c133a66828853014a027c3878877144a206c211842d156e215c1f8845f0bd606f46744d058e262a7a674c5e3100e02940508095047a1c3c2ec88770c7616343478a251036083c386853108620e6c03f8cdd8ed6080a66dc671081a191c26183ee99af0e9466b81571349335e18d82ec8da30b143684cd1870e2012666c379067d2c8e4ce8b22998f09443264cbd85de0bac0b18cbc998b0bac65fc37506ee01c265ec27b00e1327e39587b09933093c19f829f0c91316e1a0834702ce09b40384c2386e204d40b44c058946059c0384bff82aa05025fecbf50b06294c4e58bf786f61bf25fac6ff0df60df44e54bed900a0e2c37f4bd58a2217dc1784b9989da147c2eb4a878cba2a1a5cbc4ed0e2a17825c8c025004617ba330c30b06ba118c4e782d7084e2f5c1328425091619825baccc70a792d9642180110026003c3db4b6389ae15542404b5d833e15642e04b5782c603725aac45114ad2cae1568742801707640054b2787ca145a4f3c70106920f0a004c00913cd2c7e0048cbc962b002465f4b038012327a504c00914112bee0048cc495ef00245934af580122e62523c009148d2bae0048afa95d300245ff4ae380122e5a56fc00917a928be0048a2e94bb002452e4a8980122d9253ec00916e90226004808894d300245aa4a6380122d8a41dc0091075021e00480868073002401c4a5f8012297a045c009011500ee004803a807b002401e4a5980122bda529c00915e9287e0048b02940f002459549fd80122ba24f1c00914c51a2600486889397002450f49c98012281a4e3c00914a52076004881c935f00244fe49ad801229624d3c0091395223600489e280e3002403848318012271a402c009134d1ff600489c88ff3030c0d0821b020a2fdc397802e8feb059c0ad83428fe3333427e47ed883614423f4c52301b91f8e291811c8fbf124c23d47db84e60b2a3ebc31718451f4e0ac813e8f9f096413e47cb8afa2a123e0c009007600e4404831b06061db61d2876c8f7b09ac129479582ba0f723bdc161036d1c7e334801b10121c7c34787b48e3f1c7c404476d8dc61ea23b2c1c90bd10a9600482a48e3f00243cd86e30f520de43f3866f0cee269c38f870d0dc216343d28135068a190c4e5853e8e3f00241bc803b00720e4c508815706060bc42a7c31d03e514c62d4839d0e1912062cc85be88c70d74378442587fe0fdc4d643e78a3612bc28c436383fe2fb430342e981ce14640b880fe854b1c4c5c8421d8bd207540e6821d0d76085c0828101029a03944d7421d843a053407f810501ca085c39386b70f2a003210ec05d0e721e64393804501ca12a428d40ab83aa07344d74065862229a43778311018600b427f83f707fe29a416d8cf503b21ca439c879f0e4e15940728531015500b60e882da804f0c84181401d8b9e1162004c0090fe10036256804480170d8c16b40098012003400588170fea1fb43fe82e90fae002c004800d00ca009c18e87b910160c943db802d0fbe030c10d860f041e1f043de801d13e213fc1ff83fd07ee0b6c0e8821d06b633e453e819b194a0f0c07387230506267a10ec7c10f7a007439a89b70e421cbc0728d0484370d640ec82de842710b4092c58f0a2d00b6006800b0012205c004800d001604943d28065004e0c943db82e90fae00b43f4858f1a262a72092c00d001600246888d44805b1fd43f6800d0016002403280271016183c18e87b9064a1edc10782e90fae1ff43e087bd003a)) (q (ReplayFast.packedGroup 6 0x1a3c43d806510ce028c050885f0b32289c36d870d0a5221fc1c9832907060f5a4c7ca9f10ae220c2288d588f3721ec2478853153e215c04a886b00ca217c4418a27131e1054204885b18f614a43cd832903ce35d263dc87b10be123c429806510ce028404f8a270a520ca40668d690235123e63d809510d62a7c42b84150f1e21fc421809510d62a7c42b85f90c62123a63dc79d012a21ac54f885718f618c4421848f876a220c2478d6e98f7217c43d885b00ca219c54f8857014a028404f8883144e16645fd85290a2e038c18f842308b631ec08d4d75812a21ac2fe8c7b05dd35ce54b82d69ae31c7437d4d6f80ca1c7437e4d6d812a21ac6b5c8430bf534561c18d14953f220c4378a9f14da217a05bc0b705b52aee0208313043d27ae411833e931f025443585f9108721cc403c09510d619bc3ce40dd802a03723dfc095131d1e0600b813e80c30254435808300c219bc3248c310bfe070c1b982528807021404180811842273c3c7887f14d613ec42189eb10ee220c1f884f7012a21ac0328867100e01843df848116c6166426c8b2710e6100c33787810bfe2aec39081bb03e127ae03284fb07e213dc04a886b0cf217e4318886f0a4e27aa55dc09510d601942fc85ff0c6a08ac2938aba9ad3038c5fd4c418a2231042864d67840e08c26b2c0d91ac70cac1774d61863a0baa6adc32705d5025604a88829a33070c0f9436b9a120daa510ca2108b13446291850c993f03642884c3784a21922616c32504710ace1df83c305060aca604c0c109f929be1018608909f1d2410146d78846019443380830102021442f84390a2e0fb4688469f94f617a211ec1bd0bd103b664f869e812b21bc042808301021b5c610806514de03b44278847012a214c2f184db0ca21b6c43f823d06e61c02537c6e314dd2a7e0328c0910cd29be4278a9f012a214c1b980a301420c845374ab98916342a36bc6d7153d218e1f885e68daf028404a88530706028c55c887b012a214c1c185e3047a1b5c3288a2d1aa60f2c43b82eb0c3e1d9236bc09510a60e0c36b484b86360bca36bc5e3047a1c02155c01701b90256032886710f621bc1da88630d1a21cc34788770dae1a6c34c8807012a217c2cc8a27185a30dc2e182ab01ee14b421e84dd0f22212c3a042ab80ca219c42f859910f621bc30788630d321a6c3478877076a1a3443986d7144e30b461b85c30b8202543df88430a2e29b4301885709ba148c31b879310b6211c1558bc4986f183c0328867100e02543df819f03321d0439a85170c0610b442b8637108e0aae18a82aa985b01944338c350342210c28b842d10ae148c5c3885a95b3123424385c4899b1674266486380ca219c2f18807012a020c04087bf010a30b41c98399073a0e6c427887b10be166428c86db0b661b8443f8863047a145c439853d0a7604f423c879b15b206ec19f8ccd10de0d246108cc1061602a416c4c2d80ca219c3868c098b32217a5f1c6570e692e3e3348700965708e411b81c103e92b66040805f15b20054128813e95b3020c030879b027a094a36bc065014a028c36b86d30cd21c6a560c6690df5168e2d18a6c9577028404f805f156f048c09080ad01c12a961548b2a9547196c15686b6818f031c0d28171182127ae050809f156e13f428d80b501c604724c7cad910d5212e07385a90a311fb62598c0880cb01943cec87f0f1f1b6c441472381be0bc2232c4ab09661ad2032c85f01422aec052846510f61c3c552858d0bb2220c43b80830102018404280630b46218c616886b0c3e21cc032885b0a4214f428f853b08f2106c3f685110ca21bd43218c33131e333417b821d8eca0baa032c46510f61c3c55280810106021444188770b4e16a438988530b6e019461b83490dc6213c1bc8c210616087407b8709171d087643d8085010602044418065186e1b8c427837918420d2467f884280cb0874232887b01422aec052870f154a16342ec85b710ee220c0408083010a168c4318c2d10d6194437a878f0a4a210c30f8807012a1efc2f481c90e460bac03284fc843b119443d870f154a21dc4418081010602142d18863185a21ac328861f0bd2119443d871310a6028455d80a50e1e2a942c685d90b6e21dc4418081010602142d18863185a21ac32886f50f1e14944218317087a187c40380950f7e072439184ff09fa0ffc1fb821d108e0c74032c06518411c8e05a80c30e451e3e43d8a6710ad1c8e178884a8ac711e429d44659546346443d846513d6210c292852110ae216c3288a6717c51196560885f15761bfc44184651096123e1bc86e3109d119643d886b014a028455d85dd010a02042da86ff069214bc4418d190ca2163455185b70e46216c290851f1086215c31285e9194a1d5432886e9100e1efc43981d103b219a439388770f1e346c23282d90f3a216c04a87bf016a02fc28887390ac60fc4247472390f602940508abb0bba163455185190dfe0d2468c865114ce201c04a87bf10ae149442180e5018629ac27f82df005a0fdc21281d70e460534397802f02092b065608d1995761bea61bcabb0e011fb60508abb014a1764031851f1a321fb2616cabb154a163429e88730cde30c44418083010a1b8c427833b0d5219225c7c807012a0ef41df8cf9055230da552c71310a6220c55d808301020214552886b1ab6) (ReplayFast.packedGroup 6 0x37464d383850af215b43e183a502760f641ee8323036d373e1c486810df937365ba874f0a81372e2888dc9816a0b626e3c57315d21bec3378a0902b2058c5ba85410e9e1442248c40508b612441f74d9d80e2365c6ce4dc583d20bca6e1c72f00851df63b782b087471df41d14baf862a2eba3d6c05d0f5a19926e0c187068e2cb413682549b7f0c8c1814dbd84120c0a2e3c5cb0b8e14226ddc2b9046136e60d089629b6336b46d84db7874a0d026dac9af0e0536ce14886d49b0f1bec6c38c8c9b630634262829f1b5f003c00988089b5b13140c6829f002130060cd8c008ec71d8c39c4dab82be06d26d4c013001e004440b4da786920bca6d2c237046a09c41654da380e2105c2844da18a4215ec2864d9f806e048256fc5b115bd31d667d8c749b3b03541764d9b86f228cc17680d51395366636586c304f9365e1c0837f00e1365629e853b026a11c40384b2586f62c926c9c31d1979364644a8317120132be2f08caf0bad363e4f18d871b1b1bf437d85851629362e0ef82ea9b131bfc37d8d878cfe2c52126c24d00213616103863e9b071b242ed4d81868a06140a04d7f875e00426bec37106de01c26bdc7011af30df46bbc37b00e135d637f86fb06fa28225b4ca0916d12ff63878bfc9aa3099c6a84d2784c6349a6b9c245067d35be35086a3001d22be6b688af0c3a25926b6c60f0c4e22c2668c96d0c4e22e202fc05f19a1301602f8c0498b7017c62d4cbd80be32f2662c05f19892ff602f8bfc97eb017c5fa42a580be0a92004c05f00112c7e02f8b1e962b017c58a4a0980be282257dc05f15f52bde02f8af695eb017c57a4a4780be291a575c05f15d52ba602f8ae895c7017c5714a2f80be28ba52ec05f14b92a2602f8a8894fb017c53e4a6380be298a008c05f0021003e02f800e8027017c0094a5980be2962529c05f14a5287e02f8a1e940f017c503473780be1cda4f1c05f13c51a2602f86889397017c4e549c980be27224e3c05f138d207602f881c935f017c4d749ad80be26b24d3c05f134d223602f888c808f017c023407180be01c2418c05f1061201602f88048ffb017c3fe4d6b85ae0b6c2f5814f09161ce26acc60f03b217a413382d69a8b183c2f34cf18cd2192a66dc05f0aea15c40384cc18612329260ac05f0026305265fc05f03da32cc2fe84a11979329e02f8cbe98cf16fc1a98c6698f7017c402864898c7017c03889a708da14ea61cc05f06fa0dec19c8071134e11c429f4c1780be004c60b4b2d831a2cb22bfc50d0a22147c20d457b80be15ec2bf8070985715c42a04c2596da26345dec6dd12a92db636d86e112a52c0e4c286db130d153e02f8b17177a19bc37c88050cee056c0b28b6d16060d1417882510a9d2fb64a88be78dc2262a38fc05f001e004c38f4b6d962e2db45a48bb8977b2db458b8b490dfa0de45dccb7d11e12ede32686470532094a5cec2ad17cd2e2602f8011001e004c3d44b6d962e2d245c94b61852e094a5a4c05f0aee15e458a8af6962f017c5f686fa9607017c1bc8af70dfe05941764aff80be105460685f90bfa2d24251827900e12b7e02f847100e215bc097853c90df060c4374acb82ba06d254fc18d1419289e31283fd0881288e09a8344904318dc4104a0d830a14f24d9c6930f79177e0d985de931f0b0c1f04883831202ca43fc4b51849173e02f85cf0362281c36a4611885a1844302487b892a11f243bc8e503ae2282439c06b0b1521be058813e90d7017c0078b028aa32c5c4928551128d219e25a849109e5217e53285430a76056c24f858a90b7012408f485782c60e42429c05f0022004c0078800908f117422f8499083d210e02482389043012411b4807853a018e02f80628d4f017c0ab80708d4b1a9404886a68f7f2e6c5c440ab804602aa212c02308491ef601a8cc0861b199c186479d80662eda233c46719b51e6e04c8c38860f1fbc5de41d3860e074a3c7c62318c51b5e30988208c5f13145b0448f8c5e2db2201c6131855029601a8ca681470c846784095852a2e72042c1c30f79020e02f8011001e004c3da408180be004400780131021019602f8a2280c7004456f4061931a2fec4a1405f910602544358a9f10ae017c43d86310c6a0214041848e80bf017c0428083010201846108063061621ea031c0631ada1e3c43f809510d6019443b87bf0bf20fc4052854509f5019604280830102018461080a305ae1aac3c7887f00be0d2403283b50e3a100c37f40a3812a028c43540a5810a020c04080611842025443581c90bee35ca051c1c91ad5017e02f887a813f0dcc37f405f953e215c04a886b0f36211c31a805f00c7216c421880680bf214c3cd8847012a21ac54f88570c6a017c43f887310ee028c04f8321159621bc11b888303f22bfa02fc06510ce155c031805f09ee1ba42c5809510d62a7c42b8635014a027c36b89b309f51e6e3cd879c900f2a7c42b8095145621aa3cdc79b10a621cc403440380c21514201885e90e7029405187bf0e221b62403c79b041e018404a886b010602143548873100e2ee23cdc0850106083c54f8857012a21ac3188883091f1aa442f809510d62a7c42b8061144e21cc22888071419028620a851080c3123c429879b10f602544358a9f10ae18c4041808511061aa44c780a10db621cc43f8d4500c1028643788771106)))) (q (q (q (ReplayFast.packedGroup 6 0x39e400784770c76150c15f832110de047c4ed83e11d0309b43264b41848e2d040084e7d9c6e3a021e4ccdb0ae615a42a2863707921a8c3508e7d075a2e2400888370d6539f673e817f1d060bd412382fd03c61acc46f88e311b2222468688f087932cec5ef8e831cfa0eac64783c917120f1c17686b29d0706240c280b3010d3a0659d88119022214a1abc35d0fad0d461ab8351117d39fe6cb82ec9cfb0ecc38d8db3853e36ca6d8c49f16d636c420d4e7b92b639de2cc893c9c87004c0088e429ce713ec4934e19887629946d8c017079b0f342a14b4b89f624c2506c901062a22ca1e6c15b030a04fa12bc25716960f3450685f51c6e38646d8840f153e39cc7308e689ce738dc4ea8d950a7a022c12483390c9209f436086a89c3330c41bd837d066e01c4249864c9b632d2c5068e37079a095c70c818d1cc236c42048e689b6338640c68b4b1c6e395c32384c514b636c270ccb4b079a095c2b18c5f93aa39a25a1cca705e128361e68a0d0e020dec1be833918be01c2506ca0d153e0f345a18e731cc22d2c12b8e19080e39a636688089c332dac2a0833d0c992d0e54f83cd1696095c2b189d50a7a0ce438088090112022c52dc6db10a528361e68b4b04ae299470c8c970a7628343238db1098a004c366864d066e1c02506c29f133a02221e6cb4b14b638dc1e68a9f082e39a452d83cd081e095c54f8b4b1c6e2d0c317800f141a2e225a1ce370a7a2d0c09f87a902b21c04506c6df10010f365a58a5b1c6e095c1e6818d0c5e004c5918413141a214c734ce27076528360c688118dbe2e221e6cb4b14b638dc12b839307e2158c5918451089e18d42098631141a2d0c3d7880b00360f346188e2706922ebc4084b439686003a1e6c3931026200404587a90f5e202c27d8557195617642eb8191079a20441a88315077d2c8e72b8e690831296e54f8e7314b61c0437d83c70765296e73982571696296c54f8e751cee003c5ba84c51c6238bc5914e7784ae2d2c52d8a9f1cee101c73ccb51100139de5b58541027e01ac5db4b239646191a73ac53b0a7a2dac7188e2e9ce738dc5a54e7185b222f2737c2d911ad39b64c58e6b8db6262252dca651c32399c52d862f0a75296e5328a5b0a8139a60378bb69ccf0a7c3234b4b96963902732cdcd1cc704f43f34e61801e12f464b4e5f92e21a3c4bd4acd923e22ec4bc8945159a227272ec917116625c449e8acd1129396e27a84c69cb336bc3718b889caf124c1f584189cab23b4371898a9ca72fe44774e518dc6237a566c42d15991f162f687c49c9f1acc478411d823a0cba726c71b0daa18e2725c74f07d6022a724c877117920de18d88368b9317242e586d49c0739147014e4786560bb2722c44f093213ba70dc9171c3625c252dc013001e296c20f4e43801e1f9a3e9c7d30e0139064c08e3f8dc623a2718c0af1c61384e227849908410a6e036806f071d095e12b8a9f002238dc14d4df383c609f214dc29b1697373419c8e128537095c54f8011052e019414d85f5038d0a6e71b808d0536006400a8dcd027e38c40368e2f08350a6e12b80191be62d2c2fa829b002204ec0c6853f0e9e11c412884190c9218c4354429b853638d612581c6969737cc12b8a651c6a14ea4bfcb4b12fd38d60c68d7e9be7095c71a85f51be61d3c71b8011031a38dc50680109c7b2d4471dc6e311dd38e647688dd19fe222271bc29f052e19226f9cdf31c72063471b4e398a7e04bc71bc01100ca0a5c0e34e358032107c532806d1be538ce5a88e111319387638a86d49be737cc70cc18d030a14fa6f9c0151c39095e6f98e1904ae1144047801516ea1434718c157027d095e0478df30122005471885f51c6612f4262864704ad38ce5a1808f0122005412bcb75027e01ac12b82fc9c63023c6f98019002a106c036813f16e938be228850c9c5b179c4724e199be60244047801907e238642348477096a12f420c84510766389c6fc85d7079a1762715c8b111ce23fc5d388cc9c53047c090815d01c1388635988e89c3f13fc4954e199be638640478091076617d41f88e1f0a7616bc26286471c42104c6fc8e27935e1c02712cd971c470c6c1754e21803210646c281c700de095a70fc08f1be6386400c80150c6210640368e1d827e150270dca6d127938666f98091011e299400a8019083e01b409f83b307e214fc2d784c50c8e37e438083c70df538564b385eb119e075c4594df396ea0ce43808e15097a37ca1e4c3cb07921b5270bc329198538565ba83390a7611dc7094e0f8392383a709c7011be1384636d897e9c1f17ac4b34e0d9bee2632705c9bb1202233c5a388949c0b381446b4e098db625da703c5eb12dd381645d896f03ae17aa701c71b0da9380617582f1063e037a6ffc98d128616644b04deb9bd624e26fec9590b3224ea6fdc987127e16644ae42fd85fa071a6fcc97f0db637de4b18cd9126537d64a0859912bd37ce6638df192fe37be36d89809bdb1c0437d83730e3937ae2cc89569bd3081c0e34de785d60bc419580de9bcb0df4038444d889a126420c4de3826a058c1a24de18db636ba6efc0711bbb11c45314a23994e288a6edc18903060d1a2efc7150bbd376630786069adb07e410389791ada181a63ec1ed064e0bca40ec71318fa20726d7c0111b5d375e32985e89bab0ae46e9c3ab07bd) (ReplayFast.packedGroup 6 0xc2c4844ebf8dc636ba591c5b90d71093672b84191646191c326829900da0054126808f0d512c3e75785b1161e14f2757c4770b5e14ea742c649100e3a143544e758d72098435a4e718642297a6d8c929124229b4485479582c61e5265acb9b10c91d8e71c88bc83b71d8c0ed483789fe054427d4139906e36c409c8e71011e30ec3a7847116d61c044d78451089e1bec38e85b1196a14f2738c8371b6204e47208eaf1d7e1c0437d8e750692172c2d78c7f016a3b140b1847116d601c458a845304e609dc136863b18f6201c11883051cde1b8c7384ebf9c8220dc6d8841f14ca01b403785411d7e04fa757ce41106e36c409c86391d5e104475ec6fb1c4e1c7275dc0ad00713abe6d88ec29ca7155c4ac424d827e0934262853e8533191c14c864c9be7003c429808300221ecc00d86531a8920de09c83f10c1620dc7294d6d83ba071a5adc7e3023e0cb40dc4b0f811a1aa473c4ab5811a1aa241bc8370dbe2ad447248378dbe23aa408c1e905d50f2638c85dd02f606d21a8c4bf0e9d04e612b81391b620d44281863700da124c0268eab0a823b1438089c916b602c47598aee86a3390431e8451027236c456089ad0e021af41a8841118ca2c540b1838d04da31ea09cce4104ae0fc409c8811093e10ec2838cdb0792140c1618ec91b2e20dc35e831b07b120de7648bdf106d204609c8e4107e2204461d847114ca2dac2818451161e1b043228df31d9235b42864df383562e5a6b6c0db01a6365c0388df3010d2c3e720881118762dac22884710a0629941f88e790a7a14342d88ec901b6034c6b648119c822044281863700da01bc2498ec11d5520467208811161d2e261828302961f390431e844f08a204e41a884110c92143476284770b923b1c121826904d62e2470e8e250d651726126864886a3299432341399c820fc41a8849f0876141c66d83c90836140c2278b0f0b9204e429b86451d923abc04380f301653abe0f181c705f20bba09cce03010e04e42a18e95831602ca701c2470c99172638d85c8961f1c6c2e488118d4220422e4cb0f0da90d4672083510a0618dc036806f0926013475585411d8a30ec5ad80151ade192c129850d01220aec2e48e029cf304bc09c8d6d9d7601c21a8ce410c7a11443058ec30822143476283511cf21a3432286bd1d5e16c474a80d314d2036c6b680709d5f1044305853d1d5e1a9c05780871d2a35b60f181c703f235b430389749adb07e46b6860711cd35b63718d6d12dd39e61f88ebd0b6239e4764c6b311ca22847248c1911cd0d46720863d08a23b0c2868ec508ee10441a888118d4620421a8c6491cf20934763824306a2214a763c07104a603440444e7981b6034c0388bdf1cf13b1629d8eb50a813b0e20f8a6500da01bc29d8ec18a822d6c75fc015176d0d460078c171712305461087b306a2326a75ec53d1cea1a9c0578ebb97be021a75cc94312ee29b448e4eb78dc623b275ac1871c613ace31e831d1a823ac611283029d5f114422785d69d5b23941cc88fc9d572dac20d8ea9893e14ea753c8ef0732241a752c8e9073224026d9c1d711a936c62b9843a879315a421d433d8576082415042f58b1a150a166c5af098d095e1e482570a8a0fc4166833d05ea103c7334d1d875e347217ac3c9059a0cf417a8db3080e18e219ec3eb0c9a38dc4ce833d0a8606346d842f5859a0fac1e4825705ea336c722825705ea15cc6f842f5859a0fac1e4825705ea269c6d98e45849219326d9c2571a1b15141f88e6685eb095c1e482cd07d615141f882f50a860cf44d88e6696cb131c00942f5859a06346f88e37133a1a8400942cd8792095c24f82cd0ae6336c17a85031d3e37c2566c96f130e2ad44c6435792c6262c484898d11ae0d5c44e45038c6618dc20d42f585ea0b3431d84150c7d0bd61e483a504ae0b342b983c90a0e343420a856919b615d4281854507e2182c38d8db3006e0ec40dc82f5159a3974124864d08ee36a45b280809b6702447228db29a1b0f241d28257093e106c2278453059a336c2b985070aea15a428183c90a8a1c6c6d983b103720bd46f882490c9a11dc6d480811b5e2d966558d0d16c93a8e32684771bc13a762f587b2859b095c1e4849f07e210ec52b85f50c6a18c4166856f00e23a7c74e4ea1848a1f9a74fce370492192432684770d513a762a28e669d3325145aac6db12850b3621d849f07e23a6471b8b55059918be19e8542859b0ec41d282cd0c5e162c09a854308ee3a6e6f088529d330e9438e8df91d23269c1bd8ae88c5f269c61c824904f90f3627d88128793095c7208e37079200641e6862f031a004a1e4c2571d2215a41e44e97898a16ca748c2570a8a0fc427d8e7c96ab14cc32384c50d51140e2818b54879339041e482571d2215cc749ce930dbe394a74ac6b31d272d444774e918bea127c1f88a570c6a18c42a28e891c4a3a2c38e8b490b150f3600b847907993a3e2b780709d1b0024712871c9d1705940b382f09d131acc743c4fb11b93a160e380889cfb237437189329ccf13ec4954e19863e0bba6d8c4c500250f267208257079214cc733818d1b62336c2b4818d168218bc2d94db18876006431780128793390412b849f190236c42288453089e38642b485750a0e15cc66d8407079239f4047808d1d061aa45ef4e7d8e2e39f414f83b31682)) (q (ReplayFast.packedGroup 6 0x383e7078019041614cc24f83f11362352414c8db31c3e38a45db806b04da162c7678e4b96a61bf2714c5450492269c70686db1695387e707820b0ae626c466d82491d25383e1058535093e095c62d81389be709141a34db38b5e16c40094d83919e2f2c4594723867e0a341ec42b79afa0adc038420b84160fac391853a8fa7360c2ec472384160fac00b87231b66150461d87d29b67082c39183eb059a38ca6bbc8c303ae229a654c701081635da391c20b07d60b34654820b07d6150409a87231aee1c026b9c36f056f090415b4ca9880a32a26b1c6371953163470d443b848210ec13e4b89896e131436a472384160fac6f882cd9876352c14c80128417082c09c8257059a2e24105813904ae2be4166813904ae1c043914b8985f2124c6bc87b385f214e411383470492093c03881631cd23a5473047238e46325c73447af9d9e1c8e29c834085f3150419d864c859b082c09c82570a7614f46ca849308ee09241668503067e092409d89d504ee3a12166c2cd009a082c09c8d95049214f409d853b08ee095c1f8833f13aa09dc17c8a7d16ce004217cc7b90f661ed43d781d718310b3610581390a7611dc29e813b1b2a092432488070bea1c8c4ea844d10020224751420b84160b342c682f90c6e386a59cc205054129a648f897913f31634536894485f30be4026860b07e23852166c20b05f201341f8860b1d5618dc70a420b9be21c0412b813905f227e45348bc9187615046f886a50c760cec6f685af00220814166820a94d318ec5348245160f081c6b642f9827201341f8860b0bea27e400a8b070c6618c401b8df117fa1c041bd837d145e395c2a0833b038e149c17c83011c523972583c13913f217d46f88ded0e020dec53485af0b62082a534c53b0a7a124c09a807093f3399409c474b807200ec5c44723827236541bd8700889b09140e3443b844a0a8220ecdb311710b3611482a0851f28143ee424b967224b2113c251068d013609c8257009a089c24f850719b608be6538b071685089e09c804d07e2089c2288505045e2dac64b824b0c1618f414781c903be3a72147c63d1ac614b2125c04d044e114409c8505045e2dac64b82571dae3a34759422f8bea105c5a142278876013428680d301b604e412b82cd092614ec5348139009a095c5198d050a1a036c069843b051e0b34249853b1856276c20880470c7a30ec24c841d03be092c2628e8d044e1d2c175822f1c99089e31e836d05c639341138302851f10742fa8417145e329c147441d87e2107431c84111952329c6b980708877013409c8a3304ae143421d80d31a0a11343918b6b0c7a011c7558c3b0b5e092c044831d1da9092e0ef80110496081415d833f05c608c2391c50d01a6036c20882cc889b10ec06980db0c7210446538071067e0914734443b81a6036c20ec417059b329c038828f9d420cfa026c13904ae013424f843b14ae329c1a0813d1d9501364fc84510a4e095c09c8e4b192e27e4228804d083201b42fa806f089a0b3420e87e71dba0a3c29d452b85e2045c175428f8b5e172c147441d94663b7464b8cc701163b6a166c52b083a325c391863f0656358c08a8df30fce3b7435282cd0022081471a4df3998e0a6401d82cb046127e609c82571c9627e451983f11d910a3e0088e3516ce0a3c36a4ca99016022404580871be527e64fc81391466095c7258c9707e2182c6548e0f0272095c7258a33192e32a476e8c970a7616bc70f4edd827616c429f4e359c6a004276dc2991d3527e609c82571c9628cc1f889f91d9337e464b8ca9998e39a24fcc13904ae392c51989f9192e17d4318841900da12640378ca90a7616bc2d88e1f8fce082e008824b0416071a654cc971bbe2d4c14c8cc70d423b2442986db10111c8e1b68ca90e4527e609c8a330bea095c7258c9707e23b2c31f841913f201b424c8e1f1bf23b66663808b1d9d387e38c85d7195e16bc6b180b51c3e3b3e32382990d513b2e2fa8413194e2d0c19f83410d4e3a861248ea09c97124c5328ca70bea0cfc1a08b43027a1a9c12482451c953a3676580f496b302445ac4e87810e3a6a729c08f1c612ace14c8d4b15652e9e1268928967326142ab895c849b394c4bb4139827217d41268e930ae6295c31a86310ada15cc2a283f11d1215b424f8e8c8d631b7c743424d9c8204e474986fb0e022ce41f8860b174e18cc12684171caa1bec38089af0e3a2c541a486b10dc6236c47388eb1c57237c632c68f14811ac64c38979123e251446b8ec1121210b416c80b518ca110c2208521113a03f41e186b10c092e9e37d8701167217d431f86bd0e1e2d4c32484931cae09b458a8a2f02b214f435988db11ce163453688de96730d2437483f10a5e114422784150c6a104c3188b15135e1c7472a85b71cfa2ce476889b90d1e3b3c71549b99da22dfc37188a111be22f446c84fb14ee20dc157853119620f0c67d81a51372159259ccb7f1cfa220440188f1130e25e445d894511ae24245d384ff05ae0abc1cb8395017a072c1e187bd03222ce428b4ed78a42341276ac06310d60c0a769c0b505e13b4637188ea816302c401c4ecf91ce0e6447f4ecb83163b2a766cdf513153b2e0c1853e9d9316c429f817b0bb93b1e06b850c9a9711dc6a5424384860ade15b827c9a9311dc6a44ec391c6166446f4ec191ae) (ReplayFast.packedGroup 6 0x18d4650c971122e290449e4a8582de0a74504813508da19bc328860b1cbe1f0c480897b153622ca236c16f0be619e414e846d150a17fc0f781e7134e2edc618847116292a160b78679053a3902236c16f150a19e414e86330be6388433c85ff08da1bec5748277134d2a1633c856d150905be650898d02de1b7c47849998a462662669c0ef00712a4e06d8a92994305bc71e410382ee040a60fc30f0632221a081c1710205297e2b48ed68be717c4026416f8c160a7432885f314be37c43388afb0ce6051c09a8d1d13d6307c31a8ca11a1a0d240b789751306262c45b8cd3120905be5bf8ceb1102200c41e8979131a22ec48488d7130e1bc456e82af175e121435b83c303a60a2c348816e99d71b6c4bb88b9120e334c4c24ca1826a15140b3843b06820e4c67586db1c1226146ff868f0e19307e68e8651194235fc4bc891f128a307c6ca4d7f8db625dc48e898518ca250a650c13502ce36dc6504d1d826a329c7458d0d966a0d12650c54508763284675c98d1212118c46b4ca18db625dc48e898512c232063478a9087930f2429f4b6586de09bc19f43c98e32175c29283c894bf0a743338df093d735f46db47af8aae258a2e6ccdb0a790b8673089d4854324742168942853b013414e82a10bfe1ecc170846d182a17344d38c3106fa01c42388c971db1173613b8e9f16ca30c2236c6330d7a208c32442e19d221bea150c981054225f2167c3b11afd0a8614e804d0bfe1ebc72f82a103c207ac112822b134e1bec6f6870106fa01c416782e107260ce429e858d0e190b8652f89d50b1a0c0c071851912790b3e4d1846d0b9a3282150c29d009a17fc3d987af0d4a18fc41182e103ca07044d386fb1bda1c04389834906fa0b3c03884e7094a11a41508393120225ec5d788b285c317fc3d9882303e209dc3808ae91a8615b438e87e7104607c413b8d430bb60b841d483a700251ebe3d789808feb06342d942a1868e0a8409d80108f6728cc0f789a68f5f0a745fe8631039513d629b834485c307c413b89ea853b01341708df1053a1ecc60a880909ea35243d78e37031a36ba14eccc704a20a7423884770c92079403886a9026a38dc11347b39be20b843fa8d490f5e38dc0c68a5a8f5f352476784790a6611c43d987ae8feb37c4170804d0c162c0c36d89770d1e181c0fc8c1509ea3b64400847108ee09440e381e50c92365403886a91c6e1fd227ac13d10e627542a18e9f1c6e11c423b807109ea003a60ac47907de191c2618ece853b331c12881c708ee192414e86a89527336c28849a38a7a14ec09a846d00e121ce09e89d5196e0d042a18cdb0876059c3f4c4950b151f3e66d85110fd21422358c43b098d176e4d1808a8a4f01342ff44c78bba11542ed42e1809a18cc3188df105c225e448f89f9084211246d78527084211243588dae85c3131c6f884490c6601343e785ff03ce0834439818d03162cb4170830290e711242108a5a907f0ca46ce47cf8892108441f864d0a72296c0c683468a4f17fc0f7852689eb062427a46b18bfe04ec41186b103e20ec411346b184ee0d12281c00f1829131e6f8804d098e17fc0f785030a4f04ec6ca854308e20ec462d45038892108474d44f582ca02ca263cdf10c6218cc026860b0bfe208c324868d0db63852224c6a319d510ee2b58e8e884311dc3508646883f0e946df42b78ad2142215ac5090a22036429642598ae22d0a0e5c93d12b6166470d41bf839607f40df425780de21ca105ce8b1c0104fe68e8340823b004c09d8542809b013408e8a650416127c20f8e0f056e150c2bc80170a8a0fc412b813f011e09647678e6684b3013408e8a650416127c20f8e0f056e150c00b857904ae04fc046856d134e151412c89b104da392a12cc4210c6e107c00c83f10c1609647448009162a36640e485eb1ce5095e026811d14ca082c24f841f1c1e0adc2a189a71c26320412b837b1c8a04ec224863b0d4a131c00982b508751126026811d14ca082c24f841f1c1e0adc2a1813b134e0dec7098c8104ae1bf435e8503067d0ade105804d0a8a0fc46f9844882733a944c0411d856e04e400b820b09ea15e41f58e0f0a8604fc047811d1d9e390208ec04d041613d42b682b702721024293849f0bea00641f589a7002e15e47078543027e023c04686b102f621bc12b8633006e083418187cf01c204723e7cb151c011ac64d689af0c7e3b3c15f87ce89eb0adc105804d0a8a0fc4224c6b116950f3672f8980856f34342fa804d1c1e082c24f854504ae37cc4d385790ada0dec574871d056e13d4224844f16ca1a94726840907e22a4c1e644f59cae106427a8e4507d21a942a184c70276004a6f9c20b093e095c6f98071026a316a726ce5d098d37ce12b820b16ca01342a283f11bde2d2a1e6c3cd027637cc04343cd80220f32686c04d0c62395c105849f1c1e150c0ad80711c8a343270ac943123a29044bb404d841615cc12b804d1c9a18e420381391cc637c25b2ce5d1c89140e1208b64809b082c2b98cdb009a37c41f58e451d2501361058e4d093e095c1f8860b027201342818e151cc7336c1248e629c9b082c2b98257081e04e47268df11cc7336c3268e5d8a6e32da726c40f19b6127c12282491cc6316a714cd7d0685383e1058e291c1e3432714ce0f041615cc71982570416387e29a8cb719b5))) (q (q (ReplayFast.packedGroup 6 0x7367318035170e27dc37186e9062a321c5ae836307261c1c1ce8bf10c0a15140e68ddd895216fa6dfc66908e213a42bb84a4991f1c446da4c3f89d212925f8c3dd117a212e3c58b251bc90f7658a8700839b1d0439683150a8a269c2e08a9d04b60eec00f80bb039a087a0d5c16f0eb635ac0fe81ab196a2c141ee81ab02de2a1431e8e3d0db632b44838aab170e212c182830f11aa386c1d2836d00de2be40f98a3a90971aac5f8836d1c3601bc335847109d21294663854503e613f405a884a97e31ffc46a841d09b635646754bcd8f221372360c06d1bb90f760d581fd02de2a1431e860b155632d45828e63006a27dc18a83b5087a1aac36d8cad190e23545ae8b8706c60e743838e5d0c0a19ac23884e9094a15142df84a913510d8e371870d1b0e1a646df41ab82de2a1431e84ed1c9a0d8c18a830f035616c42d783dc83571b6c2768e4d120e06ac46a4363950a05bc31e84ed1c9a182c1b185b10b5e2b6436083dc8eff04d44f545cf9b2e1dfc4d243dd9c7a1b6c48388530e2a35f435182bd074e173c1ee4ad98db621f2360c6ab160a00d44fb8e3d0db6321c42988d5049e329c1d7833e86c705bc542863d03fa1b041b18b050c1600d44fb84ed1c9a1b6c48381ab191e23543468c3e93cf329c3c5c3410eff0cfc09a8e148d8313b4726860b0efe384a1b1cb05076a182c01a89f709da393435586c108060d8c6c346c18c161b8c1da8e63006a27dc2768e4d0d561b6c64388d51cba1c3434c89431696146467c836b136e0efc0b6899e86c7397464388d483fb05bc542863d1be60d8c6a68dfd1a9a07f45f888ac83fb35340fe8315135a1b020fecd4d03fa2f3236bc9ad11e909860d08ad90b8a120c6a241fd9a9a19a40fe809d0132026c43289ad0b8a21442a289e683fb182c73180351a9a19a421e86ab03fa075460c83f704c239cc2cc859d0b3e1d143c584330e0a1812130c6d7006a27dc3748c871aa2098473388c883fb35340fe4e73935a23ea0fec60b087a07f4656c6e31959399e1c9839911c628cc732cb25134d0d8e1b18e089c9b19ac02687a686c70d8c6b5c6db11710d8e1b185de979b2f3449246c191f6166447b45df8db637fa0fece63006a27dc2cc859d0b3e35ac0fe874486c705bc31e84ed1be61634542860b15560d8c3d385df0db6398c0d589071cba0c5472641ab8e2a365c64786c10d421a8c42981ab1515398e0ff869b0c0d39761c98ea7194e0cfc57c8341049207cc35382f09c9b00d44fb8d871286169c4988943169616a467c8742969724c41ff8b4b1c9712342f345df89da1dfc18a831910a2177c420477f8c162fbc0e4877f1c4a21423bfc09b01321dfc1e04c8f89da1c54725866d191d392e03881b10d61386e6cb83a519ae0cfc70ac24900e11e9e33584710ad612923bfc09b01320e4c1cc83c3109a0d2419f8af90682092409e843b0ac61dfa1b1c60b006a27dc3558e130db62354498841d061e30fc67083630bd61a6424587a70b52250a01ac03500661822709c849061e31da707c43b1b2937ce0b78a850eb636766a68dea9b33269c6ca4d4d8ada35322efc5250bbd363e23884a48eb71b6c4b641298eb61c840948d2483fb1e2c0fe4a8582de2a146cc8d9d1be215cc6c786c30dc628cc47442b78a3e0ada555c60b07e22aac0264d9d916625c44b387f3105e21c4168892b1be21ba468689ad12b6240418a86e316ba23a46ce870d0d321a6c6f98d871b7d37ce1ff85551ccd36fe4db836b17b6267a6cec379072633345088135027a380468cc26b1a3136665428df11a1a39ea6c3cd510dad098618a859f0b3a1c2c1cd8be11ad61d1436b81d504c2099c398821f104a007a6b5c59f017507f600281fd0866182269cc3ff0cba179a689c19f0b8934362b6870f1b0d2a160b786ab0c1637c43748871105e1fcc4b38971119e22cc67081d7061e194402685eb150a122c4958c8712021c44675825b1786269c47483730e0533ae18786630f561cf406282da987f075c18785eb07ee33845f08d59187d321e0eb830f0bd633842458363190e1a643d3839d1aa2198c3d58bd70e791e9e18787410f4e35643314c8783ae0c3c2f583f719c22f840e98c3f9ad6321c16d4a858ae6144438080b51a25271e0bd8155036926e63c28400853b2804276851f0ad22e643e986c302f6055402681b508b2043c28541f1862a0c5c442416f83e205bc2f98a85138e1c4c4dc866f053a17fc1168e4f03d607844d38bb708e2389a542c1f1131605bc2f98909137219bc14e85ff11e207241168a7311ad26e60f8898088db034c288422d9b3226e20f8ca851d6e17cc0b78d0d0cde17fc2368c15150a07c40f681e103d608b41158bb7134e11c461880710692058c0af85110dc61ea469c876283e317cc0b78d0d0cde17fc2368a850c1618fc0f883b5054a30fc411864d08e2389c2a289a70ae6096c7688e7d0d661f4445e88e311be13f4535859917f603143df4c3f870626e60f789a7186107c60e4866f0dd214bc675834904ee269c37d871d0b6e30fc6cc8b7f104607c47688e7d0c9219340dd868d08ee1aa44dc827f004a31e437188e7117a236446f82df0a6202f43de86049b3309dc33781e7162a11c45db4d7f8dc6237268ec6e3117934365428e4099d71c04574856d0e392a160b7829d08da19bc72f860b150a) (ReplayFast.packedGroup 6 0x358c2468e41049a05bc0d58637091a1afc4ea853d0a762bac09d86c30d7a1b2c380837b1af20cec19c89a308d21f9c59c80108d7f15142b98967122e2744495448d849a123435f86c48d9319a402683dd162e1b246c746bf8d7e3ada362c1ab091a093475b8e5d1b3112366ce824d035605bc362848d0d7e1b0637188e48d7f19a402686c1171e01b40378d8f0d7e377a360c9a70a663912246c6371ada19a4026848d0e021bec28886c90d7a058c6c7807104da1922246c6e90c6e1aac36086e30fa2213446d88dd07fa355c41b84fb091a299a54fc26d0e011b066b68df5196a36c46fa8cad0c1627dc37486ab170e2794360870d07262a7c35e8ac0953f212c5928a9e8d831a3436086691096191c0c684790b9237924f2c9d114ce27942ac8d549bcb06346f287ba9beb19a438784eb1af21c0a6b6c6690a8a269c2b985331c8a37d2362cd9d049a06ac31b816f0d8a35b44b24bb38dc6239a362c60b0c6e398437486ab1a9a27dc65a86e3195a1b1446d88dd07fa299c6ab8bb31c991b1631b8e610d8937d637188db13a223726cec24d1b3a35346fa4e5d858219a4556837b1a5d36760b7824d035639746ce4813934e15dc4094e5d8b1a3974730c669009a15cc29e853b0e02158c37d851108e21af43538e7906f638c272ece5d1a9a37f272ec60b0dd218dc35589f71a9a38bc6bb8705195a290449083fd1aae299c5c38e4d906e3552717c90d0b322442246c48d1aa9204e58a8c188d8b19a45568d9906f60b0412481dd0d8a350c4094e1387260c0a6f9c0e303f2009a6f2c3af1cc1374623c8247026a15d42a0424d849a06ac31b86db1d7135de04e809710ba10b42224d6f846208240314d6d922629b449c44eb89d639326adc36d1ab509361268e6a9a5f09246a181dd1015342e1ba881099e334f41014c9386ea30660f48d60849b09346f84b5782ae2c1e5b585108b93108400886a30b9109361268e3c848f11e41f78a9914c507760ee824704f929d60218446916311e4414424d8b1a05bc0d58637049a1944336832f0db625b448e8a67126109360b7824d0eb51e9e2388cc68d9b11c40b28070849b06ac31b824d0f4e16341978249160e163419782c1049201bc55686cd027a21cc6a1854306de11dc38d84ef0daa0ec46b747a78b1a2ab42b48a011d5e275409d88b10d99093630581ab0c6e16343d3824d1b2a16345568a7504a2093c5ab858b08e2150c09e86cc96af059409a854308ee3a1c441c8731106003a53acb5714ea162a5abc13502ce0d12556c4790842112408e4a9f80da377a542ca2314eb11c43264a23944601c2126c2570ac6275453a8915125209344e84a7584921b345ef8d6d0d1a29d23d3c58d035618dc707858d049226c43d389d5160e1b32458c44900211e9e2a286db123a274449846c584fa350c0e481dd1aae1eea317c4eb0f4d06ae0d5862f19261b123e9cb150dfd18be0d5862f12f91b5e4d382c31ba118be0d58eb702de18f40d586c5009a36fc317884b031a0ebc21085028c5f06ac362816f0c7a01346df862f10951b160d58e6a8bbf177c60b462f87620ebc28184770d4218bc325441d8d3210c430241cd874e0ea428141ab82de2a140e681ab0cd21d6a0d5c1cd02de18f454281ab0bbe10742b98d4d07ba2e3c36b441d82de07343ad432f99b636520e6c16f0c7a2a140d585df039a15cc4e486691582013438083dd0a121444387852318660cbc5ab853d16ea005405685b316b22a7c1b1c20d060507360b7863d150a06ac2ef86ab0c16073420e86510cda1b0c3628a0719b61f4c60c836311622ab4466436382de18f460c86b30ca2182c6858cf115560d8a685c8bd19c22282678c135190f0dc46db4c1999b62a4c06d8e2e8fa7147c2f0815d18fd10767048a8503561f4c02681cd02de18f42ef86ab0c160d8c1da8e3d0dc61b6c3ff887d1172386c46a841d061e338460c8d5905b60b5c245814f1a15305e6be83a50f15007e00f821e97e335f43c543638db632b43ff887d1172241c731836311aa107464343639172241c18a887d10721ffc1688e5d1332226c54e81a1186a0efc0a983628fa701340b782b70c79177e335847109d210442b884a4839b05bc31e8a85035616340e685de89eb096c038429d8132026c1e041fd8782329c1c9878a839b147c2b48a0117321f4c75785630d861af438a815502f6013414e81b50b92142c067803c83572a140b7863d0d5606ac43687ef116225944948e090dd219a40268dbf1a9a25643718b8711ce13d446681d7061e338416b826719d506ae0fe816f150a18f421e86ab0c1606ac334804d1b7e07343f58869124e35344ab86e311ca203c5c7cd79171d203e2a284fb0b7e120c6978bf08daf1acc47241cd8cd201346df860b1a9a073445388ad0dc62e1c45084f5113e1b5c4d688a28f93003c60b46d7908a203c3e486690dd21aac5ae830b1ab21cf43d586631a8a17a421280bd139e309c16c41cd9a9a19a40268dbf0dd210f4355860b0dc6073442c87dd11ba13d44618d770dae321e670831505ae074c60c835b09162efa27ac669162a0f742a789a70d7a092427a8cf0839b32b433486ab13ee2e1c65a81cd190e15145f885bf1a5f1a64647c4a90c09321e37486ab07ba323c4fb8b7f117e35640eb8ceb19c12fc62a289a709fa17042df825b1a5d)) (q (ReplayFast.packedGroup 6 0x1b6c3478c79120e2d2c46a88530a620c2c13f8d5917ae1d0a126c75b16aa146418e80e3160638f436d8a2510a607e41d78302836b38240b7875b1c7a06d40158e6d0c162c1412689d516aa27dc01a8b031c221b6c3478c79103628942b189071696235421781f91cd20c2c0dd8251038e35645eb81c9136909362a2843b04b62d5427d802507fe0fdc27e8035083a2c0c36d868f18f2289448388d50a62273c06287350e4208043a042158616221a0dac16f0eb600ac58282150e3205bc31c863b0c160c7412684c702ba06d414d84e705d60f240e4847112fe17a20dac15d160a093414181b500e105760ae815f05d906d603581e9036a32f44fe808f02f6005c29f8b0f08f90a0e2928049035e06a42eb807109c207a417582731add09362a2843b09fa07a453f42178dc6222210ac16f005618ec31c8b05042a085c653837709ce0f242388df0842f37c44ea85631cd2077c1288de71bc60bc210ac5450ad610ec27e8ca703d23b4a105c1e903be10ec4d18c5e835715ac27385d6805706ac4bc802b0c6e247c4fc84aa805700ac4d681ab02de262c255802b0c7a09344b1843d117616344b78979107a22043058909062a2aac10584f70ae614443618509016a0d244a28523113a06843eb8825186a170c08280ff02ea0a0c10b82150bd6181c59384ad176a1002105c16f035600ac12684db1c9e1b24015816f035625bc4ee820a89b706ac484816f131600ac31e88bb062a182c499896f12f22aac374880311021aac26d88d71c0a075c670848b1302137467583931b0d13766df884a89b700ac255871b134e14cc36586811c89093645d896f049a26b448444038e6e1bea126cd0d11ae1c3c41a86bf11e100ae01581ab095618dc534402b835626340158b50848f2aac15b402b82de18f421e81ab11762634255858d12de262c40188810c1600ac1268963048e13dc20188d703ae0c3c670865d0cbe17ac4a28b271a6a2c4a201c96f12f2182c1b68b2d0f5e2aac23685b3097a13144c08dd113c22022123c4ab02de06ac4b789791316182c49985571556260412388d7061e1bb2123c36d165a100c09a813d140e091c2e4880888070db46db424d805606ac0b7863d095616bc2d8871509da36bc20188bb12de25e412684db11ad100e15e865113021a8c70e424d8b5e16c46d783a706da0c6c391402b82de18f421e81ab11762634255858d12de25e44c5880311021aac3058909062a2aac201824d12c613ac26e889d133200ac46b44dd953a06842ad855d09ba170a275c58d100622044998d390aae2d742df84dd936e1e4c26e84ad191d0936484898d056e16bc2d88daf0d56182c499898109d613bc653824c89df25bc45d898b062a20f4401888111ae381433084f90f8d0936275824f068a288c29c8135049912ae27789ad09551b162918d0489df06ac2778b51131919b6038866b83d23892277c1ab095613bc4c089d50fce158c6be88090cd61e9a277c1ab095613bc4998cdb13020dbc3368249155a1b12277c545035613bc46b898d02de25bc4c586ed061e22ec31b89d1123d1bb64b7898b11ae274448f8637117633840eb86ed05ad1ebe4bc860b0aea336c55589811ba2281c12486c5946e0d12277c4ab06da06ac3f481ab095626041b683a51c3636dc57c84a3027a2ab440444ab835605bc4b784ef0d8a1ebc4ee834913162ce446b8ec119360b6445d80b5155614443058637123e1ba440188810d5624cc4c08d4d12c612ac2aa89e496731b1427781ab02de25bc3d789dd0d931b244c049dd931615142b98577162a12aa3d7c6c509de06ac6bc867f06fa0dec63189a713aa20243d389808d8b13bc3d786c504161b0e37f86c30e01082e0d5816f12de262c2a28573134e082c255c93311e2242446b834b13b9082e4c5825b11e21ba448489790416306431e420b92c6182c499854512de20f440188810d5610f431b88bb062a082c1ff82611c0e140444e81c9016a3862105c54504162d740cf834f0b8a0efc2558395072e26a2105c5450e7a1eac33184fb0bd20fdc0e480ab014e082a362c4ef03561b144c047af8e1e2a5238dca330d862fd2365c1ab13011b1633487e7134e1b1435e86fc89df06ac0b7896f12f226343658b51069226044c587af065e19b413b827306ea2ab446b8ec11672262c4c0832f0cda2ab403785690e360b6416b80b503ae22ec31b8a370a8611dc27786d50d1a1a8c6ec8daf110607e42268086946f14dc09e8e0310111ebe4c683491302262c4998a3716f2194413d86f11c1e1eba5bcc9810ac62ce64ea880904a2172409d83b1068d28de1a489810a8a059c5038aad13ba329c24a8cc7146e20224eec8d71d82274416b891f03ae18dc45d46cb835626345a8816f03561b2c3f4c9810fcf27542b1880904a22be41a28185026a281c2e446cb931a24244b7898b0c16260436f88f10a8a263441e880311021aac36586510cda281c1978165126619842f489dd11ad1b2e3658aad0fd217243f3880908ee28da3f4c13b0fd21734575c24906891fa609d8341068a062412888090166150c0b287e88fcf17246d78809049e350a365c56f0876281c36282490d421a8c6d7813b06891b161248aad17be350c40446bf8ada2fd20e6c1350a8212f40e68340891b0a5c1a0433b802632aa126ca070d462de20d5c48d0356) (q (ReplayFast.packedGroup 6 0x19862b6804d025219766bc8eb68c7b00ac1ab801d0c7a1c7432e88050af21bfa32ec6fd003918f600e856d09d6201433b8eb7026a36542d785b10a06093c1a244eb803a15b43804357803a13ac32e83570ca21ff45d9816f005618e431d860b0eca1a3c024860b0d6e2894192899286af00ac31e871d06ae1bec00e463d8cba13ac00e86610ca21ff431e466182de00ac31c85250cba13ac1ab863b0092087400e804d025235e45d98661071a048e0d78163064a048a330c27304ee28940fc8325046119762758357003a05bc01586391556197438e86610df5197632e86618ffa3b4232ec1291af23b42275c357003a00ac275855f8e3a1bfa275c357043a00740b7802b0c7218ec27584dd0e0219442af863d976617260b7802b0c72149431d80490b5b1a3c30586b5099214e22afc1af00d601b429280490a1736542d785b1064a142a29cc60b0d1e2aac510450b824221ac1d7878a89d71ba4305897311a2137438086510bd235140ec8ed1035e051c3fb88750b6e14bc09a8169016a035c49683ff079213f226ec8050e010d5e00e816f005618e431d89a706ae13741bd8273064a0124275823089df23fc18588cc89d73b445d981f914491376015801d0ada1c742bc8af689b712fc3544357805600742b6871d134e15e413b8af685d307241744259870611b412c421d803a0d5c1c1816f005618ec193860b08da1c04328821c895704d459a8a2288db15dc33589a686af00740b7802b0c760d5c38e80ad102611b437f4357803a15b40b7802b0c76182c1ab825908db0de4720444f839235821abc16f0c1600ac31d8639003a15b4126806d07ba19443b282e987163582170c56d00da0f74035884b1446365414b82510b5e16c438f42598e0219443b28d60849b15b4402804d039f073c38042478a4a0cac06a81af166d073e2b68b17162a1bd4094c4e71b1d040e3808e4701aa2012056cb49162d00760b7802b0c76182c736812912f225bc4c3898d0ca600744b180ad0206235c0a8893313561b7c0e488f1155637c40d58945039e202409e82471afa11c46154247827a350c1a0829704920ea466d82e0839f11e41f784230a2e18142c6868d036b20a419741ab84a237a20a8c6530aae375c27e82d50de1040e4c3896f131a0c9c6eb81c9036902b6094801d12c600ac4c3816f12de26343298979107a200c4408e6d0c7210f43058909015a235c760835d135607645668aab08c615142ab855b0aba0b644998739136e02d43c1850b0802148c1f28357128a145c3048287183502b6094801d12c600ac4c3816f12de26344bc8e6d0c7210f431d860b015a22740d083171bae072455586df11e22514081893313e2054405a82590a21054641e8881041e0414174802f0e5a35843a0834905520f0a081cdd70392155c27e8d17016a0d2418e82f2815b04a400e896302de25bc4c6802b130e18e431d860b0656375c0e48aab133224cc2ab84fd1a2e02d46d3401d8b6e00ac094898702de25bc4c6865312f239b431d86390c1614bc5668a171556007446b86df03b223c40a880ad113a0c4412389330ad2147c28580b518660b641a48db6815b0cb40d985250092048c09080ad02060adc499410389ee2c4464380e0803b04a44c6816f12de25e40158987142e072431d801d064e06d200ec129128a26340b7896f12f200ac4c38a1703922aac2db8653107a200c4408e6d0c7210f431d820f0c16242438c86df049a23c44998d3913e2007444e83170356040c28c851701ce03942278aa3039e26ca227c735136e1d043c98693008a1ad2081c5b7087a14bc2c6810304b629ec0c886b08357157c60441038e6a26dc3d1872f0b5a00bc081401d8656149402481ab0b1a146428b80e30846007409041ab8a4a0cac0d58cc4848f33fc3778a6a82a3235c401888112123b041ae846305b212240a884f90ac106d651d8b50825305bc3ad816f005618ec0da812916061b6c4bb8dff12861a3c51285190417082c386412982de1d6c70481b5005605bc31d86db025226143478a250e1a2d5428c820b872637ca094c02b02de18e41238128840b08146dd412980562c1436d89850d1e21f441c87ff036a05bc7368639087a18ec107860b0a5e2aac40d8423041623545aa8b4b0b521454217844f1136030c1888a6b01fe0404016814d005e1b8c094872c889f16dc19681b30a4a0124091812108b202d405680e1099213f40a38e750793017414dc7a10ac9082e2c68e3d06da082c1d2887319ae3802141c251038d06d6015816f1cda18e431d81b505061d6c704843d041e182c36d89850ffe20e443e890712c21a3c14d88d5061637640fc8bcf1ab237fc3868393073a0e6c5aa8519083a038c3a083030e5a1cd4192802f06a6067c082889a85371b6c4c2868f12c2241c5558a251c7626640fc889b1c220a6c2c6870d153a0c741c98545060611b45a7429b99260cba141c16f0eb605bc015863b1cda06d41418e090c162c1436d898512c21a3c5e7890711aa0c2c43e88390ffe2f5c6ac87351bfe2d54386841d0a620e6c3a042839c121d6c36d898512c21a3c51281f900c237fc071870d063a384a0dac02b02de18e40da82470eb5093628f856914be31fc28480db089e32ba0dac02b02de39b431d860b036a16342d785b11c1209343ad8b0516aa27dc01a841d1606) (ReplayFast.packedGroup 6 0x16342e8870d02d20edc6e441dd8ada012429286e311ca073433a88050cee1ff40d7850a839b15b402681291af5042e12682e10d8100a60ee897d03ba00ac00e80290216201433b85ad00be3adc2bc81cd1b2916b638e8eb7098f20142bc84538ffa1bfa17ec5730a2237b4713821d88e23b1210bc5e9084a179a014c1dd12ea00ac4c1868f043a234c014801d02de18e410b880505fa147c63f82b7186603442038a0110161634371870d11da0e4c11342fd900a051c32885b7113221e43fd86e90c1614bc49782fd054a241217ec5e707fe0c240618a6b04360f2210bc01d0ada0774015816f0c720134094865d0e0107760ee8971003a077401582170c1605bc31c821d0052131c4b982fd100a1b8c47387fd026a1bfc6db871c85fb20140a388cd0fde20ac43686510dd214bc2db829b1252147c63f82b7186603441f884070a822ecc2f787b50c86072417e8226853726ac2f381d905350776305816f005618ec31c843d043a00a410b8651041e114c72f88cf12f6077427b866b0b5a016444a8d4510360c440ce80bf07ca0414200802f0e661e120eece5f041e19ac2d681dd0ab224aa2d6c5c900b217a435b86b5103628940e8828109520114427879088a7182c0b7802b0c7618e421e801d043a085c328820f100a051c22985ad0cd71a3c2e489f70bd2351463c86b7066a28940e881d905021cf466e45ad8b5a00ac0b786390c76083c00e821d0052085c3288805028e114c30584c71556351433585111866058c29e8b750a8216cc3218cdf1da119ae32888970bd2076418888330fee21d440281470dd224b476883ff084a0cc43fe873d194a1bfc3bb871d076a0da22d6c02b02de18e431d820f003a087410b8651100a051c229843d0c1616dc2d685c98d1e27dc2f48d4518f21ad440d81d9090617222d6c5b70dd2182c29788750fee20cc55585e91a8a0adc0ec892d05370ffc212805d0536273a229c60b11a2300c42487cd08a623242f486b7179e289412e823d03b5114e3e68849087a182c2db866b1186147c15b84530b5919ae2f48d450d6e1ad440d83ff04ba17262548c68898f15142b989a70cee077210bc029043a00740b7802b0c7201340858217098e13ae6f68e40898f0adc46787010692225467f892a842f042c014821d003a15142b981dd919e2254535892a821701340b7802b0c72042c0ee8471098e363a0eec16f005618e400e821d005201340858e2703ba04a46b841dd9ae20adc38083491af234743718e38821700a410e801d02de00ac31d85450ae615dc4d381dd135e19ac08586e3117a29ac444410b849226c408541dd8ada15cc2a2871d0066085c68e8a6b124a23d462288dc82170afc0ee810b01761edc53587b8897322f41888888817709246a140338aee35e437e4029805225f4014801d006602ec33a88050dc61dfc4764123831616ca05dc16f005618ec31c801d0176013437188ed1bda0dcc4d382bf182a34ba014c16f005618ec31c801d0066048c4b880bb12b225cc19683b501ee00a422a84511bfa24ec28c84b901c613ac33a8805035a2c2c0ab86e313d6239a275cd8f1c4d00a605d8959065a01246fe893b1556146407185170242108c0c8802889731fbc2a28573134e24a412d8538824712e4091868f02de00ac31d8639003a00cc05d8a2503f2256c49e859917f61c340718393004d12e6091816f005618ec31c801d006602ec1968049043a182c25c84550a46114451281f90b92194427589af0aee363a275c60b144a07e44fb84eb0e0117263478b1d0bd113ae19683b501ee15144d3825b0cee0afc0ee8231012626c42e484eb0cd7042c6bf44eb8a7213aa2e4c8171a86394229cc59917f613f42e081490f7d13ae4068d430dc6238a25cc16f005618e400e803309d6048c0b7802b0c7618e402484b90ca216b225cc4b90e02007225cc12302de00ac31d8639003a00cc05d832d009208742bb89a70cee0afc512853903f2219c27982310972024c325412382de00ac31d8639003a00cc10e897b024613ae4d7805f0aee11c402684a5098f137c76741238176182c0918dfb127e146437180e311d6181c1abc1f9083d048e05d895d11a220cc3fb8875087a182c34c869b0246148c4968dfb127e203c5c38bfb0e02194440285e91a8a051c0ec8425136e03a44cf41238d361a6405d895d065a01240918701100a06b41ab8120824720cc43a843d0a8a15cc496812306af038c5fd893e8247047c09080b5032214042e085c507fe167c4d440bb865a01242b687130366149452784c70b5e16c46ea886a8067048c4be812312e200ac2e4871d06ae0d24305816f0c720874091897b1cbe007427586510df209ec57e838d00e2270c2508c97119e17a43e7802303a20764480860b0616376435a803318da027440d893d0952256c4958531017513ae01585c90e3a0d5c091801d0dc61bec2bb84ea8c7b148c28445c9824625c40b7802b0c7214941ab863b024625ec024801d0a721b8c27384eb9af223a21abc12312e200ac091897b003a0d5c38e86fd0ca2397c37f85450ae6269c12d89011bb226ac019802312b624ac49e8599090214c45ae870d07362dca1abc12309d625c4328802b024617244bd4123803a05bc015863b0c720d5c31e81230e3a3adc3fe8d790cc315dc37d41238092149433081231009)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ba15dc2bb0db3082411b448d891a0d12163c6d90d9e0a4c16344f388be117424c84f290f7150c43d853c95471c042528d78952715e44d38a09166529ee1d78da494df09ec1c844c784ee3262019c4c70065103620685f894d326d45d384fc94c31b6c4b74a5f88ee150252ece5f0e19276628580708d171a2c38f89d88cf719ec5864809992e202251bc4e908b528b66538cc505da07bc06a8070944719c451147b38cde1ecc510c5ff009a17ea30bc6171a55283e65b8254940310bc302466195d219846bc49fd833a17021ddc3bb0b8527e60cc85c287771c341dd86b893ef344c4db49e585521ada019c0330df5047623c811c93bb183428b843116c61a6c2988741173a1cd212bc2570e3d27360e682d6936b2c1449949b38dbe2fe24d8c635197d1ed6337822d0a4e1ed24d6c3251b7926a630b8a40934729ac44e47bb801e004c00887ba9327273c10b497f893a13ca492c2bf03d61fe2441c52509da2cf2429cb87109e26dc5e28c46909f195c0ec85e88fe300843f84833809220ca415c18d10550f3635583cc9087371c52e48398e1e373c5298d88903b1c4c40e8a61135d1fc65cd8c668d3f1884520465f8cbe1a7a012c0250fe112ae2558070906b04f444148338a462d6a311c62315350bf630682fc905702346e0422f80de08ba412c61f1bad205e1858d22902715cc284480f86362932406c17b17fd1f7e1f587de901709ec60242e1936e1cd44cf82e10e411fe619688428fd31ae42de83c08fcf0e5c5ed47d78132026c1e147cf8cde17ea3e6c59b03321702170c69305c11efe3498c6d0c0d1ee6348899e8d370e6c34d870c8f6f199c21047858cde17e43c285fa8f6b19bc11685fa80cf108c03347af8dea2cbc58a47a183da35823c2ce570eff0a64042864c8ee3108c264845681bf02bc0ab80de8eb7030c44a474d9b1e0f7239fc93d17f6256a399c9850d1e2632391c08f15691c7e251868a8e370ff448f46f988e215ac29d46ef839229fa376c1c1007519863418660839b03140e646cb897e11f2364ca0f0e011b0e4ad81a111291afe0f68d408d630e2460c466b986214f413b815900e119762448e4a8b9f07ac5e942cd95f60b322e4c34b05b10e3e418826d071d16b61938e7e8a73053c1b3450b88e2273222ac2bf07ad0ba66e588ce859b38dc32480850bfd06d623b81b4849b281c210416f90da35dc42a412991ce237c53688da824f0cb41ef410b8a7a38c4288402b88f20b32014c06b15250076014898102520ed4014810b12c605bc4b789790056261c4c5883d1006220400e86e90c7210f431d820f0c1614bc12688d705d2194440281470af2049c49984550bd2076417e8aab0a2230cc29e8b750b6605ac5b986b50d761a44580445581ae3442093c5e903a207646a2821707fe0fdc4db805d0ece1dc43c4873f05fa0ac435b86bb0d222dcc0938d2501d210cc53742fd8d26181c14086b685d304a4085801d0056013417e8029049a235c4c5801d12660ba444e80c30622142c46b889d12660f562a28a6a85d30934094810b02de00a400e802b0c7218ec57182e9065a01240268e270e0201b46c783d508aa2ada285ca971cdd11b616d85e509fd0ba64c38979134e096c4b1860b1266235c2a289cf01ee0ed44b7883d1006220427d84fd07ee03144a289f1056e2e1c10b89b70e6a166c12c8721133e0b861008606856f1efc28c42598d261ab43a6899e8177092405d89b110110936094802902de25bc00e802b0c76182c12c41298052042c0b7802b1316007431c863b0e3a2604484896f12f2261c41e8881015a235c7608aab0252194440284c7135635140a3857911e20d2c73780b5039a144449941cd817a1092094c0ad11ae258c4b78803110210f41078129113a1fe449985730df504a609489330ae618f2094c96f0df602b446b883d1102151401989cf11e22f64539842509f5042e0b7802912de00ac4c3898b107a200c440801d0c7215b40858713145a235c55582b7126626042db86e90c1614bc1708651100a051c14d410b80522604014890902de25bc4bc802b130e262c41e88031102007437486390c1614bc0858651100a051c09488d71d8226ac0ec8aab1a8a0adc499821707fe02f402e82d906961cfa094c01d02de00ac31c80291316042c402865112de261c31d82e91355042e4c3890912f215b4026812907ba235c76082b7126616dc4b7883d10062204374860b0a5e0734478834b14e62f646ac8e6f017a085c212865500ba1e842b284fa805305bc0148967005205bc015863b0c7200744b5810b049a11b433a88050efe1b02236c16f005618ec00e802912d225ac4b2868f0c72042c285846d0a72224c46585450ae629ac493446d815a1c741c1846d0e0219d46f5870d0dc60e4c2e788e48a1700a40b7802b0c7618e400e896b021625944b4868f0a1619d46f5870d0dc60e4c42588e48a1705bc015863b0c720074014896912d6042c4ab824d0a1614e63718ded11c9142e1da80f70fd615142b989a7124e096c29c8938849b1c7437188e5098e00cc6f6410b8216259a0eec4e708b1042e4b289690d1e182c08588cb03ba093447e871305c21944402805f0d6e06c41518ad685c31c4c2b6804d025236d2126c893062215b44b289690d1e182c37188e5039a194440286770ffa131c35b81351b2a) (ReplayFast.packedGroup 6 0x28e208851280cb1bbc27f406189fe24ca01ec07114122c3201dc3d1007a148c083803b07060184228844b00ca30640384065865a293405180cd06fe1f040898383065a380411483d7075a2854009406180760e0c1e8803d0a46041c196804900c20afc15c807100ca03341bf87c1034e14ac11083ad060501961968a4c80c300ec40783d10ff207a4038832d009208dc01d8383007a033408986ed00ca08140d3403b820e0cb401d80b51616064401e85230a4a018400e89c5041624c44a189530a8e2922105c55116f617020d3c405002610dc50b4061807602d4177403b865a26c40838049065a069c0c8811b019a00f4291852505f6108c01d89b5138a29a427e824b0aae16ec4b6898d0e6601841058a2480770f4419682c50c6e208401d87f900321bb217dc1a7007a148c29289b51d32271427e85bb0a2d069e01e85230a4a069c21189b51d32271427e85170aae37fa102c22105f5069e0d386351621069e01e845d022603341e885230a4a0cb402481a7040a08dc3fc81c105ce00ec38b8a8a88bb00f42918525034e0bba1e8c107065a03540d68b0a85f70eb456a4205834e0a8c1628991136a271453484ff07e213f422d824b0aae132439986b8834f00740d3403b865a012459a803b00e1069e4e286c707a22e0a01dc32d00920b14274882108b6101401d403d820e0cb4024811f149e0bec56180b501b206442878469007a145400e8cbb08ba13cc24c8b3500e100f60838ac300920cb408f80cd08d2069c10285ad007911a625b804905f619b400e8491057e01c426f84691d521182248c10700920cb408f801d019a0bec11b87f9038200ec0f48437092201c2336c50f020e2b0c0c88049065a047c06c80b5149e145641989c50d8e0f4449089230a2a049225bc50f020e0124196811f01b202d433684c1096e21ac22c46c787a217042a889308cdb01240838ac3034e293c2d9420583be0814008450f80920cb4083811f019a036417d837f0f822b0c0d3850f086e16b605180128a1f01241968107023e033406c82fb06fe1f041c18a4f0cda101422e84590c6e137c4bf849b0e010bfe251858885f70cb406a8109835a2cda083c2fb065a03c4077850f0b5a02d406a810705fe1b1c36c810910d70fc427f89b48db31384273886b07562992084c049065a042417d80ef0a1e16b406a810705fe038c22c84230db10bfe1c18e0104520bfc1eb46c785f6007407186c68b5b143c17d801d0212038c1968049166e203c0c881b31065143e08480d90a1e16b424f86c490672714419892118e6248a419c9c51066250c36e89349067146c639842312a6154466c8b210b891b1e3638e988db3146c74c43d1906613f21bfc1df0706379a17dc0f102120cb402482fb07a21b64435843701de0dfa36cc32d00921b6217dc109065a012406680d5020e2fd475d82fb08ba10dc43586d985721b625fac01906fd0bee75d84051b2e01c415f82fa94cb365c22a8070942f137c22d40678a8e163c0334109865a042429280e3142e0bcc1c1836d138a2d440304a1783da0724084852501c62fd45328a1697eb04244074a658c6e0bba50bce99138a14640308bfb1bf6285c4bc48338aa2151c4a942fb846e0bec1eb40658122023415c823700ca0f5a1e8c32d00922cdc22f845d035a12646cb8dc500e10dfe01c830183be081c11a42ef865a012417682ef0b5a077c180823705720f4408d80f110d603bc01c843709210c06196804906fe0c0408d437f865a0bbc0ef82ed07020dfc1b685ad149a32fc02481b3034e0c044198209012a018c26f8a6508b6130c4188e3294cb0fc453284a1176e37e205bc311016d019e27d81250b7e0fc40334bdf8b022c52056c0ad13012f6e57d85ff03de079c5db849500e11d362828157186620143a64b998e1e2e625e9ccf505b11c6e499871b12dd2e9e0f785fa973b0a8c6164b8f891634c2451c8a30632222a578c46515e21ad214dcbd70535049e0d3812690f704ec43d467d8cfa1b4a4e6c9cd09f52de6480830b119d2d8e54d8c3d175d2d6e1358254911b10c44464ae998f2281435b86b519f62a92446c5970a2d1d0e05a8d3687f30fe43a146218c42260c4b486251231188644686211235223630f8ae88eb322340f58070853b0a7455289b7069a0ef200fc2af003d00c601887588a4f19bc29387ce96ab24645338968960b1bfc58286fa967b2cf448a862912e51f8e02487e285770c9402482ba969f212463b8844968b012465d4ac3865a2d1231ec63d15852d2e0f385fe9693122424185be8c2f07bc5e9442b89b239d430b8dd9179e1814140873508561d025a1c9370c22255a59ec6150c36246259cc965122624e430d8a40966b0b040f48238966725c449e89170c22259a597c1e50bf52c3e30a8b0e963b2824038870104ee17ea589c2c1047209e43694b11865632fa587c62912292c1657e8c8296032c7c37f4ae98c52244a310c62112d52b8e4c2861f12d92b560d38ad495af0d7416c437596860dd41358344959b2dac3274ab7811a283e50783468eb71d6c4674ab5848a0d1241ac48d10692ab62098d78851b0a3419f4a9b8c322a6a555c24f143d07d613c81f48893199c224487384922bec3264871823a04ec4398227010d0476046808f023920be3f9882f10e21d0a413c7eb104e21a43a14a17942e)) (q (ReplayFast.packedGroup 6 0x15140b2851909f62a9c07183f1123a02cc2ed467b826a26d40078b2d0762059c1a38643025d14fe11382511b5a193c25e82ce82b72bec09a815b044e20440b3853f095711dc167415b95f604d450186730cde20840ad80871016059441a440395f604d433984ab0c86150c3398afb026a19c4653848d165a100c00744ab94462a12201cd490ce22bec65389e70956059417b82ec82b7208423b854302b604f40388467010d099e0b28a590ae6034c135826687f330c44bd43e181b23862003c00713710f7e1ec837b0ffa296437d43d98dfe161c57b417f87c20f640bf877a87b724244b188bb1742247a1e2c16304ee0b9c1c642bd9aea29643428bf6854f0bec4c04295854e0fe45e8428d8db6241a086c10d060509ce4f1857d080616b20abc8f907322382079c0b3010d00e60798038815f0de469b8345015e055c13340ef8c6219ea070c0e101de1acc45040ef81de22ac5bf83a504e6340c36e88b884e70a341398251116509ce5bf83a501de0c14139428d849e22ca139c8ab1152083418180e30dd622ea077c0e1113e0c444428b7f060a1acc45083a504e600540778a3106060a54106427381c22dfc35988a1074a09cc15e83c51b6e04d41ed828d11650f6e50388b2878b038445d8b7f0d6622841b98d6a857b2dfc07086b3114209cc15e83c48593128c4058832857b1c4436b427381c2227c188888516fe0c144c782730d66228415e88b906e61f0c09a813d11662c944d38805051b2be4015874a84e722b445588a9131e1b7445c86b311420dcc455858f116a1f0c1348191101a170451c80af0a8a151c4528d11114d038644f831116fe0c140708713078909a61eb827304d20cfa139c28d0591038644281b301c2263c1ef83db04e60b2468088bb131e1b8c4508aab1165263e1d288bb0f771b8c45040e1910a06cc07083c509cb263c52943c591720af636d88ba81c306cc15e83c509ca003c1d680f107b60c0c3dd85250a4200dc08d816301c2005410647bb83662e5c6cf44e5836613942ee85af18490f160d982bd148e003c27285dd097a13141e287bb0cfe293a4c7c385131d0f165738703078a2e22527c6471165291e0d983ad0f76160433f86fa857b0af46e94a4587061c4c38142ff8dfe0bfc37e4a1781aa0c7c176423b847619bc58b89f30012059c5ed4a158d0a2e9a110c22105d5284e3ef84bf0c911a8e35086a3001d184e56f8c3a82a7184c39c8bf3199102de061865709fe030c188802d0bca02dc16f8153199127563068691191e1ad24e2c649097e19324dac3af1a4125fe6968908911f023c04883b281070abc3168add0ca2020a102c60d109e195c102486b962e2f7c17c485792c624245698986909719a44a6483386822d940ad807081a3034404348218ac62754043415d82ba06da408c251068920262bd8da2900317ec2fc81ef082e01c23fcc27903e5022604489488f932e443f5429796c20a5c3e0c3a9001d022630f894e810f021c044408b864e2dbc6cb82ee8113022c044800e825f04bc2a047bb8e2626bc1ed407b8a32145c075807b08691ea6493861f12591b1e29280490d8d1e9606c876d8a4216b2399c31d1a16296451946ef8dc62422376c32d1425140e31a8a2a867719bc37d85f9093e291a17cc6ff0b062bda165c70d0dc21a3c4a742c78a12143425086a684cf0de46c08ccc84770de437e86ff13e62824342815b1d16079c09f4083957608ec5e8400f801e020a00dc5210a11004616b85e90bd60b6c0a782671571003e0078daf0e1200446d782f914b5004600787071b5d003e6d4850305961f2430e8daf001e29b43828a40801f0044009800f1b5e1b8c3d486e10f4a1b6c4008e430f76006c19d85990e1a1a343b64081969213ea00dc00f0022004c6d786e10f4a007437187a90db6200416586ed1c8615b400d86690e1e13b4381837b058d006e0088013001e36bc36d88010dc21e942b6850305961f24376808100361a3c5b146ed801e00440098daf0dc21e947218de110023afc3d483730dde305a28ac66f18990b2e28a8dae845309d416541138452044a28aca5b0022003c009851500361ccc19d86ed1c86020c34782f90dc6163437087a90f4a1f045928e0e8f8315b41d980830d1e0be42c68c390e0219dc6ca45158e660cec0098011001e1b8c28a47339c86003c00880130dc21e943998e5914b61a342db876d8a9616cc6cc473394b61ccc17c46d986f21e8217cc0130022003c72c870d0dc20e4c3d28e43109601b433a857708e20be436c47338b3236a2377c67514891bb66d780130022003c3b68e708db3399426e46c789da18dc22f46c3858a18dc58c42298ffa08a2336c57d158116ee2738b4c8b5b15f428645518a3e15f4606454b80d6092463d452b8e222cfa28acbfd0f51024e2908c0a8097024c02582308a1f24cc2ab898c89e702d406c84df89fa24ca24cc80b02ce126225bc80b02ce17fc24cc49f07d63a04038449180562022234c6c3120111762a5898c88a3223c49b8a9d11ed112e65b885706810f462be8b0082f7057c0bd81b886ff35e41a042fb8dc22532177c81100e10ae64168a991161092e32a8be284531bfc33b8a52844307bc03842118a9a27f2105c3e5086508162f486b7047a097410881da834f2c5c38083830e39044e37e86fb06f6294a083c80b1b19) (ReplayFast.packedGroup 6 0xf644218aef12de2e4c68781a707e21944477cadb12f122a65bd8aa685ff23c4484834b131613dc53982d9039202f417f896f1302229633789f3067629e437d84b70c6a295a17fc90911e2262c5ec8a73130e220441e861f084a13ec2a28b8c8067262c4c388a912de260438e88a5110220f401983df126613ec17f84fd0a9e235c4e681cd115b0d2455889aa85ff24241828ec1062e0de4176889d01aa0bfa454c9810e3a262c6ba89f304760d246bc88d71d82229e24f8a2914f122962a2845313011dde27c82d888a7114c37d466b8ca6338200fc1d70c560c3c335873d0e721ddc398801f06d104be0b38163025e11e4079489f8ad204ec2d8853c910b09dc0b1807090cf139c209846090af1f3c33788230bf2284c326477189f60fc42df87710a2d02163e7866f0efe17e43ef841308120244042880090a726d4427c3b1001d20d6286850901ae201465448338922391466d481592c628e44c3480d90622042400c6490c9a12fc23d47f596ce1aa23dcc33f07620ebc00747b5812202342da4797930e2a444b140e781ce03944d0406580ca17aa3c7c857123d1d2e30789788e4b1c94246853d0a8212f400747258276275a376c6ed127d1be607185188ddb31c448c425d8d6a1aec12e82850e491b262cc89088d2310b4479466d8cda141e52c83890a0d19b63368a0901b60e2c5ea466d8d2219b436446918a2219b620b83dc8a0f29640f782f114b207bc2c38a090a0e17fa335c6571355132e2c88549099616fa316c6930f71174644880c312450c06024830109da1494441846107d20334669811e8a7f182414486048a4f0c7c66144b9898212ec29d446d87e22d7a1d5c525172d060e1d583ad001d02c60588183002902c60588183002d096634886ad13ee09620e7c70f0cd9042e0d987150dd9041e27e84fb139e332a03dc62d15b901362cf89f8807f0f640838b16801b3a4c72088f1054a00fc5be856d11da013438780290e0201ec45e800d0f6a2392006cb7d0ada00fc15288ed009a1c3c014870100f622f41ee847111ba003427d83f107fa129427388da80f70b44577810a809b00fc55e8b7c807f0a9447688d911e22df433788e50cd223ac33a865100522374006803f117a2c544d589df09f900fe185804c801b0034236865c801b11b437487d1109a16dc00688370bd6179c132807b0791003623683f107fa003445e803f06161e3a006c8db0a8a1ba43e8884d0b6e20e415288eb11b223c45be86e1001a051c40281ce801b0f242b28657055a1e7c35d86b70f2e003201fc6e9007e01ee37088f0807f23bc14d87d1109a16dc470856d1c8200fc472846d1a6601341e481d919ce17aa026ce410ada00fc472846d11e20a6c426881509fa273c27d89cd084a0d242f486510e0601ec37c804c88db183c473429b818a2f4a085c6e311ba013671e8b7d0ada1b8c47683dd117a390438988d906160134472870f11d62f5c0cb861f0b6e1f4442688150dc21b6c14d865508da0f2454b89cc80f71b8c71e871311b20c2c38788eb17ae065c30f85b70fa2213440a86e10db616342e885cb11be146414d80e30caa11b41e48c1101862744444807b11b619c4450404d8ada00fe2938a8d186100a637188eb1c822df471e85730052238c152803f0e021bec026810b0a4e105c33583c50b9616b2085c5730e020d2437d802b054a236429f8ec5097211c4185810a8a7f15cc2bf85ad0b961be225cc0b51d8a0b64238810b87ba22f2026c5731a1e204c2e385210ba61d2c29e403f8ae619440ad8677100a239429f861f0bce0fc468788130216058c2e58a9480532df471e85730dc623ac3e8884d1c821b6c2db803f009a343c40980b51d8a11c4433874b0a7a16340d3865102b620143fa88e5028e058c014861f0bd20f6445e84b905b21c740ec83b506d22d2468441a78ae63af2026c57311d639041f887f5034e1c0437d804d100222f425c83490e3a0b5c4d783d30392104420b8047047239223fac65102b6239430f85e6807f16dc5be8e3d0ae623ac72087f50a2234441f888db0c52136446f85991472111c28c8191007e038c08d88010ca2056c71648018e021bec1e7871c8feb15cc06b8ec5100a11c475e478f854a23623bdc4b3050a1d023a6c1eb14a51d1e05a80f2832f195c0ec89aa82a7167c0cb407b8f1e0c3c0eb861f19c2355c2f5865704960fdc0a987470f0e01ea215cafb100104ae01c812b01e50b86307842a806b00d4170420580b60812306c60d10a51d2e2b9874c82a3187c0a846eb8aae1bc209bc137156d0506306884e81a715f45cc408781a6021a098c131010d04ae0958086826f04dc04340cb8196021a067c0cf010d03360668086827b04f404340a7814e021a00bc0170281051600b8144802b00540a040f5802a03d236bc31319a919ee45088d9175e23aa338c0491335199e4aa894f1296251c487868f19d1186605a80e3023d184e30c8adc8a1f143c4b1453f8876184a099c133010d056e3378e930167056c57d8135016616c42d78403936a003a059c53f016619bc2018afb0ce2194433386db12c6143c3784667826a27ac36d88d706ba24222edc2271b5a278229fc15b15f604d4339853e816719bc333815b15f604d4339898512c202cc498853f99b615045ba86430fea0d1a059c58d026a14fc33d8a5f1286))) (q (q (ReplayFast.packedGroup 6 0x14dc23b8853068d039600e89a70d0a2cbc2b68a211526285413b8e4f01762602056c13b13a5029e10880e50069001e4c589870c3e00cc00189631356179c0e48151036a1364268800701fe258c62482d1123e0fc44b18933014e14bc02c8963110220f44a28b7b024a2c9c2e080ad0802064c17e8bb4814f25542b988130c7a148c2c689fd1139001e4c384d9123e051c02c83f10392200c41e85b90a9a15644aa89331a1e204c020852311ae0aac4a280dd03a22c9c0538006836b015c4c589870c3e26ac0e483b5110220f435d86b5050a06d40a685c30082235c0eb82b1128a1dbc2cd877a836b187c35a86bb050a015c4d581c9076a220441e85c50b7e06740c98465113a01fc3b982b119c2235c1c1832909e60bca0a8c9871316187c4d581c90bce000c1da8963110220f40a8805b08fe12242418bcf1692171435d846502e20a1403f87730562338471288d682a3262c4c3861f0bce26ac0e4803300060ed44b18881100620f40a881d703b222ec12e87350e72136426887870e6200bc0da893307ee073421284fd0b72251428b851901d210d417e8bea836b136448f880311021ce43c183f10c3e13dc20083e503ca02d40da889d03fa148c15f8a590a1107f61968049046207e43048978836b0c440da41e59a1e25540928944836b04142de8b27128905464c3898b13560724019800301ff235c020c3831c4500ce00183b51316261c4b1888110062634019861f0ca60104499850f0dd617a436f8d3304c613f40a885388083261c0018033131a194c4c5861f076a258c44088030082247c26c81b511ae03fc4128ce1150e09720dac98d130e00cc00181b5131501064c689870066000c4c58041036b20940d1c1c916a20c6c51d4041800600cc4b1898d130e194c46b80ff1316187c2f481d7117601044a240ff86ca157437840419102187c32985e903b2083c1da883d0bce01042418bcf16921aec2cd877b050a1df2020c20f087a13dc1da8881100620f439c825d0f061004593859b16e60bf44bc403392de00cc020821901fd0526302897881ff00cc4c6896f0ca20a22064c3a70532020e2388bf08083261c0018033131a260406483f112de19446128a210082109c4994041931a00cc4c08963130e262c48f8c2512de000c06485f309b218a41f884470cb6196432888811006103c20b804101fe1cbc4db855d010501060e48041117632cc0f581e111ae01c418889e9026627ac47840ff80062274021820f01fe305c72740ff865210ac1c08cc2819325bc4c6865b0cb2194407f80c908b903fe4b1898b123e13644b78083954e17142c6898d16a230940418933065e288413b81e50175020e0b88629076a2204401883d09fa02d40a487290ec2068c06180fd11ae11141b68c7d05e212bc45d81c9052a123a019c98d177a25bc0418033019300742fc408382b62602019c7170006262c4c3896300661174287840f082e105448f86290f2e1a341e68629151e0a8c2a2815b144219246a581c304d60a5c0388795026614f42c68a390322308c749403387e207f44c689871316000c6f789630dba25540ad86f106922d4420b84150f16247c64c83a90c522a9c3cb800f0b1a1a340da40038066020c48f800312de03fc06484151c1907f627d8932819325bc064898c81ff25bc4c683f101931b744aa8def003a056c2fc4003930e00cc041891f04b22634484898b12c6187c36f86dd11e2255447780030bd2118c3788def0392235c1a48361019224cc76984fc81930fc44408803107a2664175889d05e20c140d08a9d016a17142c6846501fe120c197817700de2a940fe4003921226344b18881100620f428785570aba156c15688d71d820d7433581970e722b5c39887510f0600bc2008003019225140d08b4715e60f0c60e8aa4855b156c2ae85570a8a0fc430f891f1102200c4cc889d0a220c5c0d08945016a197c08287390e621e0c017840115ba16e45934259810600cc4c3898d0ca625bc328891f04b20a26612801d0bf20fc46fb4259931a194c4b782198ca228ac00e8c24810700cc484898b130e258c156896f07b619441f988d70106288422e88a88107263432d865912c618a426c89091102200c41e81c903da07bc45d8315055e25fc0418219051222742c884b10a1e2a9c2e2825902e212cc0764591931a196c32c89631102200c41e895508ba2a9c12c85950b2203b2258c0d919b614441f88945088210b44bc43f393162634185835d1452288461243db855a25bc4c58033131a242436e895507b6235c760835d05ae26040e4815b14410f6e156896f131600cc4c38629087a0f6c4c686dd12aa007458882ad12de262c4b18033130e18a421e83db03da263436e8955003a2a3c1518047159d0ab64c589630066261c314843d131a24242f186dd0ca61b7c4aa8a8f0f2e0f6c5d188f1055a266c38d83f307f62094258878f1bdd12c61568653174613643148881100620f4185835d08c62b5c0e8855d0e6a1ce43908731194a02a40218445128a12c428c859b15491e3e0e4843d1212258c440880311ae359444e81a10f1e20542a2855d0b1a076c0dd88209337194c31485e6931f141c64f42ff81b62822056c435175a1002019c03311e22e4c17f871d01590bfe01988f112121c744c5898711ae393c760834b05fe24cc16c8981016a) (ReplayFast.packedGroup 6 0x9602781050049029602780a48703013c3de4371809e2f121b7c105009e2fa21b3c1050f350d960828b7286c30414393433f820a1c8219cc105009e267a197c105009e1d12194c04f020a1d0218cc105009e1caa183c105009e1cea03fc105009e01fa180c04f0e510bce027873c80bb013c02e42d5809e1ce2164c04f136d0afe02787348513013c3ce4247820a013c1d0422d8d46298a0fec8fb0d9223da0dac63708ad001e003896e8363033417641518a9e0bea0a4c1b30755042e3148a90820b31ac40f409f906209441c7400983da0024300409d981e07ac52c409b826603ca04bc08f0f7101de31b86d0809f013c43c407586e614aa039c5070a22105c58a82f080a70dcc04f82c90df901464e18d78809f01dc03a807300a6013c0288307012e21d430a8246812f025c428809b109202743eb834b109a0a2443e8bfd03f9026613782c6812f22040d88865012e0e9415f409795b2026c424809d012e054443a4097836a211404b80990216210408280c31392216204dc1b5108a0c740a4809b03f905260a481fd90ca06c642e8b9b0b3222020a4c841036a211404e80970132052443486bf016a04120a4c841036a211418e809d012e01dc03a807300a602640278051060e041405a82ed013a183c1a4814910ea06c411641e5863a26c204ec881013a07920a8c2d502a105be0f6804082a3054463c409d813a21041888317109221440b781b110ea0b5463c8874836306d4422888103622b620b7c1b5108a1a340fe88750d8621540b7861b10d905be0da884503fa21d434686c302dd06c638a82c500820e0c0f48a8b14a606c44e58a44813b027443a82d5048f31e40fec88102a31a3c436409d860a026c424830b10a206d4422810b074a0bca04dc1b5108a097404d824710d232fc305816e813706d4422825d02a202d442c807700ea01cc029804f00a20c6427f83f109fa151404d863710ea0c1c63c868f1101026e028805300e601d403b804f036a211429280490652209c04d809d0602118443a84e70d7607f432883dd10f90ca631a886703da364c3004319836a2114305830110ea0b5630a886c82a306d4422885d00ee01d40398053009e014435f8827048e054470c424790b2215431283fd192905460f481df0a4a0124123811f00e2038c66984e7080a054422c425d81b235940f48da0836b21744408099013a09740da886484bb21e412e831510a20c6442081b3061e212418282d510ea1c54179836d14690bce15f888085ab2204039807500a201dc0278053060e21e430e8c8884bb220416a825d15b10b56440807300ea014403b804f00a60c1c43c861d191221d212ec2d510920974039807500a201dc0278053060e025c43c861d17de072404c82eb05e20c7c05a810510810b56039807500a201dc0278053060e21e430e820f013202741688b4f0cf20b54388870f10a221943eb83490e0215142e242d591020b5443286e3109a1984430859319690b564408bfd057f1b8c426429781862942144c35d0fad098e203850884bb0d241c1822d8fae21420fec09b013a07f2042c7cf045a285433785f90efe02142498e5714b20f72116c7b30459068e1368a5282930d2404d809d0fae21441c181fd10f902ee66980f2815b0724412401b9a761702005c6e916a237bc612800b003605240568cc7051202ec21d41498dd22d446f7800b003630940d181491316056c4b78a07130e187c12e83a515f109761288651101620c475788070eca38d20a4c98b0dd230946f7815b12de2d44005801b140e261c30f81a304ba35f41b7880b09421a2c7578339027a003c4168aab08461a340a4425d8dd230946f7815b16a2002c00d8a0704ba098c7078db3049e0e9c19f426380de305a12ec13d068a09bc345401b984a15bc00d40bb86de02ea0d1c5b1075221c2080c4790056391421d400b801624cc37489b3184a37bc5a883b512c600cc2878101034613ec1f884fd016a00cc4c58c2504ba25bc3a580ad198e0a244bc858b0a161a343518605075204ec438818b0193108c41680f2815b11c46be8071019202b45a080ba84bb03943db8449051236bc23883a917e1068e3748def16a230940368c168203262c401883d110219440ad8a0712de051c3a585e909f61bac1ff826306ce074407f400b8dd230946f78b51055a002c0198a070aea006e09a83710e49002e5a886e9184a227c6f785691d5e003c1d3824f04fe16dc0d188bb052e247c4c582ad02b625bc312865109ee0ed4401883d110217a42f38a8703920fc46ad88d70036227400589870c5e281c09a8e28803715a400d400b8c4a1b741888b1b001615844db825d0de2133c21f82d5133e04040b6810483470a5c48f898b0dd230946f78b51055a056c4b786250ca2338446b81a30bd10ab606482ad08e211dc6be80ad001d0ab66638832852f1ba46128def16a20a5c2ef8032852f1ba46128def16a215a444f8eaf1b5e0e9c5f8851f14390a56038857b14350a26663849084b335144bc42199bf61bb20fec6530d7507964328099013a21740dac5990b85064e3898af482a3108c28d40ff939e13ec6248cc881cb03944c6854501fe00cc5a88def08921edc6d783b1027621c4113858d0a66387c0918933128a37dc27e851707e202d421183ef01e503fe0728e93130215bc21d88730492)) (q (ReplayFast.packedGroup 6 0x18d410e40d38226248c06983a6837b098c299411385ca254c4aa81130dc618ba089c95512a2252c49a858d129e1a3c4d4890f0c2a1b6c0be88f90c3a16dc08989230c0a14642e6843101c6181c34d8531063207e43168799060606f40008c110a7213f427f8cb1091201120dec431085e1f940188381051206f44558aa90c7b0c74463411392a618740898c8b0a3e1424203894d0c7a2df212ec25d118d18f653e8b2501a102c63dc80b1068d18be5fe88e08c3b1874048818d0b6918761c9817d15da18744a7895517fa2db230ec58d0c3918b60be88f912a20c14172831506160c5c4a988ab118e22441bc82eb03d2294c081894c8c3b1aac4aa82cb1295044e08989548c1b2e4c470411396fa2db4306811312991836612870f098a1ed435446019c2a20022efc9510c2a252a2adc29f031a131400743a785ca254a0dbc3a70f8105f6172855b12a5057618d818307ae05740be808d036e0c0a2deca0b0a6509764a88315062e22ac12e88908b732f1c2ff459592a218744a544db926a252c3478607083a136a279c15712a9136e0de853889971ae435b8265090e0b22215c9510c1e252a213c6db12a9103e3f68af087d716345bd8cdb0c790f3e32686490e4612fc40340d18a12143420880d100e10f2e03985050bfd0e8e03f83a2878f143428480d7082e2c721b3c417131d07c60f888a285cb1ba461242b180b6132c5e7865509ae152435d85bf0b8a0a142ca81a105620b8603f8772855b147c2bd8c0c852735e4618874d0f9d090e3078d511a4e17a210ec1eb181d06a610e864a824306a40788120844b22cc3288a9a843b11dc007421986321e620e0c3291799052e0a5805d808a01743cc41b7838208320d3c3eb0bf1064e2de83c2816305640584153817a0314215414d944e1ab4533405f80be053440280db101d053602f83830e0229640a6826b0081053602f83830e0229642c381931392385c0a6880f0c92193439184bf036e003c121829305ca0f5a0a6c9c90c92193471b84da81170e0c0c98af5139208740458ded14b2092459280af0796099c526408b95ea19bc402867516de036c04583cb1a6e3464666405f80be0dcc10e8bed034e064c65689c90326177c57a814d034e017c1b9821d044a151452c85b904921bcc370890f129622443f2821909b21a3c0a986b905c20a8c4a484f3081e07ac31f42259392064c0d3805f06e608746f686510dc2199a10ec57309ba04d4392405f834e2df40d385df032627242b9805f0e021944014895f1306246c640897480bf2bd437b805f135e27241e3421986e637b451f8545128e243c44884d919c5069e0a680470c022bd40c989c9003a103c0038651147e0ab41c283d3079e2cac727414d8bbe064c4e48219029a258c48f8979128a2b2410983f112aa343c2b980d7100a0ab410e81a6829b272407b814d044a0d9c48986e1081e0074487436793920d9c4b586e1081e00744a843678d1e27244d480290dc224e41b98aa1126908960c989c912b224546fe8965154e19bc2a28ded044905362ef8193076a18343f78959122a37f449d84d9154e28e40a68d1b084e1a5c1b3816d82da1462213c5191cea2f3c213460d8bbe064c1da868f0c1a38bc48685190dc627c4512870d050e05d4202460d8d1e178c0c98b430d1e064c4e48d5d12821b8449a8573021619440d383c788e22aca112caf5139219bc2078c310c7e0e1c1e383cf135e105c53c877f03c208942378511019e324418146018326258c48f895512f217ce10989448bbf2724305840f0c4117365c98bb88b73253c2c8c6e1130d042606b8108881f064c33787cf0bf2105c20789af034e2004618826b14b10cb618787c682130cb4084458b846a09c411b418196ee048c2d98181024115861928b368abb0be44a6455b854a2532213c16d084d155e2f484fd039202d46a0454d82ca0e2c1764539865e1da410143b38e460eca04ec6350b0e282404e432b86563712299c0870a19143e3798ec7100913ce380827d14b10b0e2c2867f082230fa0bfc9cb0e062964161817e89630ca46374491878a17fa247cd1d11ad097e12f836a88cb148c28944639862253222ec0910642060c51e41378bd2259a08ec45d026e047423c8c3b19b60924722827b19bd117609b80190276115e04683b1141d0b8e09d808d196e0d04507812f072104de09d81370b9a0ec465b41c5931625bc6ec8978826f04dc0c6818b1c3e112461d4137811e21ec0c68e1f187611f4036813b068e04dc0e28b2d02763734288818b031a115c171830288af04ec6e685090a22062c0c680dd022e0c0a224c13b068232dc2388227025e01c2222c69313c910fe09e8540886b09dc0f1831f036110ae19f82be820b1a7c4a440ff86520afa027c105009e03fa053c04f014d109e0278b8a803f013c00f40e7820a013c0734107809e04140834425820a013c3164405820a013c5214205809e081205bc105009e02da125c04f04951006082804f13250046027801081db013c08280ec85c3013c08282e083b7013c0ed429d820a0a721f9c04f020a27321f2c10515d100c6027803087b7013c3064035809e00d21e6c10517290f260278bbe8757013c3d643a9820a013c4ee43a1820a013c55241cd809e04140e6438f809e0f2210bc04f020a085a1b5c04f06d502ae082804f0155) (q (ReplayFast.packedGroup 6 0x5461e486631a46067c3d5839d0736133403f414f8c4a31245c38a6707fa355c4e8826514ee075c1b883c90e5e136453a40c183ae338419682d7029e092a044c01f128e022449182e512a61734153817512aa054438e86691466151447c818506f20bb418284fb09fa2e4c16887e5063a0c7c45588910342030454e85c50e12120c603825f077d061600f808912460b944a98175016a25542e682a702a21c743348ad1146502be1bc8b150cea3902044c18505ca254c0448a590b9a0a9c1338249015d06161728953011229642c285870b9a0a9c1178375049220140c280171001022617289530112036c2e6837909ba0a9a044c2e512a614441f8807304c625244a8865105de02242f342ef85ca212c4a940738a2201cc20b85f707b90b3e1648d1e8597183c185802d03a208f46ac83530bd6122c1e442ad962a285c1774221863e2c5450b82208513066408983be848f01bc52c841704671c041a48dca843b2d7410b415792a216543078157115505d60ba894a8437151452c804f124505d617289530c1a05d41b9852b129905d600f894f02ea25545bd82ca82eb24d400f894712a218541da81130c1a0cc4123888d02ea181a0bec3fd0c1e13646ab8d4503ae076427d8447016e0dc46e14175850e10120abc503129104161b682f105da0c9c0f940d38d1e0b2c28c839301c608ca063c3830a5502e61858bd6815702ac6b040b18492294a055c1c903d226ac5298a80803f007c46382e512a602e44a480ab08fe2c540588175129902e600f88c705ca254c055847f162a2544058817d11f2034c30f865507fe13ec2428add0bde113c45540ab803e231c172895312a202c40be88f9015602e418a83171156224410e894d0cea2c5408140b9815619444a880b102fa23e406986ab02ae02244a482e5003e231c08285b70fca33e406388ab017217a40e48d27071e29fc27e40c792a202c449a817d11f2034c3558157011202ac328840f020a33e44a485b70fca2b742f48a671a4e017205cc01f0c7902ae10d8951016224d40be88f901a61aac0ab80891292007c1728953020a16dc3f28cf90512151452984fb09fa096c1fb82c905aa1d7c3a882ad11560abc1e080c7017203f4055821e855b0b944a9801f118e1ac4529428985ca254c00f88c704c728cc2e6421d8a8a294c27e8389016a0caa10dc62d0c19055e1728953003e231c4a880b102fa23e40ab8315062e22ac44886bf03da02d406a8a090b71055e00f88c705ca254c4aa8105016224d40be88f901a61f9467e8cf9129a19bc0ab83a1077a0d240bacc310a8a294c27d83f10c2d055e29885cd0d1a28cc2a58a52803f0b944a9810512a202c449a817d11f2034c3f2830b19f205d400f894902ae1604341870112aa0d2467e83bf077a0e842d4816c803f05d40be88f912a20c2c058810501a624d467c8b9305ca13dc2db87e5032e0afc1c784fb09fa29ac01283fd016a174416b890f003e1b9c29288ab19fa0c942b08049023e064407183c10a3216a41d0417592a202c4069847f02ae252432a83ff0439055e5c988e105ca254c6bc894d186219bc2c18a530c02092443984750f71041610d80d30d5605f40828718822705d40bc8518820b05f41c9895502ae04141568a52820b0414463817d043625540ab86e90162254406982630b6e1f9416783490dea35e423f811312920a240cb835d05f70e3c1c0411381a624d42ef85e308fe231c4a8817d11f2034c355811312961a3c50082fb041e0abc5f08cb1078613240c885d9074e10f431f885712990e9e058817d11f21f944878525112229dc66083cc85f7034c4558c65121e104c31a85f8859f1c04328846305130414463817d12aa23e41ce839b12a2034c355894901120bea082c17d12aa055c47c839d073602c41c9837905121c044a58651016225440be88f901a624d42db86150d1e103c35a832907ca33ec3c88147008a282408242898a8a294c27e80b5045d098e0be8262843705f410d82638c5a13ca10dc2e512a60b3c10d828914a5086e4aa82cf04c60b944a980b112a205f447c80d30d5616dc3f2839b073a055c6ba83791af2252404488c708fe0bec1ae81f704360e061f984fc86bb20dc06285e505b50bee06985e903ae136a167c2e50aba254a131c2e512a6098c529839302fa25540ab82ad964a2532131c34905ca1bfc4a940d385ca034c4a9425d97ae34cc0fb821b09fa00941f985e906b20f2210dc4f904360e3a0fbc4fb0bd607641c740d381a6253a058c92303ee02c44aa41f782fa23e44a8830b04b902c649180b11292173461282fb0afa19bc6188a33069235e40fb88c681631b6c058421d9a8a252a058c6e311c2254c058890f17fa253c4a58d5d126901ee1578bcb03ae2b1c03d41f785ae105c4df40d397fa1832058c92301a608744a683a70a3e252c13182ad0af603444aa87010dc623845198d7906fa0944663841110620f3c25f8513038e0b3c35480dd03ee02c44d642ad80d6109c4a98c8b09ba0a261bd860c84c725341318677074d098e4a68949129e0e9c2bd86510a3e19d4402828901a3098c06842898512144c1f88ada85131a9c0b188110c190876491821d051219cc4a64289855a248a10ec2ad082a05f447c8951043a22ac18a85ff0a3e05f447c81c903de231c2a88c5d12a602d41ae82de843b) (ReplayFast.packedGroup 6 0x2e74981d500720d041a2881104921c9404f80bb0db6002c041409f831a06242a186cd01e5020e7498039068a09244088725087626ec66d85450682123436d80e5006624cc484896f0d5613ec1fe83ff09fa0d7c05a80f30312003c253847705ea1fc201cc1d51d2600e436d800b01063a4c0ea81d91d2600e436d800b013e208452f89b5001e06340c582e2813f00e436d8e9303aa002c04f834902ea202c7378249016a192c07984771bb6100a04fc0390db6262c04f800b1d81027e0ea8e9306da020e653837708e2027c285843e8073020c0ea8e930072329c1bb84711856027c21f89310a8a150c05d84fd03161d1a041c1d51d2635f423889e1010500e60ea8e93136a076401c80f302c6112c5378337076206a201cce9303aa07644da8039001e02ec52f41d993c212ac11341d59d26075423b86450c820d1c71b884e83ab150c74981d9098a176c21f85450876336c09180f3016a075436d84de83b309241a2827b0c99047623c811d0a81059674981350a6e05940ec813c836b179c1f882b882cb14dc749813b026a263412889e10c9a1a8c251815b130a01c44b68279089a07e451289768177047474980bb027a14dc4f040bb9d2604742a280bb02ce15bc0b285751022258404d81b5120e334c6ff8a9d113502ee74980bb04a2203205dc11d0a8a020c483822d08ee150c2c685af12c22a7444d80bb019e0752116c4031d2504767498479023a04d40ecc13b045a3a4c08e80c90a6a15144c48ae303b210ec2b4893109f60fc415c897683b326144a189611bfe2a9c28b891d084620b4203885e823b250c23c8e931406163408e818d0682126462b83ee823b280c74981d9116220ec21d811d0b65076674b843b1b660404124827b053e0d0a064c13b026a11e40598873053201c4233800e81073a4c064808303b206d2041ca5f0a8206dc04141b592623a4c0da83a51d2626244d2834111aa0d2467f8cd3113506d67498479140604740c581b7048e004a064ce93036a0764064854503a9091e1278299094638a2064c1b512863a4c0798a03023a06dc1a0849901910476501811d0b5e35240ad825683ab270449841b59d2626242a0847108f203cc39280b5069235f4653890711aa04be18582d8819316340648516823b30944c68e110d5626243ff84a70d421edc23b8a5f023a25b42a1854519a222e42c685af12c216fc12684211076051c32889310bd2299c69981d5059d04764c68e11184a3a4c08e86a3048e003c23b8263025e16bc2a1412f9d26309408e86a3048e003c23b89e104c6297c4a1898912ee1edc4b6860f1bfe04bc21182a109c62cec28c80e3084220ec32888630369098e09a824c825f250c6ff8516823b25dc1d8811d027621c41a08227196e16342d8818b089204bc4a18c3b00e2127c24d8517036b007421182a1105a06d422d80f3022a14a2123c24f075e0cf2117c52315fd086e28386fe8387070c5ad420d91ea151c47d41d98ae2336c6be8aea82eb059c1c84157849e0832068c199073a0efa044c24903b1013652c80d0803f0a9c17289530112231c0ba88f912a2007c5c988e1061601344a4866f02ae1c746f689f30692229c6bc4157854e05d447c89510112231c5c988e1009a252417289530cde0c2c0ab83491af20b5c077824703921f3c53c849f1cae2d4c6ba4157854e02245c988e1009a25240ab824905ca254c33789f31862151452c8923061a13ec41183f10c6617e20abc2e512a60a9c3378089118e25440ba88f90616007c3268649097e1f7c53c85f903920b5c1a489f30d7a1c72026c01f128e05d447c89510112231c1728953054e2e4c47087e504be013438e815703a2086c11783df124508be0e8804f0a8a37b210dc175003e1c7415382e512a62e4c47086770ffa1bfc4a8817511f2022446382e512a6097c00f89470fca086a0abc95102ea007c38e894f11f2022446382e512a60c2c45682d682a3193432484bf0f7101364a8817511f2022446382e512a6097c0a8890f054e007c4a38b9311c219a4026847f170e35e449187010a8a2964117815702ea23e400f89470a462dec54e889082af022446382e512a625440ba88f906160a9c3348aaf02ae252a117c2a70112231c5c988e104920b944a986690392075c117425f861633ba026c6ab02a2243c00f894702ea23e44a88089118e0c2c1728955030a1f941e482bf05e633843b9825f04c601341ce83b906522bcc49a404d803e251c0ba88f912a20224463830b12aa06143f282bf0d56098c13382cf009a0ca2133c955003e251c2ce870d0fda24d2131c955003e05d447c894b16f61a6a12fc8ab0c6e1aac04488c712a205d447c830b003e251c16b82b303920684448804904be2e741de425f82ea23e400f8947033225541cd842b0652252c20e8934830b0d6c69182d90e120d4a0a8c955054e0b944a98089118e05d447c8951003e251c5c988e106161f940a7892307be1c743558669030a0fc41fd823314b2097c12d815084bf0a9c0ba88f912a2007c4a38089118e2e4c47082e512a61f940a7892306160f7c38e8669030a0fc41198a5904921bdc31285e919c20724117c8ab03b30b0413e418582ea007c15382e512a61f944a8894711f202244638955029e248c5c988e107be1c743558625061617ac2f381d902a2197426984811269))))) (q (q (q (ReplayFast.packedGroup 6 0x283c5ac826281ff0de429340e5833e066407f40838bf217fc31a882280c713f42a283dc803b1adc24386b8800323dc0198b7f11fe22fc188888b003a00044798637009214942768cbb11161b1c25d84c311161494031851b1202038c33881af14c5000601988bf0622222c00e8c4b11fe2dfc0318000806314840c040019212186c5368abf1a3605dc304853f0a720004018406388461b1c34888f6803b23fc00e88f31206185447b8a410d1e242200ec8bf0622222c5bf8033060a018c00e88f70a4a0124090800f01ca0fc4041841511ea146c30c84fe81cb138423086350107242447f88fd1036240a031c033117e0c44445852500c606d4031841511fa0fc445f831111162dfc02480330846039448188ff006635143288653010615f437787011af22362031c903006622fc188888b0a4a0c145bf804911fe185421188f500c6002c37788d9121224045f2860703f2012c1f884ff016a0b4c08f85eb19a623f40f081aa8097149402484591946139c270804b1af21ee2031c03316fe23fc45f83111116240c29284230c2a018c47e827d11ea16dc3ea800b1a661ba448489010dc207541f783f1106e07da13ec407036b24244fd828c80af16640da405580ae01520c5c3a5031509ee035887284e714bc2da42698a5e162200ac52f0029005e2978016828b14bc0a242678a5e11ea0a1c52f0285007e2a0801e84c714f400f413d827a007a099c133003d095e239801e84a315e400f424d8a6e007a123c535003d04d609a801e827704ec00f42378ae6007a116c577003d089e2d8801e841b16bc00f42058ade007a0fec56d003d076e2b5801e83b311dc00f41d588f2007a0dcc471003d06d634783a880ab015410241a98046132a0c6c67b11d9062e191826883130a7c1d941818e1e09ca0bacb551305059659c896a82c3147c14a415b8c661d62039c50700e5054e30785e8804300840a940e78bda039a0aac71309c9047601181da82130c7c15641018a460422078c6351249039628f85ba81c31d2c4c540d38f5224ba065c4ef12e90326760898a817736444be40af90321fea056c0af0015027e07088b68137153c00540638812328a00ecb7f117e0c4444588f7041201241828ec1003a3274181401d852208dc00e809e806700cc18588ff00660c2c47b809b00660c2c0318a6d11e5026e019830b03f9023e29d801e80c700cc1858b7f060a23dc0fe80630c16007431b890301a62422031c0330616032404d81f900660c2c05d806300662dfc271830b0622222c47b804903fa0c140478c590a4623d428b842308b60fc427d84ff0a8a083405a801f023606e40aa8a5f1201018e04d8b7f0412018c0fc8033061602b405dc909120618545f28606815b00cc056800a813700cc1858b7f0622222c18280bb05760324181809b001e02b41d880830dbe236204dc30516fe00cc18583111116032405d80490b1608d40fe88f7011e138c62c85230196078447a85170846116c1f88409082613ec27f8071041a02d404d801e819700cc185831111160c145bf80490176138c11a81c90b1623f43078ec10db61b842f58907003e0fc44d384b908b5032607181fd0a3223da05dc0490b1608dc0fe88f71b4a351c37c89ac80672dfc18288bf062e221c46283330176032446080491d8213bc01988d1132a146406986e301c6007445e8a7b06050326462833314da233205dc33309de02ec53688c0817713bc0fc88bf062e221c01989951d82300c30340b38a86007a056c30b0622222c078808d1d821b8400f86e311b202cc480403396fe18dc15d8049060a002c05d8033024213b4441870f1842130c26086cf17622c4c2eb86690d1100ce1828b7f001602ec76080490c6e23240fd88c50302123c05688cf0cd2032446180cb0066118404786a1080e316461b8cd28197132427484811af22c22064c4f70dc2145c3b8801f084615142b18846815b02b446740bb91ae233c462852506662dfc31b82bb091e1b8400f851901c602ce3348421001e0ec409d84491cca1502056c669009218dc3e78c4f01de07842048d790eb2334c38080cb02c2046a04fc6e1003d020e46a89890616241a01cc6150c0d00ce31b8b44805722cc4b38ce1119d002e6f8800b1849004e34e83190f61002e749800b005604f412880130c9e12ac50f40139d26002c015813d04a2004c29b80390c99004e749800b02761a8c581809f005604f436d8083002600cc7368eaf001e02b45b34083827604d40728082813f002c749802b027a04ec09a8165013e020e0598082813f002c0b28e9302761a8c736802b027a04d40098ae301061944320853b098a1d943fa40838f4e352c038800f098e2d9a01cc15b1d26002c09d86a30d1a00ac09e81650e3e1b6c13c828303f20712015ce93001604ec09a84790192004c01c898b0e9600ac29d809f0d1a1a8c0198101010625e204fc8b113b100ae01c898b1d26002c06480130e9611e409a85350056281c0198db3049e193c4bc868d0107194423c81b500e218142508c5480733a4c00580c9002611e409a86db131205940158651140e2c0c57185e707e20fbc211881b12ed004e530896c8017004c005811d0db611e42a08a030b1a3a4c1a0849907de315c4a240138016047436d84790a8215145018e930ab60634327883b049e24cc009846d09f5) (ReplayFast.packedGroup 6 0xda043c9630732238a01bc03f063e0f840438073162a161415a80d903d20e2c1bc836d026e144433f81ab06ea023c0bd886f16b22bb408d8303044600da073c01f030e1a8c32340878f4a00fe0398379046a05840798073162a039c21e847f06f20d24043814301fe390401f86e10e3a23c44a289630d560e543f382e703422bcc0e085c282c301cc58a80e7082216141bc8511036a06e472040e781e601cc58a858506f20d24043852d0b7a06ec09b8235028603fc37088f1123e25144b183950b1e049463987550852039a0a1c0ff0dc236e41df41378b0a04dc0a1850c81e701cc1c5838902c220e40398379035e03cc14ac6e104131b944784139930e0e6447540f380e60de40798138835f01cc58a847f0692021c3e281af0b22066c0de8195832a1b844844195877a06541df419b8dc222720cac195033506f6370891f128a10a42d08516835f0de472080f3962a16141bc81b9036a03ca09bc1af0a1903ce2c2851106ce12846c640738a4e01cc2be834280e70a54293807304b208da039c073037a0bfc07982090e02194417882ed03920c74457813686eb007c5e4826285ff15f428f850c802b091455a8097002906f60de82ff0687151411b86e10627258c484889d05ce2a7217fc0db037a0aee2af89cb0e0102b60568002837b01cc2be851f037a09640d7c1b5035e14220dec0730afa147c0de80db02c2091455a80970f72271c00a84e1057501ce29380730afa08dc2a289bd05ce1144370891f05df084c4bc42e78b1e164c4a2407380e60a5661887010cd2137406d806d007e1c7417882ed063a0b9c3fc40738e021bfc293807306860a5438e407393021c0403988391cbe2cca12bc25705dd01ce17f807284b31b844c0421b84b225ba079c21b01e61c72104c20906f2395215ac0d905690b1e2888b6b0efd08264be890504120b1c2be870109ba30c433b867501b60bc4176831d03e60b9e00c857e858f1c7401f42098a4e22640e7866912be262c38081a10a8a08dc2c985c083d32c541bc8683082e12442884143837206d2079c6790a0e0f74039870100da01bc1738a2e810f050c04380f303e207a42c2820900da0de439986ff13961c720a1c08701e6050c18b82358dde23620a1c8890dc6227207fc6e5111103ce0f48585041201b418283e101b203fc293823503be1444249840b19a603cc0bd811b04460c0c741888f028616cc047423583d2161406c808707c203fc11a867f0a22124c16182c70efe2402163c3150f750b0e484831511750ad62088464846b021c10480ff0052000a104c7a5056a0de42be81e904120f14288849309421dfc05d420983d201b40378305010e07c40b082b51072082434183cb101108260238639014608d410487da856b15f40f4806d0a4e137405d41e9810e0c1458a852705da0bac06d807103d207c214ac0db1395028e02386390471021e4828087052a226418988b70d7e07b43d080db16d22c52043c905010e0ad445b831311320f8406c85270a4609dc58a8a5901450ad604383050d6229644c582b501b6058403886e1058e1c7416181b912f90b1e37f89c306f206d215ac2ed0a22104458a408793161b844828305046e0dd406d80d911320c4c45b82b5010e06d44be84dd03722c52043c0db046e0de468582b90dfe021c03884970816171c04742b581b208dc29682b516d606d400f8d0b058e28ca1bac237060a0bb42868511162a2dac250801f011e1bec0c385cb1d2e191c4be436d846e1e94362871d056a363425087d281fb02d407e876d1139066e0cd83a086d30d9c619801f04c6124c2e343678a1a14442e58493011d0bce32882f313921b8411b865109d50d7e2ff81c905bd0d46343807114b214340b1870085d326bc2c28198815b1b8405682e906e600a2174c35100521b8411b870105d2297426e8675026a0dfa1a8c6e10b1a16641a84353846e13746188b5686a308dc131893d09ba04d401443478ace0c06180879e85d31b8405683a5005102b611b871d0dfe1bec1a480ad005200cc580845305d10d0e296850c867b076404740879b16021a19bc1b90c990cce09a832b151204f2195c1d50c8d0c9e4e28319849239140db824d1c510c3e2ac855506d20c043ba430d8aaa0cd428042998532003c113808e83b7076413d81da85eb191c0dc807085e71c4c2be86fa83b7076c0ec82ef841a023a172c1b9011d0b8e346864685b70e1c01e422f826a007a053c58f014d0286168830f013d0276117800b013a028420a86350bfa07244cb80b505b6233a117c22f001602740508635082a265c619855112fa00cc3e18e40845f18d411742d383fa023a08cc13d04c504362ee85d71b5604640864205863e28b20edc1db040a01c215dc20d0bb10ae60fe8a32855b0fb462842a7848e04f4380840d1af1069e3198ae5054e04d409e81a70bf2056c24f808e854f18cc13180b304a208b40d3847d0d9601c425a82c10cf90a8662d85fb0bfe04ec09e824d0c6a0fa472d800e853f35d437e822d1af10a36128828c852b0d9c110429198663102146c22d00e1070e1a2848d03850a0e04681c3012d09f61bc8ccd1422037c17682f1063a34620f0c6fd0df608b44d741b5811e3ad400f41af97921d3c729826283572f242498b6b06a2098c1ee8b7102b22b820ccc5231435060607283be823f)) (q (ReplayFast.packedGroup 6 0xc3558e4f041e258c4a286e517ba0d2c40184f70dd208dc2868523113a06846218355007e0acc1ca859705c1025e04b80871d6d025e3708037002a00cc043803109ee1ba411b8e410112123c4fa8029195a1b8c33488df11b223943808519030a097c1a480e3007e0b5c16c8191034221dc05a87e3111102263718ec2810f00dc00a80bf019225bc00186ab12c62424401898b11ae00c421e8945012e0b9c4c083df01c219a44bc89ef04be021c44e8523056a2abc5dd8a590dee072404488ba810f06840438211059e170a04bc98b002a258c4848803006e235c27b86e9046e025c06b889d034203741c9881701fa2d1a05fc0bf002a1b8405140bf92fa1b8400a8031046e035c0518037006613dc3748097019e02fc3e280dd0726382c480818508d203f61ac803e81af148c0cc850d1af2035c15d40dd814608dc01b80fd1af20df420881990a2230cc06e811e81fb08dc15d80d9826a0d02067c015014600dc46740a3846e0f7c38e866901461c0205fc0151959028e0478d78812f08dc01b858d04c604d415d837b1af210441f5409396d606d2043c54904c100fe2e08c35068d00c601f803104121b84018406b810e23ea018c06b046e00fc0188015006e2b043348701069204dc1c68ae104da09dc11185110a1202d42968115022e20c435e82390d66392447688bd00660b7a035ce41007f00540358237007e03fa035c031002a01ac33487011af2023c07f86e1011d02462378646811f06e400f8073866604ec351406b930200540e5404d826a0dd4288850901ae14b2018c015000600fc01880150e3a000c02683d90df620143708136809b00dc5824031802a1c7400183df12fa00c401fc6e1046d00c600a871d1602144405a86ff06920f7c01b806a802b00540188015009a00fc33c87ca809b1c3c2be851f02bd00fe00a81cf007e2dac12c8bfd0afa00dc00f8c8d0f960564340838c807f00542be85110afa323439b87ca8033000418b8214802b006401b80151caa00dc00c80150a3e16b405a813e802b15f428f8509080e10442d685511af21c0402682b501ae033c0d58351007e005413c827509c2083404785d9055a0444087845f1ace18ea026c5090822013461981aa803300dc00c898b1d6e262c2be808d01221b84039408d9282260c4c5891b12d635744ba4019803215f4046852101261db41e38509019e035c2f885f51b0a202454f81c6811b023400c80970afa30c41a4803711ae200c48480c9130e251448f889d12f2372c587842d05b20fc405f8443088203f407c84cf09aa0efc1e1851d02f20e82046c08d005102663718e2b0271025e720808d803215f404680918a4206ba046c0190afa00dc03982590cde30c41bd8d7906fa105c40480a30a2101ce15e857d00e630c438080d900f704d45044019803214842be80370eda142406b8b6b00f606d412c880509ba0e34136822280f715f400c85210a122dac3b683d100f609642878835037501ee2be80190a4214241e88b6b0eda02d401b81e9003e083401f83491af21bd420581c100d7240409788ce807f1c0404c87b8803301ec04b8621006e15f401f806b06922bbc08d85110afe0f8c00c868d0052235c40189090192261c48f896f113a23c416b825f198207441aa8361067e092c0bd82d4803300645b58acd133a20a404a8b6104a61bd4048808d09e209cc086411b806e01ec0358aef02c60aac20d811a80d7025c03d803f0c4215f41ec84dd0e0201b40a3806b0ca21f240a180b50a2214342bf85d5003205a40a2808d02d6094c566868d005224244c3891f037a1ad435b84d50741050e03d8037027f00a446b89090192058208dc07b0afa00dc09f88d71212032408d88f0827f01ec04b86e1007d046e1a58dca807f15f401b811b026e0e34402826d0df6088c28885c7007d04de0b181590a222dac00f411b8afa0f6409b8b6b06a6046a09bc1b5011e172c28640a387be15f42ea85d30b96028a03dc0370662025c09b857d00f61c041a48d7908fe1b8431089ff121203244c38945113a25e40de83f50f7e0e8c09f40a38e020df46bc8c330a0a32444da8aa308d6003c1d8818e80f7025c01b81370afa19443fe807b186614441f886e1043501ee3288621028626d44088341045207d40cd859105ee0c4405186e11212247c03d896e82871b8446b413787be15f4039813709b9025e01b809704b2061a04bc09704b215f401b8b050b96050c06c40978c4200dc2be80970e02096403941958616000204bc6510f922bf42be8037012e0d2403986f51af22c0423f849d0a2230cc06e8457159617741398091094e283c1c9819b027e0c5c000413f8b2206540cd4097812e01bc25085111866037409f409780e209bc1a287b9012e30cc2bf801704ad0ad61ef81990a1e35ea111cb6b0c9907a65d2808e838306e41b381bb998e033a0d7c509078e105c2f88d7a82bf13b465785e102be32320d5cd7906a232e4380404d986606ac0b1837b01ba01320d5c4dd102201ac02641878afa14242d68c3306e901ee03d88ba82f7135435a41618b9223c20a1c08f18662c1a09bc22f026a2dac08dc5c704c5036613183750b8d01ce2be8d7906d2270c58f8a19003d00fe6198262806f01cc58a8585007e0ad406c81e906f20f8401b8675058d03fe48f80f3928a0bbc4b1403784b2) (ReplayFast.packedGroup 6 0x1fe32b804a80fb234c00a892f12d6260c48287fb001a26444ba807d0612312c44c88b7083a003401286e1060a149402481210146312c298807e814707f413f80a30d3501fe0a0807f007e1dac1ad80c505ba07441018a248147163419e800e80fb25d403e85a713d901f63fd8975087a16dc298814117ae00fc154804b803a043a01fc33906520b2412583ff15b500166178001866200942db80150dd200143ea88f5120623f430f86e100c223fc00088bf0282004414d8d3303a20e3c08340058dd2028c05480b1013200143f5893911960654298899112ca0a6c20e83e5171e0eac1ac801984ca0b5a002c099016202a40518025001a10f42db861f00321f8446281950dc22f5c49d86051bb2001403e89d5095e12a4125870d19621ae43a483b719e100166ec861f0c0a00fc03c839d0e1a05cc0bb81711a4a0f0410b82af04961d243c38203000a10ca01fcdd9007e1a6c17e85ab0f46092a01fc61f007d006630f800d087a16dc00a828f0dc214c469980b9060a00640658b7f0c0a10745128423022207e441b83f1009502e60fe80150c3e0a3c006843d0b6e1ba405c88cd083a04440a38cf9106e20141c983f1164a01c4067c4e7018306e425240b98c3e065c5eb82d502220e3c3ab83e714d6273c07540b18152028c006843d0b6e00543ee80d3124e248404c88c3032a065c29889291bb2107401f839b05521ae400e814a807f0ca40608539047a00fc69e40a98146003434780990152259434a868f087a16dc374861f0dc21c14383893b0fde300c0658cf9032e145c69981f705aa0fdc68340a9802a24a2051c5b7002a1ba43fb892d12d2026446881950dc2264412e4099804a1b84030c37903fa0ae426e8677026a033c2468b2d041a003a012ce411302018437480150b6e00944be88cf032a24ac4bd8967140a19442db86e90cae19541ae86e103fa0e3c54b8380804b25f4012898080f7044c67c402592f6259c30f828f1256233c0ca81970dc234cc14d85e90bce0e3c012406180c2096415c40619302003400a8901087a25ec49e8e5f15fa19444c885b700c20e4c1ce839b199a09bc038847f0d6a103c25840619cbe26442db892b0d6a1adc2988cfd19f60aa425840438f22040a006c07b001a262c0308042811b0de451980b102a1018637080ad1d6d010e006808c804300841c784fc801b028c00a800d1266261c48f86291212200c03d85b7128a25e45368abf085a05dc63a809900c213ec41b8441088602a407c8545099e30c41d0834918261cb43ae8043034a0c541e1409981320e4c0068945123e01ec0518979157e038c33783f114f217e431f822b1d6102660068945002a261c48f862900f6028c4bc866f0132395c323868d148102660068945002a24cc4c3891f0c5201ec0518979085a31d455f8a6d02ee19bc484880314f217e40e4863f03da173c46b80c914a602e45398c3111e20d2405680990779028e006801512de24cc4c3891f12f22514308842d029902660de83a080630a2c4998803128a20dc08980ed0652092c6a2400d80f6003447980d911fa2f9447b861111fd008e0188a32801b01ec011800d0732005406b878511b6182c04c88e680470034051807b0c420e6c1cc839d07261c1c086802311ca237c3e8811511b5008e00a85b700461f64489890d0dc207f448a89f1023223040ca8bd7023734cc088411986f209f450b84dc804705942db86e90dc2008a08ac3fd0229045e19483a104961ada08acd1b106e0ca412583e4801b01ec00680d981ae03f2006c0d902ca01ec05180d9021a18842db86e90dc61b84699800d03fa008c3ec890d19fa14c4088814719f220141858a33118104461f283a10cae043e02e86b8804734cc1fe89d114ce355c41b85650cae008c180410d802a249c00a890b124218444944103849603fe02283a10d75036603d868d01b203f6371800c81b31b8406c40dd900a0bd206cc54b019e089c106800f049e0ebc50f40cf83fa0b4c0dc81d51af201c408c81351021028e768801500f6028c1c9839d07362c9406780d78dc202b2067c919125a16dc4b483fd125a1ba449f8d1b09f61b8441b83070f3e159423f8d7901b201c2051c01500f6028c2c880ac8147033c051892c819f0c5418b830b116a225c4688379017f04242c08102814724644b483fd0dd233e405184fa815b19bc0ed81fd012e0a640dc8d78814725a431089190fee355c0ba865d1a4e0f2204bc1fd0e0102262d2816c80f725f459e89811cbe328201bc07b057100c65298ad103de1d0a00ac031002a00dc044866f10862b1438e4037806e395400a803712be022405189751236084c4a04089806e25f2043c6e311b100de01b8235006e24243708037002a028c48040378062021c33c8ac5015a025c0188087006e005404488f11c9e29cc31981c90f9e2602044c015015a02243718128815b00c40438679158a02b405f80d70dc2033a06bc6e112f1033e2f9891e817f02b400a896312b224442d18936815b025c01880870cf200dc00a8033046e1c041a48d79082e144405a835e812f025c01b848e812f00540188087006e19e446480cf012e2b144604097919a084c4624087802a00c4001871d10860af44748399015a256a01fc35b049500c60188087012e25bc01b80c911ae23c4484834b002a0b6405a898b04be))) (q (q (ReplayFast.packedGroup 6 0x59c324864704da270c038401d801a000438e8003002a1ba44c8801d0faa23d447d890311fa2f9447f86e1005a00cc45f8a2500461b8c3868011050e0f6c0e881d71a7d008e0a08a250b3a167c37180111892074401f804f05022c8a00ec991001a000438e8003002a1ba401b803313fe32b40218023004a00bc4b288cb1892007438683bb0d360e7402b84d106720d941d081a919d90076624859d0b3e1c2469480550552111400e83aa80ab0ce402a8371066a13ea02bc55509ae33ca02ac827074239d41ac8192805f00540008003001a00dc0198cad0e3a26440218023005e00960128926804732b44c889ff12d225cc01188d08097338410140458c0a1674699814f030a356416483c90f12082c6a24023925a37ec49f869b083a008a021c0010006003438e80450d1e1b84371804311cd01160008003001a1c7437086e311d6010e2298251045a35e457b40239bf624fc5368b5d170e35641678022806f000438e809b001900c633786490c8e208c72b8a78805f0034000871d0006187c370802d006600bc30f8bcf140a00c43868b5d073a0e6c08b40318c3e2f3c502859f03f6061438483a10fd100be2ce84d1077500b658b8251045a2c5457b40258fba24842cc85310e1a0eec04d839b179e134401988c30672065c0c282c8804703942e1400d801a0004001871d0dc61b8400288e8804300044ad400d92020004001897b132227fc012895b127a259c4b8859900132d7402b40059aea0a7c1288a08800300044c580051d6d00060068021000200244b780e11072235c06480151266242440186690e1e1aac374800511e22f6412f8023171e0f22011c5e90bce10040e68545175500860008bfd01f90026334870f0011006627d854517021c0a00bc553188d00360028e4080131bec0fe88390cd21c3c5fe89f30df60034577800914a500363878ac103460be2004c277138a193425b8266800b2ff4000c017000203f44c54001801a000400b8005003200843378305001207c4110806d0b02139c2098b4b094a01a42378cd306060624166401992fa0064010c0c9032a347200cca0d001318d435f81ed0f42058c3d78a090011005e0028001001a005c3378031011a027c5bf8c4b11a5005e4be800500022de418283790db20bb417581f101aa070c0f382830362005c01b4005800a262c75b80051316000406b897d000b0004006843d0b6e005400c8803121224cc4c38945000a23c401189790c2a00844f7802f11760abc016804300fa2a6c658801d009635440228395043100be31a81e50f9e235c0e48a70805b1a4c4f78615055e010c03e83290eba1e44016805b069a03fc1e18265034a087c36b80fb0c06146a016c2bf005a2e3c30940218cde23c440185b70dd207f404b802106922c5446b8bd705ae07243e78a790c6a0fc445d84fb17860e3c5c78cfb0c25008e00c8980800b005400c8933128a261c48480010bc6003421e85b70dd200bc4c0866f004625e400288d70c2a27bc346803111760abc6af8cb1003a01143c9878d03a61992018c66f0c6a2c34149402f815a2602016ccfb00b9006607e800101ae03f448086e1000200944bd85e30dd2397c3f9893d12e214c430a841d005a233c5eb83e50ca22e3c04b83ab06920062016c37900461e841124025802a24aa010c4e708260302002c66f0a9619245298083155a30c2000c025001a0054000898b121224cc4c3896f0c3e001418280c905860c5c44e8525009204242c084e70cea01941f884a508b211bc02a40058002262c4b789870c3e251400289f112f10016012800112de00b400288f1131600544c3861f128a24cc4848803001a10f42db86e9005e01e41cb8cf9006222ec4bc81c51402090c03088d706961b9469e8d330041018618e806507e20ffc164876704061b9411e81fd0ca2033c1ee40318c3e188c157807e805f262c30f8803087a16dc08d8bd9106e33e402188d707e20e54157832f11761cc401789791802181444e84230a4a042402481dc800b23c44c58015130e187c4a289331212200c006843d0b6e1fb44bc8693000a22ec157804300620e5c1e0817102d9010e1a78cf7078500c6194803f00b6010a002c5b711e225e44c5861f1266200c3748005072e33e4121803111ae0d2c3728d3305f500c630f85b70dd20c7403283ff0dca07f41c78d4f0aad001610785b712f21a4c4c5861f128a24cc3f6868d100610f4212832f06521cc4002802f00620fc41ff8043028e2f64600880511ae22742928109009216042738091094a116402ac46b087100b600089091316009401680c905860c5c1bc80bf113900b61988001131600544b789870c3e2514499890910060094006843d0b6e01844bc81c513e2015401688bb055e07fc025807b013100b64c5861f128a24cc02a89f10662200c21e85b70dd2083c04488d701460264699829b05920afc3b386e7040616941fa802d0a32227405a80e30a4a0c9442d40a3855231b41ad804a81330e8c67c803e80c30cc44c5861f128a24cc401843d0b6e1ba43f689790d26026446b806101122e1445d82af00fa0ca41d18cf900850266349898b0c3e251449987ed1006065c14d8d33007e0afc37385a500fa146435780e9042d02261bc80aa80fb044c04483c0800b33e4125829d07fe179a000c0fd00022504002809900f9) (ReplayFast.packedGroup 6 0x1b8c02988e900a600ac009800112e21cfc51280e306ad014e02980430d81014e3718029002601140218001076a22f446e87d111ce1a3c51283db0ef23b0c46f870d02260a1c1cf4051935e1372022c013195900ae009802b008a255c44988cb124e030c5d486e311ca008c4b3404580560114028892b119e1d6c19688b280a3004c30f8045009f397c370804b9c8200041908373074a1f0c4ed813507ae115403882a3045a314a022c0130056187c00083b50dd232b44ff80430dc61d8c44488bd11ba239c5358141061d010e3708022805700ac0148966807f1f0c619803e80531b840168028805700a400980010f8630cc01f89db0c3e010c00082f30055010e00083a506e60c8422a83d71cbe29641518b291bd900fe00087c3074a0dcc57c8b2514b21374288805f080e04c201bc9171aae24aa019c001134a2c9406f8104805b08dc010402380420004128822d100a01c41248326804300041b9870109ba08bc0ec8643036e340a00dc5090126143200acc1f013d004e00082a51302000438980010dc623a4006c3a500a50026152800080072074000c00d17ce006c000800d0006002433480150dd2004c49989630a8e13ec1f880210bf229e431886331046393c28a8031138a1af402887b8804324cc4b188d70a8e13ec5d480171212200c355896f01c22e140e685e904be0f2200ec0671289006e0068013041200540008013001a24cc4b18ba9016a151c1bc82ed063e0c4a009c6e1001b00240018001002a003402b8013003a1acc00d88ec803b015c334863315ca1e143e785f901de1dfc0f5840902b6076412881330e020154442812b0b65006e00a80030012003402b8013000200cc33488f111b2238c45e8ec311be00dc473869b11ba312447387d111be04a4011888d0c620ce43e782c9039233b2009c669047602143188b530372395c1ee8617009d0036006898b0006002402b8eb6801b0034001800900ae08d2006c0030012015c3558001002a1ba400688031266258c4b788f101c2004c01988d704be2f5c1a582d9017a085c5c383c8802700040068963002a24cc004896f01c2000c02b88f112f2008400e8397072a004c5ae801b0a8a017402d85bf095a181200dc66900d1004e02b88f1072a0e5c4b780e112f21aac374858d00c21514128822d00e2096c0098605095e0294194805b0f1a1e4402c819f0cc6299c00d40138966004a010c00d000600241618317004222742c6806502110076016893312de25e402b88f10096090c00e803f0a8a1bdc54e889d063e2704176403f92de200c33486ab0dd20f7423f81b9079235141f88c3f0e3500764b780e112f2090c02b88f100960b4440186690d561ba42c6801d038a181425780611506016c0ff8201008900762c6802d12f21a34195801d04a208b437b8071007e0a141e081a1113a0c7c21a82ea807f12cc5418072801b000c00480570d56000400a86e9007e0e640358ead07361f4446e806d006622f4473860f189200343838d3304be376416483c90596010a006c5990e160032036c057073223741cc805711ce183c1ce839b0cd23b0c383860500ba01a603d83dc80bb2d742a28ddd00b7094411684f500e500fe001800900ae19a4355800100b60174034806d00661b8c37488e5117a1f4430782431a4634cc01f406d80d2016c02e8003001200040368315062e1b8c03c407b8372039c032407980ae19a44508889021206e4032858d05c61c32036c0570dd21b8c0364073865202bc3078d33057d01b616888e50fa2183c1218d331d861a6c3868b5d0d320dac0c040698006002402b8bb280cb08b4030c669003901760008cac803b00741ee405b8006002402b80151afd015e334807300ae08b40474057936a35e41a0834507620924007807103b209441174055803a098c027c25100e101165c380448097067c1a783be808b04741e4815280871d9c025403f879235142008c270eed0026004897c80471554040400993021b8472083310002256c00a892b120226043f98003001219e449e859912e200fc01988cf0a2e2d74218842d122e1a6c01b8023067222cc3a981d3047e06fc1b7403f946615141168a9d040a225201bc7cd184e0a22011c6310cf22b94011882b054e16cc74b84e3097a1b4c00f82c1051900be1168700804b0a3438040238cf2069a004c97d00122602010c015126625bc4848003060a0b0c18b889d021225e4307894500ca145c1f8871b084618dc0248a3680131b8448089670002002400a80030d5624ac4ad89710d36183c3f98b5d0dd224f439f888d170e0084467825f079220bc074821c80430054000800912b624ac72089710d361cfc49e8b8701c6183c5ae86e300421c34303839303f209f418f830280430b444b880030dd21c1c0108305062a02ec6cd88b3045a0422010c88d0fe6090c417836b051100363078044801339dc01040059b12373c14640038002000c38e8009001a1b84002400d801a395200ec22d05c90026006897512d6005449789830002257c48287fb000625047668008801b000438e8003003a00343708005010d0036000871d001a0074011868d0676182c00a823b006619bc37d854513e6059c1a48003195a034437086e3000a35fc47587d1117a0e34624825b04da09dc4e288a50d52063413f836519e5008e33786fb13e6)) (q (ReplayFast.packedGroup 6 0x24ac46780a103ae0c8c0aa8149122e0ff400c86511b05003600488b3001200544b3892b119e22540eb8aa8800b005c0068001063600440008711000a354c68a854d094609a2008c00107061c4470b8b6f02fd003600080170e22003400880091c4100460008017002201d414a40098026007400b80110012005c00d8e408013000416287111392031c004893311ae258c3518547075a049c4d140118022005a00ec0170dc20042004c0090cd2000416287110daa01dc43f8cce803700041908373074a292a00bc0071316001c4be80070dc2008c75b401180021c440f0868113960a3452a400f92fa001e0008013001e258c0088383000e005c499880f008202d40f78ba9051a318200bc007000200441c1800f0a0e3182003c00100220e0c009800f101e02d400b8933000e19445688700802f0004020880f0706149c06d8981100a137452c86b104d609c44e2815c8023003c0098011002e393c0168017001e004c72780531046235c00083730022258c00d89330a8e2f0427d889d07e2062c2ff81ad1411006e00b800f0026393c0298823002200ec4c040178022003c0098001002e006c00e801f01e20a3401b8980803f003c0088017003600cc4c0401d807a260200dc0271301005e007801312c6235c0088017123e18d400d89330a8e29ac44e80490039006e015809c802f003c00980f28023003c4c0800f130e25bc30f801311ae200c00083b50dd2005c00888ba802f003c4c3896f0026258c00f89330002006c07b88d710060ed400b8021123e01244a28979000e194401285450046000419181e1009e1c02012c61f111a05045c38c49139e13ec15b83f70b3600d2010c80302fa25e200bc0f710060ed400b8547128a0b9c4bc8141056d007e00789810036003c0098001003e08dc0118e4f0042017a00fc00f0026000400d894512c631cc071801f1c9e0dcc1d28053083e2be40ab401f8026003c4b1800100be040429182e909ba19c42a281911491006e009800f11ae227400d89330622261c4b78803003e001a00dc00f1302003c46b889d0622004c4b1896f130e00040148e4f004a08dc00d80070ca21c041198411135d006e11b852d003500a601f8000804b235c44e83110c3e200c10782b1128a0fd40928c7312f235644f8842f014d0086080819900a1007e06180b719c9003e0098001004a007c00783830cda203c0208221016a07bc3418021008e00ba010cc310dc20a32007c0250dc2003c4bd80211da1003e02286e1003e009400980010052003c01886b31d862ecc34783230e1a0e4c01c81f9060635a446f4031802600943708029001e007c00080f1051a00dc720402980521b84012801300861acc016803111d1010e01480130dc2009401e8e4100020e943e1813500a61a945048ded051a08b412381eb1ae60914150403d8cde008402a8037800219bc61889af070a0e1c0dc80dd1d9e1c8c74b833c8063008431f8784804319bc0008021051a08b401b4029803e009437082371852004c0138e3f046e37b40268a08804f08dc000802b186226bc20b81b90a29007e0128001003e009c1c1804103de00a414683f88053007c0128001004e203c05a801312ba2ea4336892c804f007c0128013004e00a4768802d801e00f2014c01f0052009c012803312f5009e009801f12ba225c4688bc1005a24b200fc02500260004021802702de203c020831b01be079c0f78031051a007c13184bd02462d640c18362806300040218027101e037c3e18025008207bc0f380b50636004c018804792b62ea4495403180020e0c3378c31176e153424a8268804f004c01280310dc2009c71f800f80021f0c0298135027628246f6828d049a0904122800f027a10dc59840278dc2009c01880251c7e00f600087c300a604d44118a091909009e0188013004a00f40138e40807b1b840188e5f00262cf402540278c6a00041908373074a1f0c02989db08ba115412a803d040e04b407a80268063004c02180250cde1b840118033002a1acc73e88bd11c622240618031008e0f54618404780020d244d7841306bd00c6450862b117a030c3e885e30dd200c446d868d052e1364085830d033a39d41d540338046000419080470c6a1f3c0f5828d0065011e337800103c2011c0278c3100ab0a34128822d0b9e395c20c86471d9e1c8c26287810165013e00089af070a0f4c19b81b9012a1dfc1184043804a19b4014c013004a1b8402180291c7d010e11b800105221f0a01dc00114f2105402f402d92f63b44370802c806f0c640ec827a80670b6c618402b8cde0004281805e80231acc05081d700210096012897b004a1b8c02188ea804b00944b3800100560e0c0198527004a01040e480370076013a019c025005600040208033009f34640298e40806700944b380250026187c0274025800200ac0208055004a00cc68c80530d8100ce0158055004a000402081df00661b0202ac0010082203c1c18013142e149c40284dd00aa346402b81e30c9a125441f40579a3203340f9806f0c9a09a40ea405580020e0c50b84dd02121b8411640258dc6000401580410392203c05a8383004a346402988e702a619443708701046e08b403188dc80a700041d28d02804b000402081c9070630640ef803311ce1b840a98651004900ce00083a5011600ca015c05312ce) (q (ReplayFast.packedGroup 1 0x1c002883900130004002871300122e7c00480011392001a004c001000a0a940078001000a0a944be80091166259c3138005000200340d987130012) (ReplayFast.packedGroup 0 0x5800100060012000c001000a1c4c004886b12fa)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h44 h53 h58 h59 h61 h64 h91 h122 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3936,(R u1 Z15 1),(R u1 Z15 1)⟩,Z911,Z1715,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z301 71),(R Z4013 u127 127),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1116 7),(R u6 Z1915 6),Z2794⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z4097 u53 53),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u123 (R u91 Z1368 91) 123),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z721 71),(R (R Z4161 u53 53) u127 127),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1519,Z2369,Z3632⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3960 u107 107),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z978,Z1745,Z2659⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4034,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1158,(R u70 Z1950 70),Z2835⟩,⟨⟨Z578,(R Z4113 u107 107),Z578,Z578⟩,(R u91 Z1406 91),Z2262,Z3318⟩,⟨Z758,Z1558,Z2393,Z3749⟩⟩,⟨⟨⟨Z161,Z3979,Z161,Z161⟩,Z1032,(R (R Z1820 u44 44) u164 164),Z2729⟩,⟨⟨Z434,Z4051,Z434,Z434⟩,Z1202,(R u71 Z2002 71),Z2892⟩,⟨⟨(R Z628 u69 69),(R (R Z4129 u107 107) u124 124),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2327 u105 105) u125 125),Z3382⟩,⟨(R u65 Z821 65),(R (R Z1612 u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3901⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3997,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1073 6),Z1851,(R Z2776 u53 53)⟩,⟨⟨Z472,Z4081,Z472,Z472⟩,Z1306,Z2042,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u70 Z674 70),Z4145,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1497,Z2351,Z3472⟩,⟨Z875,Z1639,Z2487,(R Z3919 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3941,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z929 91),Z1722,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨(R u71 Z309 71),Z4018,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1129 7),(R u6 Z1923 6),Z2804⟩,⟨⟨Z557,(R Z4101 u127 127),Z557,Z557⟩,Z1387,(R (R Z2164 u105 105) u122 122),(R u61 Z3227 61)⟩,⟨⟨(R u71 Z729 71),(R Z4165 u124 124),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1525,Z2377,Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3966,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z990,Z1751,Z2664⟩,⟨⟨(R u1 Z370 1),(R Z4038 u107 107),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1172,(R u7 Z1965 7),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R Z604 u5 5),(R Z4117 u115 115),(R Z604 u5 5),(R Z604 u5 5)⟩,Z1413,(R (R Z2272 u107 107) u124 124),Z3327⟩,⟨Z772,Z1563,Z2401,Z3811⟩⟩,⟨⟨⟨Z187,Z3983,Z187,Z187⟩,Z1039,Z1828,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z443,Z4055,Z443,Z443⟩,Z1212,Z2011,Z2902⟩,⟨⟨(R u6 Z644 6),Z4133,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1481,Z2331,Z3388⟩,⟨Z845,Z1618,Z2466,Z3905⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4001,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1086 70),Z1880,Z2781⟩,⟨⟨Z487,(R Z4085 u53 53),Z487,Z487⟩,(R Z1316 u89 89),Z2049,Z3158⟩,⟨⟨Z682,Z4149,Z682,Z682⟩,Z1505,Z2356,Z3501⟩,⟨Z882,(R u65 Z1670 65),(R (R (R Z2563 u49 49) u58 58) u178 178),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,Z1730,Z2650⟩,⟨⟨(R u71 Z313 71),Z4023,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1144 71),(R u70 Z1935 70),Z2812⟩,⟨⟨Z565,Z4105,Z565,Z565⟩,Z1391,(R (R Z2168 u105 105) u122 122),Z3305⟩,⟨Z739,Z1533,Z2384,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3970 u53 53),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z998,Z1763,Z2685⟩,⟨⟨(R u65 Z405 65),(R Z4042 u115 115),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1184,(R u7 Z1977 7),Z2869⟩,⟨⟨Z612,Z4121,Z612,Z612⟩,Z1428,(R u61 Z2286 61),Z3353⟩,⟨Z781,(R u91 Z1572 91),Z2412,Z3825⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3989,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1048,Z1839,Z2753⟩,⟨⟨Z454,Z4059,Z454,Z454⟩,Z1269,Z2019,Z2907⟩,⟨⟨(R u6 Z651 6),(R Z4137 u124 124),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1485,Z2335,Z3415⟩,⟨Z854,Z1627,Z2471,Z3911⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4005 u53 53),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1095 70),Z1886,Z2785⟩,⟨⟨(R u91 Z506 91),(R Z4089 u127 127),(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R Z1320 u89 89) u122 122),Z2060,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u7 Z695 7),(R (R Z4153 u53 53) u115 115),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1510,Z2360,Z3546⟩,⟨Z892,Z1693,Z2579,(R Z3928 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3954,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z973 u148 148),Z1741,Z2654⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4029 u124 124),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1152 71),(R u70 Z1944 70),Z2823⟩,⟨⟨Z572,Z4109,Z572,Z572⟩,Z1395,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R (R Z3312 u124 124) u127 127)⟩,⟨Z749,Z1538,Z2388,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3975,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1003,(R (R Z1796 u107 107) u115 115),(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z425,Z4046,Z425,Z425⟩,Z1194,(R u71 Z1994 71),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z619,(R Z4125 u107 107),Z619,Z619⟩,Z1457,Z2317,Z3375⟩,⟨Z789,Z1590,Z2437,Z3868⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3993,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1056 u69 69),Z1847,Z2767⟩,⟨⟨Z463,Z4077,Z463,Z463⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z2028,Z2911⟩,⟨⟨(R u70 Z667 70),(R Z4141 u115 115),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1492,Z2342,Z3427⟩,⟨Z863,Z1635,Z2483,Z3915⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4009 u124 124),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1102 70),Z1895,Z2790⟩,⟨⟨Z529,Z4093,Z529,Z529⟩,(R u123 (R u91 Z1357 91) 123),Z2135,Z3204⟩,⟨⟨(R u7 Z706 7),(R (R Z4157 u115 115) u127 127),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1514,Z2365,Z3608⟩,⟨Z898,Z1704,(R (R Z2588 u113 113) u122 122),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3937 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z919 u27 27),Z1716,Z2613⟩,⟨⟨(R u71 Z302 71),(R Z4014 u127 127),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1118 7),(R u6 Z1918 6),Z2796⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4098,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u91 (R Z1369 u89 89) 91),Z2154,(R Z3210 u122 122)⟩,⟨⟨(R u71 Z723 71),(R Z4162 u124 124),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1520,Z2371,Z3635⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3962,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z980,Z1746,Z2660⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4035,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1163,(R u70 Z1951 70),Z2836⟩,⟨⟨Z579,Z4114,Z579,Z579⟩,(R u91 Z1407 91),Z2264,Z3319⟩,⟨Z760,(R Z1560 u27 27),Z2394,Z3750⟩⟩,⟨⟨⟨Z162,Z3980,Z162,Z162⟩,Z1034,(R (R Z1823 u44 44) u164 164),Z2736⟩,⟨⟨Z437,Z4052,Z437,Z437⟩,Z1204,(R u71 Z2003 71),Z2896⟩,⟨⟨(R Z630 u69 69),(R Z4130 u107 107),(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1478 u125 125),(R (R Z2328 u105 105) u125 125),Z3384⟩,⟨(R u65 Z824 65),(R (R Z1613 u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3902⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3998,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1074 6),(R (R Z1876 u5 5) u53 53),(R Z2777 u53 53)⟩,⟨⟨Z474,Z4082,Z474,Z474⟩,Z1307,Z2043,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u70 Z676 70),(R Z4146 u127 127),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,Z2352,Z3491⟩,⟨Z876,Z1640,Z2541,(R Z3920 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z935 91),Z1724,Z2647⟩,⟨⟨(R u71 Z310 71),Z4019,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1130 7),(R u6 Z1924 6),Z2805⟩,⟨⟨Z558,Z4102,Z558,Z558⟩,Z1388,(R Z2165 u105 105),Z3231⟩,⟨⟨(R u71 Z730 71),(R (R Z4166 u124 124) u127 127),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1526,Z2381,Z3645⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3967 u115 115),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z992,Z1752,Z2665⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z4039,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,Z1174,(R u7 Z1967 7),Z2859⟩,⟨⟨Z607,(R Z4118 u53 53),Z607,Z607⟩,Z1415,(R (R Z2273 u107 107) u124 124),Z3328⟩,⟨Z775,(R u91 Z1565 91),Z2404,Z3816⟩⟩,⟨⟨⟨Z189,Z3984,Z189,Z189⟩,Z1041,Z1833,(R Z2750 u125 125)⟩,⟨⟨Z448,Z4056,Z448,Z448⟩,Z1213,Z2013,Z2903⟩,⟨⟨(R u6 Z647 6),(R Z4134 u115 115),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1482,Z2332,Z3390⟩,⟨Z847,Z1620,Z2467,Z3906⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4002,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),Z1881,Z2782⟩,⟨⟨(R Z495 u27 27),Z4086,(R Z495 u27 27),(R Z495 u27 27)⟩,(R (R Z1317 u89 89) u122 122),Z2051,(R u61 Z3166 61)⟩,⟨⟨Z686,(R Z4150 u124 124),Z686,Z686⟩,Z1506,Z2357,Z3505⟩,⟨Z884,(R u65 Z1673 65),(R (R (R Z2565 u49 49) u58 58) u178 178),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3948,(R u65 Z27 65),(R u65 Z27 65)⟩,Z954,Z1731,Z2651⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4025,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1146 71),(R u70 Z1938 70),Z2813⟩,⟨⟨Z566,Z4106,Z566,Z566⟩,Z1392,(R Z2169 u122 122),Z3306⟩,⟨Z743,Z1534,Z2385,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3971,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z999,Z1768,Z2686⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4043 u53 53),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1186,(R u7 Z1978 7),Z2875⟩,⟨⟨Z613,(R Z4122 u127 127),Z613,Z613⟩,(R u61 Z1437 61),Z2304,Z3359⟩,⟨Z784,(R Z1584 u127 127),(R (R Z2433 u107 107) u127 127),Z3854⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3990,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1051 u69 69),Z1841,Z2764⟩,⟨⟨Z457,(R Z4060 u124 124),Z457,Z457⟩,Z1283,Z2022,Z2908⟩,⟨⟨(R u6 Z653 6),Z4138,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,Z2336,Z3422⟩,⟨Z856,Z1628,Z2478,Z3912⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4006 u53 53),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1097 70),Z1889,Z2786⟩,⟨⟨(R u91 Z512 91),Z4090,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1321 u122 122),Z2061,Z3198⟩,⟨⟨(R u7 Z701 7),(R Z4154 u115 115),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1511,Z2361,Z3550⟩,⟨Z894,Z1696,Z2580,(R Z3929 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3956,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z975 u148 148),Z1742,Z2655⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4030,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1153 71),(R u70 Z1946 70),Z2824⟩,⟨⟨Z574,(R Z4110 u124 124),Z574,Z574⟩,(R u91 Z1402 91),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R (R Z3313 u124 124) u127 127)⟩,⟨Z751,Z1543,Z2389,Z3743⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3976,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1004,(R (R Z1798 u107 107) u115 115),(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z428,(R Z4047 u127 127),Z428,Z428⟩,Z1196,(R u71 Z1997 71),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z622,(R (R Z4126 u107 107) u115 115),Z622,Z622⟩,Z1462,(R (R Z2323 u105 105) u125 125),Z3376⟩,⟨Z792,Z1595,Z2439,Z3872⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3994,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1057,Z1848,Z2768⟩,⟨⟨Z466,Z4078,Z466,Z466⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z2033,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u70 Z668 70),(R Z4142 u53 53),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1493,Z2343,Z3441⟩,⟨Z866,Z1636,Z2484,Z3916⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4010 u124 124),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1103 70),(R Z1900 u69 69),Z2791⟩,⟨⟨Z532,Z4094,Z532,Z532⟩,(R u91 Z1365 91),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z714 71),(R Z4158 u53 53),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1516,Z2366,Z3610⟩,⟨Z899,Z1705,(R (R Z2589 u113 113) u122 122),(R Z3933 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3938 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,Z925,Z1720,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R u71 Z303 71),Z4015,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1120 7),(R u6 Z1920 6),Z2797⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R Z4099 u124 124),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1375,Z2158,(R u61 Z3225 61)⟩,⟨⟨(R u71 Z726 71),Z4163,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1522,Z2372,Z3641⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3964,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z981,Z1748,Z2661⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4036,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1168,Z1952,(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z580,Z4115,Z580,Z580⟩,(R u91 Z1409 91),Z2267,Z3320⟩,⟨Z761,(R u91 Z1561 91),Z2395,Z3756⟩⟩,⟨⟨⟨Z163,Z3981,Z163,Z163⟩,Z1035,(R (R Z1824 u44 44) u164 164),Z2742⟩,⟨⟨Z440,(R Z4053 u107 107),Z440,Z440⟩,Z1207,(R u71 Z2004 71),Z2897⟩,⟨⟨(R Z632 u69 69),(R (R Z4131 u107 107) u127 127),(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1479 u89 89) u125 125),Z2329,Z3385⟩,⟨(R u65 Z830 65),Z1615,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3903⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3999,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1076 6),(R (R Z1878 u5 5) u53 53),(R Z2778 u53 53)⟩,⟨⟨Z478,Z4083,Z478,Z478⟩,Z1309,Z2045,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u70 Z677 70),(R Z4147 u115 115),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1500,Z2353,Z3498⟩,⟨Z878,(R u1 Z1644 1),Z2560,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3944,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z947 u115 115),Z1725,Z2648⟩,⟨⟨(R u71 Z311 71),Z4021,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1139 71),(R u6 Z1925 6),Z2806⟩,⟨⟨Z560,(R Z4103 u107 107),Z560,Z560⟩,Z1389,(R (R Z2166 u105 105) u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R u71 Z732 71),(R Z4167 u127 127),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1528,Z2382,Z3663⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3968 u115 115),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z993,Z1754,Z2666⟩,⟨⟨(R u65 Z396 65),Z4040,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1178,(R u7 Z1968 7),Z2862⟩,⟨⟨Z609,Z4119,Z609,Z609⟩,Z1418,(R (R Z2274 u107 107) u124 124),Z3351⟩,⟨Z777,(R u91 Z1566 91),Z2406,Z3817⟩⟩,⟨⟨⟨Z190,Z3987,Z190,Z190⟩,Z1043,Z1836,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z450,(R Z4057 u115 115),Z450,Z450⟩,Z1214,Z2016,Z2905⟩,⟨⟨(R u6 Z648 6),(R Z4135 u53 53),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1483,Z2333,Z3412⟩,⟨Z849,Z1623,Z2469,Z3907⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4003 u115 115),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),Z1883,Z2783⟩,⟨⟨(R Z500 u27 27),(R Z4087 u124 124),(R Z500 u27 27),(R Z500 u27 27)⟩,(R (R Z1318 u89 89) u122 122),Z2054,(R u61 Z3167 61)⟩,⟨⟨(R u7 Z691 7),Z4151,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1508,Z2358,Z3519⟩,⟨Z886,(R u65 Z1679 65),(R (R (R Z2566 u49 49) u58 58) u178 178),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,Z957,Z1733,Z2652⟩,⟨⟨Z315,(R Z4027 u53 53),Z315,Z315⟩,(R u71 Z1148 71),(R u70 Z1940 70),Z2814⟩,⟨⟨Z568,(R Z4107 u115 115),Z568,Z568⟩,Z1393,Z2188,Z3310⟩,⟨Z745,Z1536,Z2386,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3972,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1001,Z1769,Z2689⟩,⟨⟨Z421,Z4044,Z421,Z421⟩,Z1190,(R u71 Z1988 71),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z616,(R Z4123 u107 107),Z616,Z616⟩,(R (R Z1449 u25 25) u157 157),Z2306,Z3372⟩,⟨Z786,Z1587,(R (R Z2434 u107 107) u127 127),Z3865⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3991,(R u6 Z259 6),(R u6 Z259 6)⟩,(R Z1053 u69 69),Z1842,Z2765⟩,⟨⟨Z459,Z4061,Z459,Z459⟩,Z1286,Z2023,Z2909⟩,⟨⟨(R u70 Z661 70),(R Z4139 u127 127),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,Z2340,Z3424⟩,⟨Z858,Z1629,Z2480,Z3913⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4007,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1099 70),Z1890,Z2787⟩,⟨⟨(R Z522 u107 107),Z4091,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u91 Z1354 91),Z2063,Z3199⟩,⟨⟨(R u7 Z703 7),(R (R Z4155 u115 115) u124 124),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1512,Z2362,Z3602⟩,⟨Z896,Z1698,Z2583,(R Z3930 u53 53)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3958,Z35,Z35⟩,(R Z976 u148 148),Z1743,Z2656⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4031 u127 127),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1155 71),(R u70 Z1947 70),(R Z2830 u53 53)⟩,⟨⟨Z575,Z4111,Z575,Z575⟩,(R u91 Z1403 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3315 u124 124) u127 127)⟩,⟨Z752,Z1544,Z2390,Z3745⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3977 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1005,Z1799,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z431,Z4049,Z431,Z431⟩,Z1198,(R u71 Z1999 71),Z2890⟩,⟨⟨Z625,(R (R Z4127 u53 53) u107 107),Z625,Z625⟩,Z1468,(R (R Z2325 u105 105) u125 125),Z3378⟩,⟨(R u1 Z795 1),(R (R Z1609 u64 64) u160 160),Z2444,Z3897⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3995 u107 107),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1069 6),Z1849,Z2770⟩,⟨⟨Z468,Z4079,Z468,Z468⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),Z2034,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u70 Z670 70),Z4143,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1494,Z2345,Z3469⟩,⟨Z872,Z1637,Z2485,Z3917⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4011,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1105,(R Z1901 u69 69),Z2792⟩,⟨⟨Z538,Z4095,Z538,Z538⟩,(R u123 (R u91 Z1366 91) 123),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z717 71),(R (R Z4159 u53 53) u124 124),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1517,Z2367,Z3611⟩,⟨Z902,Z1707,(R (R Z2591 u113 113) u122 122),(R Z3934 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3940,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z926 91),Z1721,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R u71 Z308 71),Z4016,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1127 7),(R u6 Z1921 6),Z2802⟩,⟨⟨Z554,Z4100,Z554,Z554⟩,Z1386,Z2161,(R u61 Z3226 61)⟩,⟨⟨(R u71 Z727 71),(R Z4164 u127 127),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1523,Z2374,Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3965,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z984,Z1749,Z2662⟩,⟨⟨Z368,Z4037,Z368,Z368⟩,Z1170,Z1958,(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z592,Z4116,Z592,Z592⟩,Z1412,(R (R Z2270 u107 107) u124 124),Z3321⟩,⟨Z771,Z1562,Z2399,Z3810⟩⟩,⟨⟨⟨Z164,Z3982,Z164,Z164⟩,Z1037,(R (R Z1825 u44 44) u164 164),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z442,Z4054,Z442,Z442⟩,Z1210,Z2005,Z2899⟩,⟨⟨Z633,Z4132,Z633,Z633⟩,(R (R Z1480 u89 89) u125 125),Z2330,Z3386⟩,⟨(R (R Z840 u89 89) u113 113),Z1617,Z2464,Z3904⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4000,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1077 6),Z1879,Z2780⟩,⟨⟨Z481,(R Z4084 u115 115),Z481,Z481⟩,Z1312,Z2048,(R u61 (R Z3129 u53 53) 61)⟩,⟨⟨(R u70 Z679 70),(R Z4148 u53 53),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1502,Z2354,Z3500⟩,⟨Z880,(R (R (R Z1661 u41 41) u49 49) u161 161),(R (R (R Z2562 u49 49) u58 58) u178 178),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,Z1727,Z2649⟩,⟨⟨(R u71 Z312 71),(R Z4022 u107 107),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1142 71),(R Z1926 u166 166),Z2811⟩,⟨⟨Z564,Z4104,Z564,Z564⟩,Z1390,(R (R Z2167 u105 105) u122 122),Z3304⟩,⟨Z735,Z1531,Z2383,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3969 u53 53),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z995,Z1760,Z2667⟩,⟨⟨(R u65 Z399 65),Z4041,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1181,(R u7 Z1976 7),Z2863⟩,⟨⟨Z610,(R Z4120 u124 124),Z610,Z610⟩,(R Z1427 u124 124),Z2276,Z3352⟩,⟨Z778,(R u91 Z1571 91),Z2410,Z3823⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3988,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1045,Z1837,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z451,(R Z4058 u53 53),Z451,Z451⟩,Z1215,Z2017,Z2906⟩,⟨⟨(R u6 Z650 6),Z4136,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1484,Z2334,Z3413⟩,⟨Z852,Z1626,Z2470,Z3908⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4004 u115 115),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),Z1884,Z2784⟩,⟨⟨(R u91 Z503 91),Z4088,(R u91 Z503 91),(R u91 Z503 91)⟩,(R (R Z1319 u89 89) u122 122),Z2059,(R u61 Z3168 61)⟩,⟨⟨(R u7 Z694 7),(R Z4152 u127 127),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1509,Z2359,Z3545⟩,⟨Z889,(R (R Z1687 u105 105) u113 113),(R (R Z2567 u58 58) u178 178),(R Z3927 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,Z963,Z1736,Z2653⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4028,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1150 71),(R u70 Z1941 70),Z2815⟩,⟨⟨Z569,(R Z4108 u53 53),Z569,Z569⟩,Z1394,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R (R Z3311 u124 124) u127 127)⟩,⟨Z746,Z1537,Z2387,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3974 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1002,Z1773,Z2692⟩,⟨⟨Z424,(R Z4045 u124 124),Z424,Z424⟩,Z1191,(R u71 Z1993 71),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z618,(R Z4124 u107 107),Z618,Z618⟩,Z1456,Z2311,Z3373⟩,⟨Z787,Z1589,Z2435,Z3866⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3992,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1054 u69 69),Z1846,Z2766⟩,⟨⟨Z460,(R Z4062 u127 127),Z460,Z460⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z2025,Z2910⟩,⟨⟨(R u70 Z664 70),Z4140,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,Z2341,Z3425⟩,⟨Z860,Z1634,Z2482,Z3914⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4008,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1100 70),Z1892,Z2788⟩,⟨⟨Z527,(R Z4092 u107 107),Z527,Z527⟩,(R u123 (R u91 Z1355 91) 123),Z2117,Z3200⟩,⟨⟨(R u7 Z704 7),(R Z4156 u115 115),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1513,Z2363,Z3603⟩,⟨Z897,Z1701,Z2586,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3959 u107 107),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z977 u148 148),Z1744,Z2658⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4032,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1156 71),(R u70 Z1949 70),(R Z2832 u53 53)⟩,⟨⟨Z577,(R Z4112 u127 127),Z577,Z577⟩,(R u91 Z1404 91),Z2260,Z3317⟩,⟨Z755,(R Z1555 u27 27),Z2392,Z3746⟩⟩,⟨⟨⟨Z141,(R Z3978 u127 127),Z141,Z141⟩,(R (R Z1028 u5 5) u53 53),Z1812,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z433,Z4050,Z433,Z433⟩,Z1200,(R u71 Z2000 71),Z2891⟩,⟨⟨(R Z627 u69 69),(R Z4128 u107 107),(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1476 u89 89) u125 125),(R Z2326 u125 125),Z3380⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),(R (R Z1610 u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3900⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3996 u107 107),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1071 6),Z1850,Z2771⟩,⟨⟨Z469,(R Z4080 u107 107),Z469,Z469⟩,(R (R Z1295 u58 58) u154 154),Z2038,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u70 Z673 70),(R Z4144 u124 124),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1496,Z2348,Z3470⟩,⟨Z873,Z1638,Z2486,Z3918⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4012,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1110,Z1905,Z2793⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R Z4096 u115 115),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u123 (R u91 Z1367 91) 123),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z720 71),(R Z4160 u53 53),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1518,Z2368,Z3613⟩,⟨Z905,Z1710,(R (R Z2592 u113 113) u122 122),Z3935⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
