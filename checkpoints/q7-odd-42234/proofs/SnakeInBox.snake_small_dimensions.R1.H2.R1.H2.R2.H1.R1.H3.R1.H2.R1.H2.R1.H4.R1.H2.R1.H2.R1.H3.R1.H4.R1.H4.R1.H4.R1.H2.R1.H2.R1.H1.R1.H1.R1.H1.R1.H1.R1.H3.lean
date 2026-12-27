import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2437587 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 59930565189709) (lf 286739) (lf 286739)) (node (lf 819750800968704162) (lf 3211615) (lf 819750800968704162) (lf 819750800968704162)) (lf 106115557138605) (lf 6107586627)) (node (node (lf 117108525670547) (lf 140203773485263) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315267629) (lf 109963377180726) (lf 7315267629) (lf 7315267629)) (lf 106115557171377) (lf 53332555817045)) (node (node (lf 837756402579759250) (lf 141304224653533) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3959857203) (lf 128657491050586) (lf 3959857203) (lf 3959857203)) (lf 127007486189767) (lf 436900847076180000)) (node (node (lf 123708011454621) (lf 3227925) (lf 123708011454621) (lf 123708011454621)) (lf 101717107974313) (lf 6241755205) (lf 1071984270166769830))) (node (node (node (lf 13423149193) (lf 132507057873069) (lf 13423149193) (lf 13423149193)) (node (lf 101716168335525) (lf 3219847) (lf 101716168335525) (lf 101716168335525)) (lf 35738356211743) (lf 14564368581)) (node (node (lf 100615985504407) (lf 508967238012370992) (lf 100615985504407) (lf 100615985504407)) (node (lf 1433647) (lf 123157785346106) (lf 1433647) (lf 1433647)) (lf 4765294659) (lf 105180088500219139439820828)) (node (node (lf 14832345243) (lf 140754603065566) (lf 14832345243) (lf 14832345243)) (node (lf 33538661720085) (lf 131956831289446) (lf 33538661720085) (lf 33538661720085)) (lf 114912455614661) (lf 141302345441441)) (node (node (lf 11208532131) (lf 3227941) (lf 11208532131) (lf 11208532131)) (lf 34638710399019) (lf 5436465223) (lf 62129454227497))) (node (node (node (lf 13825851550) (lf 1957999) (lf 13825851550) (lf 13825851550)) (node (lf 8560118009301034123428) (lf 139648178307096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405471) (lf 6510288921)) (node (node (lf 101715094462613) (lf 141303419347121) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226795) (lf 138551351017536) (lf 12819226795) (lf 12819226795)) (lf 55530505150531) (lf 9298167940976811344076)) (node (node (lf 4228112407) (lf 1157564759124345024) (lf 4228112407) (lf 4228112407)) (lf 279253966913847318) (lf 8560262142083443769540) (lf 1876069)) (node (node (lf 125905424130211) (lf 3178809) (lf 125905424130211) (lf 125905424130211)) (lf 104466222637210) (lf 14966972615) (lf 132506789388457))) (node (node (node (lf 1220629) (lf 69826438291503) (lf 1220629) (lf 1220629)) (node (lf 129205167038635) (lf 100067638165556) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588483047582) (lf 52232909905947)) (node (node (lf 7969822190145161560200) (lf 2072789) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11216124835161333661736) (lf 126458065109076) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 125908377247941) (lf 140202833862863)) (node (node (lf 53328528793625) (lf 3293449) (lf 53328528793625) (lf 53328528793625)) (lf 35737953558553) (lf 129206375243971) (lf 15906676933)) (node (node (lf 56628003266595) (lf 3211591) (lf 56628003266595) (lf 56628003266595)) (lf 68723839311925) (lf 132505178595533) (lf 486447590205374506)))) (node (node (node (node (lf 1335443) (lf 68727060930661) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652258) (lf 3342697) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 139101174472861) (lf 51132995625029)) (node (node (lf 117110136316053) (lf 9372026984762366017742) (lf 117110136316053) (lf 117110136316053)) (node (lf 3984766962290204688420) (lf 123157516910646) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 141300197728433) (lf 51133398294605)) (node (node (lf 1946378261) (lf 16980353213) (lf 1946378261) (lf 1946378261)) (node (lf 3691405347) (lf 125359358771296) (lf 3691405347) (lf 3691405347)) (lf 126457663258823) (lf 123710025212113)) (node (node (lf 1008911880453079196) (lf 3227927) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 101717107875993) (lf 13758980293) (lf 62129454243941))) (node (node (node (lf 147339658756124) (lf 139104127639757) (lf 147339658756124) (lf 147339658756124)) (node (lf 97318121824393) (lf 102264782405656) (lf 97318121824393) (lf 97318121824393)) (lf 34638576148527) (lf 14832803989)) (node (node (lf 100066162573463) (lf 132507192107217) (lf 100066162573463) (lf 100066162573463)) (node (lf 7449485359) (lf 131953878499386) (lf 7449485359) (lf 7449485359)) (lf 5033746499) (lf 123709890977997)) (node (node (lf 12684861589) (lf 140203706269886) (lf 12684861589) (lf 12684861589)) (node (lf 270245118056103956) (lf 138554169589866) (lf 270245118056103956) (lf 270245118056103956)) (lf 119311039013063) (lf 9445746397716005126304)) (node (node (lf 1351717) (lf 3309863) (lf 1351717) (lf 1351717)) (lf 34638576115755) (lf 6375989323) (lf 7584161865))) (node (node (node (lf 3422724115) (lf 62129856929839) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034107016) (lf 105564391079976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200686117047) (lf 119311307448473)) (node (node (lf 119307817394327) (lf 132506789224625) (lf 119307817394327) (lf 119307817394327)) (node (lf 16040583343) (lf 119860189937736) (lf 16040583343) (lf 16040583343)) (lf 55531042054213) (lf 1826911)) (node (node (lf 10805829783) (lf 3162371) (lf 10805829783) (lf 10805829783)) (lf 105015642742935) (lf 8560262142083443769480) (lf 59930430971973)) (node (node (lf 125906229469349) (lf 3195197) (lf 125906229469349) (lf 125906229469349)) (lf 1548349) (lf 1712209) (lf 1080992019110461608))) (node (node (node (lf 46732801122323) (lf 132507192090855) (lf 46732801122323) (lf 46732801122323)) (node (lf 129205167022243) (lf 116560312827956) (lf 129205167022243) (lf 129205167022243)) (lf 35738221944865) (lf 414381199000682522)) (node (node (lf 50031738707987) (lf 1745077) (lf 50031738707987) (lf 50031738707987)) (node (lf 106114751783081) (lf 139652204838996) (lf 106114751783081) (lf 106114751783081)) (lf 1026937276964839618) (lf 1144037465621479630)) (node (node (lf 53330676293661) (lf 3244301) (lf 53330676293661) (lf 53330676293661)) (lf 35737953542185) (lf 129207314800843) (lf 61029808136231)) (node (node (lf 10847144907794660253730) (lf 3195211) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 68723570810909) (lf 123709085556937) (lf 130307900137643)))) (node (node (node (node (lf 1122313) (lf 68727060930605) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 3309933) (lf 57727649128487) (lf 57727649128487)) (lf 9298010295745849426076) (lf 51132995510293)) (node (node (lf 1237015) (lf 9372026984762097385646) (lf 1237015) (lf 1237015)) (node (lf 15906218155) (lf 131953610063926) (lf 15906218155) (lf 15906218155)) (lf 141300197630113) (lf 68725718605853)) (node (node (lf 4093911069) (lf 8523726942) (lf 4093911069) (lf 4093911069)) (node (lf 92484965266054652776169490) (lf 138553498501216) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 40136939708425) (lf 141302345490641)) (node (node (lf 2617548835) (lf 3244315) (lf 2617548835) (lf 2617548835)) (lf 106115288604825) (lf 14832771277) (lf 7584161895))) (node (node (node (lf 13691617436) (lf 132507057823917) (lf 13691617436) (lf 13691617436)) (node (lf 97318121808009) (lf 1245208) (lf 97318121808009) (lf 97318121808009)) (lf 69823216705567) (lf 53332287332425)) (node (node (lf 18143619751945) (lf 132507192074417) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228243495) (lf 116561118134336) (lf 4228243495) (lf 4228243495)) (lf 13356277955) (lf 139103053766869)) (node (node (lf 1302559) (lf 141304358904033) (lf 1302559) (lf 1302559)) (node (lf 12148056213) (lf 139654889193596) (lf 12148056213) (lf 12148056213)) (lf 119310502125705) (lf 7181475939)) (node (node (lf 29140078370853) (lf 3260715) (lf 29140078370853) (lf 29140078370853)) (lf 279256166205571098) (lf 7449862223) (lf 108807456308923179341512744))) (node (node (node (lf 5570224147) (lf 69826572574799) (lf 5570224147) (lf 5570224147)) (node (lf 58827831861283) (lf 119858042454056) (lf 58827831861283) (lf 58827831861283)) (lf 105015911309471) (lf 119311240331416)) (node (node (lf 119307817394325) (lf 9445818464107209818288) (lf 119307817394325) (lf 119307817394325)) (node (lf 62126769446959) (lf 128656283091016) (lf 62126769446959) (lf 62126769446959)) (lf 112713432342723) (lf 69825498701903)) (node (node (lf 12819095707) (lf 3227907) (lf 12819095707) (lf 12819095707)) (lf 855785096552431766) (lf 58829979639883) (lf 468429893160960036)) (node (node (lf 1026919682631049378) (lf 3277119) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 68723839311931) (lf 53331750395977) (lf 1925227))) (node (node (node (lf 46732801187861) (lf 140203907735783) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944578930204834) (lf 125356405981236) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 292766964886405152) (lf 121510733373595)) (node (node (lf 120407194837147) (lf 8389492828) (lf 120407194837147) (lf 120407194837147)) (node (lf 132503030833321) (lf 1884262) (lf 132503030833321) (lf 132503030833321)) (lf 56630151028807) (lf 1144036915530023070)) (node (node (lf 10625756967207516225564) (lf 3162383) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 3825639465) (lf 1053962173398221003) (lf 495453140528185382)) (node (node (lf 127004935774371) (lf 3178833) (lf 127004935774371) (lf 127004935774371)) (lf 106115557187757) (lf 1008921229322191048) (lf 1071986469458493610)))) (node (node (node (node (lf 145140367032329) (lf 110016824881924623630434348) (lf 145140367032329) (lf 145140367032329)) (node (lf 3837174991453258285064) (lf 3309935) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738356244527) (lf 414377900465750036)) (node (node (lf 1252017190694215698) (lf 62129856946225) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12684992677) (lf 109963645616186) (lf 12684992677) (lf 12684992677)) (lf 9445602264933595480224) (lf 68725987057741)) (node (node (lf 6241624093) (lf 141304358887647) (lf 6241624093) (lf 6241624093)) (node (lf 33538661834773) (lf 131956697071716) (lf 33538661834773) (lf 33538661834773)) (lf 3837319128084159971396) (lf 123709890961569)) (node (node (lf 2886000675) (lf 3277089) (lf 2886000675) (lf 2886000675)) (lf 864792845495894168) (lf 15906611405) (lf 7047274537))) (node (node (node (lf 148439304618014) (lf 9298240007368016167084) (lf 148439304618014) (lf 148439304618014)) (node (lf 101716705222793) (lf 126454038577176) (lf 101716705222793) (lf 101716705222793)) (lf 96114251527134608856825886) (lf 48933972287513)) (node (node (lf 3246879176145877778440) (lf 141303419347177) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (lf 1613893) (lf 123709890928845)) (node (node (lf 6375612447) (lf 141304224686273) (lf 6375612447) (lf 6375612447)) (lf 34638307581975) (lf 128107668906181) (lf 6913024067)) (node (node (lf 10773132750418941878306) (lf 3244337) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 105016045559963) (lf 16040730831) (lf 132506789404873))) (node (node (node (lf 10134659219) (lf 61030076833839) (lf 10134659219) (lf 10134659219)) (node (lf 102816082665643) (lf 128654135607336) (lf 102816082665643) (lf 102816082665643)) (lf 140200551833775) (lf 52233044189259)) (node (node (lf 7969714099905612644488) (lf 811059) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 62126769446953) (lf 1736788) (lf 62126769446953) (lf 62126769446953)) (lf 125908377182403) (lf 12913153249393756454942)) (node (node (lf 14966841503) (lf 3350935) (lf 14966841503) (lf 14966841503)) (lf 31339772813353) (lf 113813212455107) (lf 130307766132933)) (node (node (lf 56627600613411) (lf 3195205) (lf 56627600613411) (lf 56627600613411)) (lf 68723570860077) (lf 12396644407632502292552) (lf 61030076801067))) (node (node (node (lf 86321931657363) (lf 140203907735727) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009387) (lf 138550545711156) (lf 4094009387) (lf 4094009387)) (lf 141300197744825) (lf 999920078253801626)) (node (node (lf 102815008776339) (lf 68726725247036) (lf 102815008776339) (lf 102815008776339)) (node (lf 1080961229026328744) (lf 2080894) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1468229558850879559) (lf 53332690018385)) (node (node (lf 123705863954585) (lf 3293455) (lf 123705863954585) (lf 123705863954585)) (lf 4362543129) (lf 7315497035) (lf 128108608413863)) (node (node (lf 100617059360931) (lf 3195229) (lf 100617059360931) (lf 100617059360931)) (lf 103916399665309) (lf 1080987069898653896) (lf 62129722712165))))) (node (node (node (node (node (lf 548883) (lf 59930565189677) (lf 548883) (lf 548883)) (node (lf 1035923583082487970) (lf 3277151) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 106115557138589) (lf 6107586579)) (node (node (lf 117110136283283) (lf 140203773485231) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094009381) (lf 116560447045686) (lf 4094009381) (lf 4094009381)) (lf 106115557171361) (lf 53332555817037)) (node (node (lf 981871590655615122) (lf 141304224522429) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3557187619) (lf 131956025983066) (lf 3557187619) (lf 3557187619)) (lf 127007486173379) (lf 436900847076114464)) (node (node (lf 123708011454617) (lf 3277077) (lf 123708011454617) (lf 123708011454617)) (lf 101717107974297) (lf 7315497029) (lf 127558852591782))) (node (node (node (lf 368669) (lf 139104127639781) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 92369177608216) (lf 92919941079177) (lf 92919941079177)) (lf 69823350956087) (lf 14564368533)) (node (node (lf 100615985488019) (lf 508966138500743216) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288719403) (lf 125356808634426) (lf 3288719403) (lf 3288719403)) (lf 5033730115) (lf 105181121531399715726917660)) (node (node (lf 10805813397) (lf 140754603065534) (lf 10805813397) (lf 10805813397)) (node (lf 270246767524986916) (lf 138553901154406) (lf 270246767524986916) (lf 270246767524986916)) (lf 119310502125765) (lf 9445746397716005191888)) (node (node (lf 11476967587) (lf 3309861) (lf 11476967587) (lf 11476967587)) (lf 34638710399003) (lf 6376005711) (lf 7047258185))) (node (node (node (lf 1204243) (lf 62129856929895) (lf 1204243) (lf 1204243)) (node (lf 8560081976655523119240) (lf 98967321215016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117051) (lf 5973286937)) (node (node (lf 119307280507029) (lf 132507057660081) (lf 119307280507029) (lf 119307280507029)) (node (lf 16040452267) (lf 139650862661696) (lf 16040452267) (lf 16040452267)) (lf 55531042021443) (lf 9298167940976811344028)) (node (node (lf 6375596055) (lf 1157564759124213952) (lf 6375596055) (lf 6375596055)) (lf 279253416822489110) (lf 7969930299079227113608) (lf 59930162520133)) (node (node (lf 125905692565667) (lf 3211577) (lf 125905692565667) (lf 125905692565667)) (lf 855787295844155546) (lf 16040714439) (lf 128108474212521))) (node (node (node (lf 29138736029715) (lf 110620845065368920025317422) (lf 29138736029715) (lf 29138736029715)) (node (lf 102816082649251) (lf 102266661453876) (lf 102816082649251) (lf 102816082649251)) (lf 9371806279240076607646) (lf 423388948615282762)) (node (node (lf 1269787) (lf 2072757) (lf 1269787) (lf 1269787)) (node (lf 97318524526761) (lf 128657088397396) (lf 97318524526761) (lf 97318524526761)) (lf 954875284611965122) (lf 140202833862815)) (node (node (lf 53330676293663) (lf 3326217) (lf 53330676293663) (lf 53330676293663)) (lf 4362543159) (lf 129207314784459) (lf 1062977070777794724)) (node (node (lf 56628540137507) (lf 3227975) (lf 56628540137507) (lf 56628540137507)) (lf 68723839311917) (lf 123709085573321) (lf 495454789460115498)))) (node (node (node (node (lf 1597587) (lf 62129722662989) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 3178861) (lf 1384489) (lf 1384489)) (lf 7084401006900703232156) (lf 51132995624981)) (node (node (lf 810733705035423890) (lf 9372026984762366017710) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11879686315) (lf 125356540198966) (lf 11879686315) (lf 11879686315)) (lf 141300197728417) (lf 68725718605909)) (node (node (lf 4093878299) (lf 1153060608667254972) (lf 4093878299) (lf 4093878299)) (node (lf 3691405331) (lf 126458870415456) (lf 3691405331) (lf 3691405331)) (lf 126457663250626) (lf 141302345490653)) (node (node (lf 1008911880453079192) (lf 3277079) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115288703145) (lf 14832738507) (lf 7047274597))) (node (node (node (lf 1417373) (lf 139104127639725) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 105563317338136) (lf 128104984289447) (lf 128104984289447)) (lf 34638576148511) (lf 14295802005)) (node (node (lf 100066162565266) (lf 132507192107185) (lf 100066162565266) (lf 100066162565266)) (node (lf 3154468903) (lf 138550948364346) (lf 3154468903) (lf 3154468903)) (lf 5570617411) (lf 139103322218715)) (node (node (lf 14832345237) (lf 141304359002353) (lf 14832345237) (lf 14832345237)) (node (lf 270246767524872212) (lf 139653681234026) (lf 270246767524872212) (lf 270246767524872212)) (lf 128107132035271) (lf 9445746397715736690848)) (node (node (lf 29139809902627) (lf 3162411) (lf 29139809902627) (lf 29139809902627)) (lf 2287666513556575436826) (lf 7449731147) (lf 7584161833))) (node (node (node (lf 5570207763) (lf 69826572574823) (lf 5570207763) (lf 5570207763)) (node (lf 1400875) (lf 109962437656616) (lf 1400875) (lf 1400875)) (lf 140200686117039) (lf 123709622395033)) (node (node (lf 101715094462601) (lf 9445818464107210014928) (lf 101715094462601) (lf 101715094462601)) (node (lf 8781505959783715651750) (lf 123158724870216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 55531042086981) (lf 53332690034767)) (node (node (lf 12819112095) (lf 3187075) (lf 12819112095) (lf 12819112095)) (lf 104465954168998) (lf 8560262142083443753096) (lf 59930162274341)) (node (node (lf 810742502202319010) (lf 3277117) (lf 810742502202319010) (lf 810742502202319010)) (lf 35738222026805) (lf 53331750412361) (lf 1049465172316979368))) (node (node (node (lf 29139004497941) (lf 140203907735787) (lf 29139004497941) (lf 29139004497941)) (node (lf 837765199746654370) (lf 1474612) (lf 837765199746654370) (lf 837765199746654370)) (lf 292768064666533936) (lf 423388398255423514)) (node (node (lf 10404224882845128286226) (lf 138553767657652) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132503030849705) (lf 1785946) (lf 132503030849705) (lf 132503030849705)) (lf 1026937276964864197) (lf 1008928926708908190)) (node (node (lf 53330676293657) (lf 3260685) (lf 53330676293657) (lf 53330676293657)) (lf 35737953542169) (lf 129207314768067) (lf 495453140528414790)) (node (node (lf 10847144912193109418018) (lf 3244363) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 95507501207548606221221916) (lf 132505178579145) (lf 131407411765419)))) (node (node (node (node (lf 40134926082057) (lf 68726792429645) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061861) (lf 3342701) (lf 31339370061861) (lf 31339370061861)) (lf 9298023808193998979228) (lf 414379549934633028)) (node (node (lf 17044108140563) (lf 9372022478413690945710) (lf 17044108140563) (lf 17044108140563)) (node (lf 11879686309) (lf 138550679928886) (lf 11879686309) (lf 11879686309)) (lf 7121298999747529801888) (lf 53332555767885)) (node (node (lf 6241394717) (lf 8523726910) (lf 6241394717) (lf 6241394717)) (node (lf 1482805) (lf 139653010145376) (lf 1482805) (lf 1482805)) (lf 44535120453641) (lf 123710025113761)) (node (node (lf 2885984291) (lf 3277083) (lf 2885984291) (lf 2885984291)) (lf 864792845495992488) (lf 15906513101) (lf 62129454243913))) (node (node (node (lf 385055) (lf 139104396091597) (lf 385055) (lf 385055)) (node (lf 128104984289445) (lf 119856968712216) (lf 128104984289445) (lf 128104984289445)) (lf 69823216672815) (lf 6510288981)) (node (node (lf 2066179465188917542920) (lf 141303419363537) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 7449468967) (lf 1572928) (lf 7449468967) (lf 7449468967)) (lf 13624713411) (lf 121510733455517)) (node (node (lf 2214846491) (lf 141304358904001) (lf 2214846491) (lf 2214846491)) (lf 846777897163456660) (lf 128106595147913) (lf 6778806339)) (node (node (lf 55528357437477) (lf 3309867) (lf 55528357437477) (lf 55528357437477)) (lf 270248416591036442) (lf 14027448523) (lf 132506789404901))) (node (node (node (lf 3422773267) (lf 69826572574767) (lf 3422773267) (lf 3422773267)) (node (lf 10994520702001000833058) (lf 123156577386536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551866551) (lf 123159866572952)) (node (node (lf 101715094446217) (lf 9445818464106941382832) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737416605737) (lf 131954818023496) (lf 35737416605737) (lf 35737416605737)) (lf 117111478853827) (lf 69825498701855)) (node (node (lf 14966579355) (lf 3260675) (lf 14966579355) (lf 14966579355)) (lf 104465886920854) (lf 58829979607107) (lf 486444291670442020)) (node (node (lf 1026919682631073957) (lf 3309887) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 33539064504365) (lf 62127843418185) (lf 61030211084331))) (node (node (node (lf 10182836931263069331474) (lf 132507192058063) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1053944579064422562) (lf 126455917625396) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691421873) (lf 122610245001371)) (node (node (lf 102814874558611) (lf 8389492796) (lf 102814874558611) (lf 102814874558611)) (node (lf 132504104607917) (lf 1917034) (lf 132504104607917) (lf 132504104607917)) (lf 56630151012419) (lf 1843297)) (node (node (lf 88521357631641) (lf 3211535) (lf 88521357631641) (lf 88521357631641)) (lf 3825639449) (lf 1679437) (lf 495452590436827174)) (node (node (lf 100617059377319) (lf 3211601) (lf 100617059377319) (lf 100617059377319)) (lf 106115557187741) (lf 1080978823360118984) (lf 129758144315562)))) (node (node (node (node (lf 110512261243017) (lf 132507057873125) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837174995301750325256) (lf 3342703) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738356244511) (lf 414379549934518292)) (node (node (lf 1252030385236402194) (lf 508967238281003088) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 15906218149) (lf 116560715481146) (lf 15906218149) (lf 15906218149)) (lf 9445602264933327044768) (lf 68725987057693)) (node (node (lf 10805813403) (lf 141304358887615) (lf 10805813403) (lf 10805813403)) (node (lf 29140480991253) (lf 138553766936676) (lf 29140480991253) (lf 29140480991253)) (lf 3837319124235667931144) (lf 141302345474257)) (node (node (lf 3422871587) (lf 3293473) (lf 3422871587) (lf 3422871587)) (lf 864792845361676440) (lf 8707854109071898132676) (lf 57731273269289))) (node (node (node (lf 1433759) (lf 8855504637150434525356) (lf 1433759) (lf 1433759)) (node (lf 128105521225897) (lf 128653061865496) (lf 128105521225897) (lf 128105521225897)) (lf 96114251527134608588390430) (lf 5973385241)) (node (node (lf 3246879176145877762056) (lf 132507057856721) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 12819243183) (lf 126456722931776) (lf 12819243183) (lf 12819243183)) (lf 46734143692867) (lf 123709890928797)) (node (node (lf 2080595991) (lf 141304224555201) (lf 2080595991) (lf 2080595991)) (lf 279253966913945638) (lf 128106595131529) (lf 6913024035)) (node (node (lf 10773348923201055662114) (lf 3309873) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 103916399583387) (lf 13893198023) (lf 132506789404841))) (node (node (node (lf 10403094675) (lf 69826438324303) (lf 10403094675) (lf 10403094675)) (node (lf 129204361732267) (lf 131952670539816) (lf 129204361732267) (lf 129204361732267)) (lf 140200551833759) (lf 52233044189211)) (node (node (lf 7969822190145161576596) (lf 679987) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11215908654132681343016) (lf 119860995244116) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 117111747322053) (lf 123710025195727)) (node (node (lf 8191210140627843104918) (lf 3178761) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 31339772813337) (lf 120410416455883) (lf 15638241477)) (node (node (lf 56628003282983) (lf 3227973) (lf 56628003282983) (lf 56628003282983)) (lf 68723570860061) (lf 12396716465226540220488) (lf 495455339820105802))) (node (node (node (lf 99516071190675) (lf 140203773485287) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234859) (lf 139650057355316) (lf 7315234859) (lf 7315234859)) (lf 106115691323553) (lf 120960977551514)) (node (node (lf 120407194820755) (lf 17249050861) (lf 120407194820755) (lf 120407194820755)) (node (lf 1080969475564880044) (lf 123159932829786) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1468229558850871362) (lf 53332689952801)) (node (node (lf 123708011454623) (lf 3326223) (lf 123708011454623) (lf 123708011454623)) (lf 3825541145) (lf 5436448837) (lf 131407143297191)) (node (node (lf 127005338427555) (lf 3277149) (lf 127005338427555) (lf 127005338427555)) (lf 139100906021045) (lf 6107603027) (lf 68727060930667))))) (node (node (node (node (node (lf 548899) (lf 68726792478797) (lf 548899) (lf 548899)) (node (lf 1035927981128999074) (lf 3318163) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 139101174472885) (lf 12470404363979179180050)) (node (node (lf 99516339658901) (lf 140203773452495) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234853) (lf 1490998) (lf 7315234853) (lf 7315234853)) (lf 141300197728441) (lf 68725987057755)) (node (node (lf 981886983952629915) (lf 16980484317) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3557187603) (lf 138553095848026) (lf 3557187603) (lf 3557187603)) (lf 113263121064130) (lf 436900846807679008)) (node (node (lf 864779649745649816) (lf 3162391) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115288719529) (lf 7315628109) (lf 130857387475110))) (node (node (node (lf 630813) (lf 130307900350669) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 98966247473176) (lf 128104447402149) (lf 128104447402149)) (lf 69823350956079) (lf 14832804037)) (node (node (lf 86871620378770) (lf 132507192107241) (lf 86871620378770) (lf 86871620378770)) (node (lf 3288719399) (lf 126456320278586) (lf 3288719399) (lf 3288719399)) (lf 5570601027) (lf 105181121531399715324264476)) (node (node (lf 12684894365) (lf 140754602934462) (lf 12684894365) (lf 12684894365)) (node (lf 270246767524986900) (lf 139653412798566) (lf 270246767524986900) (lf 270246767524986900)) (lf 128106595147973) (lf 8302034753247350751392)) (node (node (lf 11476983971) (lf 3211559) (lf 11476983971) (lf 11476983971)) (lf 33539064487979) (lf 7449747535) (lf 7047258153))) (node (node (node (lf 1543675923) (lf 69826572574827) (lf 1543675923) (lf 1543675923)) (node (lf 8560118005452542083208) (lf 100066832859176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691372719) (lf 123709622493385)) (node (node (lf 88520954929289) (lf 141303419314385) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819226791) (lf 116561655005256) (lf 12819226791) (lf 12819226791)) (lf 46734412161093) (lf 9298154428528259072156)) (node (node (lf 6375858207) (lf 1157564758318907584) (lf 6375858207) (lf 6375858207)) (lf 105015777091751) (lf 8560226109437932765320) (lf 59930162520101)) (node (node (lf 99517413531813) (lf 3309881) (lf 99517413531813) (lf 99517413531813)) (lf 103366643761306) (lf 16040845519) (lf 132506789159081))) (node (node (node (lf 46730922074131) (lf 110621361578709332567638062) (lf 46730922074131) (lf 46730922074131)) (node (lf 129204361715875) (lf 105565196386356) (lf 129204361715875) (lf 129204361715875)) (lf 1581121) (lf 423388948615282714)) (node (node (lf 50031738724379) (lf 1876181) (lf 50031738724379) (lf 50031738724379)) (node (lf 106114751783085) (lf 131955623329876) (lf 106114751783085) (lf 106114751783085)) (lf 1026932878649893058) (lf 140202699612367)) (node (node (lf 35736342732825) (lf 3178765) (lf 35736342732825) (lf 35736342732825)) (lf 3825655849) (lf 120410416439491) (lf 1892455)) (node (node (lf 56628540203047) (lf 3342663) (lf 56628540203047) (lf 56628540203047)) (lf 68723839311901) (lf 132505178595529) (lf 131407546245323)))) (node (node (node (node (lf 1597603) (lf 62129722662957) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 3195245) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808194401697964) (lf 46734814781461)) (node (node (lf 954848893111279762) (lf 8855513644349823500462) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11611234469) (lf 126456051843126) (lf 11611234469) (lf 11611234469)) (lf 141300197695665) (lf 51133398294557)) (node (node (lf 6241361947) (lf 2089087) (lf 6241361947) (lf 6241361947)) (node (lf 3959840803) (lf 128657893703776) (lf 3959840803) (lf 3959840803)) (lf 1646665) (lf 123710025212065)) (node (node (lf 1008911880453062808) (lf 3162395) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115288703129) (lf 15906480331) (lf 57731273498697))) (node (node (node (lf 1679517) (lf 139104396091621) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 109961363914776) (lf 128105521160359) (lf 128105521160359)) (lf 69823216705591) (lf 990910679573102740)) (node (node (lf 1253401) (lf 141303419363561) (lf 1253401) (lf 1253401)) (node (lf 4228243499) (lf 139650460008506) (lf 4228243499) (lf 4228243499)) (lf 6644359235) (lf 123709890977949)) (node (node (lf 14832607389) (lf 141304359002337) (lf 14832607389) (lf 14832607389)) (node (lf 12685090997) (lf 138554572243056) (lf 12685090997) (lf 12685090997)) (lf 114912455614601) (lf 9445746396616225063072)) (node (node (lf 55528088969251) (lf 3195179) (lf 55528088969251) (lf 55528088969251)) (lf 279256166205636650) (lf 6375989319) (lf 62129453998121))) (node (node (node (lf 1812127763) (lf 62129856897103) (lf 1812127763) (lf 1812127763)) (node (lf 58827831877675) (lf 116559507521576) (lf 58827831877675) (lf 58827831877675)) (lf 140200686117023) (lf 123159866671304)) (node (node (lf 119309428007063) (lf 9445818464107210014896) (lf 119309428007063) (lf 119309428007063)) (node (lf 1450033) (lf 125357748158536) (lf 1450033) (lf 1450033)) (lf 11953868503918762827842) (lf 69825498701915)) (node (node (lf 14966595743) (lf 3195139) (lf 14966595743) (lf 14966595743)) (lf 104465954168982) (lf 1663051) (lf 486445941139456068)) (node (node (lf 1026915284316102818) (lf 3309885) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738222026797) (lf 62127843434569) (lf 1080992019110232232))) (node (node (node (lf 46731190542357) (lf 132507192090831) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053937981860438178) (lf 119858847760436) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 292768064666533920) (lf 122610379350219)) (node (node (lf 10404368998033204142098) (lf 2072701) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132504104607919) (lf 1835104) (lf 132504104607919) (lf 132504104607919)) (lf 1630279) (lf 1144037465621479582)) (node (node (lf 10625612834976808796184) (lf 3293453) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 4362543157) (lf 981897982156300482) (lf 495453140528414758)) (node (node (lf 96218610196643) (lf 3293515) (lf 96218610196643) (lf 96218610196643)) (lf 95509714830349899919622172) (lf 132506252353741) (lf 130857723322570)))) (node (node (node (node (lf 145138219417609) (lf 68726792429613) (lf 145138219417609) (lf 145138219417609)) (node (lf 26940786647049) (lf 3162479) (lf 26940786647049) (lf 26940786647049)) (lf 1564735) (lf 414379549934632980)) (node (node (lf 30238247673875) (lf 1974385) (lf 30238247673875) (lf 30238247673875)) (node (lf 12685025453) (lf 139650191573046) (lf 12685025453) (lf 12685025453)) (lf 9445602264933595545776) (lf 68725987057749)) (node (node (lf 4093878293) (lf 8523595838) (lf 4093878293) (lf 4093878293)) (node (lf 31339638579221) (lf 126459138850916) (lf 31339638579221) (lf 31339638579221)) (lf 44535120437257) (lf 141302345490593)) (node (node (lf 3422855203) (lf 3178785) (lf 3422855203) (lf 3422855203)) (lf 864792845495992472) (lf 14832738501) (lf 62129454243881))) (node (node (node (lf 647199) (lf 139104396091565) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 123155503644696) (lf 128105521160357) (lf 128105521160357)) (lf 69823216672799) (lf 53332287332377)) (node (node (lf 3246879176145877778452) (lf 141303419363505) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 7449600047) (lf 119859653066816) (lf 7449600047) (lf 7449600047)) (lf 13624729795) (lf 139103053766861)) (node (node (lf 2214846487) (lf 141304358772929) (lf 2214846487) (lf 2214846487)) (lf 1499191) (lf 128107132035269) (lf 6778806307)) (node (node (lf 55528894308389) (lf 3178801) (lf 55528894308389) (lf 55528894308389)) (lf 279255615845777434) (lf 14027448519) (lf 128108608659657))) (node (node (node (lf 5570256915) (lf 69826438324327) (lf 5570256915) (lf 5570256915)) (node (lf 10994736874783114616866) (lf 125355600674856) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866543) (lf 1794139)) (node (node (lf 119307280490633) (lf 9445818463007429755056) (lf 119307280490633) (lf 119307280490633)) (node (lf 62125695672361) (lf 138551887888456) (lf 62125695672361) (lf 62125695672361)) (lf 125907571876035) (lf 69825364451407)) (node (node (lf 12819095703) (lf 3293443) (lf 12819095703) (lf 12819095703)) (lf 1515577) (lf 12175256455500821782594) (lf 486445941139210276)) (node (node (lf 1368103) (lf 3350935) (lf 1368103) (lf 1368103)) (lf 33539064504349) (lf 62128917192781) (lf 59930565173323))) (node (node (node (lf 10182981046451145187346) (lf 132507192058031) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1417261) (lf 128654940913716) (lf 1417261) (lf 1417261)) (lf 106115691421857) (lf 122060556427466)) (node (node (lf 120407060603027) (lf 8389361724) (lf 120407060603027) (lf 120407060603027)) (node (lf 132504104607913) (lf 1966192) (lf 132504104607913) (lf 132504104607913)) (lf 1468216364308684866) (lf 53332690051153)) (node (node (lf 106113677910173) (lf 3244303) (lf 106113677910173) (lf 106113677910173)) (lf 35737953443865) (lf 5167996997) (lf 131407277777095)) (node (node (lf 127005338443943) (lf 3342673) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472891) (lf 1080987069898670284) (lf 130857655943338)))) (node (node (node (node (lf 11275534473) (lf 139104396091627) (lf 11275534473) (lf 11275534473)) (node (lf 3837174995301750308872) (lf 3252619) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 69823350956091) (lf 14832836821)) (node (node (lf 87421443301523) (lf 508967238281003056) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906349229) (lf 1523770) (lf 15906349229) (lf 15906349229)) (lf 9445602263833815416992) (lf 68725718556749)) (node (node (lf 10537361557) (lf 141304358756543) (lf 10537361557) (lf 10537361557)) (node (lf 33538930286629) (lf 139653278580836) (lf 33538930286629) (lf 33538930286629)) (lf 3837319128084159971336) (lf 123709890896033)) (node (node (lf 6644129827) (lf 3178789) (lf 6644129827) (lf 6644129827)) (lf 1531963) (lf 1695823) (lf 7584161893))) (node (node (node (lf 1695903) (lf 9298226494919463764140) (lf 1695903) (lf 1695903)) (node (lf 128104984289417) (lf 131951596797976) (lf 128104984289417) (lf 128104984289417)) (lf 106115691405495) (lf 6510288969)) (node (node (lf 88520954929301) (lf 132507057856689) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040468655) (lf 128655746220096) (lf 16040468655) (lf 16040468655)) (lf 55530236715075) (lf 139103322218701)) (node (node (lf 4228112411) (lf 141303419248833) (lf 4228112411) (lf 4228112411)) (lf 279253966913945622) (lf 128107668971721) (lf 7181459523)) (node (node (lf 95119098552483) (lf 3162419) (lf 95119098552483) (lf 95119098552483)) (lf 105015911211163) (lf 14966972619) (lf 128108608430249))) (node (node (node (lf 10403111059) (lf 69826438324271) (lf 10403111059) (lf 10403111059)) (node (lf 102815948431523) (lf 138549740404776) (lf 102815948431523) (lf 102815948431523)) (lf 7084410014100092207262) (lf 51133398278219)) (node (node (lf 7969822186296669536392) (lf 6577340466) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11216124826914795126824) (lf 123159530176596) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 125907840344261) (lf 140202833862875)) (node (node (lf 1318945) (lf 3211529) (lf 1318945) (lf 1318945)) (lf 3825655861) (lf 129206509478091) (lf 15638241445)) (node (node (lf 56628540153895) (lf 3342661) (lf 56628540153895) (lf 56628540153895)) (lf 35738221977645) (lf 12396716473473078771788) (lf 495455339820105770))) (node (node (node (lf 117108257235091) (lf 131407411994831) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703013) (lf 102266795671606) (lf 3288703013) (lf 3288703013)) (lf 141300197744817) (lf 122060489179290)) (node (node (lf 120409073901723) (lf 17249050845) (lf 120409073901723) (lf 120409073901723)) (node (lf 1080969475564880040) (lf 125358956118106) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 113812943986883) (lf 53332555800657)) (node (node (lf 106113677893785) (lf 3178773) (lf 106113677893785) (lf 106113677893785)) (lf 94298575369917379513745432) (lf 6241787981) (lf 130857454854342)) (node (node (lf 127005875298467) (lf 3342685) (lf 127005875298467) (lf 127005875298467)) (lf 139100906021037) (lf 5704933443) (lf 62129722712109))))) (node (node (node (node (node (lf 141841429446674) (lf 68726792478765) (lf 141841429446674) (lf 141841429446674)) (node (lf 1035927981531660455) (lf 3342687) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 139101174472877) (lf 1744981)) (node (node (lf 117108525703317) (lf 140203773452463) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315365933) (lf 119858981978166) (lf 7315365933) (lf 7315365933)) (lf 106115557105825) (lf 53332555816989)) (node (node (lf 1286173) (lf 16980484285) (lf 1286173) (lf 1286173)) (node (lf 3959873587) (lf 139652607492186) (lf 3959873587) (lf 3959873587)) (lf 126457260597442) (lf 436899747296051232)) (node (node (lf 1008894837821505688) (lf 3211543) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115288719513) (lf 14027432139) (lf 1908841))) (node (node (node (lf 630829) (lf 130307900350637) (lf 630829) (lf 630829)) (node (lf 101716705222823) (lf 100065759117336) (lf 101716705222823) (lf 101716705222823)) (lf 69823350956063) (lf 121510330671253)) (node (node (lf 100065759912082) (lf 141303419363565) (lf 100065759912082) (lf 100065759912082)) (node (lf 4228259887) (lf 128655343566906) (lf 4228259887) (lf 4228259887)) (lf 6644342851) (lf 123709890978005)) (node (node (lf 14832378013) (lf 1153061708313116862) (lf 14832378013) (lf 14832378013)) (node (lf 252230719546621972) (lf 131957099724906) (lf 252230719546621972) (lf 252230719546621972)) (lf 110514274869385) (lf 9445746397716005191840)) (node (node (lf 93469629776035) (lf 3227943) (lf 93469629776035) (lf 93469629776035)) (lf 33539064487963) (lf 5302214727) (lf 57731139051561))) (node (node (node (lf 1812111379) (lf 62129856929871) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034123400) (lf 102265856147496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691372703) (lf 123709622493337)) (node (node (lf 101715631349911) (lf 141303419314353) (lf 101715631349911) (lf 101715631349911)) (node (lf 16040452263) (lf 1638472) (lf 16040452263) (lf 16040452263)) (lf 55530505183301) (lf 9298167940976408625308)) (node (node (lf 10805829787) (lf 1157563658807279808) (lf 10805829787) (lf 10805829787)) (lf 105015777091735) (lf 8560262138234951729288) (lf 55531981545509)) (node (node (lf 125905692598437) (lf 3178813) (lf 125905692598437) (lf 125905692598437)) (lf 104466155389082) (lf 8781650092566125297862) (lf 1080992019110461640))) (node (node (node (lf 46731190509587) (lf 110621361574202983892762670) (lf 46731190509587) (lf 46731190509587)) (node (lf 129205167055019) (lf 109963242962996) (lf 129205167055019) (lf 129205167055019)) (lf 35738356162593) (lf 423388948615217178)) (node (node (lf 50031738740763) (lf 1876149) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030849709) (lf 138552693194836) (lf 132503030849709) (lf 132503030849709)) (lf 1026937276696404162) (lf 140202699612319)) (node (node (lf 53328528777241) (lf 3195149) (lf 53328528777241) (lf 53328528777241)) (lf 3825655833) (lf 129206509461699) (lf 61029808365607)) (node (node (lf 10846928735012546469922) (lf 3162443) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 68723570810925) (lf 132506252353743) (lf 131407546245291)))) (node (node (node (node (lf 13020446866) (lf 68727060930637) (lf 13020446866) (lf 13020446866)) (node (lf 26940786663433) (lf 3244397) (lf 26940786663433) (lf 26940786663433)) (lf 9298023808194401697948) (lf 51133264076869)) (node (node (lf 954862087519248530) (lf 9372026984762365821102) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12684992683) (lf 128655075131446) (lf 12684992683) (lf 12684992683)) (lf 141300197695649) (lf 68725718605901)) (node (node (lf 2214830101) (lf 69826438225983) (lf 2214830101) (lf 2214830101)) (node (lf 3959840787) (lf 131956428636256) (lf 3959840787) (lf 3959840787)) (lf 44535120453701) (lf 141302345490649)) (node (node (lf 1335331) (lf 3195163) (lf 1335331) (lf 1335331)) (lf 101716973658265) (lf 14027432133) (lf 57731273498665))) (node (node (node (lf 1679533) (lf 132507057823949) (lf 1679533) (lf 1679533)) (node (lf 128104447402121) (lf 116558433779736) (lf 128104447402121) (lf 128104447402121)) (lf 69823216705583) (lf 1777753)) (node (node (lf 18143619768329) (lf 132507192074449) (lf 18143619768329) (lf 18143619768329)) (node (lf 7449468971) (lf 109964048269376) (lf 7449468971) (lf 7449468971)) (lf 3615931174303144902723) (lf 121510733455565)) (node (node (lf 8117414157133615939732) (lf 141304359002305) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103915996881045) (lf 139654083887216) (lf 103915996881045) (lf 103915996881045)) (lf 128107668906183) (lf 6913040483)) (node (node (lf 55528894275619) (lf 3244331) (lf 55528894275619) (lf 55528894275619)) (lf 279256166205636634) (lf 7449731143) (lf 7047028777))) (node (node (node (lf 3422740499) (lf 62129856897071) (lf 3422740499) (lf 3422740499)) (node (lf 58827831894059) (lf 1376296) (lf 58827831894059) (lf 58827831894059)) (lf 105015911309487) (lf 123159866671256)) (node (node (lf 88520954912905) (lf 8892402629997261095088) (lf 88520954912905) (lf 88520954912905)) (node (lf 62125695688745) (lf 126457259802696) (lf 62125695688745) (lf 62125695688745)) (lf 11953940561512800755778) (lf 53332690034719)) (node (node (lf 10671579287) (lf 3219847) (lf 10671579287) (lf 10671579287)) (lf 101167352037526) (lf 58829979623499) (lf 486445941139456036)) (node (node (lf 1026919682362613922) (lf 3211583) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 35738222026781) (lf 62128917192783) (lf 1080992018976014504))) (node (node (node (lf 46732801155093) (lf 132507192090799) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053944579064430763) (lf 123157382692916) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 292768064398032928) (lf 122610379350171)) (node (node (lf 102815008792731) (lf 68726792364093) (lf 102815008792731) (lf 102815008792731)) (node (lf 106114751766697) (lf 1867876) (lf 106114751766697) (lf 106114751766697)) (lf 56629748359235) (lf 1144037465621381278)) (node (node (lf 10625756950164884652056) (lf 3326221) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 31339638497305) (lf 1053955576194228418) (lf 468430992672604198)) (node (node (lf 100616656707747) (lf 3342667) (lf 100616656707747) (lf 100616656707747)) (lf 106115557187765) (lf 132506252353737) (lf 130857723322538)))) (node (node (node (node (lf 145140366901257) (lf 110016382146554406048989228) (lf 145140366901257) (lf 145140366901257)) (node (lf 3837174995301750325284) (lf 3285391) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738356244535) (lf 396363501956268052)) (node (node (lf 30238650343447) (lf 62129856946257) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906250925) (lf 105565599039546) (lf 15906250925) (lf 15906250925)) (lf 9445602264933595545760) (lf 53332555767837)) (node (node (lf 6241361941) (lf 69826371108926) (lf 6241361941) (lf 6241361941)) (node (lf 33538661834789) (lf 128658162139236) (lf 33538661834789) (lf 33538661834789)) (lf 48933166948361) (lf 123709890961617)) (node (node (lf 6644080675) (lf 3211553) (lf 6644080675) (lf 6644080675)) (lf 833265998702641304) (lf 15906480325) (lf 7047274569))) (node (node (node (lf 647215) (lf 9298240007368016167116) (lf 647215) (lf 647215)) (node (lf 128104447385737) (lf 125354526933016) (lf 128104447385737) (lf 128104447385737)) (lf 96111964126363120197550110) (lf 5973385289)) (node (node (lf 3246879172297385738248) (lf 132507191877809) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 11879702699) (lf 123158187999296) (lf 11879702699) (lf 11879702699)) (lf 111063963566275) (lf 139103053766813)) (node (node (lf 4228128799) (lf 141304224686305) (lf 4228128799) (lf 4228128799)) (lf 34638307680295) (lf 114912455598217) (lf 7181492323)) (node (node (lf 55528894341157) (lf 3211569) (lf 55528894341157) (lf 55528894341157)) (lf 105016045559979) (lf 14966989007) (lf 128108608659625))) (node (node (node (lf 3025491222364862709779) (lf 61030076833871) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 96218878664867) (lf 126455112319016) (lf 96218878664867) (lf 96218878664867)) (lf 140200551866527) (lf 52233044189267)) (node (node (lf 6789122479188201341064) (lf 811091) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62126769446957) (lf 139651399532616) (lf 62126769446957) (lf 62126769446957)) (lf 117111747289283) (lf 69825364451359)) (node (node (lf 14966579351) (lf 3326211) (lf 14966579351) (lf 14966579351)) (lf 35737953558581) (lf 12175328513094859710530) (lf 15906709733)) (node (node (lf 30239321546787) (lf 3178821) (lf 30239321546787) (lf 30239321546787)) (lf 68723570860085) (lf 62128917192777) (lf 59930565173291))) (node (node (node (lf 10182981059645553156114) (lf 140203907735759) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3020251173) (lf 131953475846196) (lf 3020251173) (lf 3020251173)) (lf 141300197744829) (lf 122060556427418)) (node (node (lf 120409073885339) (lf 68726725247036) (lf 120409073885339) (lf 120409073885339)) (node (lf 864788446912544936) (lf 2064508) (lf 864788446912544936) (lf 864788446912544936)) (lf 12027736546106405347394) (lf 53332690051105)) (node (node (lf 106113677910169) (lf 3260687) (lf 106113677910169) (lf 106113677910169)) (lf 4362543145) (lf 6241755211) (lf 131407277777063)) (node (node (lf 127005875314855) (lf 3277139) (lf 127005875314855) (lf 127005875314855)) (lf 103916399665325) (lf 1080987069898670280) (lf 1941613)))) (node (node (node (node (lf 13423018121) (lf 132507057873101) (lf 13423018121) (lf 13423018121)) (node (lf 97318121824421) (lf 3187075) (lf 97318121824421) (lf 97318121824421)) (lf 35738356211759) (lf 121510599237781)) (node (node (lf 100615582834835) (lf 508967238280806448) (lf 100615582834835) (lf 100615582834835)) (node (lf 8707709976289488486564) (lf 119859250413626) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1597507) (lf 68725718556701)) (node (node (lf 12684861595) (lf 140203773386943) (lf 12684861595) (lf 12684861595)) (node (lf 33538930286613) (lf 128658296356966) (lf 33538930286613) (lf 33538930286613)) (lf 3837319128084159954952) (lf 123709622460577)) (node (node (lf 3615787041520735256611) (lf 3195173) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 34638710399027) (lf 5436465227) (lf 62129454227529))) (node (node (node (lf 1695919) (lf 9298240007367613317292) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 138548666662936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405487) (lf 53332287234073)) (node (node (lf 84122774184073) (lf 141303419347153) (lf 84122774184073) (lf 84122774184073)) (node (lf 11745452199) (lf 131954281152576) (lf 11745452199) (lf 11745452199)) (lf 46734412128323) (lf 139103322218653)) (node (node (lf 6375596059) (lf 1157564759124345056) (lf 6375596059) (lf 6375596059)) (lf 252231819058266134) (lf 119311039013001) (lf 7181459491)) (node (node (lf 99517145063587) (lf 3195187) (lf 99517145063587) (lf 99517145063587)) (lf 104466222637226) (lf 16040714443) (lf 132506789388489))) (node (node (node (lf 84672462880915) (lf 69826438291535) (lf 84672462880915) (lf 84672462880915)) (node (lf 129204227498147) (lf 139649252048936) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588751483038) (lf 51133398278171)) (node (node (lf 7969822190145161576584) (lf 2072805) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11216124835161333678124) (lf 125358553464916) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 125908377215173) (lf 123710025195679)) (node (node (lf 35736342749209) (lf 3227913) (lf 35736342749209) (lf 35736342749209)) (lf 35737953558569) (lf 120410282221763) (lf 128108474179749)) (node (node (lf 30239724199971) (lf 3162439) (lf 30239724199971) (lf 30239724199971)) (lf 35738221977629) (lf 114912858317001) (lf 495455339819909162))) (node (node (node (lf 99516339626131) (lf 131407411994799) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094042157) (lf 105565330604086) (lf 4094042157) (lf 4094042157)) (lf 141300197744801) (lf 1810525)) (node (node (lf 120409073868947) (lf 17249050813) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691421747) (lf 126458467762266) (lf 3691421747) (lf 3691421747)) (lf 127007083520195) (lf 436900847076180048)) (node (node (lf 123705863938201) (lf 3195157) (lf 123705863938201) (lf 123705863938201)) (lf 106115288719541) (lf 7315529805) (lf 130857454854310)) (node (node (lf 127005875364007) (lf 3162463) (lf 127005875364007) (lf 127005875364007)) (lf 139100906021021) (lf 5704933395) (lf 68726792478821))))))
set_option maxRecDepth 524288 in
private def p2437587 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0417f8a7c9ab71cbc3988b1e92e3287c4b84d59896615ba6abc9291242110c4a34a15943e28526aac3010645354e16c88a29aa31e243a64d4f90f624826a6c2d908dd352e397878f1a01352639b885519ed351e17f835d06793336005805d1999351626485189a8721043f74d418992186a69fc391092534f620a89129a7710542374d39836a0c9a69bc92b10e2248269ac1f10efd34ce00982189a63175c28c4d2f8c6e184a696c6cd122134ae20e89129a530c041924d278e621d3a4bac9750071349639f88dc9a4721044684d2190aa244268fc42d122934760b587069a3724bc6294d19801603fc6664d178cfe23c268ac8090e99344e1e48d118cfe23d2687c8910fd9343640488f09a17210c39b876a9a13175c31e86fe9a0f0bfc1914ce189da3382676c64119d934161c980890731340e0da8bc29a0306d43a84cff988a234267ec7f70e9933ee425891099f301bc1934cf783ba1db267ac1b5064533ce31d8c7e99e30f2c1d74cef85fe2372676c16b0e0133ae0da832a99d313b42a14c958e623252673c2d911393396264861299c721044674ce190821daa66fc84512213376358867499b71cc43fc874e99b31e8c5e24cd782c21c124b2c0290aaa279c4b24cd583fa1e12669c6810c29334633f8614999f17ec30a4ccd8ade19f2665c8550ed530b62648c2c9993175c44d4cc78bae228a662c8550ed9330e1bf849c9983131c3a64cbf8d9219d265ec30f11b932ee3ff88f2997307743b74cb78d2e32d62fe85ff16dd32ce20b833c99631cc440084cb0e9932be39887f90f3a1d325c5c007134a2536510894c929f253c2618b8a995b05a45bfcb7f007132ae17f833c99531f8c3ee85790aa9329e3ff8b5a994b21546204ca382c610842374ca180d60c9264fc16b0e0932760ea876c99370db464cc30107960c8a64bc8a5121532563fc8c8699271ef43be4c9192ca00a2647c6c90e5132361e488f499170f5c47a4c898d2a23c2643c7a318e53216157825296eb0c144a5c94b16e9320e20a83c9093132063ff88f098ff01bc30a4c7d8fee23c263dc449093531e61f088f498ef01bc1924c758ff623c2639c4c90e9931c601c886312f2281450c49e7943e279a207c4b30b1213a2206c40f00561032610c5ed184131be1c28c6d83ee091a5eac40917a931ae43a8c6983f61dfa633c385069531962cc80310d7e20f2631c59509c531862ca84e898b7316c6308a4b0f422b32630c7ad0f3e295262fc87511a5316e62d8b1898bb0dbc00980ba98b72b4c3d38a5a98b3316456787a714ad31663c6878f14952e1e35b8b8698af16fc2d988d298ab21dc2f288d298a711244924c518722060c06f4c4f8c961caa626c5010ef92ece43a8bb298971ee43bf4c4985ea1252623c841122531164208910988707543c24c418846244a61fc423122930f601c843713a325dc50b89d0939328844e44c3b883a2452603c5a3180d30e61c58bf297b70e2c5ed49ff943e27fa61bc2e9092525ee1c582f50925256601c895912f530d61eb83ae9867175c3824c3181fe19f2617c8db0c2d30b62eb851e985703fc1e34c29905e00c2613c85f122130963688916984720cc46a4c21905e2352602c8331809307e2248bdc983b212c60dc72f0ed53066397876e982f10f41a64c1583ee1dfa609c453078130464428920981f21844894c0d858a0102605c4ed0ed530263688705180f16944884c05906a00c23b9c8550ee5300e183833a980326d44c6ca1f13192ffe364891497fb05642304bfb922a16c44894bf9807203b44b9898f9442263a5fbc3f507812fd6428891097e70bd424d4bf187f60f025f7c8770bce23425f6c79117d71cdc3b64be987a223d25f3c6c912212f96438892297c70bfc1934be188862d825efc6cd12292f761bf834c97b70bd424e4bd98ad619f25ebc6a70ced2f56203803097a7212c4894bd189aa003a5e7c68511e92f36278876a934f28744d349e3943a278a5e5c73711b92f2642a89129363264c50b89b0978f0c041eb832286b30bfc1ac8326978b13243a84bc38e5e1d3a5e0c403080200c25dfc5fb11b92ef64f38a1f13ad2eee2e18bac9773221c2e18040976f09a43fa4bb58e621fe43ee4bb390e601025d8c8690fe92ebe39887ff0fb52eb61648040975700c45d4c55b00812e9e39887e2974b163433d4ba384b20f0a5d0c877173f24ac4904b9d8ff21d325cdca3500de29ba5ccc0ff0ced2e5e22083c0972b077419d4b938b321fb25c8c91f07812e3e3738b8d8dca01025c5c94d000d2e26034861496db001c0db8b6c970f1ad40184b8587fe2d9a5c1c7ef0fea0a742c68030970306a40d34b7f92e62df60148b7b929e259a5bcc8430ed92dde4a5806916eb25240034b738ad61fca5b8c07116df001c5b6c0291292287c4b24b6b8f3a1d3a5b4c971143e27c25b3c82b105200c25b2c56916c71b9433a4b6187de0f025afc42d12252d764048b5b87c223ca5acc4c915952d5e27e8b558aca12da5a9c3bd0ced2d460f181e5169f001c01c894d144225ca5a6c97300712d2e030805e969312cc3f64b478712037a5a2c1f10f052d0e0fb8782968329cc3c88a76967f0db453f4b3d94fe0ddc5224b3b95da18f45634b39966e29fc1b68a60966f0d741b18a64966b2cd458a879116312cd63c5879d16412cce56c863315d9) (ReplayFast.packedGroup 6 0xc8a762c73111b90a260d983cd05a609341444ec381d22dba760c98112d13afe3978731154a21ec55344f7899e001c4ee44ad895a168430a861300d2143c2bd84f69d7b245457c4ebb86022372755ceab01d53ae64a889908513200c14444f7899e275c4ef894b0e7613da75bc98912e93ad60b6895713313ace18088dd064e3554399873500e201a41e9894b19223ac63498eaf8996184a756c72f11b93aae4c78b4c9d53293c1b88a6a9d4f3a9c1bb836d14853a9e524837114c93a9648a841d15653a8e751836506e22982751ca4306ba2912750c3cb18393a7e57c8aed0d9a2baa74ec25b0fe13a6e2db85c10a913a6620b8e9787a211aa74aca490f422afa749c26918513a462ea85cf16fd3a3e5538abd082e0eba746caf315ea2bc442187dc9d172a7468f8af89d133a24522837b144d3a261b3836514453a1e54787ff15153a161bd801304393a0e5898685160d3a0658e87a514bd39fe0a681869cfb0b0c16381a69cf707ec3c24e7984d237e43f74e779bf21fb273ac03f0b7a1fd450f826a9ce71ee43be4e718b8216f425b4e6f82ae02a22fbc5b70bed396e2e0850a998b1cdc6624d879b0e396a736c41d085a29fa6c3c9151a3e361a730ce611cd72cac3ff8b1c9cd3347c5488cdf151d399e5958b2f164a399642187da9cc7054c0804e619656396458e4e5f9ab639763ff874c9cb72a5c61f8a7c9cb31cc43a64e4b9c962c9c3ff8b1899732c7452f8b25152a1cbc65c4e578b8a2244376c03b0ddd1ba6376803d0dd1395645688b90fd9394e0ab80a49ca3136c2a14e4f82ae02aa726c1d7067d0d7e1af8a4506c2288a1afc37506be289a725c7fb10122c5a724c2bf008139165458e3314c129b67228aec940b281453688f099eb1abc67a4a6d91e60f5c537868514d9391e14587ee9c8b19045184e438966135c71a4e41991623c471fc80914e138f63bf87850a5e1f3a71dc02d020138d63f68a1f107d285e0d18a169c6706d45e34cf58cda1acc50f8030940b28144784c1d86020da467a4bf7882e0d7c2354a218ad612da50fc7ed05221fd250ec16b06ea11c250bc28d03952836183841706be2e52502caa10d0a2a7a4fcc1b3178527de17f8e3493db1e2460e49e9887a2fda4eac2b71c6500a64ea8028800f2754003496393aa258a01cca05007125565028954937f28144f6499b940a266a4b0ca0512c125ae50b896a92af285c4ab4953942e254a4a8ca1d12a1268650e89a0931328744c44981943a26024afca1d12bd0c465108310937b288450649ad944227e24d5ca2113d1267e51089ac930b28844cf497f944225fa4b7ca1f12dd25e650f89aa92ef287c4c2460593ee1812188c9bf062125be4de8310807325e401c496b92ee00e2014c96f005125a64b4802892af25ac014400792ae001a4aac955000d254e4a9800692a325440034e398e622efa4e8c84b13a135ae3c68d6a9ae71cbc6b947738e6e1dca6c8c7891b2138de1c38d709a071e3c6814db9851a36e26acc5891ab1252639787390e76001c0dd8949143e267271ac8d9061206e43a74e3385160bea718c16b06d611b2717c12d0d8e38b601784129c57006c06f4e29908a244a713c5690fe53896394872303061942711c5690fd938860be849c9c3f17142db88d29c3b23342dc88d49c3715a443e87ec9c33006c2a44e178ad2171a6eacdd515c9385621989129c27006c0704e0993ce15526f6c7e90cf503ce079800e92e7046c24b49679be2216c01c89731442259c7048dec9c23206c707c7ed119e38362d98e0b8b0e17c2704c807100a00a2703c259059538160a383c09c07054c1e04e018bda1ca26ffc86f1bfb21b40204dfb84c200c26fcc81f104200c26fbc261077d37d608b88f492e325c401c4df3852209b26f8c69b1bdf0fa447a4ded91e623c41f483e70d3200a26f5c2b505660cea6f4c4351bcf1b4c48a4de580d60fa41924de388662dfa6f0c2ff06ba377e1f488f51bbb045c1924ddb8082376607c83c092db00a4502896c9baf235c3a640f981f2003a6eacae31ba71fec4794dd18d0a2b6a6e7c8cd0b26234a6e6c14d0935372e3668cde9b93060424c4dc78e5e2b7a4a6c94d000d37163428c749b870b6c5bdc02916f626da6e0c029099a25a44edca1d13b536fe15382a5067536f613383be93b328844ec4dbb8ff22b8a6dcc1a303a136de00d80d69b6b16944514db3834a0efa6d8c87b12512f9e4208be69b5f078c39d876c9b5b17a439249d1909a213c01c89d108712da62ed8b69007136ae13483be9b5317140204da7859a0f2424a4da58d0a34326d1c1470236061a6d0c89d03520b3411f4d9f879223ca6cec80911e5366e34288f09b3324f42f788d298530f1c1df811f170520e64188c28906f20dc01788389b2f0b6c6cac03912e226d24efca1f13bd364e3a787550e6613326c8c72f10961db26c7c1f7069536363d08ce69b170c1c21683ae9b132d7c4898d87883a29fa6c2c1fd06a5360e016802b1075360634d88f502221c026bfc451177535f635e86bf006135ee34086cd19d935e62428477069535de016802f081535d62eb88430f261fec44d4d738f161dba6b8c44701420d326b7caa707a22af26b6c5930be135ae3978c729ad30c1c6b3c41706752b262648ac89acb21e46b1c45512453586175887911a5357e22d89249abb)) (q (ReplayFast.packedGroup 6 0x3cf41938b771921407e265880b1e414076262901b8d12184a80ccc070b5a147280bc06f1a7140560378616a02713fc0075011a0123f6c648900f8d32203c4784fdb8d363bfe1ed88f48c7f175c31f8eff1dc61c1434d8fdaa01b276c4b4500b9b023b8c648500987b2401e40888f2a00b0aa4159821aa0070a1447950018436086413e82de9fff201c4794ffd86ea05ac2374ffb8e7607643b64ff9896616242724ff793b22df40d98d929feb257c4b44ff38832106c5a74ff18dfe04e43834fef8baa160c44d4fed8bf6184a7f5c8dd0e7a25427f4c04501313f8e3978b249f8f0a9c10d4f979f8e05ba0cec19d1f2d3e364b689b307ae0c045e38f8d1fc53f9e16a881111393f96429825512da26ca7f1c3b3035609527f0c1d51b213f7e7b589e109e93f763f689010ce93e261b78ca11f113b4e1e58ed29fb705845bf4fd98b6a17d27ebc5bb0add3f2e7e586749fab260403a4fd386e2293a7e8c97904a93f3e20e8f669f9b15ac0074fcb82a619ea7e4c16d1f8f25ac4cc4f958f5e004c7ca4fc583fe1e127e1c1f906953f063be8b149f7f047402d808a9f7b239458d4ef38a3a3bcc28f4fbb81ea003a7dccaaf12722b4a7dbc1dd180537761808ddc855f0c0419283af075a01a409f82ae940725ac50186d89bbb0f546ee4fb58b0a2df27d9c1ab064d328618083d519413ec612587ee9f5f0dc479e4fad87b223cc13d83ac859f214c1674f9f886210bc5a64f95980e16bc28e4f93902a27e2768c3071da128165028a6a9f2302040974f87922a10bc21888f511e21bfc7a783d90afe2dfa759c3d11d0705ac2364a059d663e1c5028e83191528167c38eb31f220dc45024dd18d2a3742502cf871d6628147c8ca531f2a2942502cf871d663e4c5028afb07ae0c046458bf5875e196c48a4a0587ae35540d58301064a3b747918afb085e10c41ce8a05191616143488b7d12da2d344d98a110daa3e7c7c88eed17ea205a7cdc68b19153e4e7598f931f2a3e6a7c9cf951f253ea6570884b15c93e563428c8a9f0f3e5452f83711f0d04ee09d804d01d93e1e7c38f9514be3ea47594fab8e5e1e3c3a84f8d827a3e327d4c3d715d23c8c7d3c8e516393e7e023804b076623741568f969f2b3e1c32a8eb31f2a294c1b88f9e9f4b0c041eb8c8b11e6161476e8de51f471a847d0c95713f53e7e1eb8301191623cc6ee8f9d8b0a1a844fe8edd00513e567598f951f3a293a760cec100e93e7632a83711f370c041eb8c8b1be20ebc48a86990da63e327cacf95149d3b8e34c8ee29f332df47cc8b4c9f2b3acc1b88f949f331b447a78c070d323ad43824f978fae09527cac6551f27322c34c8df1085e10c418083d71aaa3b747c681ab16fa25b41d98b4d13661b4412a896712213e466aa8edd1f1f06ac5b74f8d86023b741928957008e3e2e4c980ec9f133b745be4f879d663e1c7c08b129f0f3acc7c38f8106020f5c47983ad12261fdc3e9824b10821fbc58647d98fb209527c3ceb31f0e3e045294f87885e10c432a8f8586e20c041eb8c8b11e63c446aa8f3d064a16140d580690c1632444b4895111ba26344bc873d01da3e0e12a83b29f031a546454f4f8da23d3a759ceb314d53dfe53b884b14e53df653a884514ed3dee03680ba80cf18cc4b88b4d1e263dac30a86130996130c648806712993de6264851a9eef2f544854f7593562d324a7cf7311ba1d44186894e9ee71cd4399894c9d673acc5764f7190aa2c327b7cb0f108a2c32759ceb315ed3db67898c7f1ed717f42ff894c9ed306941354eb39d663ce27b3c3cb1c613d96561841715293ace52783711d653d8e26486169d67293c7598f6191be2bba7afc0e30ced3d7626487a70c26235c5e24f5b85520acc10b44bf8c6612fa253c4a711b93d6648586771eaf0f247a94f5592e22d346488f130996186a25fc97112ea2d346488f13097e2e244a84eb38c660c040da87a51e1e3aca5c4c5ff171112fe2fe84bf0c253d4e07183ae9ea30cf46f58eb701313d3e60386fe9e9b13243aa4f4b908a2bca7a4c84b157526c607689b104a93d1e58c8845162d3d1655e8845157d3d0e3988af29e83097c3f74f3f8796058c2364f3d86020f5479dc07106493ce67968af69e6f053424c4f358026086a799c7dd0af21f8a798c99f16993cbe009851e9e5b238456c4f2b90163ca62ea889a9e4f1cc440087dc9e4b07ec0204ef9836a1cbc68188611df13c8e0da8d549e4306d43aa4bf9965a212c59142af855e2fe278fcd2715c53c7661d8ab09e3716f46ac4ec98bf6184c3328663122a244407385750b563b2278cc8690ef93c5e4228b5e9e2b2c2c4258b0e9e271a5c3498b7c9e230dc476ec3011db93c3e1938f0d91ae18343a84f0b90962d7a784c1ab036232d2783c4ed13d93c1634085fb18fd3c0e2fe85ff12953c063498ee29dff175c31f86fe98ff18d463f4efd9876299277dc60312a13be63a88b4d0b062df277bc5831deb20640148a129de7128427d4ef185be0872777c7af15993bb639e8eeb8c022372774c1db03b22d3a773c1690e013b963418ee38ba21bfa770c15d09313b7e16c846a9dbb0f4c76dc1b106453b6610e821b032207aa76bcb270bae2b4276ac42d17293b4e16c836908d53b46216833c9d9f1eac16c8cc6859f0b3c4504ecd91c22bda765c4311d9310bc5bf4ec78792) (ReplayFast.packedGroup 6 0x429630883268e8723743a18612a147059c38350a19a86244a84fc64d01b942763d281b50e9d426e3708ba0a133057423650978d92347a84acf03133a06e2849c7330e6a252a848c84b11392fde16c8bf6a11f038406e81490311423640e87ec9fb3151c7ec854aa117132c2618b6ea11316f433d508782a21172842c14d0311420e40a83e311f1349e0db8d26a103209c4128030a0ff00b4015883ca0fb03dc33d507b8962142a83cc3c7051e104a83bc3c1051e0f1a83ac1470e4941ce155819904a541c616c87ab11413fde2ec8ff713e541be19e8f85084225c2836c8f311e20f941f1857d204541ae46c8322a0d305340c2506788a60efa831c5750999418633b867d025a162c0184b6d835e2db282bc3e7209f20544794faf8e6a0c0c46e450f8e5e1e24425876b109624442d6850f12263ebc0a287890e5e20244ac89e50e9a16b425084f4a0872df47ce450f90961e2439788091136143c3a64faf856236427d2c3d706493e762d68f9b828a2d327c2c33d05620cfa79cc063060a0c92791c7c31d93006c2a34b7996562c943b0c73716f106ae0d5904d140a1d847918f390c5e1bcc7888f9d1d92413c7cd4f39873a23b4206893d085e10c479c8f851f3728c43238ad89e730f5c47987f706023c441b886f318ee3ce42f787bf119621047ce89109e4706ac1eb90651f364134502839d035623b43b0840d127a0f5c216841515163e948318f229f4b41847cdc1ab1f363e948268a05073a06ac4768761081a24f421684151f5e0084472840d150628bc1c381830936038414a812908213ebe1ce88ed1f5e10327d2c1ab07ae0c041b78c771f4940ae36a8c269f4b28141ce81ab11da1d8420686f31f4a3ce2814c643158d3ce64728f389f4b02b400e83d7209a281464588f30cfe1fdc7d247618ec206ac7cdc42f08623e167cd8f849f5f2814826893d0bde0f5c64588f30cfe1fdc3968183003a3e923b0c1ab07ae28143b08f1f209e3c8c323837120553c8e8328a369e3f239456c4edd90d21dfa3b0c1ab07ae10743b0837115623c8c728c8e515711d860d583d711da10742168415209a281449e876111d6415c37980ad06de00747288e331dba3c7c5664e51927a0f5c2f78c8b11e619fc3fb87230e5a1b240c0817b1222210446882ed05e600c472885c100811d8649e842d082a1bcc4728a831f5e40a400e87611e733c4479c4761927a17bc3df854b0ec2137446a82f300620604821872ca0af415c832c3711e4541860d5904f86de38cc577502b9e462b7a7d7d02b15051aee35d86b900613e9649e85ef0f7e152439688d51196170c0bd8f9585da010279cc36f158a3c7e3218f9d1222322c7d28f952089253e2408c20835741345028f3903562bdc1e483711e463d8238cc6d5122106ae57b89370c5e1074217842d0862105444a83010de60dc478887191f5e253c46f905700de31dc19383a10356413c33f906512161fdc40e8b1710b624442d487de8e3324dc20e841511c2237c5588adf036a1e9478f871912153c7e3fb881d1e3d1c6638c849905e635f2829c1b50f4a349a79cd04d140a3ce420e842d082a0c041ce837120a60f2463b906115262b0451f893d20c7060c1c3849b052a104409681290e5a03842f78020a0c30c041b883c918ee3c8c20e88df126e2ae451b840717aa060c6be905b8bda1cb2829c371083a10b420a830120a63c8c63b905b126e237c82bcab9151640a451b505386e2181c20e842f085a10c420a889506021bcc1ea83d3129e415c5608b1b20b624f431d806f064e06a40d5904f0cfe414c83290611222309c4209063164541967658f9f0b023dac30b50638f661df446587630bde17b425884e2a09f01bc31d8b890c2a3dac82750618d921c8c39385ef02ba317456a5053927a414c41c5057912a10b4217841d07a6253c20a893711be2ae454590570cfe1aac6be8afd05e617ec24a838719e628da82bc93712163014829c18120ad253e1b88301036a1e9419380691e1a253c46e89a5136e1cd43979052a0bf17ec332505d8c863cba82dca93158228fc49e9028a0b30bcc46850578932230c39650558306125a829c1eb20a30b7c10b504f930e265c04d817101693ef64708fbca09b196c527504b875a41260c9827704a9411e3ce8a549fcb01bc05a4f8d832e06ea5bbc29505f1196e5bb8a05208e196c8244f839012226a32dc3d706020dc464588f320120c8c8178ddd101e1fec0d5865b075a3f94489465b9bba0c041eb8c911f1a25e432d8f82a0930f5c18086f306e23c8c7888c8b11e637742c2896d1422205c7ce87d3875a1f4c4894f9d99160f5c479858506e23774218842f1d961b547c28f9c9d9310bc2188f111f5e3e143458ec8a08f2ddc57a891506e224444288edd07ae322c4798ddd101e3b2a822c68f0d223b2a821c67f191541060c18726a07f0dac63b503d81320cf281dc5250962139281cc4b50b76141281bc1b519b540d64888cdf10962c7a5bbcb77149d40ce4f885d8a0631fdc790502f885e40b64298912a05728bc814c183070e125a813c67f0fee242a80fccdf15e52dde5bb8af499971cdc6654b7795ee0dc418087ab1e5a237c57781b5203e0c9c78688dd0e661cd45bb5025880e35f202bc5fb060201a407480568433087410c82a505bd408e2ec9021805227d25bbc3011dba))) (q (q (ReplayFast.packedGroup 6 0x2f2a944c6d1184d2d162828b44a50f108c8d85285850609fc10b528383460732605cc0b0a8513ce279876aa50306a430d8061066549fe4c18074a4fb09a43f7527b83de0d2a93cc38f0c920224709527788da11c415382dca4eb21ac49992738886248a938c78b178549be32785429baf375c309526d85fe0cfa935c097017149a625a8504a48f1cd492351dba3b6219a933c7f911352e2e5c581e6a4cb11246334cdb8f3a336a625c8711895498e43089130562494a930c7f72139413e1ec904ea4bf12e43a65143814a450a92ec5850afe1c1a92dc27f05b949663699257884e245292ac1f70f9d494e397876ca4a307f40e981a69fcb05ac1bc8fe4a49f2034648524d8e5e1e3c67b524b908a3632924c94311a1491e0c8874ea48b214c4505243822611b2920c691247f1a3c5be4e4389b2390a91ec009020148ee1f292398d3e23d291bc3e311e60a0423852358d3a131430951a785a2469a919c743099d48c620a8c46a45f06941e3522d90a63852915d1bb08d9401e1f19006a4532044479827f1139489e1c28d8ea44b109460752239012481a910c19b11b9487e1e888f28b47168c2d8889aa43b15ac33a4b438f6e2d0a90dc2d908e148664228c4098ef1eac6734c2f86e631dc0378c2ea42f05843805215850211aa909c353045a0d32908c0ff0789483e40988f0a41b1a3c4784df587d237d4195520b8ffe1d3a904d0210bb5481e34588f0a40b1a5463a520381fe19ea900c2ff179547fe3458cf2a3fb0f841924fb386063eca8fdc0e101be016405551f98fee233a8fbc3711a7147d63a888d9064d47ce2a4907b0a9547c628591ef896a1fb28f6c0391352079a8f5c43d23d604745b051eb91ce00ac21e837f06660d2c1df83c1034a046c0e6821f092547a61e88a7ca3cf0bd446651e58ff21f6a8f1c63719c9450e1a7914306994786005808ca3bf09a43f951dd87ee0fe401851db92b2286a816c2a72059476647888f5101e0f6c64851d78b3204b40184efb8c023bea8eac11b0205474e18688dc9d5719ac331813d021a3aaa8e8c5ef0c8a1c8a8e7c7bb239b07d43bf51cb90263302771cee30dfe1c042e5811116fd472627f8782a38f113449251c5925e470e44391c18896248a8dfc8f5237b1bdc23651bb92262fec09c82a9169946e65608aab1ace2a4a896c637225946de2f7893d0e5946d60148a13102d46ce3a2906a988710b45af833b1082310a844d0890ced46c617f8357067546be0b486970e0146b6094808aa357210c53a51a995e23edc54e51a785ae2dfa7b6c06f02d6460c8ba80bb1eda257400c51a591ba23c46f884a50d321a546e051a38b1a15ba8d0c64901b1467e022894a9d070de4741519d823e04028cdc273053d46664048bc2a32f0a3413551958c6618528c9c35d1a0d3e6e2d18f9aa32306640f4518d87c223e25b6c4cb09862db28c3c72f2312461c8c5918ca31f17bc3dc8544a30f2f0c4fc9186a31b3ba45a6821705022df28c5c1db1eb61db28c4c1b3230f06b45b75185870a10f46c75183835e0c0c193518186023b128b2c06f22c942b643f90aca2ff21ec491517d9256248a797c0131e5e44c428d517b902a0f8c479517991521ca28bbc7bb182945963d39164a2eb0f740db832aa2e70b4c0d98216a2e30f948b7c69111e945b636b8914a20f441c101516b82f6126a8b4c26b0fdd441e1639106a2cf1a2c3095165836a34e446c8bc4a2c712f43998750a2c313b46b9515f8bce232a8aec2d11d21456e2298922a2b3109c5bf515787c238c28aac92b1249454e43687eca2a31ce48a7c73b12a1453633a914b8b8a1fb28a4c8810dca24a209cc1370272245217dc2bb05f5451e49488ad124945162298928a2870b141015141870e060c249513f829e029289ec1d506a544ee18288dca27324cc2248922a26b0ac489a5137833606441915135854a11aa899c30b0bfe2372898c5a10bb944be38385a30bb544b62648c8711ae185a895c69511e9323e0ae8c8ea253130c30951278d1623d2892c5fb0d161852891c5d711413b6e1ee8edaa24311541df511f87ba0c8c88ec27d08d5446e1e483c0a2330f7c88bc16908d944564358946a2271eec3bf511184ce0f1a887cff5002944364d081baa21716b43b551098d2a31e2883c2bf0fdd44161648460a207099c22a83c6a2031a2c63c50ff87c211aa7c7c1b11f1d3cee1ef8f3aa1fb24545fd8a02a1f725347ce4d418c72350287ccf6b169943de4228bb4a1eb08043c250f390b625c2878c5bb0f0943be48885ab0cd543b621a833d02862452875c8131e4243a62c088f0a1cf011c07550e5877e0afc13650e387ce401a870c435012e0cf286fc6cd122a199420a80e30781272e1f689571395312649c8c48a1bb1a7447850db8b56436625185549b3b0f5c6ce50d792ae272c1f550d381fa434c33e50d58dce19d2869c7eb078d02de00c80b6a1a31d3c19187f70792242a81bc7a1206d433e22190cd87ea0efa865c3ef077d432615e82f89e7f106c79f4de78862379a863c37318ed30964288c24a18b11bc088846aa18724b449050c19e2642fe0388614a17b21443688910a17706bc7b550b983ea42de17482caa16b0f5c47950b383e611141a850b1836e0f7419150af886637ac48950ad84ce1fba855c42306751d0e3a188f0a1532374853c7470c2d) (ReplayFast.packedGroup 6 0x221c020541f928e248284fc021213d334e3198cd28e43037406b811b03121c84490541d95622a6c5418ae1230a29329b8c6df26e1506e17588cea1e721748795419870e305aa0bc44d124550560fb834ea8271a2c3345411918e22e414f51bb8cee19d407b90ff8ac600c27dac3e121fe11b45ad8c79050246ec0898fb4a81f287c7b4540d87fa37daa05d40b14560d8c513540b86f20d9c53f540994760de455e50698e5a41a4391540783ee4992a02c28f04dd500e0bc845b0142056aa00c7ab11354ffe1da83b1061a0c3c1ed83d916dd4ff657a884b15e14fee3fc8af29ffb0b647fe53f995f2244c5af8415150a0d2c633837f149e4fde0d58a6aa4832bac822d02f248241149fac8510e3141162189009208a25c48ec5241a05e402448a8bfb0dae25c45a6924123b14fce43b8040a7e32bc45e58af2a7df00742a14fd1882e3f429f6c3d11ba54fae1328040a7d311d448f8728a7cf056437092c0a7cb372c57953e3a06e293a9f0c41517bd4f7e7628af2a7bb10745ef53db97be2bb29ecc41715654f5e3c2877f0f6a14129eac88712454f4e20e83aca7a307f40f787cca79f1b8c02053cd918a1c9a9e5c85515e14f261f983f100614f1e3da92aaa78b0ffc1fe8030a7871b8402053c182a601029dfca4f0f4a2bba9dec43d06954eee52793b986ee2aca9dbc91317f631c290ac28724294476141911ca76b09741df53b390de01029d8c7ed0fe60b0c6fe53afa75e29543cc8b14a75f1e2c3d28a56a75b2c6c3d28a5ca7570a1c86b53a98bfa17fc5a853a7877e0f049d2c261274703dc01853a186460c9c3a881150b0625a29cfc78b036e2f0c1438322a73b1ee4439939b8a021e029ccc87118961df42808c0ca72f1cbc3c5874ca72b1acc3578030a7270d2c0638352a4171cc49055391853207429c7c923256e0d4a9c6cb2f08462afa9c5ca8903ba2c2a7e8c3631fa14e2614e829b06654e1e34a8c80a70b105c7e8538396ce1fba8bcc8a722f14af61a78783257a1dfa9c0c12125d94dfe22a83bf058624a2701c1591c054df6357867aa6f7108c48b53798fe61fb4161826aa6ef0b0413553758d5a19da9b9c00d0ace09b29b8c56300621ab49b7c0f10ced4db601d803f0a0a4dae00580a4a6d3221c49452ed829e4bb29b3c7fb14e94d960ac9352a6c71ecc3bf4d458c6e1e8c6a249fb8e6232ec3ff8c8110ba1d3c8e581190506255c5be89fb169a1b4c36b86a0a6c31ed43bf535f882a2ffa9aec11b0e514d6e07b83c4a6b32f4c53b535790aa29d295cc7c525714d561b38a60a6a7054433b5351927a479a9a7c3d1224d4d364ce934b93be13d29a4c88500814d1e22d934588b201029a1c307177d4d060ee81e303714cfe1f182d708d523e61f2924311f14cf68368d52a677060c3954fd187a20c1c5f4921f2012300c1d783ad0b0a04343fd8c91226a06647e853398036193a99bc69517d1439e3348663027e439a99ac08100bd4cce43b8920a6631f1446a532f84960a7a996c2e711a14cae22692c0a6530bcc24e532783aa494a992c731190d4c8e48290591af94c8672c8a74a63f233446582f30bda35f47bb531d82aa017a11cc23900394c6e04e800ea63305ec020531782ae05641a6531585160bda389c713030237e4468531383e6319a029c05301d54c460f88244a61f07fc3bf530d82b21dfc3be930b8b82303285bc1a1216e074a984c299077d4c1e648897904a54c1636d8040a60721549265301922a244433182b50b5631c297fc1fb034d4bf63988e5ca5f7162c2b7519995522a8c523919915494be655181b5148d39167228a44a5ef055422e52f58cfa19d40908100a5e7150425a850aa5e300ac3634e3f9c7e29da977caa910122a8a976c05d02014bae49292bd12413ace5328a61144a298c1b084171d654ba65388c7915714b9e63c8abe9a631e7c26486311a614b9639792e49aa31cbc6a851ab94ee46ac53952e58ed61e3c3c48a5a9ba3374456e868b15f54b8e293852d0b354b862fe81af16e14b7e13183bea5bb164436352db8b66161c2fa52d9881e19f433a81210b2a1b1a96bc1f306954b561338c28a5a70984968c12908254b3e22c92c8a59b113422b8ac107962aaa965c88112414b264418922a58f0b2444652c58a16151c2a4858f09d14b0e3fb87ed1c954b062258040a57f0aec12352bd82aa2eea95dc01b04914ae600d8246a56f0b1c02052b19ba223c2621c307188512b646b84aca333202468141ab862606aa32dc20b0cb5405e1b79016a09b24348264e5f86264ac2693c7d11cbd222e3c491989113200c69346c3911200fc44546c18d8200b436141ab841606aa95ac79f199130be31d8c2e8cb7243432d52b38f3233da826c31320994ac64868a04a3cb1cc48f24edb86d23b6a780c6311e0127e63c789f89ceb171473a4e858f5e3a127c9c78f1f25473e43a91cea55f21ec3c250b3870a42ca831c4a320c5067613d819c9ed30afc7b451978346465a956c5470b6a152a955cc4d008144fe02e913ea55301f402f52a7802e0872952c6970c294a8e0d484b90ec54a8669e834aa53f10b4601529d87c2341e1ab8d06a53726f45a6529983ba46c2656c16319594a5e191832b060a01d2031c063064d49168169244a52b356433a529388a60d2a948c00901154a3e46b8614a51b002c080528b8602)) (q (ReplayFast.packedGroup 6 0x4ff4489553985920b043f7552394be29ec1b88a5f164a2e5454a4d01801a13a4207802d1a015446a7d9510aa4324f446855118ea2544458e4d019a024d7e0ac81510cf13406004952084df12e49af95231a0254e429c853509be09bc2b492518fda3dec33a426f807a00fc231845f00121e1c84481012a8600ac08d88e104de23a4535925129f6552436d9546aa9353ec00487252a8f545caa281ef070a384c052834eaa8b397c5558a471546547455352518f7a4942aa1c11d020154e63ad9538aa8328145555539807a4d7c006800909ca00b40809088a9971e1ca844d01aa464d7c01e8009082a12e43c386e516ca19d4844855b0b7e16cc071810102362384a9c853909be1c944748a6b299653ec68095291aba5334a9fce4b186a1d345514d01a9f610543c387c52a7a2c6c6808a5caa7b541c551953b860230d2a65c7870f721ef4a9d94cb1c9642d45238f21154554ee5938b19165a296c3ff8f20aa7300343ad84e4aa471d6ca9155378e4611fc392553581ba037c091808eaa672bb4a98cf8114d554be571873715c154b65968b2914ba2a4c59188432a571cdc959538ba716294aa94c449283d549e5028a9caa4b2ca46628b22a9df53bc56f5523a6be00f42078009001a13a40169521820219eaa8fc6e50cf154563649509922a545a9afc75b26bd541ea7d94cf8ea2349c53a81b514b14d7ea8388e12a2a16f48ef87870972533ca84935f2a2d5456a67950721120ee4a8480f7077a00343c386750ab615a427287b90f8a5452a8ec7ff2139545601888e1082a12e4a8b88e92a3a0bcca8a829eaa3b545c20a951b9d4e546c5948bc91645546e489950f1a4e2af47da8a74aa332f2457855179cc22cc2a8ac1a92a21544ea878912aa2353ec48987512a1f2c5c42a8b14aa13422401f800d0f0e114c5b18b650ab613943dc87c529f6081ca84550d92621c8aa84c453077a105425c88e914d6069c0d495050ea229545458ea329b1541e3ad9506a9ff53fc5785507a99e003425c878709d2103c273802f0b1e1ee43e29506aa07540c53d5501aa022cc2a83d1df29f600fc20a867b0cea0ef436486db0dca1714a8381a703522454a84550b8ea22c6aa84c7511639541ea7d841503aa081c21e924911c629aca8195052a0e331458b5507922e21546808a58aa0b295c6808b14aa07297c6808b1ca4930bdc924550194be2c74735909d14f5352e58d8b2314ba352c53c54ff998a2bcaa7ecb2f1642331459354fb9ab62c5c39b8b14a99f1d6ca675205a40a2bdaa7cd1df0d86171aa67d4cf0ad253de25c94e4a9eb29e481b8a5ca9e32c9c52d8b1920a629daa67d4f111c2533c25c91df0cea533436484150f0e245473054f18972103ca7854f3965a2ca466d8b1aa9e3477ca7254e7a99a1e1ca7354ef8d2a2c22a73d4e729d153b63a78aeea9d71cc43a854e995be2b8c6578ae4a9cf392c59994e729d21a5430988d71a2a2bbaa74cb09195e2c32a73cc89161d53965778af529c732bc57954df947632bc51b54cf801a1b94a6f94cea9c32bb456c8635146148165768ad915ea481457954df8cea156ca6254cf8eb6533aa6eca8115222a3c5468d751511536e5378a7914ee29d49028a68a9b30bfc5ca54cfa99e0ee484454cfa99e535e37294d58cea16fc49054d396b623c455894d18d2a2adaa67c6e50886114c01e800d0012251c33a855b0b66103c27290890c8a23a4315853b077a03dc39280ab0062061406e8393047608d414f54cd965a532e5948caf1635532653b94c794ea32bc53854c591c2530e3ad84e8a9830ffc01854bf8afa3e8aa5ec0f702520f12a5dc0312973158c73b54b78fde207c6fc94b5a3ba4d6aa59c155029e0f1aa58c14f00ba02aaa57c02d005e1042a56c93d267552ae3c59252885310a42158b4ca95307241c58332a94f076c42c876ca0a30764828505b927a416aa52c58f0b2a1cb2a51c8090e9d5286174949f888a126aa4ec2f50f76091aa4dc4c919624b865e28b890c364b843095499a112356433d54978bf62baaa4ac4d10a8a161c25b5493837e4c42627c5ef189d52463be87850f6e0802a47c1c50665443e0b4816b221d52364ae8014a917202490f54898f6e1dfa761c0e51d853b7e1bb8edea90f1fdc3f78e86a90b103c2a25483850e3b8aa40c09f073551fe22d86e3125151f65768ac70bae41c2a3dc153078e380c147826ca8f303f4020547790f245f2a3ac9bb24ed51ce0f98352a8e306bc4a5546f88b60102a31c38928c551b63de939aa8d71b84861546985d208faa33c7fb16b53f9631d8fe4a8cb116c0518352a73722149cd546388b651860508350a22721c4889545f8ff642d2a2ec63b0c6e28b2a2dc3e108d951661c4802101b1515e5d98784a8ab278c4b45453870a5052a28c43d0781513e0fb83850f764af4913544d8d0231faa25c2bb11a13dee2e28159175905960b28f7aa893111c2228040a88f21fc43e8040a88b234c465829705ed510e4d08968a88321c44998926a87f15ac9bc543d8702363aa1dc38128294fb69f68af4a8731fec44e543787a22aca2acc5590b8e163c25b54358806061aa19c49f0aad50c65f483af1ebf19fc7af51318a3644c428f542f87024b5aa16cdd111e934ce1bd8d32a8571dfc0ff92aaa8530a4c17c54278b6a1412a12c1ff08b20d2aa11c8852843) (ReplayFast.packedGroup 6 0x2f463ad8bd0abbf01ecaeec1a7001d576e31d8a30abb3171c020533b926a4ceaadfc3c92b7323d457b4bd197a209bcadc866d2b6205643128c61001a56faadcc26f0c4a56e2713c25f1c4e0102741ce8322af2aac5888ac114f23d9c51f4e839d062a8454b8a2922ae298a741ce832baf0f5c1e88a64abab017c00755d3910201027dbcaab15262c8c7db8a5caba32a8c5f48ab8ab9f554c47894cca8970b24a2555cd940a2a9c5518aab2a6e482aae5c7b929c9572601f8462ab831e14a7d4bd197a255de312826e9d0723d45888ac11d0628faa8ac03d02a2356433e4bd184de12e4207953f18c2002c1a28bd10cfa54540ac86c9170e5704020845f0b8a55dcae1c2f32af157060ac86ab252954560ac891d123e1b9402082bb11a253925e8c26f18c254fc680840f082a12e43c38bd12a2a5702a65c6c9082a532aae0c26f2b733184207800b2b6b0d1433e5251aaa623c25e8c00b068a19fc3c3867d02b2247448f86e5181a01043c282bb29f623445ced55311e22e721a2c12102a20402137c26f068a5704928953917a213649b295af2b8d2f461a292512a72570413795c302b256b45e895c302b20d14a9c84e32b91494692893652b82570cada95ad068a09bcadc93651ff257266d487ecab8f2e6400755c384de0d14ae08b992b8549461a2840f24a157160ac8040a6a74d4cade55c3a43a003aae0d5b504de0d149b295bd2b7f39d402055bd8cea56ee2b48040ab73134c00755b796ca0102adad539068956ce5458367146d56c616487ecab5f003cad6c0410b7a480a9abcb9926ae19d21a2c75b0689375647a86951ba93df67be8a7aab57569457c44e38b1212cc27155a995562cc452e865b14f1517e4898aad16562cbca2f8a7aab4f357453551a9950a46a452755a5953a568e8268a6a9d7b1b2475e533795d22ab456193371625568659587fb165d567ea1b83ae99e30c04678434781b20d1c0705593940a2ab2abec3012adb0f2c8635549957a2f2455d4473807e11721a2c473068a09bca4c80ff26ae19d44709365082a12e4aa4956caad3250c46887c6aa931154abe53578966003a1a2c47311c20d1294ac03f0ddd0d1623983452b264a54aa49356aa6f4be45315357a6ae568433a8d590b6654da9abc41509721e1cab484b92abe19d47fc87bd11d22812982d35714e54a569b28345260a4a54231559d86ba0c92aa2ca9506ba29ea982d5452b264d94222930508e6564caa2893d23a25672aa2c34508e6105425c956d09721e1ca8b959f29f65512ad0c5392b3955164748a6b0cea55143e28ff8ab3f1ee4acecff90ce9566e5519597ab2e298aacccaa71546565e97c94eaab2b1494ac75593a6ca0d1422f9295a52a55263649548a52b00fc94a5591879255aaac7c4b10a09563602e80a4ab1742d453a55878ffe414aabfcb291c972154591434588e652640a883450dca247c48e86dd0e42010415d88d1097223a4a64955f299a392c85a555f954e2a8c6578aa88e4314d42c785f0868b11cca4c815104de12e43c386751ab216242df84b30b6600fc2dd84e5001e09cc29c853b00ba03d401888e9124255441a2845d08fa11dc14f81a9039e1ef4a7d955f17390d160a89543089254a439281850e420d141c487850f91554646387c51266073c206829e88e711cc207957f0cea554448e86c92b0d56260e7829eab0f105475e5585a2ca28eaa81cb1d16561cc4a8155838cf6560607f800eaaa35544485557fab0255fa318c63115d95606239840f26be105425c803f08aa19ec33a83b90d925604485957b2a9d2cfe59b8b3eab0312e4ab6c6c9299511ce207935f2a7e12e4ab6957f2b02117c02086750d921714abb89392af211cc4855581881e4d7cabe557f881e4d7c20a84b90f0e55fca8a8674aaff103cabecb63008155e649c88d0aadb00ec207867b2ada19d4abc86c905760b2401f953f082a12e4aa788d12af724dc37755798076112c48e956f9216238c6bb811f251a13a2ab6c40f0cea55b4ab786c9097255de20a954eaa87016caa1556f858a0b2436e84b90f0e55bcabad4fb2ae72e74725874d15be55c66448b08aadf34043c2556d85760b24a9f84b911a21e1c20a891d2a292e7658d8b29173a2cb2ab5ce4b11e555a6aa39516aacf2b4431b8ae2aacb2aac53c8ac12ab73a8452e4e3b89ce13ac0058e3aaa7f14d42c784ea9a03149425884e684df09bc9b280412a7e556ca9c8d00aab71d7caad556395720f845384d01aa7e3404470826f1ab219d4364936500821154aa4c4150972532aa9fc26f26ca0104a9f875f181a010416081a6aa7f54e401d82c50582069c0d4800904de356497a953f082a12e43c386c92a9155860c08030aaa7392caa98b1aaabf392c3aa955d91e6552e55183d714e154fea9c826f268e0aec16082c5059200ec680800d0012105425c87871ab2526433a80e30202247401684e50a4a14d473d88d111d229aca7d81a71aba06a43a8953f1f793406137800d1a02552c3af95572ab6010407e81590cf235642b1826909c61fbc3da87bf1121556e162955984c6069aaabc4552aab115c020554b9a0209bc20a84b9081e477c33a81590082303422a954aaaa72ca43fc8b2caaa30ee433d554f922a553658e8b2b195e2cbaaa5c2630d921e1c0d381a92a93245458e94eb165534063ad8d00aa8f)))) (q (q (q (ReplayFast.packedGroup 6 0x14ec43584b91f6e1fb48a3840f0dce19cc474862b081a0e4cb1691fb025e39bca5d805f2b9958b61c9818b01ba0244ad38ea32c5a58fe5518a472a6e3eac552562d9c8a0cf420b8ab9149238cc53255cd9e82003aacbc081001d4e4e13784832a1214e429a959b16ca21ac89c914712461b9c72a87ef081e19cc474862b081a4e4ca5d956f84b601029c9c02b025e3da49c9818aaa13120c4358ff90fd939763dc917f1ff23952241ce5d04de12e43c395092a165734b1685390a6a1ee43e294fb11c213a4207802d0cf6398c97680e302a6010cb2189370e5a242cab788e30792120c1a6963f14d63a8cacb5647885a2a0aacbd5971aaa362c54581b51489590ea84962d1cba1f1425c878711c62814acb563f963a2ab45928a5f152a2ba418381dd06ca23743a885fd1972494c19d81ad129a16bc214562f82a6550ab16d5092c47238427355cd8cea238420755099cba1e1cb1795cd2c5a14d43dc84b90dbe1b6ca8b86c92a1224f467fcf9519fd5426b1195089c97392c488562d9cba58bcae6957704de12e4272802d005e58b436487872c7d58b636d8d590dbe1b24b1687cb0cf6398c020800905d607cc13882cb108258d64888af8ac5b19ec97680412c5707fc1a955cdac5e1b2472e826f09721e1cb1685350f721f14b1a962b18c213a4207867b005a00bc73192ed02a60024377803f0b8a080c924835106fe5732b16c6c909721e1c27395172c5a1eecb215635ac6a545ab22caef2c822bdab11c9112c4658cc42a8d27164558d6b1c96351229590e488950f2afe59066938af2ac7f545ca8496352c7b2aac2168a92ac6b3a1c2169634ac5f3974b1796290f8a58f449e95772c7558f6b1692d8ac7714e429a8722ac732aac5918b29152621545af5635ac6a2a8a743ce87151558de183842d1b162d7c8768fad17f60f6c6f58b7eac6b4bf45534e87951e3a1c72c562fac5e55dc33a86772c5235642c485b3081e14e43e2803d007e474439288e90236103401881010012073c1399410ab2f2a8cacb8aa6ac672a8c20e8ab8ac6303ec020562fac524b643e28e5d2c5b1e1cb15c8e92b9958a67fc84e52c4f165433a5625955610745605623954e107455e560d836a29e272ec26f1cba451ca3b8b8eaa171ac46304e5dac1a14e429a959b2a161f1429d826f1cba24cc8a38b8f10f2588617688d0ac271b9c020559b8dba24c439195778d4e318272ed5770f0e451c3738fb729f6584cb0f84b92932038caa194b111d20e4c06e959b1cb9584e25c9612ac3f19fcacc4fb7955629745498ac106ca105c7db550b84de451c37386e52a16587689c961990f20102a85c26f228e1b9c372950b2aa351dc020550b84de55dcb0687c529f612e43c396192aa22c6c52e8a79036a542aaa8c26f228e1b94373804104de55dc3c3960d0f8a586447584b90c4a526407184db10f2248c463961d001e017407a835300620afcaa8561d83f20b2c1259507154629c418095d70765586e5518ab919e229c2b0cc4b911d2318420786750dba585e57b9613ac2658566938aeeac2735bcb08cae322562c32b06c26f2aee53ec25c87871ff2139427387cb005a00bc2c7859526fa2d8c86a867501c6550c08092ed0dba0024020827110f20bac16588d1045a08bc0f9892b126623a48428d5d81ae2bdc72e8eb31aba2a74aeb960d1d1e2a3a72eceb32a762a8c72e8aa6aaef12e43c387b90f7621c47fc84e509ce00844918929005a00bc9be892b118e24c449986e7210a1b9407181010012010413882cb03fe23a41c9862123f655dcacd8b1b1652297453c960f836a53aaacdceb31aba566c5478d6f1d1d566eacd960dabae42d465d8e872c07105c55c5599aba223d46408d6eaaef455c759953b2b313ace7598a6eaa2b54544258845163d54565908855164d544636d85c6986330c4007426f8eb609ba6d4c2c105760a7a5e8c7fb157d09be5e8960304de12cc3f9953916920ef433e81591b5109be13794f6a99732bc5714b8d88aa2e32137d57704dd37f6545835d14e10d1e63c8a7084df580c2598bd104de37f45c38347228709843f943479bfa2f441378b8707fa1adc355859509d61f143dc853b0a7254fcb0184b10966003425c9515068e10fcae1804111c617140e7867d077a532a1a3c3fd2c1a1e1ca888461001a002c228818911c6023c1a3839b2285544620a82c10576544414f4dfd84de165427587b917a2580c25984b12a7e583420a84b90f0e37f496c867d0d5a03f41de83b900622dcca65951183525442a65d411053e512c45895d89bfb2f44b0184b3096254fcb0684b902b2532ca9c8dfd1691583622a845700821b9443b85c6ac174aa40074d15963a2cbc68a8b30ac131f043e284e49e972bd47a58912aa2b0564a8a56079e862bbab02cb1f14b253645475523952a29ec17f9522aa335464579560384de1894b0152e798ea4b9a70bc6e51102385ab01c26f2c031d6c63055ffaa7209843f787f30ad22242afeca6b18f22bdaafdc2c108820102afcca8f0ff62a42afbc84319cd57d66458af6abe7113402055bb824256ec33e55f186ca2e52adac00b0ad656d2af7c6ad006135d65638aed15e62bc46ba8af4abdb2a7457b95eb97d22acaaf4ca9b15d2413453455e794ee31d453a55c9807a5722af2caf72bc729ac57a8c8b18ea2a9aaf0cc8b1539) (ReplayFast.packedGroup 6 0x2acc695956112255b161eb8b5f14c145362b4914cad87096c172c2e5053d3b5618383651da95b069f581a6a29715a48a54f499e922afab5fc36d1f695af614a8410ac6b1b24b1a56bb9bba3e8ab5ccaad165e5ade5618fd115295ad6b5986df2cf619dab59c5690db619d2aeec7ef256e5772b58c41d15395abe33b867b0dca3562b56c3ad027a03b2b55c01f072a08fab54c8a10502226aaedd5db15b15a9e1d983af055a0952b52ca4f15ea486c55956a381e200c2b50ca6b07ae2a72b4fc6e704de451ab4ec04101ea395aa85caf72a16567eaeb8a6b07c22a5aa85ca8511e6542c3fd8aa7060e3a3aa85caa9060e542cacf569b90d6249ab4ccea72d1d25ce08f8972ad2f08ac2495695aa16575c6e98e8ead270b9c02056918726035ab47ca9d150a2acc20b91a8ad1b16fc0205689961a1d845855685ac9e4f067dd93c0acdb2bdcb2fca9d2cbe0f5c535565fac9223d2af5d5eb15394e165878aa1156e4e14544564995da1a5456c5609ad160102ad4c49509320e446d15577a88606e2a85cabf082e2a42a62c617022e184a83ac0411cf6003a241c4832a1641d401e8fcb1ab2158ca625075ac12120c4709074a99701640075075aa1613a4207802d005e19ecb2481009fc70c1c5424d15a9962b7a4a4ca8b151e32bc548448f8d2a2c2a241c9492aee120c36f96290cee14e429a90748907120cb0489492b5209bc3c3848f0d921b6cb3687c9008212e4b45840f11d25a1415f8fe318ce345448a965f18765a24555568b8fda0b0c3f9566dac12252424786db2b2a010443f87ef2c770afc3c2448f890658244a495a92aee09bc25c87872c5258ec33a86770a7214d44a085690ac61c9408d848f0916124401892ed00820d3412d87ef053e210443f81a92cd95a0e1ae8373144d59b668a89132c7a59b4b29caa316be2a2aad4d5770dba2d94b1486750cee14e429a85630e4a051c08d93c18082395eb39803092935824241826f09721e1cad493c112925a0cb298e57007a00ec0ab814d02a62244b46800f2d1e2bdc49f86c90fde0a3c145849900be020cb45568f807645a2b46c6c909723d043f78f6906a63f8ab45cd15122a597c61d968994c64bbc5ad4e5789065824ad493c112925a0c72b8e230ddd3f8e7f18d152d0e212c5488d1f15515a1e5528d1f15195a163f788411fc7244468acb1d1fc63452b29cc6109d2103c016802f0cf63f2c73180091cae594ab41c94909065824ad493c10f8e14d4292853b04de385c37396830c5623a402096730dce220cb2787ed0fde248c00781d10ce63da415b894700be08fc63383911cdd5a0e20787ed2d03220c020567fa72a59f633680412cef220c74e559d951656745385391ac9e003a4a4c4832c1256a49e087c704de12e43c392d909b625249c988e90cea19dc2b4967b2cee4e440185679837a069a9c8d39115ed586e8d080dd072206229c8c101001209bc241960900820b8c071893f09721e1cb3c81a9272208d424a961aacf700ec448962cacf30104171825b0fde0a7c42082c70792103447993f925dd59de071893f01e2047c07a811b2cd6010400793eb2c9e07b40d382bd03521264b0d8b2d16462cc4b1e8bd2ac3759b458e96332c35252696c8625129159d65548c8b14ed59ce441967184b61fbab37c0fb001d59b63a887550e5e59b24a4d6092b524f0424187c70a4a14d470b92d909b614ec105826f0f0e19d433b862b11d224a4492884111061fac4a38041028e053c07880fb234200c4007827505de06f414f81a7079207540f7894924a659bc591494995162c545388a3723261db41ae8f39129159be9298aa516423674539566d90122c829e0c7bd1c3659b47fc84e52c521fb49be887f278156a6b0484830f9e1f24292966d04de12e43c3966f2ce223a4ad456719c3645fc3738919255e39243f7566fac12120c3e4966d04de12e43c388e91b6256a6ad48a0525de2a8ca9b8754acdb386c63084e9081e00bc3f98fcb27d64de2b35d6670081562eac58aa6acd3554ca66874d2ab9599e0f9834b06a60e24ac65665910e07d43c25663aaa623cca6656619252588c33a565f957658cc560965d8a1e2afab2dd5d711e5596685a8a6eacaf1b24aa69643aa2a2442b11c5bf1ab1582624194f69cbb1f14b1144839cba542c24188e1081e3f2c9d855cd952e55862118a7ca2fb21ac8be4e5da726573472e8483097255847e58563081e3fe4b0485390f7259544749642acab05ec8db5561890637fcae68e5d090612e43f68563081e3fe4b04862111d214d43dc963f2ac22812b29c7f1252a09aab28c3d70765558649e91b720b25582b27d3eb0fdd57369c995ccac9b097c3f955cd89065734b0487c5005a00bc2c496290cf6398cb24c00926f1573672e84832a1214d4b268fcb081e23a431595cd108222b4b2786c90dbe5922b27d63b2a4d57367e58563007658b433b81570dbe017cae69248ac5b03c407d962cac9b37fc3f687ef0ad2158c20793eb11d218ac2068041001e0adc12d88d10062250c07a86770e2a04baa40c35306965204007564b85ce0b2ab24ca0512222ab2b21ca052c7d58b6ae68030ab3719d4b17867aaa133fe43e588690fd9397672e93938c4a318272ec48310d609bc5b295090a6a3974499892711a21b9c7ca4e5da72609bc2418e5d2a1214e429a959b0f8a)) (q (ReplayFast.packedGroup 6 0xc4094800f29ce56b2b22d6452e29560eac196458ce60f02ad7d51b0b1219ccaba951b0ce60f1cad7826102ae003c018812900bd56bea8d8673078e099cad7551b8cf60eec3f954e782ae017a9abc6e701fe440cad64e5d89ce120c13786750cee46ec2b48261077e098407e8b99053257724a4c86b1251139e4a4875b2a363974273529b95f253ec48a8aef0ea21d341428911260a0ad49ab8855157a2064213929aa6af2c2c55d836d084e25c45bf89b502d249da867c1ed0595139e9ab86c909ce433c3ad94e709721e1ca81d50329f62444b9493050ea206d4aa8ca5710aa2962a8dc4e72a031d6c25c87872c89537e47993d195de1ffc57953579292139c867848326ae1d6ca7d94e704de12e43c3962927a21f1412e83bf07fa0a641f895012a36537c0ea973aaa3753ecb9494cf2c1a1d42a82cb232a0e2c52a6fd4fb2a02546c487876d2a0a29ca4a4c4e70eb6433c241935704de12e4b2b8948a19f4d5c3ad848304de5abc07e90cf29be1f147fc8b63008221e413181ed05d60b2aa6fd0cf09065abc07e93570eb6139ca73826f0f0e1f2c29a94df0dca5544b5780f709722e3c43c8263077e0f24b10841305ce0b2c0fc8d4b2c2b5854a74562190f224ccb1054df84de5982867c4832d5e03dc07e935700121d6c27394e704de12e43e487c70a7214ec4a486e50dba010413183bf0792598c1fe90cf0062062426d808f2cd63456a5894c901b22bd468a8c2f29bd598eb5780fd12921b940208263077e0f2425c9662929312e44a493d0ae7f0bfc86355c78d9253f69e58af8a7a319d433b858927452de63c3825d2e760efc0ea93d107e2571ca7e903516f1571e59c95c72a2a244cb978beb2e6b2a3c2118abcab8f2c9453d8b2b16625cd45f5535789064d5c78d958289cf120c13784e71c3642b4ae382692e7b010407e83c6aa131ee43dd9508ab8f139c3ad8483215a571c00780ff240656b420781570c56017a3bbc6df0081139e3ad87770f72139c470875b25fb1e1c97e5559a9d639643ff960ca5fb12e497e54e9962e29d452c8a8f036a464a3bbc75b090609bc25c8777293203f407f800f29d21ef4b1481f111c25334aa7804104c656441df554f8b8217143c254e9a93203dc25c87cf09b600c44a4c25d077e0f241fe96628eef1d6c24194e704de12e43c384e909ce103c680802d005e14e429d87bd24063f2c33a808f03a61ddc0078f250d9253a436d85c51e861e1466a8db307920fd40c4839301c253244a482ff2a9e431c51d554faa9a2524aa7938d084632bc55c4f259e4a55623bbc6e5001e55643bb9074ae7709740d3573995e6337c57a5303a606544ab9bc22505955c96a7d8aef2e4a541cb06d60d14b9414e58d8a5d14f2414c5944f439e862bbab9ad735165e519c5615735908a243cb99cfb5157d4e369c68a90ae6324f4712572f9576108c546572d9ba631d43fd8119113a1f743ef827f0e7a2592b81d70315c95cae3fd8af4ae3f2accb89c42315094ed601883f12769580612e8030a4373a9c90d8dd317d62c8290dcb27157a486c52c557584d20f1aa73c8e929cd544e5458ab90846544a97ecaf715e64bf457754e7ac02539c29c875b09cd55ce34a8ae2a9cf1d6c27384832e26480c47184b92aea1ee4b8f800f23be539a7a1cf432ae55c7e3ad84e72aea1ee4a7b84832e265c7c70d9727a15a0102abac75b09065c4c3c395752e4d5ca6a878910ae4f238c25c9203001e477ca8b86752e371b249e5569f808207e4aac55758eb609bc241971311c6480cb8d9575001e477c5b1969f0082098cb91c3bf15de0f24b088cbb15ed55d6b8d875b0906238cb89920309721e1c00791df2ae95c6e3ad84832e2612e43c3971f2e364ec4b9194fb03525c963a88aeeae4712e4241971311c61d6cb8f971b09ce1f14a9f93b12a1a5c7c901878715de545c33a86db001e0104aac81f926055c869318b7ea6072bc45278af326062a12b8ecae1149a2b8c9818a82ae37120cb89971f0eb63404a9f92030f925c6c00791df037e1b0ca88971cae3f03f436f8678ae3b55640f68040ae371b7433a571995662bcc61f8cdf15215566aac8040aa1b1b74a86571790d652eab8ac7ed2d162242b89c75b081d5c46b6880a48ddb00fc376570f83fe0d2ab86ca4319ee2982b85d59b2932356401e95429a1f5a2c8a68d0ea33346645315709962a295c55d8ea114e518c6563863115b15c1e2478ae0ae0b592457b5703965a1a54587448f891e2c8a241c75b09055c064258d2aabeb57d453556ff90f24fcab7ed59f11e95be6b7c8af6adf7028402056f991ea23c46b787fb2def2aa45f48abea143092c85056f59a562992b79c42d150903061a580c106a540a68148a30ade32a6420e8aaeaddf044c23853cb92224f2c5795611ac222ca2b76c91115e6245442a96d6add7374c54856cd8d9239a673496cd154d5ade5568b2f2d6e2cc2b74c7fb2dcf2a5c5ad8a62adcb2d7c54254ff83aa53fab71caa9209a29dab70caa7209a29d2b6fc05d001d5b764799367a6ce29dab6dca0515413d967b28aacadb32aac550869515355b5e552841d15755b565428b5f15395b460ab96d0ada72ab45988ac32b42487ab68c14f0cf15b3e57a8af3108a5b2ab66ccdf15515b2e5598d2b15395b2636f86772c5a051c45688af0e515b1e68f8a60aac3) (ReplayFast.packedGroup 6 0xd1c33e80fd170e450c1fe86ab093e13ac286953f207619fc13784b90f0e1f1498188e3077e0a2c12c88d1008221042ce8b3329f62bbc578875129561dacba181911fbe184a981c8ad2eae0efa1a3d6970eb613642ca84e9001613ac29c953f081e1c8433f92d90cfa1ab41a393030202051c39589352bd94c0e13784d90b2a5a5c3ad872125b240ec1a386ad0062103c33e84b901fa450ca72975912620104926c879124d0d1e26c85952d2e1d6c274872125b21ab4207867d001613ac29c953f0cfe12e41a38101007a051c395924d1caa5c52926d4e5127a57b21a3c4d90b2a5a5c3ad872125b21ab4018840f0cfe12e43c3914329f62e7426c85952d2e1d6c207872125b21ab4018914309d654fc13784b90f0e1f141a393c905e624f4a90849510825c941bf8af71d0e293c578924d15dd0d1eb4b84d90b2a1d6c27587c5081e13a439092d90d5a00c48a1867d01fa003429c953f207619fc13784b90f0e545c1a391dd077e0a34ba09511115a1cac0c2930307060d2a1a3caf71566541c1a35741ae82080a736ce6d1ec95a460109690aed3293c5788af3150a07745f5576795ba175c56257658cfe3572bb1c71d09312f4647a88f12bce57641f08bd0aec329340ee8a82abb329d463c8abcaa2319f407e95d92a22381c020575f927a0bcc9e48499092a060c1cb575d98f22acaa88c5e72a21576646482e72bb15d6e14a82caaeb321dc49388c50b8d5d5e12c95d8aeab5bf4b658b30aea72bdcba8d3d111e15d3e64683beae8f0bcc9e4829eac234f241e154c395e62bd45778a4f15e229ac3fc8d028eef1ddcb218b131a122b5a3bbd643165d1c8639096110972539439084d90eee1aaca6186c90cfe1354ba35741857e5d02ba3caf515da4cb66848ac697470ff45d147218e4213643bb86ab170e5a5c337859504de5d1a390c4d90eee1aac5c386e50dce24ac390804110f24cb2ba3c75b09d61f14ba3974d91c6549aba3c3fd07815d16ba28af28eef584426c867f0eee357657b8af518ea2bca3bbc4d90b2a5a5c3bb86c7025a584433786c904de12e43c397470dca1b9c39080412c421d6c27587b915ee2bbc1e08d5cae972accba4cc7914d55d1e57c974709d61ee49e557478f6653f23bbd61109721ddc3ad94e4ac6b590c57c477789b2165435680310eee0b9c385870911a2210436e9634ae73320453a56978c4a1362b0bd6fd15ed5846a6184d90cda2d248a5968b108201043739634ac13244459854c389b209bc24185952986580e33790772729571e12e83c6ab0b2a74abdd0b514d51dde36d8776aae72a2434a8a82aab355cc5865321a64239647908a58aa070efc15b8494aa032b4452c8a752b0a2b8a172d3c905ca00c2273c2ed0931136627384b309b219d29e6c3852d2e319a94dc2f5070a124a71dd3cd0e4921d61cd834c89b3139c259800b097221d426c867b1f9656bc8ce890b11c21d6c4718e3b29ca1b243c3892b0f72540a68ac3651505136627384b32b5e571c68a86dd29ee1364902529595ee5c1463a4d15ab8e1b74372872109ce12cc7e58041001a56bc43a800b0cf6398c0158271023600b48ce959b096209bc25c87872c421d6c68a84d30f72585a6aecd271ade584268ac87901c612e43c384eb1a2a1eec17594fb05960894116822f03e60ccca588d5c9a2b1f2c3c281d503fe3452872d603154534563c384b911d23a9caac95a7237235bca744c4587a22b0a48cc2e9092608b4165487589ce12cc33d80f72a02238c00588e1011e1d6cad78fcb0962003413784b910ea1b9436e804128ee246444391c52cca1e1484287cf039e0afc15c81ff0a7214ec2688d152e7200c248cd4770f8e1f24268803107fa0b8c48589192cc521d627384b30cf65404470875b11c656bc7e584b1001a09bc25c957b005e134443a87c721ca0f241fa8c4501ee4214005808f0f9e1f1c377864d2a9e07dc1178d14988b139c25884b32b5e55ec3ad84d110ea1f1c25c86c90f9e3f2c36d804103ea55346228784a1cb0efc13682bf05861e1243ac4e72af600bc25995010eb62384a9f95af1f9612c4006826f25361eec87283f510ea4a541fa88ff2c115d0e53481b5149921d649b960910ea234415c8784a1cb242c45690e50f0955ee27384b32a0223843ad95af097213aca7287b92537225427384b30cf654043ad88e311da56bc7e5826f09721e1cba1857309a21f2c105957b07920fd494d80410d92599c579974515f14a6e364859d0db64a6aabdc4e72e8600bc25995af2a023f2c006826f12160efc136803f2af55d16488891510aa5cbaba1c4e7096654043ad88e32b5e1b2425c878711c213aca81c7c52a05540627384b32b5e1d6ca8094f6ae4759943e7550189ce12ccad795c70dba3f2c37280410eb612c413788792a021e1415f81ff2e461eec25c878709ae0efc1e491dd29d25566aac8aeeae830ae414f573987920a7aae3c4e7096656bcae3878709721d6cb9c9516ae7724fcad457398d925ce2172c25905c9571e27384b32b5e571c3d992fcae532ae461f8a8aad5f07cc165566384b25cdc14f4b3d967a0d8c1b28a48ac13010417b9608acaf0104b04c5b70b8a2342ad7cfcb229a5822ac1c2e9219d39763fc8af489cf139c241826f1cba56bc273848304de36ac72e848304de560aa73d51b0ce655d41e3826104ce))) (q (q (ReplayFast.packedGroup 6 0x10542298a6b25322cfc63c8abb1492536453f55b9abde359499995b91c5e110cb099146ab734cccaab94f8a6671b9499954f9878219bc8a354e7a5e21b7449891471242359422b93f2a9bb19fcadc4e6790ee23420e1c8df0385378e220843f008134466d4804096f31144baa44d9878e0b2ca3c42e5ac0a29d20e1c26f09b20b940e18bd1001e378c68841c3a3be09a45bc85630ad21fbc0e18031112203dca9c95749bc7452c6f195392b89378e8a597150ad619b42b194e72c89344607f9771173219f4aff95390ac615a4018976d00812f462b584b70fda170cb8a4b79a3be09a40d385690fde0b1c44842e589b20b94598839d16f2239c53d4b7996562c9459788430e6e56843c38c751ba6438c73387dd023215dc4b689b320e61d82172c8e709b25454a7c8d3d05c91dde0c187248d8719dc33a80f70abe00c2172c75d16f20b943e184d92a2a1b0c137878711ca546c07b80fd006234443bb83bf034e0f240ea81ed0082156c33a867f0b22171c27688f50ee22c8a3bbc0f7006215cc07e95150d861e1c13181a5008216742ad86750cfe57bc2c8877729b6171c2768913028a2f445918ccb16512f46a8a891317a223d463383e907ce378ca6e4d1181ee00c4bb8973b077e0f246888b2316522cb4007855f096e13b46854d11801e157c688573b81ee00c413683bb001e0adc2af8675096e19fcaf784ed2e762f4459191419652342c5964b7985ca1f0c26c81c716f241dc07f80fd11ca45041e483f12ef6003c57b95152ee607cc02085651a23344433a577baa2a2bdcbb9921306960e24052577392264e346e99734a28341dc07e80ff0f0e0efc125825905162bdcbb992130082003c2b286750cfe4bc4ac6914117a15dce07e80ff2a2a244456c951512260514bb9977b163e29d4ab3800f151e127c020922d1b5e16742b289750cea254433f8b88aef71fec63a87df2ef319fcbbbc54d0ce95dce5698b21164e003c5488737198a332c24f913309e22d42bb8c0ff173241dc1e0867d272a57bc096858b0d8d0b9626c82e529f31b24b2142e589b253e4172968981fa546e83b9524a9f3545469e42e58eba0b9290dd5ef2e950b9626c88e50f9a54543c38d3d05ca549407b80312a36486cb4f9768a437177c2ad94f909da486aa8dd5151a7a546ca92d0610781546e07f80f7001e00c42af97650ce9486e5788ccb15e50b963c395151a7a1f34361826f005e00aca8d825905ca0efc4a083c9052a0b2c0ea95250f9a1e1c90d8bd11baa057433f96892e971ca429e8726aa37545469e907701fe546c12e81a700820efc0ea83c907e22504a92921b17a237540ae867f0cea16cc3949689ad122bd2a8dc04116af2d5c00744d995f25d2c26c87bf0f821b24bb982612ee21b7c7018af707925d7c8a988f5122219fc420951b2976158c1f985f124915dd6baf8040aee72f9c3f7576d82aa5db2ba5c8e72e955dc6baf976fa2a60102bb6c12b00bd5d2e26c975f22a6010407e86770cfa158c57b867f11ea0f249d384412e955daeaf791ba9b7b54e46de55ef8d5257babafd5392eb14c2698481caaeb321bc96a51538ad2454a26cc4d915f1139e21f84e689b35c6c26c4fff87ce3ffababd54912215d562278040ae9b0f9c47a56b792e226d416f44d991ca1efc3e0878709b2239c57c8b3315e22bcc42a8ccb198a2bb448885ad2e0a293c56c8ac714d61b4c5c484ef1dd15a5e2b2800eab97159402052f1805e4bc2a7fcae929fe2c4aa9fd53f15ed552642a8af2aa7f5c14ba554ff94f6442456152fd9d4e4bf2390c3c1078a0b0413644d989b21efc3e094ff2e6217b433b80f70e4200c2a88d059006153fe26c87c111ce544420a8af90f0e54fca7f834b06a60e6c06680c71c7554fe75392fd2e8a243cbb455238abe003aa88cea715f24bf6aa48913260a4bf45e48fb516454bf67da8b28a5332c8c52e8ac115264a6453c49038532104a26cc6a90d5a00c43e084d90e43239c49e8721082a10fc220843d2a46244c42090590ebf179c020472185e624f49e4975f093245040bd9077077e563412e828d2e820d4a26ccaf70cfe239cba5448394f631e4561426f868e1c8413784b9090636c48a394e509061c841378347124a4bf449784d912061ac45c38db11252588c442914726d21d7c3da87b718c60bf4006875b233554260e2930397820a7a97ec26f068e1c842418db1228e5d9426c475b808203f433e4483868e136424186b10b2a1d6c27587bd0d565d3426c84830d622e1c1a3859509721d6c20784eb2286572a259c5d7158d120e1a3872109b2165433f826f0eb65444241800b096619f409092ed020200c40a392fd16922dcca848841051e0a2c98186a709a624fc3e784992eaa50f4b6596b6a60740eca9f84eb25b214e43de872b2b5625045ee849306aa4c0aa88d6972a215c96aec8b28aa231d6c26c8595068e1c8433f840f09d61ee496c8af70d5a00c48a19250a6072be454e8c4315093f7e63a8af4868f1364390834704de3f7c47e89249fbf5a5c3ad840f09b216542748721068e19f435b800b09723f7c080803d26065c54a725303ad2e1d6c26c8595068e3f7c35584eb0f8a5d327efd6970eb6103c26c85950e420d1c33e8b872a7e40ec13783fd228603f47ef87c90d86171c02082e32cc53f7eb4b875b081e13642ca84e90e42) (ReplayFast.packedGroup 6 0x483e34c920eaf8b00a45be89f5169a176c09c870499fb1e1c25c8cfd068d5f0e5be85db0d3605a43815283851a4a0abe0c63319121a546c08f87275623d2bdfd23b22b10c461888af2af7b48544fc57af8da6019a774cb9503ba0c247745221800a076427a876e9e4f132c409874c9dd30d040a197ae86230c445784b758b524362188cb7503861f2c3c388552f760c4448888e31dd1329642a94ab19962f2465285ad084a051401c89751352278c0f384ab24413ba652e83a9a416349c6408cbb1996498c5e482830b02046482143119a420c4ca7d850d0caa33146658bc9028a16b40ec81dd03b621547ce89750752267c4f18d2b09560c4446e43a9828a16b40ee81db007225d44e989e3086e12ac1d488dc86230c4401382531e4d12ae2d684ab09e90ea618783a91dd212a45d343119356267c18857bb83862bba950c93d1c97060c6274b75838653ec44a87871c9623b49508b17163e29d452c909d036a1fdc3a888e10b062b8c26197b1157a24e45ba82751e222e1c55397b987ea242a5bac3711032282c508896d00e23ecc5ba8326af6306d41b88751098642742c1918b2f62217cbdd84272f715eee1b8897114162064011939f060a461abdcd2151032282c508897112da04e41ef846caf6306d41b887510986462c7fd876b0eda244448985ad028a3e747748f6b22754a869508af0af5b192cbd3c14702360612950c1c31c9653ec3c386552f5a119447092a11486215466594a71a9224442d68bc9028a00e44e98437140a1bcc50152a1af621954bd38a4d10aa33140ea92a12f6f5edc48852a186aa4a8475157b7999616b4662888919622f240a282b1208600e45a68f3d00e2274c8c184371ed633babd3c855122252ac66597a717915ec642a8a5514e2244466594a71a925ec2bd6ce4b03861e1c4708cc517920ac442a8911199616b475394fb0caa2bbcbd68a4314ca29a47ce8d491ff61074658899f13563dac46e83118622000c2aa87db0fc6200c83957ad856205142d688892f4e292452689710072108c6588c91135201c48c181e6af4f222415885ad035642740da97a6aa3b41cc3f14e4b83861e1c72584652a3a2c8c58d8b2914ba55fc53c89112956076c0ee97b119955476725846503861f2c3c397ad2a3a2bcabd9c9dd09995e9635391d093b324443b589131f3a12844ec84ccaa3b53eca8e97a5066a181ca7d850d10aa5ecca67920b190232ec5d78581050604648069062af6b1ffc44494cf2416320465d858102320c5c8d28fa2af67215452a8a711222332ca5397b1979216b40a281ab18795eb6bd68af2af5f019c5014ef990be3be2bd6d4fb2f5a547652b8a732a3a2c52bd6c8552f4a53ec57787ff299e482c6408cbb2e860f243ee86090496237418b83a514c65eae21e83beaf4b5e9452b8a73162a5ea60da920aaf4b53ec42a89110d925e8c97eca5519ee2a2a725c1c329f61e1c32a92fd2f4a2c8c58d8b292c4a2b0452e8e4b2afe29e46628ccb2c1a0e742128889213a16b4bd3cf9d0ea220044cf89ab094241cc2aa8ba6af4b2bcc0e1979f10aa24443648aef2f473204bbc8baeaf431844195579f94e62aec6538b14a8bb5174517864315895e76a24834caf3717b40185799953218dc54d579186ee0de4511572d95365bd66958ab0add716b450156c5964e2c3476b889aacf75bd4531552b8fb629d2a2fcaa916be2a420e1c8df03862be25fcc69f0d3a32422e6c09f001d0e7e5528a47154e54ac53e41c391ce070c1cf85cd0f8656922e6c5cd073e070cbc4945f153a1d5c5e887cd27fa2bdc5fc8415122229ac3648c8b0cfe19d48a686770ac659ecb354bf992262fe41808f7eac73048433e545f873e17340e195a728be5bcc5fcc9131efe2fe4ad5c3d7216a1fdc850545f83862a729e6c2db114117360e1839f0f0e56ac3e196390b9a545448886c9122634ac20a921314d62bdc5598c8b0cfe19dc976805d029e467408d93cc8b9b545432a8aab15322aa455387fb1222226ca2f85d70ba617340a2972d055a280ab1cc6552f225454b1c96c516be5bac547579794d20d745415791aa2a2aac54c8aa9154e29f43fd889b1222517c2eb85cd086a10cc501439f95f2239c1cf53f781ea19da850d0a107590e7e0e1839f10361f0454e8a4f2f2221043f7824b27ee29acbc98af6af2b0694883579387ae0c041d65791a7ee244abc7c37106f628927e3c1db1f8d0e7e57c8af703860e7abc6c3d907b60e847998eca873f1f04527878715e22a74579865510aa1cdc6658bc9294e24442d6839f11ea23cc2c28807086225647658a070d361b621cfc5ad0e6e21541cf83a117961f8c79984ab0aaa26ac7cf578b948e0d9453e57898eb20d1a0e1c75703855e1e4788af6af0b4f24a285783a79219ecbc0c7e907895dfe48a8911271a212cb97571186a60d2c1c39710aefb0fc4bbdc291077d5dce56a8b2d19922c42bb6c93f09395d56a8a8912ad2f2d6c5595605a72a19daa6cd61315a92d4e2b79202840f1f040e194d911ca1d74473969708aa114c22b82072b5a0104b0286e516a6069ab4bd697228d5cee07b8412ad2f1b94373969729cf24cca7356978dba54fab22c673096e003ab09cac50d2a2b2aad6d5ad1731581602095b9ad2e2d8aa73cd65008153663e081c30cfe239447394e72bde56e44998e2f29f2)) (q (ReplayFast.packedGroup 6 0x13c3648913108233fc9ca8ef784c21fba689c6c923ba320c67fcb992fb246ea641d39504c25ec43f8496f8c8a1a9c5eb91d11c765acc90e88b9115a24f408d814704de0614b27862d08cf01f4007404f8622070c3e5804f08ce295c58a896f103a09bcb6d8c83122a10544718a0519da2a92641c81d0d5624dc47197cb121629cc36f86db07924194020975f154925be570850d112a2c8c4b78573103e158c2f5826f0b365f7433f8b0b0c6636046448911122a3d3c67f496f96462b8428688950f0e25bc55d8c831616123c3198d811912244448a8f4f102633fe40a82b52f89320e49e8d1319fe1fdc45e88a5122a23cc3898c8299ff24f42f78d130dbe1b6c67f496f86ee30ec5528915082a4e9c1e491dd11e623d453991b3036a5e843a84467809e070c18887cb12de207413796db08ce488448a84151dee2f5447193a7140a2a8a77bc41519da58ca233c81d04de5b6c28688950f0e48842338a4d14a618cc529872f1222309c48a8861082a5304349869711c65f145028275148e00c41ff93a688cf488440e826f0f0e119a76dc72f213a0ddc1918edb1f560f7c77b53a58b421daa233d6db103a119c9d28ab112722f54471890b140a2e1c54d826122865ec633883c4a74b30ec54d8915082a33b2233d6db0a1a119c48888612749119e488886108cd5b6e40e85630bd61ad42cd53a5922a1054613872f103a22549d28633298219fc349869711c65f144fc81b3050e3eac30896db1eef24e47bb56db9d4e0cac53254c18e021bfc09c897113e2176c265857f0e994e9655b8bd511c64e9cb6d4467922a1054613872f103a23b43e8850d112a30ec21397b12fc2119c9d293b38ac617ac2cd53a591c6298c676d3a7281a5302233c63312e2256c1bb867f170e1c04676827508ce005c03381ad0439488640e86ab126e17bcbe5890b2fba1b7c36d8bd5276644ee46887ef056e0a5417b496f83862bbc527922112de013c0e183110f9644ec57393a515615fae8748f931fb65fa66138ecb12294e962868895122221049248add1222217c8748f93122a5f9c54d841510c24e945348df116665f12bf3cfdb1d9552e61ed8ecaa277013c4888841062244ec924c02d297144ee3c381c30f961434027896f24424924488885f06222bdc48a841521d23e4c89d97c114de4e94bf2caa12f7b3b2c77fc69f1dfd4926488885f15822adc874913b2f8148864b7804f03860c443e5850d112a1e1c9dc922115ce2b748bd90e9184e24542138b4d12e227c4be1522188ca250c44a891124422104017881f0ac617ac92488d1056e1fc24b7c04f03860c443e585ef2fba5ef41aa837712de1b7c36d8ab3127a17bc488891510821054a8881811f2a126abdec31103861f2c2f797dd009e14343c393b92f7a1b7c36d97e51222309c48a97e710822b9c55890e91f2624f4a8881071d962df454d8b4d01ee10d4bc28a82aa2337e4a8853a597824e945b057e79222309c48a8841082a2acc020893d05da1c4c24c8af722762f0453557e5912a2b64910c4650e5e1f4448a97e51f264882bdec1c306221f2c02797bd12df17bcbee8911108225bc55953a5a74a0efabdec78718764ee42f797dd2f7a2b9c54d90e91f2624446138915108210542138b4d16fa041c6fc80311e8241dc13080ff2fad5ef623287870e5e17bcbee87d1112a5f9c7c992212f795f9e3c385ef2fba2254bf2c46527721cbc3e88c27122a02cc910d2212f6229e2059d0e92f7d013e0e183110f965eec059804f15e1461e20a91872dad013e527804f06e25f8e4718a6a809f013c56c57c7882a107454d9187a81a5f32140c16b0c824974383857b272d013e3c393b90e5e1b24be5850d2f8e008c013827513f206cc1408fab043a130cbf186d10da618cc8c389710bfe256c00b80650c2a1bdc46e804f01695f8e4718a052f9a2a82bf0c8e314dd5f1e36497cb2f8d5f7ea068b86816702cc5784f5b9eb6244c15382b1042d344e2f797dd127a25bc42088b110da21bc4898041082a05ec24c8d130e515f7640f826f2fa902ce52780b32f76070c3e58af715b23e4cbe3c7870a1a2bb49dc872f0da21b4cbd797c712e95f6e36886d3169a2df4be9c69b07ca23d2059c1c30f965eec397831119fa5f4c18980b315ed4ee60ed886124a5488620a9625243747749d34ee98b0a1d32059c5ef2faa2b64874878724c61bcc36486552dd6244c5fd8841140604e44b793b90d9225bc0a18f930caa3ba40598ab292df17bc49e896f104241624b7c0310302486a059cf930f0e1cbc286923b08de11b45be8c9107a227849108f0311ba25bc0248043000613d43b7820d041e1d3c05987f711de18543178a9d14625f64af7803102fe38eabecc2611e825f5e5b9800eafab207c2b186a90b35490e1f2924311e943a640990e9272d5f4e57b87872fa6195437996eb17f61434535913b8e5e3c9c7c981b524721d445be8c9112d2130c4f092211e0644ec4a856eb8e5e498c48781452dd61daabe9c78724c617bc39786c90a1a29a4ba18371213a38cc87587510fee2a6c4ec8841121e3ed4558893d20b25daabe8c81d2f9a09841fe8b732422003c6d591532ebe0f14be7c15100815f365c391baaf97207435589370bde242cba58723024a192c33b8675028e158c5ea8184af93158c2cd523987d248e2be3c9e32441) (ReplayFast.packedGroup 6 0x2bdc0e1804f0f8a4bc490e82f1005600bc6469303001e19dc33a80e325da03ec2b48dff2b7a17c4ab490b3153a54cc5789797150643a4b1b530385e2097c7a0974710820f2447a96d916be55cc0f79678991b4bc490e804f05e200bc0e187c5038a323433b867501f615a46ff95bd0be2096c9819568991b3234b6c800f04be3d04ba39679108207bc2008d88991b3234bf056abad56488402796c30d925e0c364921d05e25fb449e800f1e82454c457886f26321ca2bf6c40d2fc3003cba3c1bd04be0a7ab61c6c92fc207140178bc12e8e5b0cade57e18d9248743c39783001e097c7a096791082075448992532dad5e0e33b96b301f601046ff9670ad5709d491087d1009e1f1410588950f0e19fcb5597e1141f2c8c56a8ae714f21cbc31b84c919b2184c0d785ff0bfa25447818dd7141e256c30d881900de5e0abf5c0150a3d5f8632a867f2dfa0bc4bec82f10cfe5bf449e88f507921bcc3c38499093a105411a838517f65b0c231813115e2498c50157d982f61c746ff9520afab0e440c1849caf8715ac50f56ab8caa1e1c027820b0f8a488413a86f306265ec40e282f1191a0a7c12d91532d555ec65918ad515ce2aac39786370992336430988db212a06440c99253121e16c443083b5027e280ab55c04102625d1cb559775954a2fa455d5747927a05ec5ed56aba4c6280cb758bfaa64f03ecbb752218d92070c02787c524421fdc41080bf264e582e98e8b1aa64f1fdc478867f23754c765918ad51ad62b9a910c1c324422bba8efc56323bd488636496db009e1f149109327017e098489d931d164629ccb05867f0cee19d407e85692ee9582e0178c7911ea2aec1e4960b2e8d4c7636480bf04c25ec436480bf22760bc4130802f2db6003c07f9771242219f41f882990ad2250c2f888d1289637fc98e845100fa0824b55563f9be25c82993c6c90d4e2f5cb5980fd2ee948863c3804f0f8a1b2491093272c7e46eabdfc415078d58fe36496db2c7e09a413397bf0d8e158c61857bf825603dc33e8569001e4c76bb8931d008158febdf963f0d8d5efe07b812d07895e86b1f94b4adb715ac8a9975f0eb558fe2b187f2a96b52d401853278c624bc489d921d17324c9c5678ae11646123c53984c90c2623d430d83211e194c9e130800f1e8259e44209326a44309bc364804f24425dac59191f104c20bc45b9963f1732003c0de8f412cf25d1c42081ef2e5e244ab1fc26116e619fcb6d522184de1b2402787c50f0e4884bb5872f23e21b2413082f116e658fcbd08b99001e5ec60de8f41034e21040ea94aaaf4309845b9867f2f4158fe9e4963eaf435b6c13a820b15aa2b9c5608a790c6e3364264963f06da06bc30983c911b63c0c6eb8f3b218e256c6489783802a15fc28f56db991a58fe14f960ba42206f40075221a2765daa8f8c5ed2fa944ee1fb82f104c23b6e0e2829e99af03f483b9604943b04e438149d99f6a0c4621297be85a700a45be89f5169a176c66b40bfa72a46ea027d7bb009e23840e187cb0622013c689889513b202fc3fb8821117222ec6fc9395143a23a450282d3164629cc5528b5b1db62aea169c1c30f9623a450293950fee1e1c397913b1db60b4a89dca63213a291a76dc0f72f0528763fb86450e5a060408d8123024a19ec31687e911d212e49ad963f272e5c2205fc9d903861f2c188804f1a2609bc05f8a1d14ae2c8c4748a0514e62a940da83711222210448a8edb082a2aec4a18ef907c20cac9d380610c5a14f489d4a1d8f0e070c44a87cb0622013c68989d9017e0b4c50e88e9140a291c76dc915082a488250ec78703861f2c188804f13b202fc4748a05112a344c16984650a1a245420a91f1244254dc531954106e24ee48748f931db637c4056896d143a25a2910cd131de147c65508ef1a7924e9a76dcf9321d2309cbf58a290c823604be242d385a629745298a4911d23a9c4888a4310be21847da90e9084e45ec6f88b7e85a7181c28688e9140a3a9c488885f10c20b4c55b8a65158206d46f890eb20ae5f144b689690c8228764dd895f002e3bc2169c915082a1cbc3e88427169a25c44bf89bd13e247c45888aab14f2583484e8fab1db6160c18293a710320f2401182d322ea287403a51f1a1d23e4c5be97c307ca29bc47a81b5022e0caa77cc67f272a23d4130896f87920efa05fc26f03861f2c2f786450d4e25bcb59862d0dbe2f9c8f8964f0fda150c2b58673003a02fcb0549d983861f2c188804f1a2627645784d13903e158c2f584db0d5e166a4ecc1c30f960c4402786c912de27643fb8821272a46ec3c38bc311d22814a9b49d993b2293a67fc33711b9320e874917b24c65f6a4ecc72f03861f2c188804f0d9225bc3c38655277227642328c8319fe243c3b58cf715ee3e4c87485ad028a00e44e984372fce280a67fc91311d22814aa08a6315423e4c6f886d31df1320e9e48c83108233fc4894c83a7921b246898c8323760bcc1308f412b11320e9e48c8293b31e1c9dc81c30f960c4402786c912de27645608ab71f2643a436886d3169a2df46f888e914c927660e187cb0622013c364896f13b2488448796caa4430ddc4748a052a823ed45314cff882a4e9a4ecc78727721cbc0e187cb0622013c364896f0c0e143467f8415121e4e9c8ee8af71f2643a44ec97db1f5606d45374cff8622))))) (q (q (q (q (ReplayFast.packedGroup 6 0x322c82789151f3e3b2c4cf8117021a0ca40d796a6a4431cbc6138637099233648748c87122a2054a6c97bd14c543fe54c8ac514ce43a482792392fd128465678b1515c22c8c539863720ae48e44888915056a283c6488a1510c616bc2d28d44941f472c46b923481672bbc3e887c5041622543c3872f01662b54573931d14f218dc2648cd9036e06bc50785851032282c5088f032d9102ce39787c5112a1e1c910863124c6309c87f8ad9122a309c874872f09923364643828501665364be08a6ea1ff43fc56252218f8a1e1c9b79263184e244448a92211082547456c556987c20db4a3acc79084e3e8c01c811328e9547620a90e90e5e18dc2648cd9190e0a143fb80b329b2299417a93c9127a54841df84990bce099c98c54d9a47206bc6488f0311ba4b8618d8616a4432b14533841520ae02cc7788aae9e3b1f4411681c3009e1f1444a92211e3a2c8c58d8ad515ce4c74555872f184e33641428915082a58947cf9281137a2c4478088189e3b488411681c3009e1f149708f1d159e2b845528637209e244448a8415056a5b5c2189281091e2c2c77188f4a5c30c4c3e28acd15be2a8c48a8c3b082a58cc9408b091e025f02940d36f29753c769108313045a1e1c9708c271e3a43a4931891525022b7454d94c1a09e5f9a940c91521d21cbc643881501665f04bf24f1da5c24884116804f26de4a040188107184e244448a8861082a52eca608f1d1535530639790e9190e205476594c0a50309d46138911122a218420a9281298230ec55890e92f79530654d80b3152d4a061789280a5c31cbc9108313045a013c3e2878715324b849b78c3b122a2abc20a94bb85ea0e2c49e8bc109294dbe2f697dca5c32b14a6c8acb17d23c9cbe052818716100449e8494a44308b402783a9122224544208415243644ee01694baa1ff5364a608aca9f1713249704d6b8c36184c0388cb48753208489d422d8386013c3e2820b0f0e195411694fb07522c54a878acd162e2c6c6628ccb17920ac42d68f9d09de05144ba899f1356269c654819903ce10b4839880704f223ca1d4c22d038653ec02787c504161e1c32a83a916462ca456a957f13f733146658bc9056216b47ce84ef028a25d44cf89ab134e32a40cc81e7085a41cc40182770e9d0ea61d4822d13f6013a641ca7507ae2a9a4fdc7870f8a2bcc30386c92f46215442d89fb159d0ea611681c329f6013c3e287870caa0ea458a950f159a2c5c58d8adf198a332c5e482b10b5a13bc0a28f9d1406267c4d58695191223d440388052f1a1554a8e43a9845a070ca7d804f0f8a1e1c1d48b2316522b54573931d198a332c5e48cd9099232c431b880319050ea66b58af30ffe321c1d48ace9ad72b841d48ae299070ac40c890431f3a3daca624b8196fa25744f98015226108b6364804f0f8a070c910822d0fee22e445d88211bf22e0458d8aa3190623a485a8a7099072c6c56f90ff2ae12e06116881f1bf2208445d88b90fee488436481c3009e1f14105878719064e54b028675243a03c407a811b0ad21fa43948d6b1646003c0208bc303da2e026b5c8e90f0e23c4abd8aa114c61b44369869920ae55a2641c1070d9213ac87f8c83263a23c485a96d899073e2c64188f311e20f64a6c9281161635ac56e52818da21b4c34a86992e422b8287fd5ef2d5508b6bdd822d04de48843e886c9009e1f1410588950f0e4a0487f8b2315aa2b9c555872f19b24c741428f8b062647c618081af141e23747818585141620627c5cae715aa2c8c3978cd90c6e4c7414284c915561f4444a865523e22c4436886d31f163ac4a628ef49f17236c2ff90950322064c929890f10c20ed41d6896b02163e2a8f8cae715aa2c8c3978cd9050a1f4444a86550de647c4bd880310b0a041c77a5281a87e4e54b0286750ac600c407880f52606003a87fd221045a50fc364804f0f8a082c3c3928126de58dc33f96d921fe003c98181312b561b447ed86950d322b84534926312e2415c64855ab8caa2c2cbc183012dd656aab1bc8f511e20a1cb1b536fa87e09bc36491f12bde00c49fb86c926de003a940c22d24421b24027963f25025b0c87fc6770cea03d487f56c38d925c14a1f88f50792003cb61936fa6de4c0e8a99302af0718c45858acb15ba003c39790e90992063c6438bc5102a06e484a89a32d9353144b64c8395322a6cb6c8aa51ad6320c47a5281809e1f14910822d2c7e18c418987870cfe23d447883c9050e204c6418be907b64a0436886d32e422bc2940cb0b15962b7455b872f09920e2c9408bc4a87f0034a1f56c38062158ca5d8e55108222c4489867d082a56a4b654c83902618c454c8a9b15422a942648c830c3604549d5563f84de1b248f895ef00624fdc36495ef243a09bc8f880310f8a003cb1f88ad115e5aae391872902fe1942b1fd153243a09bc8f8964f2c5a4dd2a99c00f26070104437964e99c324f45ed422d83862bbc1168af6991b15ac25b8ce11ced08b63649221191a013ca99867711d208b407d9302845b19dc90e82f1005600bc080800f2c5a05440a381bd04be5d1c456840d093608b40d355338d924884646953304ea1e1c33f88e92c6f23d447888132c6e1b44369956919160f6cb908a72ac6f2a846458a6eaad3298cb1f8aa4aa6700bc353921d2d924c0e6ff96712b79323691086c92d56) (ReplayFast.packedGroup 6 0xc8a752c835080e242a74ed36f103a00c4485811f0ced32de41a890b051e5f2c8a987ef115e21bc3948723008205e432849fb9bf221bc74e49bda79210fc24c497f9e1e2372302c38b038a08fa027c1c3009e2bba059c301035e3e2c65b88dc809f2bc405997570f0e070c02787c5016653ec1058655158e546448789fb15e517464ae97ea81671744059804f0386181457787c50f0e3be44bf90ff154a207485d497f91c21f1487f87871df23a944888841249220744bf8a9b18763ddc558497f903a238c3e8914b0c6224444308841184e245439788ed112a402c2f88131169a25fc4de8f1d24425bc417a95789d4b1f1487f87871df2207449b936f12162f547528a9ca1ff244448a8841082a33b4a06913a9dfb4f144854ef9903a2e1c358866d2286244448a88411dfa43fcb6b46058ba202cc02781c315de238440e87c50f0e3be430297d1154a42ee61d89111576210449c82f5121655e43f6858717a918163c387c511c24a0477c89111082245420a91f1243a20743e886770cea158c2b488e32c5a402c54d97c71a3e1812805c5f10c62245420a891110c22104613872f11da22548ac8c3b1a3e3e7c4bf89bd1e3a48848058aae9e3b2b2c5378f1d099242ea8acc631153201046438cd905d60a14abc9158a3e348745cc91879d26003a77cc81d0cfe2e1c35586311df22c2c37f8911122a172442095c3230d3be677c90ff8d5618c45c382750cfe1f44476889512222454613884110c23bf4b78915918763e7c55b8ab112fe26f487f515995422a6c54b8f01235e456277ec6ab170e1ad440e8efca177237485d87508ba3070c059804f0ba22bba77ed5c322a617c271dc3cb06da11aa2e8c6c911c21f1471d8af10d924a043c387c50ba23bf27acca9d060229aa78ecaa1060229ba77ec72f0d921f4447688951df219d47ac8efd0ac6244c3b5925311c63c741588a6b15da33647ce81b712fe26f48f845d18d924a0440e826f0f8a1e1c2e85281903a1aac49b936f1216454c33b811f00620a3c5c188af10de48d63948fb9828e010271dc62f20522cec355893726de38ec391817f02f222bc2f380310082096c9c14f598d9219d42b185690be22074471867701c6487477e872f1df21f4447688951082243c2d888612c5a3ee43698f5919b2321c142896b12b22d347898983142643fa7acc67701c62a6c534830119e23d6449c8ab0a4431cbc66c8c87050a47c678990fe9f732a84537804119e20bacabc8ab68ba33bf4364872f1df219fc35a86b7191a1744489876b24a6051415885ad1e3a132466c8613032243e278ec41515365f1c5af860595623c7454145d1970e0bc433f872f103a1f4432a8841121e16c44308f411f721b4c5c382750cfe1cbc47688950caa25ac4ac8b4d1306284c87f8a9b001e010c4718a690602237430284bd09de1d3428c85d1103143fe39784c919b2321c309861b103217fc7b580250ba249740d7851f016201ca7dccaa115ba280c2648cd9027e184c0d488db075e0ed41e4932e9dfb1b243978ef9103a1f4444a8acb158a2a6436886d31dfa238c533830111ba3ee4487842f0ed641f64ac89e509553ee6180867701c63d646788fb89dfb2a6435a8b871dfa244c5af84152de2402e5408f1d97aa0e146244efd84ea1b4c368872f11da22544308959169a279450988e314ce0c0446e84ab1ed630640c892470ea2160c40c4ef9903a5b6cbe683fd05e208b613097472422003a059c22d01664f2a508c11324ed1c7e40a874f050623ca059c1c315de1c7c05987d1045a284457888e915ee309c48a90e91df2530454e4ef9954248d45374a118e3e08b448a841512222104059804f1dfa3be4b128a112c793bf620a968714225b5a77cc6f3122a105448888410c0e1f4410588950caa309c4748ef914223bf491a8a9c9dfb5b1c5314ef9a1d2309c4888915056a3bc491a90572ad22a5a778cefd14c51c7e83e90ff016608b402787870e3e2c8c3978cfd1df2244448a8841082a3a4c00780ff2ee241dc1e086ed272a56b47788157266a104a77cc56b191a03dc359867a8e3f41f487f871f016608b40e1804f0f8a082c48889151082105459d8ef91e3a3bc45788911122a0ad430388950caa309c8748a6b20ae402a778c2f523e23bc2805d221201625c42138ab2a44355a455b51f1903e158c9be859b0fe20eec46295a8a1ff23a4059507d816608b44748af715e2244448a884121d229ac82b841526de1bcc3038655274e0f2447988f50fee3e8c0838ef700613c761a38ff920fa37e238fc22d009e1f1456a871f1e3a299c54c8acf0fa2309c91a4f1d8f8a2a64567904f184e245420a96f125022b2c59d8fdb2fce1a647c3471f809e1f1456a8acf016608b444a88e914ce1c7c56590e920ae37c45658c271222218459d97c48e3f1f145338ad5159e1cbc9b790e919fa415c35386f314ce2b54303820b112a19546138911122a210443084151e3a191c516837321fe2abc17a893d2792126438f81812a2143fe1f094749e3b18b49d38c2927924b4a508c38505ea1f149b7893d093612540c0817b030600c4a88801f0532179c11f81f3008102ce3e8822d0386013c3e2820b112a1e1c78e8a1101662bbc3e88a110e5e43fc56a8ae7263a2aac53c8cd9050a47c287fc7d121fe309c9108a9b14d248d618083d721d2)) (q (ReplayFast.packedGroup 6 0x3cf47aa422d84c22dcc1164d898e5e1aac35895ff1bda4cd44258d9113da36246d04ef1a18e5bd26d0cced1de136265768ab31f9e2a72676c5ad14de298c369902f16be41f4a6c422d85de08b229cca7715ca2e2429c4cbf94de19045124c0b94c60dcc514489184c2484229cca77147a2c3c57283730c8201bc67988db12fe186c0d48b6d053e32841308aa888170afc0d2820884cb09945784351a3ca337c2a68cbe84cb0d4461281c3009e1f243e382650722006c3c38d9103aa4fec4484351984a070c02787c90f8e4b4c132840b0722006cb638787181614f429c8d9103aa22443fb835117aa1ad4be44351909636440ea8d8906a122464258da117850d46be48bd1229a242c3c38d9103aa212c1c8846504162bb41a88031020e05f467688911b724fac11f813101e20b3433b88a1113a1b242e7880d122e0ac49e64891834e1fbc11988910592124a676c1d1047e0ba423e889119da45a21a8c84b07220bbcba3823f1b720d426c4c391170e20ac1779747047e36e45b98351801e484454e8b5f2a8e2a1420a809f06a1343e2ef9714981730940e1804f0f921f1c00d8c0b0fee4e82605cc0b184a070c02787c90f8e4b4c132840b003609bc68792db1e0e150a605cc250386013c3e487c725a60994205839100365b1c35a8b8710560bbc6c88c0b03aa4b6c2fa823f0b7236e43f84c25809e2bd2205c39100361aac49d81830c965d2c36d86df23f65284020426595e22acc0e1804f0f92082c3e3826529f614343c3963715e509969698265120e013c6c4909904ca0f2461281c30f8e1f2400d96c725a61954470914d1a1e158c9e2945f1e923f849bd840b024a047c09490611b6e055c377537b85320a5411f4f4990964dea6c4c26525a6241c0e1804f0f8e192c84c8265079230943e4801b2d8e4b4c32a826f2c7e4f14470945f10964f4c205817f0252038406c83890122362454b8a631e9229f2a2fcabb14e62b84b6b8aa506da0abe180832500e234ac48a8bfb055d4f4e4258295053236440ea823f26f70e24ab0509984ca3094b6392d3009e1e1c4838f5391c2343c6f68563278934a655f963f278a5b22132cc252d8e4b4c027878704ca251448588e10fee2d9c0838d291bda4dec55d8a732dae2a947a9836d079642629bdc1c3009e1f1c28687870e5e212c3a79397113a226c4f6827d0af616849bac4a126b74d2c6484f498846351a6f6cabf14ee3d241e58aa89a5303dc6f6935a84cb3094b6392d30386013c3e387c915ea34a49ba817f04ca1fdc9bd93d31ea72aec53996d7154a0db41e58301064a01847a9812ea7a7070c02787c70c961f2400d93a190961e1c44d85c918154dee0bf802b005a192c00d91bb0d921b6c36f937b07125dfa605c7870e5e212c67e8c0aa6f747ec020844f274d09969ba817f005a192c00d826f17a25accb5a937b04ca0e249d08abb14e6428455253a190965582132c0df01c2010403c94cb04ca57729bdd00b00814dd65b3826f17a25acc687856300625ad49e9956f053d34a60e1804f0f924b4cb638c250f8e192c00d8787035236e4112823526f600ac0bf81d101c20184a5e93750fee2f0c55d8a73154a0db41e58d28a6eb05fc070811d00561fbc3f993750b7e22449b88f7b1f8647ea9bdc1a916ce23845b98d0f229a4e0c2b18841112200c46de953904ea06f41a5800f1672569c0218d89154a298c54d8a7d0e5e2f0c9d08751098636bc4a8522b9b7a01027a4cb21157e29dc5728aa90e5e0db420e830112fe23740d78f6b245638ea612d45f009e4b4c3558b87105609d435b86b103861f1c3e4801b2d8e1e1caff96db1e924f4cb75823f071236245528aa1152e2a6c53e9253084636bc9bd81e518495bae3c381d524a62bc29e9c82b13aa0b8c9c187f30b7e22427a4c8411e92212c7bf9383154a092c1e5830127a55b6e55f8a772d93428455455ff970e20ac35a95ff19d9428620e83cb06024282a2fc04f25a61aac5c3882b04ea1adc35896c703861f243c38db9044a08d414c93830fe621042df867111220f1415095390696517c6c48aa515422a5c53e8a9b084636bc9bd8c25984a5ebab63c8e325a55b0ebbb91e4ad57156c2af850aad0f192c1c7808502fe384ab1fc5e92f913296a8a8b21157e2c9c6528910ac6f32946905625943e02fa969d2d315f1570e479923b11ba0f8cad5c969032a26840dc50ff91e623c4141869f21ae43fc64853cd80723a444dd93ccaaff2c2c3208a38aae30c6c3a8556999f62c8aa8ec50f161d54665e08492a8d32b7c31d8a3693fb07b4a3446a3805227f435154d992262374158819b23d9530613481a6a8eb1a64478537d96422c545918ae1091e34329b7caf124922bba9aec36d14494b4e9698af0a66b28a4515970114794c765148a2b17d228fa969c1c315de013c924528195ca143c573524995ea143c57b40b3978a06dc059522187ea10fcad483c0a3e317fc03951df997a32428acc1d91ff630642d784f4997b3c0c65e894aa2972164983513b903e477a87fc4c30c122374187830d129542ee1828950917724dc45d404f809e2be27bbc001061a064c1d683b3083603b274ec2b711a132de65b8e9c9e6f056479b48bb8d56242c45d8f771809402e9ad80f71f170b041e04f778d564d7433b4f1d85da21bc3894f0f84b20efa77cc1b506e2) (ReplayFast.packedGroup 6 0x252422c8b392dfa2b045558c9914f12dce027892b0a72258c2068931051e09bc3e28b730dca1b9c98181cf1bda32940208d13001e3bdc0188f0781ea0204316812f0c92062a77bc25b282137b637386e52cfd2dce1478d13009e21ac5b9921d16ca19dc694d62d26064f025c1cfbb02012dce0279147051e4e54027892b0a72258c20687c510d63d040e7941104b619fc8a9804108b634a24b1c28f009e2dcc9ca91bb26ae32945b286e72a650a3e027886b12c61f14147893305ea23445f78b83196f2f4437285f097df00b4017971697a321ac4904b8390d624cc36e8bef2656249a147cb8312c61f14027886b17a237b465b93331242248c37393031dee242c3f7828f26ed3bde5c386b505e217c44684cb7809e1b743558cb69bdb2e0c6d0804f10d62f4436e8920994b15acad74bd1809e2e0c4958ef69707013c5c1917d125611546524b838a7223aa4b1c04f12c621ac4998bd092c714e4027886b12c62e0c6f68b8722fa1fbc9b2930326ed37b65c1804f10d63c1c999892112461b9c36e804108b237b2783c04f17063bde4988da09a535bf47db4b838a72258c027971701ee013c5c186e70dca21ac3f78d1184ce01025c1c04f228e555c2b4867c92c7013c435802b12c624ac999892112461b9c688866d12160a3c5c14d11ab6201024b1c04f16e621ac7a081cf081a258c999892112461b9c6884963809e258c9788b73081a21ac7a081cf2822096c5c79353228d2dce027886b1ded14e6474804f0a7222e45b9886b17a33624491933325812dce02788e316e614e445c8bd11b41343e999934697a3207c6fc80f72436440c652453996e6013c4358bd10a7224cc6c493031a521f1417a88d11a1e00b45b285f09a1f343cb8b4d89889a1b9c4934d29809e2dcc29c826f17a21f2c9d98bc11e0e362400e9275005650fc43587ef26ee34a26c4c02b071a02140be8d889e0f14e41378bd10f964ecc027893310d654442f28933282e3bc696089228a732dcc47185391b43368457b4ded9f6e3686b8295ea9a53013c8a389231cb623149374d0f90d63d048a987ed2ce615ac007932700821b9c33b453997a2013c4358539005a00ac07b921b296a440c22b87ed04d256b47e64539809e5c5c1d48bd104de013c43587cb276600c48ee8f410a712f465b9804f11c621ac5e892f11266343c3f787ed0cda249c69493769b1324cc5ed8333092e0734694c44d2605343e22189270cde2d82676cd6512463296999955497a319fc5e895ec984b01ec0074bd196e64bc4027886b2ebe454c3f6866d0ce25554a924b73809e258e43586dd128b24c44904891909e494c152889c9057202c6489183064e3c0c3a586168c83213c44b8ff1169914e613088912fad0d460348b6c8387202c6b5404f95f2070c0278aee85574364132c9bf137508b646d8f3a80d71cbc5e18b6d0e99013e57887870386013c3e487c70a1a4b4cb638265045a14e43fb820b0caa2514a8a8b7317a22bd41558607194a20ac1a8802514764e5c4f6837302ce01ac32084a10176133400c896313b90aaea8a872f194a20ac44d82ab0d2e1bd46908ae297a31e1c02781c30f8e4b4cb6382650f9214341168539128a54545b987f704161bcc5e8882b905600949cb889b13da16842ec84a1269627c25e8c72f0a1a23845e849458f0e070c02787c90f8e143496996c7045a1fdc1058b67020e25146128ca5909620ac5e1939711363fbc4f681b70b9e4dd2415c84b17864e5c44d89ed036e15ec41549458e5e1e1c53b8f7f128a29bc3a7889d1e56364413e92472aed251628687870de625144708a68928b1cbc3a79397113a226c4f684cb04fa20ae2d090228a731fdc10586550cfe1ac45c386ab105653ec155853914e50aaea8a820b0556545453b8a6f14ea32fc5348dd71962479444e89ed2c862f2485e90d9205a26ac7ce422d84ca5b1c96981c3009e1f2410587c70f0e08b4a7d9515128a32945908351163d3296a8a88e116e614345e8951506a22bca5e8d515194a2b942328bd096e729dc1a88a74928b013c11681c329f60994b6392d30f8e14343e487870cfe1ac43558af12a2a082c53582ab928a119456c8bd113da36445b98a35147618cc3fc8caf176a34845e48b89248e130c15590fa97a328f459383732f6d251665289ed128a2dcc558963715c52dce1b9806f19e6460c7b5903513c212aa4a2ca2b2c6e28ea116c22d15e114e651c83730cfe1ac45c386ab15c209d4585957f00de33cc8c1861b1ed63c0c265895d192200640b380ba845b09bc0e1804f0f8e08b467687870386013c3e387c925a65b1c132826f045a25143978bd511c2242c5e8914d127617d4285864f0a8608bc29c8b7310964fe454e4539a29a2f549d384410a7125164a28ced8ac6343cbe4494599da251448588e107923d4c9e2884b2cf6362499a4ced91c233b41e493c5266a34a4425967b1b132a741808ef09a5334a453b4ced99da5b6c425967b153a42845594ced97a25ad48a6922a96e729dc51e8b0f15ca2aa41b9863b00de0c0446e897f064a17f42ff81af036e0f544a88b6d12d21a4c30d453997aa48aa116c72f04ca5b1c96981c3009e1f1c28687c904161e1c33f86b10d6a2e1c355827514da36245ea82ef0a72212c6c889ed15b208b44888a6d0b5a33b45768a31153a1b4c0378373205e))) (q (q (ReplayFast.packedGroup 6 0x6c67451a5a34a02cc417955315ee5c1447851a5816620bc41b826f2aa653ec2ce803f007a1f1c3e4804f0f0e325c4a391a5125221042dc85c30b7e19d433e867f0d664e5407192ed02022e7417792130012010c474861d04e6569c2a18237053e0f2446e88f1094a2c8c5558b2915262fac1d7842b16a1469601e8c9729f6246ca9491a4a38342d44748a72a34b325caa9850d11d229acad3966915ee461e47990b507ce46945504c978d4e2f5c32295430c5920be059804f110215a44178e35114b166433a482f8ad2013c44087ec840f21e42258926816702cc0278c9711be229437286e70dba2394103882f107203dc0208455078247749e4953e914b02cc64b804f2382461c10388a52aae249a8e0c04f0166325c99991879172081a8b4c4572ee2003a64bc0b311be013c64b86dd01661efc37386e50d921f044728af7153a3684b0e804105422cec5769705158e2a1486d88f511e210aca414c978166237c0278c97228d453691a86769a1f1a545704c97809e02cc64b84150f82343c86d4bab81ea2eaa87dc58b0cf9436e8d48f07949e37b61b28a84992f013c4988c971266368264bc8e501650a3e2b4828f2c722d92646c5692c4922ee40e953890b324ac5e8428f9bf2454a059caef009e216405986dd11760a3c221914691771b7449988bb0d562f5486191470bda4fa2147c04f10b202cc646828f15e6325c2f787c512661b748a38af7082a1b746298c810cfe1c8c3258e892351325e36e89331bda19fcb9888af0bda179c6c489270cea112c78340b3809e216449980b30886436c1fa94f9192e248a059cc8d0f0e2ccc14794fb21b6238c57980b30f8a2b6454e8a4f14d606d41b8830112fd02ce3c38ad915da2a745638a6b196202ca86dcc8d051e40d45794c8d991a2bba832c415124d33b6b7f8926991b238457b804f10b224cc67690650dca1b9c020961908963232832d7a310822482694c5810506046486b8fa30c12570a676c28f15e52166027885920ca1b9c3728d292c3233b284cc2831f45419602788591a52451c22b93332c32248242cc28f009e24ac498906510b13d4e40189f89e932bbc77ccc811a4e32ec3ff920b0b020f2408c8283077e324412589e70fba436c3f04859809e24ac498828f0f0e21645998f490f8a3d4c57b909929de3be27a9cb2914ea2af47f88c789e935c147a94859809e3d2448e86e70dca24ac45c88c7115a2314694828f0f0e195430388590a1a1f145778af315ee53ecbda8a6a90b353ec5798aef0f0e2bdc137839d1bda216433f854d0b3619ec9d187cb19760f24b318040a143002c2b750998ffe482ca699743270e29ba83ecabd07c253a27a4c04f125624c41478f4920cb23a4579906195de40d6b828dec9fe355645944f49809e24ac3c38d291e920e7414794fb0cea15345798aef10b329ac6f68af711125e7c6938cbb0ffe2ebc905858107d21f8442c81af260d3f8633f97529ea753ec77c972519022b9c56a960b14f2200ca4d4f498cfe013c495828f2ea53c36b928ded1df34ba458d4ded99022bda694c28f009e37b46948ef90dba1aac7a44ef9809e34a47a987c51e1a1b9437388e3153a5c247f08ef915dd3f865218a6500822834a3b845914c13f3e7508a4c9df30c045598a4f07963be27e6cea114b13c360278ded1a520a3ca7d892111623c3454e4f539a5223843c38b33051e53ec7a986c9153a238c5638aef15b22bb45358f0101653d4e0278ded1a5223843c38b33051e53ec7a4867f170e09d44718aef15b22bcc535949b158d3c367a48b8711c620d44708787266624848a388790d6a2e1c020815108b619f459c95a70ade2374006827312120a7c53581a919360c9c5588f0d15713d269998921228e229443c890b11c635dc33a93651e0f572c2b74d2995ee013c1478ded1a521b74acc867f0cee4ccc490914710f25f3a694cd291b413bde22c89229de32ae490f8aa29bdb013c49589311b42013c4958d2995ee0a3c4748cb7a7a20b725f7d5992db253bcaac87ff243e2ac49c38ab68a73566457b428f809e21ac14788b91bf22fbc29c4c9983021ca25f7c04f1b122fbc3728ef0991b248c0274c018722126a5f7cd89124e112cadd95b68a73013c14788b90a7237e407b910310d62e3c490494988aa461a29cc28f103a1fdc29c8af705bb596cb73428f809e21ac16e89331b120a3c4a48b6500822dce49991c092c70f5c8324949809e24cc5f7886b1b121a9c35993952a2232dc2f2967d1b124b0449342dd851e23844b1804f0a720a3c16e89491bda1b9c36e86e517de21ac1378b730f8a010498181cf081a32940078c011e0e5c5a600c40d10d636a44914b738f9617c446882eb008125260278bd105bb0a3c1378539009e21ac4958931118a258c2068b730f960b7437286e7123a4c0c6f68ca52f9201040078949006203d4040862d025e194c064805e9293231c77b825b2e6d0b76462826f009e21ac16e921d16ca19dcbe48d2885bb1e1c4b18b730a72013c49887cb041624ac206828f04de21ac44a86550d664e5413a8f4112925dbc64c8b2316362b045558a7916221cbc1e5836d0602326c64681a9001e5044021824b228e04c420a845b08d611b41d58a931b7e05a40768c0105b9326629c89630cfe5bf24a4c28f272a19fc4b18539009e24ac2068ef70352) (ReplayFast.packedGroup 6 0x3f76ad394e5167229ac7ee8ab288e700f42394fdd879653ec1928ebb0c1b183456c4f5f88b224a275fc45b12512e2e01e800b0aca040433e4b83908647924d8caa3154a2aa45508a9b154e298c42186330ff2336c4488dd7035e52ac5c484c31715019e11a80b300ce237c3e44067846a237c11a80b3009e1f1c033892d0d565d2c861888111063ee433b4067846a013c5c188811106019c497839fabe62492033c04f1706220c440823500ce19dc90e86750ac61f943f5804126ca0e7c47f8924873f03c407d80312382003a033c23511c623840278883110202cc3c3867f170e23f4482890904ea249420a8f5f073e21045518aa515522a8454d8ebf008229f431981312956078c0f2876b00ce173c2d686fe854711ac23682a3026626c27afd34712493ba64978920970708d40278921125223f447d8fdd0cee48745b293650ac65a74b278b82986b160477447cd94e21cbc539475d94e229cc0dc8bc28eaf2acc1b68a6a873f2acc535830119360f2c71d81a9075a0b3499742358166013c3c393270de649bc3ab87cd0a1a08d45968b2315562974594952d10861cdc9698ac106ee0b64838889d1a16529c2bf87fd0b4217644f889f312e22df420d90c4846b08d499380b30eae1f34937804f0f0e239c1cf875d10824d4c7af95e32cb619fc33a86770b7e038c96392b7186a0d4c976958d0236192c39285c92e562c9c52c907115794dee5e58abaa6eb0e0c0524f5f8f0e21049699768986b596caeb95a72bf25a541d7475d924224a449a84152bae30d4b6e439f873e2a945548a47154e4b4c42187fb19ce2a5a3abcaf7046a239c93793270166013c54e8757126a249420a8c3514d51d5e02780b3264e49bc11a87570eba239c7af8a9d081a29ac9ba8a8527b230d29bad35326ea16fc963888d2cd60b0c15e8677053e57ba9bac6750cfe578a7afc921125224d420a8a6b26ea30d618095e31ebe30d29bacaa9154e519c54b5353807a00ec44652d3926a314a966d43711e549be99382350166013c93792d30eae1d7447392cd110601049a291c705fa3a9c206829f0fd65e5433a93530cfa56d40a783532d1d471e49a91c6a5a722042b492352bde19d2937caf7009e4b3444182350eae388c47387c301664c9cbc48041268a00bc2f9850914424d4c3f592d30cee453407d893524dd4b4e966804f046a1d5c99388e71c46220c020867f25a6249449a96fca6a719f4b26966ea5a71134b7e52cd809e08d43ab8e2311ce4c9c49089290fda24d4a9c8a6b0ac615ac9a98aab00824b4c180962d268a05549668b391e820c945a5800ea6a70104b1686770cfe5782711c8811c454d16af793710ce9333602e8ccd0cfa162c33b533591ce59b2995c64f27dd4c9e57b823511ca4b06473965e873f0e7c5528aa910862a9a70bc0f1008117e6af989468a0f17e42838e169ccb1cdc73252358ad2287a87fd52912512e7685a8a9c905f2494164946e846b08d457b43478ad238d211ac04f016608d4492892105920d1c020844d02a24b0433b4347910216fcaa98d170ce908d657b804f173a24d40598347046a48d21a3cb21162a2aeca458aa4846b013c5ce8935068e20bc05987c921fe246c11a50d58082028490942358de6082c32a90d515de220c42087870e5e494c67e876b03aa13b451080410696484ca328235001e069c3f5825f2bde5b4286ad0d5260f2c645518ab91fa22a2a87fc04f173a24d41a3882f01661f2410590fea5d3052c0aa80dea1ff24a437990ff16322a8c55c8fd115164b4ea3f9344a1ff195486ac72f21aa4b4c57a880911164e5c90f90b50b0243fc55852d3a1aa2aa454b8b5d0e5e2aa4977888b11e634a49cb52c18cfe461eae890d591e223d4977880907a22afa132c26505b5325e4788aef10122bd25dec38b037e0cca5cecaf701660d1c57a8aef2e0a34325c9c56317250d1e41780b30f8e013c1a3883704de2e745eb8c97007605444468928973b02cc1a394fb0f8e43545968b2316362ca442196c316222ca458d8b2d2aa6181c28687870caa19fc5ce87db11363cac2cf9063177a436286ac0b3128e0d1caa994fb105e1f1c28687c90f0e435442092c7111a0b1c96086750a9a23a463395a72cd2461ca9552c1aaa6345a8d2c44d12514356059882f009e46944944347905e02cc3e387c9009e435449a86a717ae19d42b192c1068e2c8c58d85350e5e33f464b52c18d4e19d490e8bd70fca1fac1378c9726e203ec474926f801e10348e0c1bd034e08acba3434797ae0d1c29ac15112510d1e32286a7192e23a41a385350a7624a453587f7107e1c9420a8c0d052e0a6c0ae823f06aa42d4a2d8a96a1ab2bdc02780b30f9220bc4a391a521aa2c8458a8aa5101247028cfc2ef092543563c389291082220c020926f243a19dc86a80fb01e2158c3f287eb001e00c40c781bd05de0a7c1e48485080249ecb3c81d52b4e494c3b68b1915462c245458a711bfa567439c9011233e49b2937c9291106010433f8c7d0cfe23d41e4939505de1e1c137974724de1fac14f88e9035259d44458e41154549be47a83c9108219f40a380fb0926003c1c59675096e39042768aa31d7e1daa8d2d32b128d20be57b80b3105e46940278935246b554ca7d961f0cea153491588f315760f44552522b91e635bc3ed884324372aa490f8abe99d3)) (q (ReplayFast.packedGroup 6 0xbfc545573d908a2b8a7b7cf6f162554063bf81fb034a5cf21afcabd06be5402bddcd3115a15ede3c192b70ef95ed62df85bb0ef95ec63bf85c30f055ebe07e81552a354e4e33b867d27265cee2dd854089b313641df83c7052a5ceabcad737147d5e36b3f83bea4230a4490857898e6e1f72bc1c79519cd5dfe2af859aa8bf179c36d88d305e611ecaf7872898b33164a2f8accaeef092c1655501aa022c5aa2fd45f16295dc617b828b052a0efabb7c29b03a15d5e78780308d872e6413182590d855d2e5518aa5155a2aa42878aaaae8f098484087f2ae6f28e451e850f146d586eb0d8abaae5704e4236564dac9a03f4bb89575001d593601d803d2c9957deaa995f716315c962218924ae4306d44bf571580de0ca2b85c02d005620fa1adc35b19f15c26175970183e6091a3c6cb2316361cbc3c64f8b9f160f12b7ac8d511960af417b501785fe405ab75c7ff14e95b9e47a88f31fe21ffca77478d8f1a2f12b71c2eb048d5b760e8960aadb701bc05d56c98052277426756c783aa06a412156c3857e0b141df56b58a92151c2c785f4ad672c245878acb192a2c3297dc7f9176a2f0c126909511b94b5e33e92fb0ced1d76586875d1dae1c127b6c6351ed932ae22792d686af0d5c655569d95162a3c3fc8a90ad2b0a640e9567f853a104ab3ec59709d557de58a8ab914aa2c5ca5bc7952bed1b0e361800ea2770c2c4a8486f84d221bca5b886d008203f41e2913b23b959ee03d809d00bd21be4378267296d047608e8ae0974b20fc9f48ba4a2471e4c8915677a0ee09b2b3ac41f05a211bab36c95b1922005c0d8821caccf1b9cb2fc45712493ca64078f2882cf1a5c0b38700acbb0104b28c4572ca1594eaab9651220701044a4c94901fe440ab28c0fd2aea00ec37391692c9b15ac3ad49499106099c4a4856b0fe9591e58f9639008158fe97893e8ac73115444192d4ac6f108c1ab8fb4ac4b2ba45898b311cd63222b0fc189024a402a08ec11d15d158766fc9520ac37597455c560b8492091415c8208abff19b45c389012ced534690f94d111e157b649e82ed103621bc46655eba3ca32c42aa48bb917651daaf0c01d23e540fe55c903f146d35b64698d6d11994b2622592c8a56b210c95a55dd90862b8aae1c81b2a7130761e58c1cab772e2403555b78b2617d2adac2ef038e4aeaad8c64b02f21c9a70cc64b0bde3862611c5eb18454a9603892a4a1833ac4ad790c116f956be40681b717855636476958c92cf21744b351d9a0124762abfc01b2afd492e3fc924aa1ab50bc86a556f81f655ba85bd0b703a134ce3d78d32a8271bcc72f532382b24c8a8f5c5fb28250fe61fc91ea905720344154f6d86d63db2ac6c6072e0955fe324961aa4430ba4910556f9c465a72a83c7412a0d42de6dc90b6835724340d548918f122242a81c43f2a0551ee01d9666a64700eca3d4715927a4c8a389c7150e2555263c592628cb70c4c32d41e18e76078278ec7151e390a3e372828ea7731e3c9dc55338c4e5c2aa53c737294d5166a2c80daa9471e74a51531f927a4c7a9ccc7b9273127ee01589fa9293220c4a451c78dc6471a302c2ef0c094d5e9ab8b98aa5b1154a3b552b86025942a50d5b524392e360ac8b8ca8071b8ca0150c3870a52827d9c3711f6539b61ce8e6c9d4b24e475242079266081a5bac6dd218515d62ba8b74967f0c4c59f5373807e4dcaa94c8e914d543662ba90d8a3ab051c8ea51d7853a475a95dc391257544d664d836d1e7e0c043c883cb064a01c403491351ec213ce3c8939f00d606bc40584bf19222134279894aaa4b058c38041e1909e07843b65135909e44d43b6551d909a2d328a9c81b22a5544602396a6a9f32c545858b21163e4ad456754d9a9f62372a5ec58d10754ad63fc92b4a96b235470e85f0a9375a2c8cb87f2a2cb11cc494436f86de4592940cb1116122c2ca8e8b12823b4a0456f408d80b6047404654838b32164446a5465940a2a92a2fc79b14a923f647e8aa8a87f2bbc5359437949e40dc57953fb940a298a9fcd6e3165d4fbe596884b16614fa62cc883ea7a7594c58e53cd8b66161c2f953c189922b5a60eca4f1566307453553b38342003a9d3d64715354e8eaa48af8a7434c1453d53818d52156c33a526f962a2c7c5d78b229fbb5cc42f68bc09b134d4c6c443518cea4e0433e4235925e24920c8c07106a1019e059804f046a019c30688df032126c62df856e91fb2c8455f8a91141a296a3aecb0d02d628ea306d0c30d5624b430642ab953a29aca7d8eba832302cc3e48067046a013c3c388fd032224bc155860d8cea16fc9638924855724bc232820b170e539420382ef04ea4d4c4208655153a0aac3fb8925258e0b242df92f5001209cc14f81a915e62bd466d8aee855753ec5798af50fb61f7444e889b0aea167c12782ab05b50646059806724de06440598067046a1ac44718fdd15390646059806711fa4d4c3e481910cee19d42df92c72cce22320c8c33511fa210405987c90416019c11a87870cfe1ac45c3827529ca238ca7d89b115e62bd43068a7114e629a492984c319b61fe40c8875d197a2672306d4fb06023aec559836d0796183419248fd809e08d449088fd0cea1534059806723814cbe5518cdb155149be9378674a64f2bc44218af4a4df15348e0caf317072bd45778b8315e1) (ReplayFast.packedGroup 6 0x43c633b86751252054422e81f721e20102b48c8e10cee038c9b484150896381ca944479842a19d47fc854d0cee1f3c3c3825923722384b2c89472cc6210449490ff089a11e423f94b12a8618b402086530b76035c1178784acc7554cb6287db0e622c645668cc916115966c0997cf124946e644393691242112c4708946842b239410a88e10dce1b9412c8041237219fcaca563b94aa0d9454551b9842a1b9c372887123720104ab286dd12320964b14d80f0042002cc06877d0efe566c33d84b103fe18b408094b111d20e4c329811b01ad46e610a88e10dca1b9c12c91b90cfe0104acac5392acb24cc8e15487ab32559458d51b98dca1b9c02086e50dce521c282821511c2096447487bb10e23f143c295a71d46075460682bf124624cc8dc548791c21b9c12c800b290e5556137949920fe0402a43c6dd042a002c3dd88710dca1b9c73d825911d2521c8e1981f1246393c1628785096a566c33d862d0202194c08d9690a90f1eec47088710dce24cc463891d1d4e50447e287852b4e075415f91b9a372566416e948711de0ceca748cbb21c9504600584b50ef219ec1658101005609c210ac8e504292ee633f86b12821246644391cc842b246436e8b3b0dce1b9412c97b7171e13b45dc88e90efe23840fa955329e2316caa9945729ea4cbc5338a7114ea290c66385d719b6085428e532fa16a2a9c97c932ea9eb596455054579f7a53d459449198d921b7448c867f0d622394a08507dabc641f2a08d55311e241f65968b111a122b5248cc6e50dce0104472825911c2221c36e86e50dce39ec3e795532cca141425a88e9001619ec0718101233a00ac08d8271123210542258a6b1c0f32345ad90b5152d32365558cf1158124664918919128d096612c887b12922e3c64695551b61358eab18cd7a0fa5ce2462c8f515262c6c53c960d2325096612c8871118a60046b1914708ae24842218d371c0e19fc3d98cd70f7623a4908ca6b15de41f457b4b5596aa0102703c6750cee2e6407b83b9077a572c02085bb0ab6515c01893b32821231637286e7118a010466ec4552c05231637386e51cf60964462804111c23594007893301fe480c7c5856f11d238b2462c2591ac621c45c68b8f17ca231c45c88c519ba19cc25a963b078d337613784b70cf6166c3bc80f71c0e00c212cc8e504b2358c908826f1ff2337441b52119ac61f3c12c980124221a9c5eb8675173203f4ae5800f1cf607c444290f0a4230964c0092112b2a1ac46ab888528f24b5aacac2590cee2e6407e88e11aae221473d800ea4230964c008b550082115cb44425991ca1b946b187cf04b25654b328b8e84b31b9c37280411ac61f3c372888703ea0964282878484b31b7422a93d504b2358c3e788870bee599425a867b01ee2384908558f957e2adc6638aaea42320dc4a3859b27920ba4b31803084b34e5435786b10cde0964b0889469ac7358c4729211300258a47fc97ff0eb548466b186e50dce563cbdb4d639ac6600466b983110e234dc49089291266115c02097ff306a23949085835af6a19d2908c041082a19fc9ca92110efe23a453581d503e22bbc83e8a9323622b0283ecc8120f9484600780ff0cfa16cc2dd878104020bc4467829d242160c66b198353061335ec00914508a6221466b8040b06b6004353983517ad60c66b1980130621ac433b98358cea03f4c19d7b5008160c66b194210886358c6ab888530025a240204d3f82ee34faa10cd57110a60044a396670081358e37286e70dba2394a1088711ac60104499892b123a23a4c17d7ed057a0f1c1df80f72cfe38b42f888ceab3b2c6cab1959cb0571e8c3d28a4a9c5f4e54357866f04b20b9c2f88e2f07855086a1088e13056110c36e85f70dce20dcc078b8f301a5fb42cd982da7920efac15c443272a1abc337961104b22e3aa10c8e128413b3e5668b091d9e2952c14cacd1a122c22c13c5d51959508637286e70dba251ca108d629c8b391453e58259d42293ac11c4ff0a81603e37286e7301d60860fa87809ac7358c02051699252054496b867d096a1df28b2c88522c9187e00580ff22d202a45cc861f00bd029e22b80fd014d607e22c93d4ab1309ccac4581da5ea572c87d800ea0f741ecb5a581ba27e0d4ac0cc6e51102323295fc47308ba303495f581784b60b8c16558159ece29e2c09c6e51821604643f91ccb01f1414bdb580daf6a12d4bdb580b8ad64bd2c04c87f0fe92e2e33e867502422e2ac03c4572ff539ee00680410a0a221c73d5805949606d453355018082555c4439500b007221c00784ff0ef9600622a9368afff2214bfec5030ef938be8eb88ce96a738b47178b52aff700ecb3b57f998d60102bfbc28b04d95fd6339855f2c215fce560842315255fc62e085c50ef95eeebdd8ae2acef59dc1e342bd857a0ae43bf57ef95d22cbc5958b1d192a2b5abf6c2bf05861dfabf3d7e714ed5fa6a1f8af4afcf2b9458c8a3d14b60dbc569573dae7a2b92bf2c4c9158d5f860da8a4aafbb098441087eeaf83482cbe057d795a6211456857d19e8e2c72be5c00f0ad638d268cc0ff1a322e62be4c77b119d38b60168e2caf8f2adc54491b114dd43ee2df85bb19a9346687d8d18af8b5edc6068bbb0efd063642291e4814f029c0c6815aaf772c3459397bb162d2d562818b54af833d3456857bd94e2)))) (q (q (q (ReplayFast.packedGroup 6 0x7141244ce38b92338a172c2e50d623c3410a84d700ce1abc9ca867f27e6585c49982f315ee31f4a5a53f385ca1ac4786867f2bc93c3626b82e51e1a4ed43589764a76b110c9084f0d85ca1ac433f88e911ca3c32937d14520ee21e443b94789c5f23d44788c792dd6558a172d3b51c5e0b9449984d70cee48440a893f312414846499892485cb135c33a950b05c933b6703953b11de11ac54b4c8d991a29e264ecac1152629e4555841719190b9647082e509ae19dc07188e911ca327420a8a6b191a381cc1b9598993b08549da82e511ca53ec4708e2f09ae19d42a686771252210443b804124de053c8a58ced193a0d4a676d50915ed3166ad38fb7290e0b7447794e685cb4ed426b867701fa0b94499844319d90b9647293b511c223a426b86751c5e19dc07e80f717320e7410a854d2dfe4514b14841507720ef4020855b2b7200c40c7827505ca0bc40de829f0fee069c0ea97c715ee31648dc514b8f161e5c5664c59a9f62bcc47888f30d32452cab142e5967253ec62c8aef2532484461a91b905ca452e65d87ff175e1f8408c914aac53135c494550b91ca3fe29dac21509ae19d433b8e2f2a1623849da854d11d2239454e8b352aa6598c8d590b515ed4ed62218b9901ee03f4ae5800f0082156c9da550b842a135cb2288e10cee038c33a854d11d22394a858b352c5243fab22c8e11c5e135c33a867701fa01042df8d569c5f135c71788e10896081c33a854d042a23944948b352c532104b314e2f9c5e21e410a80b311c2135c33a803f1c1619dc07188e92a3224a420a82bb14d65866467957b8fee381aa8cc87908aa24a2717c8e111d22acc472955315ee2d6c53547c782c6469a26bc7c7042a02cc36e86e50dce14243e3821501661b7437284d70d5e17c49ca86b30cfe23845c7887905ce38bc46788390a7138be36e86e510f2115471744d78f8e085405986dd0dce1b9426b85098a12010226bc8e509ae32de47088e9196e2bdaa84c8e929f6181cad382dd11ba5bf42c288ef29ce018408b804b0c5a194c05680751306255c40a8807162d539e59c959d064a5baa284c87912660bb46b644d78f8e1b9c37294e70a123c6ca4c920311ca23a407b84b90f8e085405988e10dba1b9c372961915ee135c2f88031171e0b9c46787f723724e5c55c8b5b14e146e6bcf8b1e89af135c716914798b6003a284c8e50dba23a43e382150166238437285090dce58648dc85f125be00acb499146a5bf00c441e80f7119e232c48e83c7056e2e3a8dcc6e70dca38b402090f18dca1b9c62d84551f1603fc87851479ada233c48e967f2ef543c6b2283c09cab0bc4124829b119d316e02082632aae0efa3e3c8e50f8d2ee653983d716452e3671d8a6a8f8f1f1c47488e12aa625be54e957b15ed1f1e36e86c9177208545c687c70dca223416188e12aa62bdc4b788f28f8f248ca7b86e70dca010447086dd128e20dcaa988e9042a1f1ca7d85f70dca142462d8e551f160f1c1e48489090a0afc6dc82411f7323cc23c4e558ce603fc2cd800f27924b7a62dc4b70ce6157c9e483c091732c445559815158111e658d8a79213a297212cc0fb25ad085610a82590d4e1b745eb8b65243a36c40a88505181a4aba12cc8e5042a21ec12c84791b622484a508b45051e1414957877d181a0b143dd88b902a2116c3f7960504be08025a2cb450bf321ec4908db1272a1ac491a96910bf12d166d88b650cee46e4be74479842a21ec12c86e50dce2e3c67a84792aca473cb14887b168a15ac28292af181a0afc8bf88b90fdd2d16c048e55058245fa23cc6e50dce39ec10a887b19ea2e3c12c84770a0a2384005856b2f9619ec0168e6288ef5c8cbdb421591ca11e410a825908ee1a9c47086750a9a43c44928929126224d4b9c4477968a1ac412c86af272a19fc10a84771082221444388710082554c8a3844d1f72316cc1a4fb9906e21041778fb91362003413995092ee53ee6420867d1f725dcc1c59518aee75dccaf1981caee7554caf19772a28f251c49281510cfa1534778447d8f522b3223bcb450d624e5433f8479042a09644908477126611f4474948688fb085423c916904b211f48a35169807a45a223ec92908fa11640fb80410b761e028a3c215125211e412c867d02a2305423ec91908b911de49489212d22251c226847708fa0104bda883725ea00244748273053e06a4af194f2968b11e410a86750a9a23848788929108221c4b318b4518b543c633a97b5228d2d1612c821508f219d44709691106e554c2a6867721e2210444296631f72451c4928947008203c407d8b4530660f24479981c968b2d140075833801a12d42af82730f065654018581d965a1e7458d559585de124c110829ea28f19dc0a897c4a1e319d449490f1089a60ca23cc8e508f1231e5968a5d19ce2b023acc75904dd11e610a825908f221c447091470f76248449988c7117260e433f93952b2a43d4020845d303a23a4ac4c009081a562287ac03d02a2116c96b867d001a12d487a5839882a238433b88e901c629aca438e07191a60de477953b154632ec553583591e25dca23cc47930631ac433f97ffaaa65e1ab48c88726d25966490844b128d11e63e7821504b219d433b854d08f22384aa996912cb224d4878973990823bc6aa996c52ad635bc5d78ef0ad8b2cb459491e51635) (ReplayFast.packedGroup 6 0x52d4a8681d503e61db499791aaaa1b02fc1a99265227e135c96d867aa96b2aac75d8a78a8e32384286860728ae1164b1581ff1f8a532c3bf852f0c59515eaa994570f0e60743bf81f51d19515ead396071695451e594873116352d2eb348b4b0b0215ecaf190b78dfe2c42805c8e101521b9c05f900b0972134caaa800f18d22512805c8e12aa602a48a38e53201611641a9962b03aa07cca7d8b3529e211e46ce932f0ec229d2805c0a911c2554c05f850d0c0e569c85b900b29f62cd4b3488dd094a2bdcaf1956b29ea1a6426689dd15e629ac577888907d200a26cecd9d1645402e47095530dce1b9405f92e30ade12d4b32900aa5c7566c316914d2457003c83a81fb238314bc3bf514d89fe12da85bc02d1cc619ec2a6855f001e42dc8e0514781521b9405f86490c5a566c04392db0c922384aa98837228e15bc018800d096a15042a1801b039e1f24a78878505720afc14f959128ad451e96d86490abe003c71f90b791c2554c0fd877f0f7a402ea7894571d1b4cbc5354e3f9cb615042a1801b0f91382e3f08af29917554cc0e8c8b216a557a645ca770f3a29c25a5d5532cd2237425284cd13ae276c5a595e32ad653d434d896907b20f9c5314b4ba9e62c6ca388a78928b53ec59a966889af1f2400e854481531b9c372804111d2251422a80a927920b96805975681531154491894505ca238437380bf09b6135c33d855f2d5643c41e383c9090a098c15f800f166e35e41a580a91696322a6bcca7514ee374c53c4c8bad060c9417f956b15252cde03e86490c59135e22a8945005e42dc05f84db12460b94a7d88e12aa6135c37386e50ce603fc59b84b721e2003c1e483bb2d3e560ca7884791ba653a259bc4db0b3600b427692e30a5218b40458b3529f62cdc06081d50ede2bc259bd4fb2aa62cdc1df824b1d192cde242848b23f525164708455128e248a172c8e108aa1b9c37280bf1246251c4a28b370ade4f241724b37928e554c01784db216e3c9400780ff18563e2c15f82b7079212146bc8507166e29d453887311f712cde75182bf2aa638f43168061064a23647dc494589a613fc3c284b7057e5fd2283c7bd0481135e47088368877210c3b0889d04fa4d02172d203228d063ea5a8508817f135c17280bf031e21ac4a2418f91ca23a426b80bf05ca1a9c5b286750ac617cc5eb850711c2487407d800f031e594401d914d126a4d1413a813101c61bcc3e88607121a195457b8a9d087638fcb2d443babae0c0464590b52a5654ecb538585055a267cb5d89cf166e0db421d4d9d964229cc5528d9d1629141e47480bf0d4e0b945b2968109ae02fc47086a70cea2f5ca8682e5243a158c0718b65124224a449a841514d655ecb42428f85ba11e205fc8e905ca141c43584d7017e24a210ad21d0cea19dc2b180f11bf258b205fc2e50a0e21ac10a80b3017e0a3c01e84d710b21054a50844d0296054422d81550cee5814705867f10423d04010800f07263a0c03e80d6851f0b94283828f05ca135c2839585017e21ac4948921126648aaac2c2e509ae141c42c8af69c1719f4b028e0b10420bc446740bf85ca135c43597dd017d5436172924d92926064470965ca34b34345664ff993424d02283c8e90a0d2e2e2eb96a922461cbca558f2b0ed60a9464884f112e1141ea8688e10a0e2e2c57b8ff915a6299c54c90b5101223945664ff9a6ce21044728aed15ea175c44d8bb990122bba5c5c2152a1a23845dc4507aa1a141c7fc84d7249a4694020450789ae0b9410a8b650ad22e2c357850697732c845528b23177223cc40488e516293fe626b950d11c2251cac28ecd2dfa19fc7fc8676ab0b493417295d32a1a23844a3924d09ae43fc493845d02a219dc33f9616aa1b493417288e12a1a2204b2e550d89ae23846ab550ba59a2a72926d24d09ae0b9444194b5889624a2a0fc7f72b09493626b82e511061426470941e89af493436e82150dce1b9426b80b30a11135e47482e509ae238457b8a9d15ea29ac85a880911ca2bba9f9cabb1646487c552524d85ca1b9436e924d10d6085447086e711d2440c9f954098fe20a2c46753f381662bdc16e87f700825a2c3f78e0b056e233a926c8e905ca1b9437386dd11c2251c26b968112462bdc915c2dd00821fdca9c4fdf87060d3226bc949171d0b961728fdf09ae48ac103924d10ee01042269210a49b24d449050418c8e4102915c2e509ae3f7c96988e10de6181c32a922b11d22bdc54e8a85249a2c9c53a835d07ae464c85a8285101e5aecaf1524da49a2bda9b3c7910f2e2b4a926ca9d2bc629ac1ae83d7232642d46ee8285100a3e8a915c9352e493f7e47484d705ca1a9c33a8bd71fbe24c4a5a85ed0bce15bc49088792b963fe60a889249fbf135c17288e11fbe1a9c33a854d0de6085430386551ff2191c9158a9d15ee2c9c53a8abd2812401c85a96f9101e5aea915ca9d15ee4fcc39b96f924564d9c402880715660db4b5d4ff989ae1a9c33a8bd7042a3fe4aa18535a6a614d27efcaf3042a135c17288e1249a2bdc35386750a9a2bc4a848fdf11de399457a55099ba62bd2926cbd701fa1a9c33a8931296a17b42f3856f2b96115492654b592622f5c353950d0e52191cbd34ff98d4e23947fc862ca7e72aec590946714e538be6408e2f157149be229926e85cb23a41724f0d85e2)) (q (ReplayFast.packedGroup 6 0x4e5433f850b2f86210459a8d9d0ed61cbc58c8aa31c822c6a5d4c03d0ad24bd25d2c0a9173b6064b2e4b55810202a25a2d6591251135e1ca8240846f23a411b42fd80762524080423780b219dc0548081046e03ecade4237817e016433b82370152020447288e10cea4b6c2b1921d16ca0bf45a28b350a16135c007804101e205440188929037a097c42081a70773075447283459b3a494c57742fd80b219dc054808116ca51e211bc0bf11c219d496d80a9243a2d943249653168a019c0c7c50b0a810206441818e80b301640548b8f110633d202cc8e90dce1b9402080bf01520bf402c88e50772238437386e51106020411b80090016396c1a28459259e25bc4a384d72a1a56dc883496f83e64b3c9328946868b02a4737805f0ce60d14b454237928a398c11b867b0f92007496d8b4b0a892516016802b1c6a20fc2b59390846f398c33d856b0ac6003c01881bd03da5b02040c0a9110602fc17e805911ca0ee447086e70dca188cacd856b0ac64b6c5a585430a82135c11b822f2d82003c04080312ce6605c3fb841514d6112c48fcb9d22ad0ee6324862d2b3615ac96d8e3e868b1fdc4b7425b88b251ca045d68326aa289202cc8e9017e02a443d8b8f07720bf447086e70dca23941a2891f0ce6158c4a2862d00c2022c04080591cfe00c4b39825b053a0a5c5aa84592c552d5659b844b09260b2c0fa8396966f569c59c8a6b153a3e9457b408b8116003c0158ba52c9d2516311922b00be39bc7e281ff2381247eacd87f50c5a0afcbf687bd1c790ee62b5914c868b192459b862d25c6021c2b58563001e00c49f5964f05364bfa17ec6e70dca440c054c0bf01521a9c36e864517ae23944708675106e0d1426d8d5904de00f401f85e30b761c8c3928549126a046c0c2803111d2006c17e97b52cc20ee4ac48100877353ecaa994f1106e0ef41dc829f2bee06a45b5434581521b7435386750a9a02fc47288e117ae191431683452a86471c0a8973912510d1605f80a90d4e1b7432286750c5a2f5c4748fbf123e239447080fd068a2cd4aa98ce90082367c9bf491f8bc616ec48f43458dba2f5c07e80bf0c8a1a9c31688e91f7e19d4c008b55068a15bc2f18501123f1c940678542868b1b74c008ba8815323a405f834509be12e4470891f1aae238405f834509be12e44a280a90cea0d146ac85bb017e2384b1184df106e09bc3be434591ca0d124d8c5bb096a4b5a1a2cd57068a2cd44d886b10cfe02fc28686072bc645021a2c9b10d621abc33f80a9017e0d1433e92db0c3a385c0058baa9c2f26c430e80a9068a19f496d80bf0d621abc33f8e17001a2eae2b78bab2725385e4d8861d01520d1433e92db017e1ac433f800f09fe2eac2a04345817e02a44d886b12d2219fc1a280fb008222149558bab8f7a2eaa1a2c0bf136219c48a68d5701521ac4aa993950cfe0d14007892910822eac0de81f1034e092c4788b29228e1f725d5d553191526c605f80a911c219d42a68d570a1a181c4d894fb166a515c8d58d9d2aa6450485a8aa7265e2aa24d8c0bf015219dc47086751aae5a445d5802f0056385c5aa8041020226c42dd97b5001243fc3c287bd0401385e05486771aae0544494884111c219d42a68e172ad6320cbd1954a975702a433b88e12d2219d474680fb17553a3605f80a90cee2384b4895530cea355c5ab800d224215bcbda87bd1d1a414a890cd57015219d433b88e10a9a00b408081511252210470b956b19062ebcaa54e2b872238aa70bd14728ad2d5e5ab95231c2e00c2787caf1272e2bba73ec4551e1d1b0e36191209aaf23946ab461f817e1924004861e9aaf355c59a8e7d0d62554c33f80bf0a1a181c4789141aaa62ca45968b1116362c8c421889b195e173c2ea9141094213349a589d69aaf39f435895530cfe23c40548e7d0d62355c44288413002554c3578b290082115c07e94210cfa58442a6824b0fbd33a65968b231652210caa98ce90b92226a674d4fb2aa611e45918ce9228139f605486750cee2e6407e88e11aae554c2df947b111a4b1c9bf89250792251c9e4855f001e39f40d488f329e552d653c9193152551eec00804081532394054532f9cca35e63fd8af682c3058474840a98dce1b9402088e90151247e33f95ce815302a444380bf123e21046bc88e10a1a181c32a960328f535e605482c3110e02fc470891f1082143430386551af230aca3d4d798152221c59a94fb017e238442086e70dca14343038655265e12e426984db001e51ec62d83c92792554c3a694cd1af22c5c58c946715714cbe0548887017e2384420850d0c0e1954997947b966a53ecbff96690b0236743b584a1099a275c4f3945728e3169c86c5457aaa61f6cac596c4a65f02a44438b3511c20b0c48f83bf07920f1c07b8673110e53ecaa986e70dca4adc42086551af2402c3b584ed096e003c73e81a91206464c3a797111515402e58a96471df22c8a054d8310151322e478905281531b9c372804111d202a25a5c4b51cb515ee2c0857b0dfd02a605486e70d9202fc286860711c2402c0219471097254cca4c80f500ba4cbcabf8b4b08b251ea5a5ca6d2b4e515c64594fb16954cbeaa994f12aa6533499794c6a8e3402c021800b00122384aa980a90d9202fc2868607166e29b4a3894fb166a396c5a588db2b4e11646ce8923128e) (ReplayFast.packedGroup 6 0x95c0fc83bb03da5594499844b2b0602cca7d88cd0fee23c423c41eda10a0b4c1ca948705ce1f140f681bd04810eee22a95c683f311640fc82ca8153016443c8b730102526407180bf09a6003c02c887909be12e447086e70152394c1dd955518d21364292c45903f20d4a26cd5a7193a46e4acc8aef0f164e5c6938e8711de3a3a1ddd49900b221e405f84df09721b9c37288e108aa316c07b82630792240c26c8f2503f207b46a593af2c2902a6040949901c602fc269800f00b221e426f84b911c21b9c05495332aaa398c634802b02360b4c24f81f903a6069c12593af2a0a0eeca838a712a562a8a1ddcb1b2c1a2e92169c6491c9e081606d91a100360e4a054c0bf0c92016443c86e70dca238422a8c5b01ee098cb3f8413210a136413782e703f207b446783930a6e47ea040c6e70dca0104472805910f22dcc05f8059015219b404080b3272a1acc47086e70caa081404082e70cfe21e444a948705a6127c729825a85a719fca4382a10d92143430383bb14da0e5416981d50772566420a9156893f0e2400d9708877719248428e4f0c5255fc1c980da840b3374054c05910f22dcc02c80bf01a602cc054820500b223842068879017e116449183bb1ca6123612d887487771924316959b010e03045a581f9001e07cc2a081cf0abe22fcba08030840b016405982a111c21b2444a80bf0a1a181c32a95a716720814536839515de2cdc030862d05a607541dd8fb7275e521ca8382dd1d661d2c4778322877721e41758247077214fc48e8d6085a753ecad388dd166e012c5778b3915ee56648dc8eb30f1635cc3b68c350b5e4e7c08b8fa312ae0b4c93f43b9848236e416542fd85d600ac83f88cf0a7e5b740f68246840b192431680612b362d2c2a3801b18b1034e62587b903f6600a054c059017e1b9437380d30c5a123405986491ca618bc22a887911c21b240548f8b20ee0f1c1e48e2d04c636e415f92df06a6172429f83952c1653a41028b09146e327c55c420599760ee2054c0bf01a618b43248e5308aa1b9c37280a92cd621d2054c0bf00b21b9437380d30c5a1234a7d845510f2238432a80a9001e316c13183c909b207b457b93af1e9253a2054c0bf0c920e5433994fb00b202cc22a887911c21b9c372850d0c0e1954006849f096e13b429485310a4a4ebc10280a927160eec2cd82fd0fee3ef4ab18fb8877703dc17280310776592a292ce552db9123643c922b1ce612d404040d381a63efc8d68f8a81a71154470808701a641e47c540d3810e188c03084550dce1b9402c88e1017e195433980810166034c0078e5b18b6151c1e4890300365a7c9d794fb29d20d1477c83b9ac1a52d2069c673001a127c25b84ed29f6115447086e70dca1954069966b01824ebc0ea80a881a713b4a7d8673010e188c03086e72c3e115402c887911c21b9405f850d0c0e195406993af040a341405491fb271614b41a282fd05ca00c41dd975a85fb4ebca7d85730b361fdc17e8478868b5ef4ace42fda9f6533c3a78cd7099a1a6c4ed8ef912d229d40d88a5881a753ec02c80b3010e188c030845511c21b9c37280bf0caa0bac00d91f30bd60b941e489030486075405480d305fa3ef4bde94e685fb1e2c58f87ff1645034e0698d7311e63ef2069c8f3164502a63b7900a8103453462581fb001d016e17596ae80b302a402c86dd0d4e19d42b180bf11ca23845eb8b650c8a034c9ab805b01f618b402084b9110625bc49487f708961164292808081a723a40694081a7e64e5c04040d38152016436e8bd7017e239447086a716ca487417e864501a60104b289345001e4d940a3814f04be36c43928727166a172429b89350c5624a48d08841068a0e6c1dc4345acf207541a240d38152016436e8bd7017e239447086a716ca487417e86450c5a3efc020965102f2471c0a8814f0e4a36c449485c9166a019c420850b0a8e006c06983b9869a3edc47e8f83260d0bf601d8883128a0bf2040d30716350166474805901520ee4246862501022d94b18867692df55bcb399604891b0ee405f805909b6137c05486e50dce17d4020894911062384310862b1c6a19cc02f80911752123404f896f0f925782246c4df11c2188426d85f51cde2bbc59a84b91b3a1cbc67e848d003647ca5d4c5250bf220fc14b8291059607540fa81ff1d462d525cec7a514b52d56ad3833f1c8a2a4a2fcc26f2fda1fba292cc0d2f8a40ec3c2448da72e1d44246960d036a202453b448d94ba202452d43b9817e016426d84d309be12e405485250bf22cd45ce88e10c4a188431580810cea19dc0209651001e2d549b28147029e019c12f8929124a21043f2894720f6123400e83b92cf1123606d8e371c560d54242848d053e06a46ce8ba523322f1c3e6970c974b2c6c7d58a5c973b60645d44b55ad4658122fcc0bf09b6134c26f80a90bf236c443d8b6526ca5f1481d90748a4b02a402c84b9017e137c269823711c2149437386e5001e01049f588830fde1fdc6ce93972aba3ef2292c6e52ca514263fb8f0e846f1b9c372887b20ea2e3c007852518d101664748058831f1cbc57740598152016411b85f90d621abc9ca80bf16aa18745d2800b173a019c28488810bea063a284c0a90a1224a491a95f2974b08dc30e80a900b217e435786b116aa2e9403380bf175217d42a084ed11ca))) (q (q (ReplayFast.packedGroup 6 0x34c359834481a723a405f80d309be12e402c80a70cee020490e886b051e062c01d803f1a261424b42418b807600fcbe28db081a702044a4803b014e19dc90e805910d6081c01f80bf1a26238411c968512521fdc20a891f14d5029e04086e50dce029c069804081eb0bcc46640d380b224cc96440a791d2020402c8b8f014e4e5433689fa814f016405f80d309be12e4147808110d6029c4919539261a1422053c05911c2029c20680bf01a6134c37386e50102344c435862b068a03d40c5829f025e003c33993eb0fe903d602c8081017e344c1a2802b10d6073c06980a709a6137c37386e5051e03d498188cf2d0a1fbc2fc800f03a214dc9548e49013e090cb4c40f580b2020405f8d13068a00ac43581cf01a618ac48e88e1014e103426f828f0fee07e400480f5053e017c0e8867b01220314063809f0fd2092459c82cb03aa2d520fcc0bf09a6016447086e70dca21ac11b800f27d6433c0fc82dc81a71b9c37280590102034c9ca866d13f60102069c6e70dca0104069805911c2029c05f828f010221ac11c839f082a0aec8ab941f11990e7e435892281a71b9c372804100b202fc0408d1301a60d166fc8e5681a71b9c04082390316016443580bf039e247447080a7081a0a3c472829f014a034c1dd8395081a2cdc030812f0ce61fd4b4582bf0fee0ee416ec2dd1f6d0a7e07a8f908473016405f86490c5a021c6fc96732e2d073e46082b70fdd029e37386e5220602064748081017e016414788e1014e137c26d81cf0472189433a42399266588c6ac85e518aa232c179883c839f02fc05384df0102073c11c9623053e19d217ec01b234108e60e780bf014e137c11c829f8cfe0bf211cc0a7039e016447080bf09a6137c25c8081051e19d433b8d590b76038c01f85e5053e44fc1a29661082a3234626823923720e7c015907f01ea233c00782cd05ee07bc1a7835519da29d4538878b1a4d0e7e20a80e309b600c43108a6b077a15221a2c081014e19d46ac81cf08e6598214fc0bf0102029c33a8d5900b2179401f803d0cee038c2dd81cf11c2137c25c828f0c92152400d92ab2cc24ebc20a8a6b2a7a32320e7c0a7010201640e7962310f221dc3ad41cf817e029c26f84b900b22384040828f06b224a422a81cf255602fa0e7caef15ee46e43c59640814f020402c81cf014e24cc14f8877073d0a7e02c825992662482053c8e5014d03ee12c8040814f03ec33f80a705f908e698e9599117108860fb939a81f7029c02c88e1081a073c04080bf051e19d433b829f227e0d1411c8877008203ec0a8892506a60d3445388b5073607bc110919b16ad08e61a280810cee02fc02c828f014e19d414f913f11ca038c47081cf1252105422d8a6b2b9608e402085e50ab616ec0188545077b00741789618847300b4015907f0ade17942dd88cf0a8a08e417b8229069d0d160408677014e239407181cf11c2421c49488412b4e327457797a3151e320c747429f8c9218b414f954302a2249449488b310e24bca053c08100b223949da81cf010202fc02c828f068a0ef4359939524de123426c8877014e010226cc0bf00b20a3c04083bd272a49bc2468345039e23841ac84d8891b016447080bf0c3e123226cd3950cfe0a3c02085e50a4e0bc446787f709b229aa293c01d0a8a140427e800f04ba23141e48d63077e105494c43bd839e020433a867701fa5a3405f8059051e02040e7867701ee03f45cc8675068a23842868607228a4aac4948041082a29ac1de85e50ab656e42dd80310a8a09d400e82f12cf2233c0ea87f709b22bbcbe38af70d361a648dc8d73272e12846e044d995ee46347178abc868b020405f8059051e1924246834501fa115c1ac867d124a26c44598540891b346407f829f0cf90d160408059017e0a3c0e78649091a4e5493786b30cfe23841a2435988ae24a21a2c649031201042f2854b00360d141c980610156036a1a2c34519ae29e4b068a5d06b22a4a246c6750cee03f4020829f8bca5cea0e7c05911c2020410381cf0cfe0a7c472853885fb238429c42d38c923b2214fc059010254620e7c08100b2081c43c803b007e02fc14788e10cea19dc4728929057629ac22c84552732550c3168649072a073c17e92bf020214fc00591a3119d073e59f968e810323a40408625039d02a60548aee84af07d40f6c01b0485020602c86e50dce010443c8b7300b21b943738081008202fc0e784db293203d401882e711c2095c02e80e31e36566c26f84b910f20a3c842862103da0eec26c88791ce6148446787f705ba3272147c7b9016507b626d803105ce137c8d080db2afe14ec293853707263f1446794fb0fee0a3a0e7c8e511d2016437286e7008221e45b980590dca1b9c040804105a6002c66e866f0cfe238436480bf0c3a18a402f81cf14da39bc14f80b31cb607b42a0429f83fe312a0e7c08105a6187400486e50dce01040058cdd00b223849ca867f017e073c0598e5b0a8e006ca4341cf881a0b9c3dc97ed239e073c14f87f719150b4e02c86e50dce010443c8b7305a50eee22c848c85a71b9404086e7008232dc12bc00b00b2238405f80ff240611541e0856f0bd61634b108e2c83db1724acc90b6810323a404040a98f162bc2040c6e70dca010405f808109a6137c02c88e110f2003c054867f0d664e54337862705ce) (ReplayFast.packedGroup 6 0x343457788e72a610d7e49792c881ff016407f807d1292368207fc07d117608e402c80ff16660d7c55988e30d920a8457a8af115da29ac8d7836d07960c0464d8f3f064a01a47b0872f09e50d7e03e894915390a7e89a97e281ff03fc03e88bb129201646d040ff80fa01644a48da104722bd403e8883129203fc22c82c127061adc54e8a8515da0a7c55940ff80fa220c4a486e522fe57fc5768ab3153a0a7c54281ff01fe1e1214fc6e506c6105c60181d5255e03fe3bf80ff09da2bbc6988ac704ef1ef447181ce841b328c1e68e9081ff208c9b08ca50a0901f607f8059166601f422586c915da0834a3b887912660bb40598af704cb233446987f70b920a7a106c05915b22bcc57680ff15e201f423282a10caa2bd49938791252a1d8446f8aef29ca1fe466d926709862274bc4820d04ee173c13295ea824b125424d93c917820a740928410853f23cc38283c91dc103fe02c807d2aca471490240f589861e848c4920a80fb01f402c80f5016603fc14f8da100b22b6454e8ab315e221e449588e31dee29ac54295a70796105c86395f11462293c00d8c9b23620bacb63429f80b201f4a96845501ea19545788af315665c1457b873718f229ac4738aef0f163be207fc05901fe238c59982a10d922bb45598ac72e0a2bdc47a870107c6058c771428fa2962b3c3d18b1481ff0164a9f807d01ea02cc43c86e5125635b415d947681eb016403e86e70dca03d43d98c6b2f8a51dc14788e7300603fc6d0428f81ea239c37286e700fa03d43d9887900b25f14a3b982f1b4103d607a88e300b236845778af300fa1154a3b8059206903d603e86e5053e0a3c635980301fe03d454e83b915dd0b767e68a74839f609453540f598d621e417581f501ea0b7412b82430a0e0e54296845900b6073c46742dd90f236e40e882cb0536247446640ff8016016422a80ff28ee2d4c7c5429f80b201f414f82dd06be1164a3b9705290d0d7e02c82e3068a569c1c9835f077229c455c956d146d0ee65598c1d14d50d7e01080590c9a1b9c37291fb0312046c091802d024e427c33d90a11c9d0d165538aa305cb2a64a9b873119b10b8e5588a9b15be3f3c53442dd88aa51dc475429f8f762462041ce95157101f603e88e7010508568d785d71e02448c278821484df17fc2fe8f031ed625444f0826f09ea173c37f96a90d2625a2137c5d71e025aa464840838106016459986c9166a2bc456c8aed15e62bd49938ab315de539495a91af1a16499c79587f90986173c44e84f505ae515211dc8e715dd020e03e808300b2238c6d042158f8e1c12041c88708aa248c471894680fb2bd45358af300b21b2403e850d01060854559946711be2bda11cc05915b108de1669776842b2ccc59a8af514d62bcc56c8aef040b32bc4448cb109862bc457693271566342c93391af0b9e4d6a041c083110e01f4102936103aa07fcad38b39150a0cec9ec8a9c840b2bd44438a6b15e608143de91cc840b4f8c5774083910e1154491894711be020a0fccaf5014f1e74577408395ea11544438923128e01f40538aed01062bca07ac7bd3041020e02c8ad90d2e1b9c37280832a02600c02180f529c9020ea728455110e248c25c845511fe020c29590f0814f115403e86e70dca029ca8098032fda30aa07aca6b15de2db466d40a780fa221c22a8923128e016459994e509721b243de80bf0dfe1724041c08311f6029a05fcb0d161229bc81b8a5280fb0164364807d017e2a7457a8ab314d62bcc576836d07960c0456c8ac7064a3424305928b15e102fe03e80590d9202fc33f80f511be41f207acb3301021bfc76b80f515ea60a4102873103f108163fc982883f34cb4080cad3190e2c6207ad76715c902fe372888700fa016436480bf128e248cc0f8415058a536c59f87850a0a12d433d80e3191a4e1483e8e0711de375205fc07d017e03d448e88df0dca1b9c23b8505096a002c33d8101233a360c48540bf91be246401086e7110e0164326877f301e1df40ff800b09da02ac1c995352fce0d7c10280be81eb237c37286e71cf6221c03e80590bee1b243e781f503f209bc3c284ed0a0a504425a977f05c619ec018811b01ea0816bdd8e5d15dd07e63e781f5110e1b243fb8d83210a03d416581cf852209c207ac7cf0f0e193459982cd047608f4a1291fb2b1e2bbc3ae8e592fca2b6203ec2a10d92016422a807d1082221c16180f5073a2ccc32a83bf11be0f249e28b3529f653e42b98081156629ac579876d15de1dac1b68ad9226e22248d78c9112f2279c1298e5d0fbe51c472c40f59aea2bda069d367159e1ea4590407d88aa248c4a3807d01072e1c3378ba280fb251c04189470bee115433988fb11be01f4a7b859a817f2b645598ecf192a601466d40a780fa166c339808391fe3e2a040d6b315b901f69e282e480b302fc02c807d0dba24c4bd2407d80b2020443580bf051e073c35993951bf201f449980f480fb073c9ca8059010221ac3598df91e825f0c05380bf1a2601f40fc800f2c5a020c02f8155125101f60e7939500b2020443586b31bf23d04be1867f01a6029c05f88e1249a07e40078929082a052c22d92f71d06192403e820483f3020405f8059051e034c0e7886b272a1acc6fc80410bca15a4a0441cf81022d9406980a700b221ac10a804081a702fc02c80811a26)) (q (ReplayFast.packedGroup 6 0x3fc03e805915b22a1457a8ab315e2238c1b1873714d60bfc79d8345153a237c20b8d671d762bbc88f81e30f1632c465a43459256599c102cba100810046579889501020164599807d040a019c56c8aed153a2a14559932715e209bc183841706c61e4439b8a6b2be25da45e585fd1b5e342c3b092fb1ed6075457789e10392004416691231142173c27a4205912a020402c8b3301fe01f45428af10f22342c3b081d503ca0d142ce82052fc508563c88d0b112a2bbca7287f919b63254261934d087508165598895264e2bc43c88aed00b22b641538daf0e6e4acc527836301fe01f417f8f3b040a12fc10a8aee868b22341ac8040842b016456c83630262058c2108ca30082351c1668097028628c410a8701158e19fc3e181ed17320704adc42a785ae1ff444e428983ca494a040c0ff00fa02044978251924a3044af9408180fa34dc57a8ab311be02020e7c1f72911020604080ff00fa073c1bc836d06ee0a2422d825111c629d2128c05904a2238c753804114e20d1464a8a6685130d54494888500820a24a1e834d0142288a144cea7054e2892128c8e314d1073e02c808106be01f469b80ff0caa073c020845b1252210454e8ad904a20a245868b17077229d4a1e8a591ffa28ec1dec0a11fbd0a260988aed05121e74657926723ca2ed42e790d9049e3dd2144c45b077a29c4a1e8288877b0c041e58ed3207e0a9c52a425188b604c41288af287733a84abe8a5914760a9e0fb946284a324a44208aed04a250f426f8aef149e1fe4673425195de29ac3ce83011e7609420e7c05901020d7c54e8ad911c6073a144c4df15de581ca728a4f19b632c426182d9051206b415341cf95e62bbc64a81cf158e0d160fb946c854f43148ef427d8ffa0b5444e408191be01f469b8af500b20d7c03e8d3715b22bcc0408ab282cb0d8c542408181fe01f48b2804102620204189865502ca2104577879d0ff2336c657926715da22746c685cf04fa0b444ba8959134227bc0dc90d903261f7a0b2c0ff00fa4594020892915de03fc03e8c9502ca2b1a040c05900fa459407f8ad901022104020813114d62acc59c95a71e760a9c88f8af315da029c57787f924ce457444e42a788ee0a9c3ce8251154e105c54742a7a1ca2a2a128c7f924ce222444e82a71d21020602c80ff00fa1954494841508ba04c40408165a1ea1ef48b4408195b20f340408251077205941058ed306890ee653394c9099229c2128c3b9157905965798b392b4e3cec88f8165077a38ec1e58c9b05a20eb41928e9104a201a425f80ed108e2644933910c86bf237c1af45078f521eac525435f86be115c07f934911c601f469b835f08ae141c28497e88a6f200c88e874e8a4f094c3f0450981fe1ef4955450780b201f469b8ad929ca5f9457744f389be2e7458c44df8f56411a23ec4c929c90d7e03e892901fe5a249a44239879a2c643d18ad2841b2b745ac8b0883172a6c3198aa081ff083402c823901fe01f40c5420d80fa083444180ff1689083611c80ff00b201f4106426587a250c2106d2050317081c6d040ff80fa08e420680ff110601640c588df166a2b645768af5153a0d7c5598f5f150a2bbc5788363082e0c1c19d820d04ca11f226cc40f25b60eec99c854084cb220c494892105820994a9c447d8076602c007420d882e1cbc1b1803b007e4facb2793830fee041c6a8874f0996447489a8ff912d1062e03e840d01fe220c7af835f04724da40c582c5058252843c293830fde041c3fb8787054200fc5768af5153a2acc542850506c61ef45278bf705b208346a9447795422a2420b8ab6879b1e7423e43bd82ca0ee46788a67192a29c21dccaaf192a2ae20b2ca99192a2a8a07fc239007600fc03e805915b22bb45798af5153a03fc57887910ec207540b284591a362acc13783fb14d509be39b913482cb2bc45798af50f22016456c8737264e195454283071b5e44cc46e85fd12a227ac46f83b880233dac4f0824104860e3c008801f146214340b284ab04dd0ee657a8af10f224c9c5778b8324ce167caf540ff953a2bcc02c8ad9007600fc9b48887238a105422c82c515662a1407f8363060e4f5cb038aef0f3a1fe466d8caf223a132c2618c0325ae491c0718cbd075e0f3c648423980fa115411c8879125108e611c894900b2481211cc45500fa252401d803f08ee103426c8239228a210495b82c307720f1c94983c906aa2bb4150803b007e2bcc5598af52cd65a94527816902c60ef4bc1423980fa0f3423b8b390472600420684d915da25245798a6b15662bd4542932705fe3cec7b082058f2218cc3fc8c9524ce01ac10286f51711136603e980115e112365858791161d11de22a8234885726140dc440d90f22e7a1fdc3fb199a0d4a1fdc34b26ea0d4a1e6c3fb07710ef683887fd1d210eee96d948487731b0c73e8b86872b469c5be83cd08d50e4e1e68b7c81ff002c07f878484cb4e0c48093f681ff12d497a40b385b24a9a03ec6e70dca010403e88831292016407f835f016644e4099d70515ee2bd468692c115dd02ce03e894900b20e4c07f835f08962ccc44182a10d922bb454e970515ee2a1409980b315e904ce1838d8111e2402437f87010fee3a443f7842b0266092c1da40b392660bb40598264872703fcab2805900fa0d7c4a4823915da2a7457a970515ee) (ReplayFast.packedGroup 6 0x402491d8809008204c457782e3131a25e44738a6b064a0c8c0348f7701da5a9a02cc0110dba115c02c804108b614e41b6837914d20ef4517453980b20044379865517d2487c804858510123e8c56f8ddd11ce29a222bc8831ebd0a9e00886dd12920a9a151c0111262081c57a8011126a24b4b29865504cb1f4457b8a85156609941b18a9d07a2105c8048d671966490c1d683af033201341514265860e2a7207ac7fb196203d472c420795e6187400886dd08ae081cc0980670c52189c22b82070c3a14e457a85f704ca535a314c457040e187454e853915660f4499995088c4f21dca2f892684cb23b433f88e724a1081e10382650022189602091c71565099629c861d08ae081c13283b987720102132ca9d150a0c1c20b80110dba099230ecaf3040e14e422b861d2cce01049998af48c43201440389688c3b599c30e80408c3f114c492461d80221b7463a867f29a9115e5798457002224d44988539153a4fb4559460d94920dec51545f98ff6469c4b888492872227c3d4906c88af115c579453f901e437222bc53908ae00444988af10bf22bd222bc45715e514ee476925088af004422b859d073a24d449885390de6195429d8ab315ea1fec47983e10476519c63a8dd30ff61cc43ce8cdb192a396499e8d288a77221400886dd125210548a2893512621bcc02c865515ca2ac454187fb06c623cc47c900707c229a463a8fa30b0232bc4738ade88af081c02080fd08ae004436e951a8a73103457b8539040e010400886dd0d562dd42df86748a73004436e892509b31aac9b2440d802224b457b43fb80221b745ba82c91249081e00886dd07f614fc00886dd07f6103429c853b00ce183426c820715e9136647684d910f2249c15d88cd0fee542a306c3fb00221b7420688ed0a72225426c844b124917e63fd80110dba31d4bbc8e648bef5a846e9440d881a2bda29fc03f105e3d7a29dc8871241103600886dd16ea1034443860c8a730fec00886dd08aa24921fdc011125a24d4498853b0a720fec57b8af515e61fecb2d96e887f7004436e8f5f058e116401d803f07f514ee008892d126a24c426c8539802224b44988af515e62bdc00886dd18ea374c33f83c90d8514267e88ae489b32a7457a8ab315ee3f44542447782ee300221dc2f525750ee63738d5e875721e477b43a581fa4b5a1afc831119d0d665738ae51a1a2b7a137c77d03e21f3a11ac7b30ef904ce166846e81ff53bcae8407d95522a8c55596d91a190046137801100b208d407f914900fa11246d0407d81fe004403e826f1102248402c823506b224cc099423b847629aa1acc47322910d460768193076503fe07f8059046a09bc99a42e3a0122fe48ec429f9252445449240ff80b208d413780ff1b4257cc02c801104de08d46d0807d053e5c1464b8af68513213c144429f92665a6a13bc1a5040108d6008823504ee208c711427780fa0044137823511c62204774892908e6216402c829f00ce09dc5768a9d15ea2acc5778a6b15e21cbc89a429f80fa0044137823511c6220477485691252248420a8e1b0fea240454e8ab314d6092ca8f83010796038c1d5427795622a6c20a8a6905c60d7c13b836d06020f2c71d81a907120c9423682cd04820924030815d0692006c326945884ef2b745588a691ece28ba11ac8df00b22b64008807d10b22bd407f823506b22bc43c88d1b0082116c494884104de019c5598aed15de1cbc929876b03aa13b41a9834b012202841a8864f14624b6c2078fe50a8229aca3e8381149d08d646f826f153a2a1418380ff008204c402c8ad9002201f442c8af515da2ccc577827700ce2bc411a8415089a421ca5090db1566142c1b18d67074a2b1c26c867c846b2bbc03e801104de2bb407f8041150a016442c8af504ee2bc43978a9d15b208d414f8ab2874b1e7469884c909e21da49d494c5171509de54e83071b6221ec22694a115660d8c6b381d50f0a1dfc13b850486bf2a6c5588c9b14d10d66a378db084df004403e805904de594c440856916c619f497880f7172600c2153c45322925934020426f802203fc03e826f0082115c153426f910209bc49042a7a29224a4869804084df15a45b197cd120209843f8408196522fb4596401180b200440408ad915da2bdc5798a9d1f0229ac473906084b34aec0d0820881030204008807d00b2110c9089204849f2a141ae8a6a849b252c4a88c91132209341e9821581da0eca102c87104b1032e22d83bc810301640088ad915da5c1457b8ab315e631e453593870475004607f807d002224bc0408af5124a113410240818102016403e80110196237ca7d8d1b125e03fc44a8d890082167456c8a8515e62bc457794e5153a085466d835d1e7a44cc5b640cb925e5c92008c01101fe01f40658af522aa2e84a3740cb80220cd4040805901fe01f432a889501962b645768ab315e64c9c5788a9d04de1e44535876106b21674473879115e60a9c39b889515de53943fc8cdb09865e0c9239095049d0d664468ebf0081093e46e830f061a3fcc187830d129a001c4d289ef1952093c1d28edf03cd032e44a8011010203fc03e8059228a114c420888d0b8616e44718a6b15b22bb45598af315e21e445f581d525260d4c0488fe514620e2406580cd287e293ca3e85490eb2150a1a2c28d04d9004657980110102)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec62880ab0112238c08e852b02ee030c00784ff096a181402090b323e6582c47381c5006217ac42c4605809e19d496e91f28a57181408e801b015614ac027862705de00c42ef855b2c4e152a313c60500ce006c1c880dd009e01ec05582472576068400781c509fa525401846058156006c3de85010a92177c0188543838a0bbc95d452b91c6019c00d839101ba01ec0448c51041214ac47388588a570e4400d82f50bca091c95d8549034213f400742098f861f1442c411d91c6019c715815d00360e4406e808900c23144364811d1d361f0c3e287bd009e2ccc0e4840f0e023744573411d80ce38ac0bb801b18a202f2061c1bf13fa010205ec6eb00221bba055c391010a027e0be8e12813b181401840678722019c05080ab010a02f44718209013a178c2f48041088a047204ec0c3013e019c47182090f8a1f0c04e86dd2676112437090d4841302ac03088e9013a027c02787c50f860822055c8e9013a027c02787c50f86030c1c880ab1c25019e474809d013e013c3e287c301860e4400d806723f602ae0c188e310b1013e008804e80cf027c3e194b10f8a02740618391003600f401d815502ee055c7098061010a047401780ab0a56142c25a854300ce35f499d86dc80cf2b64033875b17e21b02033cb330cfe019ca4b86148a87055c39286268157055408e80610f8a1f0c05594cb09a2150c2f485910b0e189eb6888e304132ccc24840ab82aa04740ab87c30f8a003447180ab166608242a192db0b225b44248c1c915b2103ea4b87610c29082600684b9081e3184b688ad91666525c30b41c9961e2c445848dd11a1902ae2f4854318c21c9204fc09d0186006c04f803d02ee239c93c80ab001a4b12055c0c30722027c0bb8e13013a028400d83312c15027e04e80c30722006c0558e130eb2239c0e480411d3613f42e186c30012027c4718209048e0bd4248847b080b249c36e41c981861d6404e839100360ba495d8247037e07cc31340ab813a030c1c8801b00f6021405e866f299607242a384fd008202ac1a4c2e92e010726a6584d1178200c41778348813b030c1c8801b0f7a21d404e80410a021d642a4807b0b723054055409d8f7a0e4400d9493018602740aa8177001e384c27f80850a92151c2c7811d9782467c01840c38722006c08e87bd2926030c01e87fd105e2f02061c01b072204743de88750392030c06486490c96010428084051782227c3f88332913f2f043de8875008214044738c6f0156002c47184e9093a15142f2893e880b04743de801b080a1da243ac1f505d2091a417c09d001e13fca4a47fd818604743de83910036524c06483330eba010404e8155001e124c27f87f1843e1e0a3b4c5010a47177c2a244058186047447381c90f7a0e4400d94930192192432584d10a461654007853900ba238c20283330eba0104bd8877d043e21ccbb64405881e0f2433d86e483931924061864b072200440e487690665072608e87bd0722006ca4986490c9606a40e487fd0792101441782e9043e1fc2417c0110f7a091c0fa8875089a055ca208db1105d21d6a1192aa905f50b4a7947fd823a1ef41c8801b292603243ae87f1043e1274249891b089a4aaa3f8d39b008202748e4800e823b04741c8864b0186192406488e70fe220bc49787fd0022216657b88499ba2325a417c7fd066607140d48bbd0022127424b82e90886113422480412962238c360812f0062177c417861d8c3a53ca417ce751102157497585c68ffb24cc5ed47f1823a0044324864b0ed30f2420286e5a85a2bda08ec3910186239c324864b0dca1da419983c9080a0474940912b15ed1da637281c911c61b72372c0c90722006c17a87c525724aec0d08349178206fc0e48769001e238c26886dd00361f142f586e50a891da60e483910036027c47186dd0f8a17ac37281bf039215142cb88e30dba0bd44678247058e08223b0cdd10d022c121a4c75d048e124c1a482088ebb00fc01d82e9048e303424947598722006c70985490a8e05f42c786e79782523c01846e58722006c3728247257606843138e37013e07cc02084fd0d85189e104803f0076189a372c2f511c6239c36ed36f15f11b0e007866f815619b60df81ef048918a625c840f0b2e4de446a8b351e85189e2858625801602aa30ecdd124a117de6e88af68b3f05542314539813a05dc6db406386e60c1403144d9a41606bc4448731190232ec61a831707d223744b48efb1f4510362dc85c50e550fee024811516dd0ee653e90b514c10d1e3988cee826b04dc09a833c854f2bd4364901f01950a8e2cf87da840f5f449e940cb80222be202ccae927822c72008c20700221b7402c92cb040e016406580110dba2f4457a42659042391c466423b852e0a7424c40cb840e016432a80110476032c15382a304ca4b2431242a7819608ec232865504ca0a8e96783b88477594c065c0110dba0fec492804109b2004202cc011126a2acc1038059081a032c151921e8197081c02c80cb081a08ec5318b5b05471fdc711423b80221b744409381125a24c44738346819715a444080110dba2edcbb5867d2f86560202cc01112622bd400889351566004410382a3125a0a9c54e840d00b20c0490f88090475016600886dd08ae01641b68379008229ac0658a3080b301641e880110dba115c3e88655243e) (ReplayFast.packedGroup 6 0x2c1a5c5c7290e4e17bc3284b8792762f5424b4b8390e624cc6a792750b7a553ca078bb096eb14047394b738afa354a5b2c01115d52d8e5188a4f158e2b641b78aee96b3125c24d89732d792d5e49a91c296ab2b7c3ce8ae489af07b426b4b5385160be25a5cfe315392126325801b10912d160d7800123060c8c08a8ec08443116422d822100811f5647887d50cc52cfe48882b512292cde1c88bf2960b010437092ca93fb226423849fbabba2b924d8c47312461714492496f899228b24a4ce9b2d69251656687f915a1247e6dd8ade8bf332ec64081190ff2363442385f8923b1a7448dc80511e1246629f8b7c920306cc86b48ff864e0c8c08a8287139523f62bd861291f30774462cc2710be16b43b848bb887a0d4a45cc7b70f0522d60d78efb11b922ce8768a02914f0a2c12148a592ce244c48884330da225c244fcf4f1f921c0242cc6852e99215e3458d2e909317bc3e28548905f0bd43e28d988ffb021c0bf80d88fe300ac13093828fb717ec8c047618d7236b23adcae90d2a2cc23acc06d0c290616391872b024e0612377c0610112185457445518aa2215c3ed40fb8bf6449c4788613050e04542c18c9112ae00a44c189dd14261d643ad807306321bbc07d88dc8eb7000c02492328eb317ec3098583099212ec40b86ef00e6012402388dd0faa47aa377c6130b062e24068894a8ddb000c02391eb20be1bae2d4855687270f3c1c946c3a73a0102360caed15ee1a14575466f8b7a030a314d5731525083e10783408c4f2be430ec0110a71163e53f91e91525150e1e283bf02a2441229cd49715b114ae7b28e6d2b9914a66018a9c8a4739ac59844fda24a124630b847795aa132458d44758bda5bd2202cac10d162ac21ddc2bd18bd0a660ee84f1109a1dc2146c1f324c9096683b92d107810826405924e83a301bc31c8616823b0bfc5df410591ba3ebc195830512960f7c64840fba1261cf440b40d19f5e0c0c69288168187055c05e40ab982a2d0c2238bba811f13fc26a854480cf006c1c8887500be0bd4a4e92bb008205dc033802b05360a3414c81c72b2a12749748155089a24e449e864901ae023c055877b0a523952055c00b02b2105478c962501f63a7c48a40678036017c17a8391293a4aec0f8806702ee31bc43a803103a202ac9d984ff09aa15140618477093a055409480d6818722cca4840ab872201e429c4067805a00bc2f581d109ba20e4be4854480bf0e4400d80670d82017c3de88752926030c01880ab05ea527495d80d1008205dc06b807b041213fc9d940d18bd61da44398597119d02ae36080c30062006c02f87bd072221d4082807b0a7201043b4859501a206a405586490c96140447383bb11c65fc43be867510fa1872082c6c1018600c402f839100361ef4a49811d2026017c1c8801b0f7a524c00780ab0036017c3de86490c96239c1dd914c8187017c3de854280bf238c05586c10c92192c31780670722006c061806111ce1b9c6db815d02ee11d424880d1035213f417a92b903aa101402f8af70a46041460b96c304b1148e2f5800b0a461b2496c85450a165aac2e188a5119d148e291858f0f1614aa291c52b0a46163e58494ef0e0114aeb8387011615148e9298bc3108247e227ecaf711ce14ac47380ab0c961924424447591ce02ac324864b08ea12463e2804f10b111d60338391018601846db81770d821b9c00d80d1037e11d412382e9001e11fe268847f008111d60338391018601846db81770d821b9c00d800f09a211d4606847f89fa148a23ac00f0156192c0338391018601846db817701a2087c20284750d821b9c3248bdd092a096449f82c70dda08242f588cf096a1fdc2cc867515ee374447844758156192c0338c1f04b200fc16382c5017a24a2202c0c300c2034410f8067072236dc0bb86c10dce239c055864b08ea122c5ee8259007e0b1c05e8dcf0809034603383911b6e0ccc24392ba818702ac324864b0c5e0e4406184ed11ce163c17a92b903aa2bc46b98aee8187239c055847f01a201ec360866f018600fc324864b0c5e019c1c8801b0922189c12382592576068460f832f041224fc661447f8d8219bc061803f01561924325862f00ce0e4400d88e70dce36dc2488627005e177c1238259257615145ee9419034211fc31446c180ce0e44042817d1b6d19be473806700360e440bb80d7007602ac324864b0c5e124431392bb04b20cbc2238d3e8c4f0bd42c742598722006c12c8246818702ac324864b0c5e0e4400d80c300f6010447386e705d2189c248c7c5009e1242313c247256e163c2f588cf0b2e15122c7c4910a57004436e40c38a56030c027804100ce006c1c880d705d21d7419792ba818702ac324864b0c5e030c3e187c50921030e00d8391018602ac324864b0c5e0824473849084130e4400d8f0d041200c2295c01b0722030c05586490c9618bc06888e70dce14ac24887c5041114ae32580bd0c92006c02782090776003c26886750b221512104c01b0bd6151408ec4d1001d02ae03383910036037462880ab0112238c295811d0c4e0824027858e8c4f14ac0338e2b02ee006c1c887bd0c0b21d402042098412163e8f985472d6a163c7868030823b019c00d839101ba01ec08e8e2b02ee14ac06188e3011202ac628800f09fe12d4302820900ce38ac00d839101ba)) (q (ReplayFast.packedGroup 6 0x405272ac6812a49394e2fd901c88070e2c2014e4f807e00ec05e8456991b24d49678c8c968f006c5a34d63afe62cc2582cd6314c1116e967845b160939264258cf69b4312746d084969c8b5b6490f94d115611d6e3ad8b129c8325c41714e3f96624fbc4894e07b022381a5ddd5ef177538f62be889a9c5f24447cd89128b4316843b8482390462bda711c4d53045385e0c1864b0e49381e020887d2555375646d919480bb10f486689e907ea540c24a849712e62d4c1458031182e49ec02e800f04da475441497df194936ee1a582b91919182646b88f10c121d326d6c599092e125409382970061245e2198deb122d368615d94289b3b2cbc0088b029b1300cc01a88629b07110c24b440f95ca2c0c5968b0f0d0a03ec20744038806124a6bac1592f890226044908e9ae32c2c7b88b129acf2ecc3c04d6394ca108c53d488d88a6187c49185c526a622349c782c320ce0f1c1ff805d0205357eb0d8ac09aaf5e545204d4b90224242698ca3f162231fc5734d2995622adc63f8a2a91032204b404d1996122c343fc8b0e996f29dc65b8a70892312445744d138b7a1fb2685cae12f122b8a682c2c11f8a49a4c044cfda2fe21ec6a78159017a26c473a85c119a9074651184c903a133d66b8804099db4e9c5744ce7807a00ec44943aba136339c1d5946e99d3291c1808a4299cf51dc628915499bb248c0ac892099af113424c4ccd82420f02661caad060229ea051c0a3001d32de5338c9514d126fe2d48253136626fc01c86d70ae932d60c1893d093932ce1d58c8c99470bb4225849a8913233c24488ca866316648eb8330993f31344914c9d8926327414583be993b0be464cc2b7077d101e6be84072651325e176949e991b314c8e393c29917060c641c64b0e5931ae39d88dd03361dba4b7c96f145d316e5698ad12de238a20b0c70102c21bfa62cc93b121531560ac80bc80ff01fc0074c518dc24f3a626c5c50179312e24b849d05760be25f6c5c102ae01025decb310a4623ca457c38928c101de05c80bb008a01da456c8af115a1cb40a6872297774dc47e54369a2ea0c9c8c1832b060a0f7c845410586d206d43c7872f1a061d448ba83270b06130c46d8104905718ec0378373101a2eec30b8c2f11b620aa5ddc06f06e6460c3a58063065604648454b07829605241a94ac98f1221349d2889a92334cfc91d8918898325342608b7c94431fbc2df87f2914f1fbc3fa858d0ad9215e1c28c168eef113c8884775807a00fc22f44918d022c1a1e1c31b0c310d6e1e283bf02a21182198c3c12efa048401842cb85fe0d6a148c269078909ae430842f122508f649e8c9884671ce4775422f837a229cb3c422b89fe134c2a041fb808207ec9f5887f059508a60a48724843f28f431d8ae4834f0a6c0e640d595b218dc563407b91c63134840805f11d2087c030807b0456035400781f1037e069c14887e904d220fc9f4959b0b2614142e0822f045218bc3bb8b3a845f14e46a789350c6208bc11942298a7208a411940d5843e0cc406a422f8a7217dc318822f06b108c60ab91fa8453215c1178ac881ab08ac28184b5043e238c626908100be23a41c58229108221ec43f87750ef60104122824102ee0354177883f27d2164c7e582310d921c9474f42318a723142114c38b0456140c5fb84b5001a087c03088e3189a420402f88e904521dfc71a87f5143e166462d8c4b05d208f4020826b02ee3f2c56c83c10a7208c2114c22b0a0607d4020817717ee12d4006821f00c2238c626908100be23a41c58e350fea287c2cc8c5b1ed23f2c2498ad9078214e41148231a962037c3178233045f185c89283c28457087c03d88e900be238c62690812cfa08ac43e878503e2003c2b384b68457087c03d806111d2017c4718c4d210259f41c587f704621df43c281f503e208bc007822b00824ba45108441089a18bc29c823310ae1244564cae515b61f9e8228a9a892314e411986172f0e1a2c1e1cac915f908ce2488ae68463087c474805f11c63134840967d0fca1f9c03d8331096e003c0f881a6844b11041df421f87160ccc10f81770462511c1124231843e05dc0c1838b11c63134373858d066606a4840938927d223a402f87f7046200fc2e095bd0bee23c462c4231977a0e2c0208c6b05d2125449f80bd1b61087e1c588e3189a1b9c2c68333035242049c493e911d2017cb3e87f717760ba4119821f04621dfcbd880d710f61f9c02096d102aa053c1e1853918b22fb442b4bbb87160ccc0d48bbd00be124c5dd8c5518d600fc43e87f526ee2b64ad68c8318b108963be82250f09320ebc3868b15d531ae62d9809008131560a8967a97770e2c2498415066606a45de805f001e12dc2818c5918b61fd44208bbb26be14e443d8c5498b757ec9bb4c5995aa2c6c573981d1e993156489885698a358244888857960e2ba456b805910ad3136016802b08060214a54883e9897124c067823e845707d41158d3f008130ae52083671529307648a96f315393006548836714792fe63dd82f504812fdea24943c97db2fb457b4bf395ee2be45f6ca9d24822bd25ebc8f116612f46434881f119e2ede2c387ec975703c433d4ba98d162ba25d2d10115d12e8e40f85ed11952e769e4844109312e660c18b98905704644154b998c9638aa5c9c1f70f763b725c7cae90d16) (ReplayFast.packedGroup 6 0xc946ee90032366065c4b491b50e7a1f5c1d99065808e254255ad1f907ae23d485a85850fee4754498801106022ad446e91fb239a2af43f7824b240641941d652038602475449890b523f247ec46e8c512406248a8e6c73f100e4732901c7f7082a5e4ca9c87d7157947ee435887126f62af28fccab307ae23d485a858523aa1bcc180836d19360c946ee82850c163e8c8ec8968824b1254a578124a3cb2b7c3458afc831f063c57851b1926232ca580c92327ce2482371d1d500220f5c18091b123f24f445808b1723ca258c47b8bc714b21a3c34881b712d24764a6c87bb0dc640ea8fcd1d5237324c48dc51e98d162b7a8f2c93123ca0dcc0c18a3aa3cb0dc41ae8373149e2a3c51d8449166d46c63a091d51262225400883d711ca46e4659915716022a3c57188f706ba17ec79e973f178e28ec1428183236a46c42bc86130cc6559c3648c4ea3bf189c46e51cd9dda1f5c8e651d98cbe3bec0c9952aa3ab23b400883d70d8223d28e6cec3076522d61eb830106da326c8d988b4a3930a14a2187449aeb5fc46ba51c3806603b28dcd1c71bfe4b2481f4f8d8f76479a3a2c7451f19129e8ba8c78894b129425351b18b06160447b51ad85da24f40c18cb50936475ca2551ab805e00ac36251a396fa15e42c190e70c31073619988e7039946863198b890c264a94845519d871244fa4dec9bd0081466e54a836514bd46663d9804ea32b0c646ea518d81fa2e5a8c0c7bb009d173e2e786cb0dfd45f67ef8616a2eb19fc3164e558d9e39522d3c4f50b4e16b433151698e6a474a8b3cf412115070e0e18dd6a2cb032c24849cd92ae25a44c989510946439a059c1b50f560dc405990d304fe424cb3640b392da25a44e6895f01660fb25d5c12d02522eac2b595d4a2bf5c3cb7d834ca2bb1a9c07e86df0ced42164029084a2af2c043458ae2a29717a426e854a9a9b35345275149a1aa1fba8a0c9e70aae47aa89bccef1529150e0bd8b9c858b0efc2a1835b058a1dfa89acb79077d44ae01f803b0de1448601f803b017a600288ac42702be516a888cc17198f44fca2847ad8f5a0b544088cc6a2174fbc591510595122c4c7b78b5ea2075124b878040a1eb21a43f750f189861d42864c07f2ba9400e1f3900320d531b63de8c6c9def11241c381831e7e125c14a82f921923bda872cf910e3325c487987189f7f3efc12c50dd80ea0004a8850db8f7a305286ad7ed262a233a869c80d16d5433e628965f008143063488968a16f213ca8e44559246248422a8c50a167248477b8c50a14b51ac66e8ef70081428634580fa9c330b344684089871e0222336c01b0cda17bc3258e190a9612c461285cd01b9427e3b782b30ed5426e213972aa12b119c06e5087927a0bd483d5085900e34845e49043199541f635d91d0a0f717bc9984def8d2237ba83cc5e71ccd41d64988d65207f314449048b782f624f445b85ed17391b8e371903e9eeb3dd42ab506d8bf6418626491668f031eec0fb8780a08f31843914e679266399a449c8cd1c3a224a81dc93d1766457c81d503f889a510281dcbb300820bb44664d258612349281bc1bf17f140d69e88af6a03f192c8db501d927a2f0424b8495030240561798030a0273144493500b8f7217944654ffd926621c49394ff987f20dfc21e8c1716c23fce7f9814f00113fceb6f814f001531ee49a8c7a99af05ec66b4fe58dfe1c042bf8cac984f324410481b70ea9217e613885f2215116e22d89229fc74af41a545d18f7a013a260c0270b0a15f42608f210ba13f7e26487a30c6e235c3a88c87036a06dc0d78f0312b632442c2857f0c36147c03780149f9f04e40b84fcd86ba0bfc8764fbd90be2f327dcc8691dba09947b44fb78f760bd48f388cf127a38327d2c6470c593e4636b92569eef1cbc46e888b062e23ca7b8c183127a2cda6cbc7472149304644d88a310a2365a5abc93516ae30427b3c9332aca21c4a0b92aa9ecb07dc913838525793d86345918699fb45fc2248cfc9ebf16f462a4f498842057c2374f4382aa02925cac795172a236467b4f41835e3a547d74f3f83060e1c24d4c1198a230448e380409e371f146b0445d875621ac40e917d2a72337422e4eaf986a3aba632c1f706a530e62d882a912e11e7e3cf880d03663d3201ac5fb0cca198c37680eb006a155a5d6c2f51266112460f883518720524a1a483588920e1424a482d85ea17bc3e2882f11aa20744168835180a319411e81810b8a3cdc5d684989e1f1e8c72c4f018e622daa48ed23b123a32441888ef9a1e6244a775d0e92a922dfa774c80d07ba06dc8358b6a9dc7214c770c42512253b5e6d28aa89d9f1b4c09c87009d931b4c90b40ab8f6e02ac9134ec1a1ae3afe08a861a81f703ec8924eb3860a01a41934e9591ae236c4bf4e9199e63a3e46c882b21393a364968e8788b64b3c628892489833dcc3a7874d035e1302741c935191539fe0bd87289cfb2c442eb8b2c8f131e248604e4591da3912446c01111192fbe4768bee95931cbc564453582a614d2729c6371ca5154639b8550986718f4619463581f25fea0b3c63502cd39ee3c495ae9cdb21a473b42898f120a22081c87b0fd901e60ab97ae801f01e400740438086003a005c00b020500260048102814b00240524e6b945e28cc8938a3e9cc729443458a4c9cbb101455a4e578c76))) (q (q (ReplayFast.packedGroup 6 0xdc4a9d83251bba46d445a860b05c51b8e379819d032e0f5c18090b511ea161414286e312c606ac1b88ddd0fa646d2371c6e3144603448c08a3281a3067485a828507ae23d42c280d121811b8e0ce90b5050a0f5c47a858506020dcc8638de51f4603444b446bb8de61aec2ce819d032e0f5c85a88f50b0a0a143eb89550c0e20c451986e30d2246d44b481b501a120c60ce90b5050a0f5c47a858506020dcc6f288311f4525560ce90b5050a0f5c47a858511da0c047358373218e379456d88319d962fd23ebc7f72332013c70d93d08d77179c49e819d03520f5c85a88f50fee19fc70e88cb05e621b42e293d1047a1aec3b1803109ba389235dc5e7127a1f5c70e876305e6138435d823d00611f5e41888390d7608f2208c0d701b6192c0104329830609ec65a42e38cbe3e8a092c2f52892126c092817b210e010400f970884f7179c70e88d31c3e475c8bc419d86020f5c1948d55032e42d447a8585022e06743a082e304f6255c8da899313060dcc46e87d7075a0ecc09e8047082203b245ad0b5060223740d587d72f2509ee18083d711ea42d47d6827b2e2a1a543038415100e09d40ce82151aaa23b41b88c9b149e1f044a988b5146a28ec7358a2b22a657b45dd8040916b1054ac688b51565254e1b88a4f06ba255213dc30107ae0ca485a827b0766011c7d6813d082a067447a8117042a3554476837119360d741b98a4f00ea25f44c680ed0caa2f3c4a98955951229fc7b8968292a723945178ab10bee22d617a842f927a3cfa20dc0a300810b8e18083d7065223d408b90b51aaa182c02582e304f63eb41d9813d0cbe03b44c8898108350b8e025860b022e16144ab89830835067618083d7065223d408b8d55033a182c02582e308370dcc03a42e387ae23d485a858501620c044be8983131a255c82b827b1f5a2c741d984310cbe03b20cec3d71aaa0dcc18088dd216a4f443e883d7065223d408b8585042a35540cb80b106260b8c58e91b506e237f413d8fad149e2e4c1d98b15008e1cec39c895312aa264c4c189b3033a1046893807485c70f5c47a8117216a161418090571f5e255c4b68993130626cc86e96a70d1610ba10acaf5032f0f5c18090b511ea374c871858505c6181c10a8691032e3554194895712da260c4d98410832f08541eb80b1112a374c87188f5216a1614348896d1366065c32f89a305c6202418088dd0e8a196c7d3421585c6181c1eb80b111ea42d42c290e3062608541058371140a37743798fa2842b085485a880907ae23d48718dd311690b8e20d80b1112a42d440490e307ae374c47a821505c62ba432d88b5916a0434a958197032644344d748b5a16a20241eb88f50b0a438c6e9830112ae25b48e48993134626cc46e81bb032e015445a42e3842a42d440483d711ea16148718dd3060248e4171896d131a25e44d18197085e0c941b881bb000222d60c996ac885f48e41eb88f5216a0c04305806911ba03b409e88b4842b0f5c05888f5216a16148718dd306020c4c6aa832906aa0dc41b98117149e255c4b689691326260c4d990dd0c1601a446e88b5082a0674aa28d8f22a22c920cec42f0862067410a48b5af2654ec8e1819c88370f5c058889511ea42d42c290e31ba60c04893869115d2255c4b68969130626cc32d80d11aaa0ca4208c37321b903461eb88f50d2242d42c2830123b22d62058c3d711da0c0400880d1082242d447a85851fd62f1c1928ddd050a255c4b68993136602c472e88b51ba6065c023841b01da3b0e8938ad8883700cc20d8e51a0925e4a45acb030833449c57240b1a3aa03442088feb07ae23d46ee90b50b0a2f1c1428029142625a437986071f4602c455f86e3116a205a058c3d7082223d47f58ddd216a16145e3828512da26cc6e980b1032f0f5c18083af2a560ab482440b1882242d48ea8feb178e0a141eb88f51bba0c042c286070de63e8c32f88dd032e3b0c1eb84111fd642d45e3828511ea3774180858512ae260c4b689b3064a181c6e990dd13461d143d5880916fa269439c8e511fa20b647698471083202c476c4feb86da2aca5acd1c911b92c0649a92c920f12a1e49a887b160110468ea893501a20f5c2088a8716b231447f58d4f20822bd283cc9351602471cae9504180222bac1eb90e311ea377418090b50b0a255c4c1832512da26cc89390dd1e7225a45e391d911ba065c4a8873915e13fae2088af296b3104457991d5126a4b2255acae510122b7a543c93506aa0dc41b98a4f11ea2a1c628844b05d2126c0c18a3b259e5a0a543c67f06ba24d4008831318a65a0c5439041224e5e5a208d1d5126a03441eb88ed06260e746e98ab506aa0dc41ae837314b62a4451e844903063cfc5ac849721860bbca01841118a20104809812d0b721ca255ac01101a20f5c6e98b03178e1b8e1eb90b511ea1a448fc40d1a3aa00441eb8301112a42d447a87f70b0a2ad437187d1100e4f4483c8bc7064a37743108029142645ac0688301239a2b6c30580691fd50346403858501a247343058adaa2d7475485a87f7156a1b8c3e893d123f641e6498835506e2293c17a87c120f2233443c8041089a45aa8fdd0b50c0e201c1eb88f50b0a1bcc5e38ddd1f4647e631091cd8b0a0f5c18091cd23b22372801cca318a12ad655a91f907ae23d485a8585112a0c041b68c9b11ba) (ReplayFast.packedGroup 6 0x239c149833311c601841d185f709220722377c10b150a017c474832f024a0fbc17c843f1931049674f838d11c60492248c61521be2b6a1d1cb1309221bba197ce9f1d15049649f8af91a3e245420a849507920fbc54f410b950a017c0c1812511c630c401785730bd20cbc49e83a31c2e1b2489582f911d20e34189846517e60e741f78af70926042c20a8915171d1ae6581868b15c90e8e197893d11c630c42b98125150a0c4c232867f0d722fcc1ce83a28a83293c3d58af48217042c57c43a395f22bdc085c8f115b223d45758af5275648b408583a320bd0cbe4718c31005e04940c1805f071a0cbc62583ef17e50cbe1c6812511c630c42f48e1b1b7237f4645858b0b32192c0c194a50e5600bc45884890a8210345f686f101b60cbc4348e5b001a4de2197c32f280a339c27f877b2bbd22c61c688e3186217a464581830c961cac364858b0b321ee4a7e87ed1bfe22c40ac849a9c370e346fe88e3186217a40c1864b0e561b24645858b0b320fbc24b84410082171480587ed29f930c63258bc111d204940c1805f071a386c2f791b71b721b1447380851861386e4738ad915d62bd457b8ddda4462bba092c6f3150a35b40928e1b01960a865a590ec824b060c712864b054235b454286f31bba238c72e80410bc61c94473812515ed30c619980db250652c41e24125abde19fc02088f10fee4f442b48e27024a30c272ecbc10262463470dca9d0caa0c1c57c90af085a43f2150ce25150a35b40c1864b1bba1bcc57c838d1782386c1508655153a0c1c728c42d1c9743b487e413b875a0ed4085813a9c4b0e3436d86df0082060c3648a8515f2347c71283ef1539389654e8e1b887e0efc15b84929bfb192c0c185ef235a46da669c5fb19a537762f486a90e49374e49a81832006392a6b6cded1ad90a5e24e8297189536e63258183127a46dca5691ad092e3144ae481590de135b602f8a4e9acb060c80f4d61a7a2366a691c7a91991341671b8cd7976650aa659c93519663bda652c30922750e8e36a86d7240e449c143868b0bf625d45a689db1356329401283e52472045408583a30c3219a431b84a30aae32042674ca5931e17ec8d143a3850e17ec30986150b0604545be90d707461b5c36a8b4c874719941d1891498bf1ee462f82bb17c9328e56c868115d91dd63ba845f0592341254fca9b1556449c54f456184d2098407c80ef0ac200c262ec03b007a44d41ad4c2f8f8a479a5facd6d0b6a234a5e3cdb92ede1fba5ddc6c9082a36c25ccc80916112e5e7fa80188ebf24f424c88d302f61d7a5acc5e71c3e1c8a59bc6b920b528ce3e285ef1ac23144417908705ea21dc020817b19ae475c39449af926241d46b28877219d260e17a8982905b421c416883317a9260e1c892b892c703cc0184955872241523aec34b233a0d4a094c183070a192c3e18b990036384cada80a1229600c4094812b0eba01042f18e9b1c2d254e5ff8728916b16646918912906317b449e8ca3089a314402087290b32399a3ebc7c118411f4e36696428c7301bc31c8c5c8dc7182446e46bb8cfe5d42305c81b21e910be434881d0fde1fb446688cb04ca0adc2d9858705ee01045ea8031121604845cb8fb88767511c3c24351a05a0b6a171d12f0e0108561c68cb483572c4c3198ae8833b09841e241258ad632948a195ee821b0434348868f12d9043647a88f107ca204c4b640ed85de00c2058d13714f5012e058804b15f1034625c862c80ab19148db404b80aa0f5c02588f50626504c7538e5f03560b8a02ac3d7009623d410580551fd6377202ad0b507ae23d42c2819d050a0c044ab91c913260152025c04b08ca0f5c18088f5042a034434d810d1bba06ac1d78a4f082a0bd44a9842f15d9034685a83d711ea16140ce82850602255c4c981251cbe082c8e4805591ba034402a800103260eb41d9843101d901560ce90b5050a0f5c47a858512da26cc4b489a112ae264c18081bb19765a9c02a80ed006604f47284125833a42d41eb88f50b0a0a14648821500960c04379893d030606ac8e488dd149e2cdc20a97932a76064c32f8f031f45012e0ce819707ae0c040258a3d0cb642d447a80d106e6431c6f28f39050a16144ab896906a23e8a025c1251cbe082c02580d107ae23b447a85f70c0e397c10590b50b0a0674142830114662bec1b98de51e72255c4b483518c16264c4d08cbb06a1012e0928e5f07ae23d485a87f7033a06a432a918100961d043b184b90dc6239472f820b216a0f5c47a8585033a0a141808add145e1aec6f883731e7218844ab89a113260d460dd8de706a1012e32a83d7024a23d485a819d27a21f4402594ef0e961aec371c695185e28d235dc3d7145e0dcc79c860a8097049485a93d10fa2195472f820b07ae23d42c2819d050a0c0430386bb2d060c946ee895712da47244c189b311ba4374025860a8d77181c09290b50fee0f5c47a867f27a232943e88e5f2302195417a819d03520e1412081ef008628c4305d0b507ae23d42c2819d050a065c18083731bca255c4b68fa3236a264c4d981af2d4e379c07641258dc61aec37983d711da0e7447a81ab024a0b8e6ee82e2824b24f418983552d06049452742e3860206741eb88f5216a16148e488dd050a1bcc192860b01a23e8a0d5c19d216a0a141eb88f50b0a065c18089630356)) (q (ReplayFast.packedGroup 6 0x3adc7f4429f8fee2a144728aef15e2238457b93d103da07542058d43295507b657b87c500360d744c181ed15660b341f0963708e211ac57c815d082a0a7c17e8e9b01850dc63e284d300362bb454282e901b2019c4708ab322262bdc57c842317e6245206cc1f503e21ef400d82e900824c6c06c81472ba90ba628085e50a91046e69c8a4e81132ccc5368b3b0c5e02244748a6b0236293c1b888e511c22bbc57b87a5036a012c54e97a915e6091c55983871c6e10f49de8dff2eb23a4c0208b750405091e1f0832b20d601843a884b9094d046e59988e914d62bd408d8ab311ca23845778b5d15ed046e599952902362bbc536838715da2bd40448541149e2ccc1b882470dfa238457a8af70d8238cc4048011153a23cc451893f087a369a123c8e11a1a2bda08dc8e51665022659d811b0f861f140448b3315de2bb457a8aeb1b4a3b3208dc247166629b459d862f023605ca123c08914da2cec599862f010e30c4474817d14d62acc4708af703e71b0463c417380360e240c4804103e6091c17482bb0182423a08dca6d1676006c1c48b330c5e4ba40508c65115e037457888e503aa07bc577846709a645842a3408994da2cec00d8389166618bc08d85d102e6062404480410bbf02845a3418980360e240c48031255a134c1a481ef0b9a42521a4c2450526091a0c4c4db0bbe152a0b9c1f3048e0aec1a54089967617443178b3314da046c00d8389011201041a48188811318bc59d8a6d0036004457c8b330236013c0bb8a9d15660224470841d14d65afc57b411b8d66021c618811b02e619dc84480bc97e70db436886d307c246fc2128bf3169930c61c48e1297e70db463c86990d361bdc91b8b7c972b212c5ca4bd9987211ba336c7c50cd92ef63dc887118be51122a1d5210bce17b42a18040975721445a64b8f9b7e370a5a9ca1726112bee57d8d4e9607248c7af87ec95f735d48bf4adb807e00ec05e4a9f82f24c6c06c49dd807e221c9eb49d7987232424b9cbd518b1249e419890a829305241a648b18d9219e474f489f82b24c2a447c4533036304a437c87d0fe91e6e563879b15e11ac64b890328ca73b7c52a46238f22188c42585a31221188e66f87910c462f4c0a28b4d10963994bc488f311e2046413c857716f9188e425889d054a3312299c84b205a2272244ca67216a2a621d2c03f070a512461b41b183620f9c8c942a7a3ba3e2a0a6c1191f4501e640088fe809f013c00680fd007601e415384412a360534b3b42a791c201e4474804f001a239407e82a702b219dc5ec8fe0854f03f401d9077078259dc5d58412809f03f4008804f054e19dcb02867f0d6241dc13084412b7e3172153c04f02b2055c0a6d60310de3f2a027c03d074a0564b018fcb01fa0f1c31a81a3034a5264701815711ca45741a988e9007a15bc4708e2d0022161c2c683c90d92013c2428481029a210446882a6829b24445de404f91d200f42b788e11c5a00442c3858d005a1b2401d814d252218b43298533009e339c24496348a6714cc8e087848a6721044478bf912223a045958b1d14f6297cbd48b30829b23a401e856f11c238b42c3858d02ae053401d80110c4618b406b86490042227c2998bf9111d227e00888b08c4723a401e856f11c238b400885870b1a0f240ab814d0d9200ec030862301be227c458c04f19ce122436e489f8a6621044478bf9113d14ce3c2877f0a66141244fcea3122229ec58e8ceb14bd21be07e83c120ee158caba8bab00611f66403880519211bc633586671df61a1c4b446ef9b8e2b82372cf1715e514e62648bc50e9a0a14abb44cf859a12469e4849488b7295c52a850f14b5113672288f0889760ac7778a54881f2b7c31b8acc876b2344a2582f6869f0d3c7a1834a874721ac22d432f8f7a381a14bc3070bf63ab2026c30716be347c2168ed1215e43b42d88f510072014402689b311ba362c1da82790fb1042e4718d6d150a042c474805f071a02b42868297065e04941d18415089611340208a9d180607549ce91a8874702b400886e5079224cc44a85f71666125c24a815d02ee0bb40208877124e1b2457b870115ba03ec57d4125926600441c683ef17c2110c0928973092a05dc179800b001230940e6432f96660044207832f0745100615b8b5287472ccc00885f70a720c4c2328af715b22bac5768615224e4ac408a853f27550cbe37283070bee2ccc29c8af711e240241ed880f15b200a44ee832e852f23a402f838d0306192c49a8dd3052e0f245e085e929ba3a0a14bc0111896368414b8497235636a46288726824b0fbc6c1410b91d204940858a851ada017c1c680ad15f2238c1d1970511ce5d4a1d1cb330a1a10041e48bc107de158c2488ad911ea0e8c1838aaa892319fcb6c8307085a347c1d786c901c619e2200cad90a1a2ccc200970511ce0e8c46d83070c2a2a74030918d06664a0c1df8415087e245448980410d92210491a91ba88032ccc33f92f115b2239c1d188db060e185454e806106660734941886f2c7e5e821d1caed215e43b47a7897112ea2d344eb8989149e2bdc644832f0bfe3dac04c8e4c865f184c3a184a50b06133a092c10b150a04944748af9112a02b423288e316663a7c2fb8915086a2bdc0e48add21422bea0e4cb3f1b02227a092c10b150a1bbc4748401071a14e4599832f024a) (ReplayFast.packedGroup 6 0x6640028ca886834974a3a42b3856625f419e8073022a445a19ec04906790ace4bb89711fd20acc1a04ed98c6618546ea85ff1ea101365fd8307009a00047a84ed3883a46f461d47ab8f560872766c8d7214d371e4b4908b1302371a2bdc735050655da234cf5d05c6005c234821c899b15ec2664eb788a624ac8aa8d471245350e4958d429d3f361431a4e9b92ce1b445a64d898da636244884e99836a3d6a745c4431b61259e4b389109d07464409d4251925e47141284b9192720fd42218b9122a939ae1fa892f08865c945c8c923189a054c5c8451f8eda1dc439c84f48a371e2c3978bc5036a132428d801506e6395c6508fde8a371e2c3978bc5035e06dc64384c90c7a147c28d857f09de35ac0cb869722f9070e264863d0e5e1e2c2eb8cd9272e06d40db81af0386147c4158f132919399eb5482da9ccb0ac461e4c0f967e3602320c84d0c81282e2198c0e902f0a1c4e389f114160fac01281150222205c30d84c905c5397e1bf834a9cbb413c7754e4d823e0022697c153300d12ee82b81b51922018c84994a288e324ac5f240238c6e0db401183df1e7601c419588db06060c1430b8615099212ec089894b08e2267416c81ba8d470db4774863709923f7c72b86171a5e01a426086a29c0304e42374bb7a7a2487a4b2c8dd060a422cab88616915744f4a5547118bde24c45de4237882e08da1d6c8cd0e22233a11bc30707a235a474c83ad03aa08da454d13503db07b41e34833870e457a35fc8a9115624f44198c0517aa1afc0c084991ef61ca24b1c93d1c0225ca3ebc2f50fad232617f90ae918717bc3df88ca8fbf1e64a53873710be35245e48d21028a30f235ec93d0fbe2f5435e85ed10661ca424388d08fbf24f42b087df180a230c6e447df8bda24f498f897311925d8a2b0c93d0e2a242c11e8c048abb099c1308561008215749b989628aef1f743ef873d0aee16a44b24b878b262eda076c93b17aa2e1c24a818101d9391617a838b092939064098b7c9c67150c0c08df89c6317a4645483190622f02713d02f1c8119264fa82e28bbf044438341738e5e217c77540878c92021c2ef8172831319243e281888bbf05dc2ef431d8e9e0c744794e2585ea32d2210c4211699388662889468613491c184833a9c37491c0f44e07822a435a6fec1ed077d221e4968e8d08aa2234492888718a12e868aa8ba1268d351e2298877189a030c0a98d469ba7130c3a38ca511b92bfe592801115fd2bf657e80111639371e30b94c500e536e61c8800f01ad36a65738c791561369e5d993629b435fb413641c183821edc9884d8390d2233a114c1570451095e00d824304ae07c40208467153d36067678f4f1879072676781c89aeb4f546284d6d8d0a34226a5c72f1832427c8f641058996130c0828e7b032d327e6c086ff11e223d47c3857f2755314e64f8c529a8f4c8c91783529a8720744358b0312411e0669b887117ca1e042e093468c1b5e443064a5194a2004452f4d3980065b220f2c1e5083e0cea44cc421026a11b209bc899216e11ac09b8470813b179c2f6893d29762f045ed814b0302303404e452f9bf237fc46590590a5e00c42ae85c699df182c43490d4996f0f94b774b73901e2dca64ccaeb18cb1a2c56c45a5912e1694479897107c6324262fc37b1e6931660c1838307de10f424b893d193901161b182ff064a447c6a38e3112d201147ea4c4b86c6108c8de8c3e98733bec3354c3785e62e72618c2ff1f0906260c4849f00812fd61c88e2097e70dfc2f685e7289240725e3c2f52fa9230624988c1092d2dde3c59215223a2f0a48dc69912352dc67c8902b12e12da653a806f14752d1ebda926896770b5c6a5433d808a0cf23d3c2672f7d11d601784748edf1fbc98a88d08dfb05e405080de8c5713243d38e588beb32dc53a45d18aae439a2a3c925262e327a285c6cd122a2cfc9448665027a30f2253ca6700de28b221dc047021203aa205c70102d642821b8c68119c907460e88a4a85fb3e4459f8b4c85a7301c5b4429f899a1d4213bc2bf04ed06860d08202845f2ddc24b41ed823e3fca0cbc06916e1046e17a87bb17ea1df204fcabf06c62a42043c087013d001e46c8303060a1d4400397b2813f0e4404f40d980962a82044c04b1539019e3978cee809f29b45998b3b0c5e0224a948ecd015a2a1457682ff06ba23940278a4f15de046c0cb81b523260454030958703620f8403380d915e5065e5778af1031e077417e40d995ea2acc3d287b91dba3d9c0ea8af9042e3d6c9078b7b05bd019e3d288091e4212e48ba8d0c809f2bb454282ff06ba2394577801b009e238457b806700c2021c06c87bd05a6152c27f85c908ce07c4117877f006221042f58af50f3a3e0a06ccaf723fa2acc19381a901961f1421d40cb95ee032c577406795ee2bb44728aef00ce0364065caf526de36940658aea81b32394577862d0cfe2bdc0338af10f163204579801b06261f1416992ad09da142c6b98c1b001a07544208bc703d9019e316801b15da1ef4169854b255a13fc2c885f500ce036455991130efe2be44208bf31221013e57688e515de12e4315829f15ea32bc57988e115ee065c4048da5153a35445758af1009e0cba14fc4b911ca2bbc1b88af1031e1e2c9cb875103520a7a17ec35d0f160bfc3b794ab067649b46f585af0282)))) (q (q (q (ReplayFast.packedGroup 6 0x1f1400d864b23e5089e008822715d5096e54283631565089e12d822715dd096e46d8af7153a2acc1e888f50cbe0eba113c72f03e72d2c46e41ed90d624c4370892083471d9417f811e828f179c391823d0a5d047e0c788dc81a30344498886b023e570c81f411f81a224c41cf40d1912a03446a19275023e02b447288e7002217dc0278aeb14d636a407d8af6823f350c48688e511ce189c00885f715d629ac6d48d31220234a2068c8e50022239c46f8a9d0bee57d205fc0fb15b1020e49883a28103020406684530022020caa980bf044e3cd40d1824b01a2047c594914708f2319c71088410fb9047e068801108a6020405f82271e6a03340419553028e499408f94f0828f0334068801108a6020405f82270346092c79a92930106554c710814725260e246cf888e828f21041cd82290142508a08fc01115d6499412e80f998a24b4a068c01108a6020408f80bf8102114c008803f11520afc94980f90a0a00440408453007e22a4161914515b624d4387870b057e4a4c13180cd0106554c47580d10c5a051c2e6838909623f14ae080bf08f1051e06688eb0a0a00440408453007e22a4161914515b61c3c38582bf126a034431684b9252600ec041955326d6223c1cd8e2d09ca051c05f8f671635051e3de97ec81a303047df40bf819a23ac28280110102114c01f88a90586451456d89350e1e1c2c15f80832aa653ec59a88f30792558c447874d01820342041c081135e02fc04184530022047e1138f35252603e61c1832d111d02fe04089af019a2bdc05f8fa715ee26bc89c81f2817f26bc0088aeb0a0a24cc298408390f2104a040c0cd08a600445758353010236140ff967701c6020c4d788712272451436480bf11d214c457b40bf802217dcba88f8681070204229835303fe3614b3b81f7019a0e740088aeb2aa613cc08f91450c3e21043bd8885008203e405f8935118e23c4ab586910d1e0f24833826d005e15c425b84b9028e0c4c47480830d7247946c68e62828f4c84ab140bf823e187c066808108a60d4c0fb955300222bac05f8946823f0334040845306a607fc0fb95531b0a0044575932318a2313471080bf9ff253c405f8d9b20a50206229835303aa03340088aeb010206940f781ec8103047c06694fb08a60d341a981d52cee080c42b81470702554c29a8e2110820204ab583c92ac6419ca55824b0fba2c7a08fc0cd29f6114c1a68353002200ec282852504b60b1c15f9145077e0f1c242832d023e0e6c475800b08ce2b6c4d7870b0e1e554c59a95f724be18b2282c03b007e114c008915b271e0b0c4544229a9f61f7452c8b17213a29d2113d677045237f20a3c453019a0d341c0885706a607bc2dc8227242626bc28293231a8e051c05e45b9a0fe37ccbc6450590ae26bc229834d07020d4c0fb80cd00222bac8a285050a634f4477b4505963622ac591425d9b3602fa0f6ce4d078e14d40a989af228a2104a7d93af0eda2c8c6b08b0a828f16dc46740cd84ba419c22980cd06a60afc1a28db31be60d3457b8011121a23940a389af03da374490983890ec6538425c86270c262b620a3c8e711ca09748338453019a0d4c6d982bf04da0d146f9824b15ee051cba088571a1638820a3c8e504ba304c0718453019a0d4c83382bf15ee0044575890d028e01044428627228a1b246288dd10cc9051e22980cd06a609748338db3057e09b401780110056239436288e718262bdc486803d1bb234bc0a38571228a187c313877b096e12e426a85f30a0a24d4392862f1932184c7dc8ae28a0b37446ae441395b645120f6c20310e208d48a285c126460102066c453002203340f683be819b114c06683c104bb0f2457b801111ca326447a40cd819a0044071845304520b0c8a286c915ee2bac48688e50c4e32643324229acee09b40158ff2819b114c00881a304c603320d1d4b31c9903364738f9718a24b4c8a2825d0022114c79a92930346028406380cd0b7201020d1cf97135e314496989d5228a068c12e822926a60292114c01108a63cd4949839b001a508c44288b90f6e223c2828243082614b429882289a1721040088d0b22ae5762685c01115d63ee434586b90ff6342a7dcd2e72bcd3e5e57b8f97228a3e9e0088af30d8223d463a83c915ea304c43b814f00813e5e00884531e6a4a4c0ab80a5070e0e0c0f9c011156607cc5354f8780222bac57385f720bd0206420845306a6075495b8877110a02045914e4d877e39341e345b98b72104c666800918252d4e3b188e716a522ae42088aa9f0b1fbc2ae87ec9c43248c71089289b6345fc7108db09ef70de45204f67a72e2c8a02dc267089e016a0c4c01b0f8a0e2400885ef0c96314437e872b0e46152c093859503121b127afc63b0c261854036908a9e8707dc7f14945a86e2bba117c22f09351f1e4a28ad28de305a43e346678de21a0c3334f31a18a11bc5fd8f911f2d0d160d1834484a73cc41294f3f994a25a23cdc79b149d020e5248abf01063f9c86b4f3995621a0455b45b98b8a16e43924413825a104a79ac1a503da36ca77bcd9b11e629bc1f08ab696df40ac17e454f8aa6153c5b745bf9b7a1fcc3f7835b0b7e44d2777c36d2161201e1f0836d18f223cc34d8699100e3ed45be9259084a3a6a60dc78b0e5e0db49cf8b77036e0c144878751129a128460d4edf83ce) (ReplayFast.packedGroup 6 0x1045d98fc4852700fc2f3887311a2232c14a87bb05ed073e01f803d10e61ecc9e38235039e233c28182f705261d8c4728c629807474c65e4bf98d521ab401845c38a92170c8f94bf182f62eca384c93d121635f438687090e2a0bcc2e2944909311f5e49e87d6975b1aa43569015127a387446a8de32ec522de49e86df02f62e2a39fc5e70db61ca239ec73d0e7d0a2e14582e706b51c7649d83f5121635f4179931f11aa387445b871d173f139c0204b9d8f8224f417a817b18422e7225ac4b51fad1cfe39f819697233d5c33b4b4780825fe4bf68b46970705f46dc408385ea020c5fc42c38f82224c46682c905860efa129c2ad04a52d162b98b451e652dd61888bc893bb1adc4ee4b478f6e0f1a5a2c24b278a0efa581c6cd193d2bae2a68348946710f41df93bd2a0612546d997f693bb1ad40184009801600246124345878a3e2c1a249d5a4b208965fd8b4c807700ec1a2822492ef24e417a922111251e3e5a689ab0e622e9c65480050952332c3b9878f23d924861cd834a923f03f41e048c992725ee2463c3492c5e19ea45ccefb12d10ec61e483b08f5f22e457a45078a0e296c3d78ad2917335e457945bd925a16f2337caf515e61fe45774459923e2b9220cca6b11c629ac20c8af708af239c9e844198fee29ac5b2801110f6040c3f7841903fe115c22c92cf1f8a099c72f8adb125a12d44748a9d13ba2bdc4148ec288331fdc081887b0022106445c915b08a620b45f8866e917321ec081801119fa238c337c94721fe19bc60f44198fee21ec081801116ca2d5c131947f18a236c40209145082a16ec3c288e903ee239c54e8af71052106445ac8090ca7194c55c482987a223bc55f8d0d15711bc6c088db08b7b35d4492426390f624b4a35826322fd003613b82010fde1fd400688290b7a15b228ec4f513c227944a681e112b113c634091e285a3175c31e907111362284168851d09e222d4367897512be22e4378816b1fde5faa45cc70724ba1a1c8d3451d8bae228416896a920e218f428e85191fde443c61987070d9e1b2c3438b7e916b175c3828ee50de122ae224893310ee248a454c31306e6302c0258a3e88cf30346d3429b8f723f8a12bc1fd1fc508ae44e857f114106f64248501003617bc11582f104ae0a6c0de88cf08ce2a7c5d948a782fe1ab439248878d4e0d221a8c26722690b861a882e08ef71e3c3bd487986fe36ea435c3031689014e46d805290cb1a6c773476d8f661db2419c8d91b2d1d8621e876089fb17ec27e482da4fa3e123c0c92b0f01188e3fd86228be7114c2f946c580565d1a32ac6550d89002632a800880171954005456d8caa15b2374c6550dd119ee33d8aea8cef19dc57547fdacde2baa3dbd58115d51e867dd8aea8acb159457546af8d5e2baa359c6b315d51ade35b8aea8ce319c457546738ce62baa078c0f115d503de07b8aea81fb03f4575455f8abe2baa35ac6b515d51b7e36f8aea8db71b6c57546ad8d5a2baa355c6ab15d51aa63548aea8d4f1a9c57545698ad22baa2adc55b15d515ae2b58aea8ac7158c57544c18b02130201ac68b00691e562c888b4849b0c04126477b800a45621aec35d11911db640d8cee8ec30e1c64e46ed8d161bb207ac7a101e91d1647696e68e1f0f64a5c470b8892314a194c93d06511bf63dc8d0486d70dac88a46e786da3ba2361c38719e904b60968ccc8d833a0465c46b98f5e317a33ec7af20b908961128c5c8cdb0e0c336436186c23d2233cd1b11759101e49d840685331e5414c4675888a4c4a316c9af172117dea2488328be726bc44342e98f720ba22dcc7bd1ec916be4998a328ae30dfcbce455d90e6402a29ad1d71b5914be3da8e228a4b24ec416450590e62dd2110c7bd044113963228760893f1f0cada448587161b9a047c7b5011d11e632387fc88e71f1424f445d84d2157220bc2850e89104e49690a4875724ac1d5440b80222be21d1c4d51e450bee00d864b0dfa0bea1cfcbb322ed0bee0fb801b05f5089e00d87bd044d0d366848c330d361a648718b3f02723e621a4c67515d50d0e33c8aea85f71ef411397090d85090e33e8aea844f07dc636834905f6363a0c4c7c5093e24c40c441ed8f221db2068d5691659020e1218391003d00460688083044e07b41a1890d0c4e00442fb8aeb112a2bdc5998ad915da102c57786cb19ca23d430983e507c6132c07d92091a39014e3318669027e014a1a1c0110106089c36088e9044e57f40f6432d9556556c58d42c1984a36da15fcb470ef908de6cd8aec83db07b4113c81d1256020c4358b03173d07b6559927503d9081646e82ff150907b60418aed15662a740f6886b227203440088aeb121a1f4444a820511b6180c3008a8515ee2bc4577878b1b363f6c5e78813050e32445be8977142a252c0f18daf183216bc21488650686300c0198367013108160f6886b227203445428307023d07b6499808310d608145c194170179020e8dc8ab310d60344041893123720afc0f689af17ca0b0411b8aab1526105c113423790d607b44d7823701062a1211bc93120260d8c11b8a9c858324c48098b23151a2aec5528363046d0afe8dc8931135e11720f6c9af03da21ac49891b9010611cc57882638022353c0ac8c51181a0b049579809096a229a0f6c0d1010624c48dc841503da555c22e822684bb)) (q (ReplayFast.packedGroup 6 0x3cc7968a9d11c22b1c06a854d15dd21fe43f884d90fa0db44d8454d8de613242a689110d922d44501884d15e11d663bb80408a9b17ec3cf8911298a1b544b891a7041222721b6c6df008103ce06a8841109621444878bab131e26ac56c8a85153a10543ac8ac70bf63a4c72980f30fda153481c866b06da10ec7b140f38fa22d9c5c283c101c603cca19866a82cb237c0b28912977b408c4504b518d5626c43f88374936321fc43e884f808203f433b43958de643f21c9c5fb0f3e0e4c1ca846d0d1a043c30a479f8bf6132c80d416582ca2bba1b6cb151f8249543c2416580462bd411c88e115b20594420836d0f3e2a7461d813f19e25f8a3cfcf910eb10db6429885106da2eaa3bad43d287605543ba436d91c21e7c1b697e28f3f0354379879f158d059647086f3109e0a840b28aee85432a141b182a082cb0354429885102c9213e5778841109e3e4409887f106ea1f1c36d83ff01ee010413383c4909f035442988510de605965d58ac702ca1e7e264897121fa17ec72994c5234e2df4613820908d61e7c2bd47c796ce34123acc7f106ea1b7c36d804104ce113c61446a39ee62eaa1bac6ab06ea158c2b593c500620e6c07b829080472bcc0118af88beb1a343ac402380462bd45598e131c5111f65b581b7035e094a080c7a9158d008e46f839d0de6238447688e301aa17d4bf78aef00462b642fd9607020223743e38cd906363d8a011c2390bea11f43988abd15a22c9c57180230d4511f608087c708fa1162080c2390e9e06dc0d7810104a62b446438ae284a7337c71488450b460514129410182022b922f2ca8115222a3c64a8a8288e32ae458b8b1d16324864545422188e226c411093470bca2ef2341d557110a11522ddc5bb2921108618190ba85a31cbc31e82d1109e175c660884d0841172e2eb816b2cea172c34149b192562f9469b89b118a909be957887b04dd108665687070e0a1a1c21046838d061c14210cb7d08411a0e34390a28a3b1b3c365851c899b1e7437382ff03ca23741198b510d061a1c32e865f12d2199c4ed81af099a1d425a8c7010dfe173cc13451d8f3a0bfc11988dd0c0614745a84cc190163302269c56b09a5000e00184a91d5539e607b83c09ccf2c243d18aca9cc745dc5274e4d8ac619ec6bacd7501fa37fa717d3db1bfa243c716cab3187e2a126c6cab3153a2bc49d18d2a8cc32acc54e96070796107475d86611b1938ae559837926b9089e1c4822682b711440ad4e2397a62bc2129c253176936ce4018db28b97172c36587049c3b2cbc20e8aa89c275ac457c486fa1f621ba6fec9111ba31b345764dbb91b619a25a8cb511ae535c65898ab71ae231045444db98d9a2be26dbc1a929f653b26d9c1b30e9d31b62b28c6c9b5b158c33d4cc7818619da5e6cab306f228c259bcac306ee297a1a7c1ef069d22ee0c18647166d120616686b903aa4ef445d8481198d148e2918b5b16612136397884d1799369e0fe834e9b2f0c0419283d50412379c81790bd12e110863678b4c883f107c2104d8d9eb20ebc54e44d389a645321a5c5690691029621e81fd06960d4c1c380a488f7060423d961c8fbb1aa45fc8bc105e62084bec849c8aab1f843ee885b0aa9090611f82410f8a007a6bcc8c706651fce2b187f28f270fbc3c94d7581ee272c73c87b69ac33edc3f649cb8ad61fb24b1c9631ee1247e510867085df24ec1779025191617a45ea467184c2450c6f186712c21220e1fa87939a3a42b443e8de3123e010234bc6970d26272a074c6931fde186a073c26711061fba072c79301ce03940748b7d12d242dc6d789510e7213bc3b54d5da45a38ba6a7c1831a5e378c6a383f1233d351e0c18bf91a86158c9e48ccb0061350eb4580411a631b7c1a44d2f8ad21b1464c4d29806e1b6268ed0ad24fa1fb42b4856b0ac6378c02093c91bb12eae4298baa9a1748b46f48bab1221314e43e8c529a13072438387050cfe1b241a44d0599de1fb20e0c1830c960702177c93b2faa242c1778d7c99fb3f2492e4cf58fda5f74677c563006133962eb8e672245338e49d86ab1215333e4888ce30dfd15ee3a6857b0ea9333621984351f312fd617a8c0512722fd216dc85305b5037e0c1893b120a037a14ec183053a20da2c9c17d0d6e332a14ec93b053a20ec2c98924999703dc148812f001e15ac33d442b84fe370c17091cb098e26dc39a842b0ea90e8e2eb8d231146214c686869b0d32370c13f88f28383006c7098e2b0382532c27f83a2853b0bbc14e97d497eb10245fa4cb98ab60d2264ec2bf143e2fe41a44c9997f2320e2b48c6d8db60d22633c6d30da2243c45096a9205a365417041c98d9a1a140e44c638ac60d224b1c93d17aa10241fa8c05204a17b4ae4944b2b8a258a62fc845113908c642087ec81bf037c118872698bb212c3c8876b11ba33ec2fe85ff0b5a1b4c28e4c538ad21fb2610c7912121249649d8d7d0e5921de07b867a8ee72bc457a862315e516a66f183c086eb1aac1a442118cfe333c3554199806e1cdc2d685a919961dcc3f1907303320f4420e81e706ea0844235425984b257521cdc7b70ced0b1e49290b310ee4d1a15cc5ef11a2232c14a87c505ed031e49b85ef28960ae483d88d1058e031a15cc9370bde512c17582b9018f17bc49b88e306a60d2c1cd80c71905053e0a78352983f) (ReplayFast.packedGroup 6 0xaa4912902b169a267c54e841d14d60eee18083cb2096326a154d6d7154a29cc9db8913055238ea1d8c81d126e2a7420e8c3b1a561b244208fb10761000e55988e30eae2ef447188df15e248947c8902b12ea278c40e975f1e5a24dc30c8415281a35f448593c50bda000c9d784750ede0eec4208dff115a143428f864b03aa2482001c573244a3e4481589710bf60e7419a820b14d60b946488aef12ea2d347d7878b1dde306c6a5800308410dbe011811d018e3cb446f88e3103a1f4449b889511da1d94434866117261fbc2178ea704961e1c3dc8a9d0a9e2ae45328a49155e3cf40da8f1106de3d347ae8eb309823bd22a7c023018e238c40e87d1126e225420e8c3b1a562fec36483b11f2231c41548b8c87631aac33b890b01c60ec215cc90b278a0ffc2f690690e5a05e46ff82b901a9031e0638af8895f06d42fd87311d8a0c0c18288890ea20b9484540c791be031c559436990aa1e2c2fd88dd1e822224172855f060a33142a7897920e62e9a0d1c42112d1031e4718757034602a406388e10346238c56c85fb023a0cd45358aef15e62bc41b493a3041612ba2afc2e50f3e12d64448c9085cb17ec34690be842319fc6be82110c2609d42618196818f2acc06381a30d56238cb7686c90cee2a74071841d1a5633c49d040c78d56008c47181a3023a24dc16b874712164f1406383bb15660f2417243bb8f9611d2063c6ab126e0b5c48593c50bda1d1c1dd86db018e0102172c7570bda0b9420a971b0cee0d242ad966a85cb2454647846c85270b94553406d80da40820d1c023023a238c0d182931e5a17ec53596071d762a721fec4c91e5d0ed62a98dba83472acc471893705261aac0d183b51d4e1bcc54e841d14d60f2c6958e3b08da0aa409c90fc876b1aac3dd81f722ee1e0c5d984b51a610a4e55988e111c60a4c79683b5082a0ff42af8a6b15de2bcc1b4c731149e1e940da909d100620047a087510986065c1b4455f926e1eec8bb81f7239e2ecc3c18353115e1d745838bed20ee35f45c543b5876a0ff61aa8e2b1d4e5054050839e876b2bbc5798a6b2c0e0ed452787a5036a3d043a88eb31f22244c5fd86b0876b311c8bb429391c624dc47086ab0e8e2ecc8bb82d712160ff49e282932d2a17b423a969f183e0ed43bc8d012902157c2cd42d78e8e1aac602890701ee3e2c16b86768c33207449b891310825f746be861886eb42bc9db41a39aee249a08ec8df0239019e2fd8066823b04745c2837515f2008c47188e12b4e14ac48a86c90346207449b86ab12162e4454e437586ea2be25dec81d126e1aac7268efc86eb5c7c011811d170a238c470891512261b2442097dd03460dd25c2c023023a238c3e888950eca1984295840b054355845fd8ab32b4e093c1508c71055242bc2358a61079629f2330c869103a24dc85697dd1afa242c9e285ed17460b163dd876e823b237c57c88e111c60b140d186ab004604742f7893707761b24ba241a394d62b645428af10bf6068a1ddc7230e525eb433b42c591c6047401182c50cc20eea4cecae30e622b7a1ddc7b90bde24dc35585050776010436f95b10e52211ebd386768cc319846c342c5823a008c3dc8ab30bde24dc1dd82c5108e5112162c023023a17bc3dc8ab3058a211e420971312250b1601189370776232c69a89071be60b123a3c6ab08fb03f436f8676823b2be423e8ab32e2604746c6447d95f2238c559824f08fa14ac6c386c90cc21aac54e86770692038c81c8cf118862982330c66114d511f647088e3156611f4225811d2e6a2c142118a8115162a0c52284c92c1d0476470802311c6093c5598913122a2104364874714d62b64b03811d15091d1e49b86ab0cee03dc602861992160f249e2846b0bda386223ec8e32e26008c3dd891310821dfc0ea847d14d513e61b18a94895f244436a86d717960c0c662922523d9008e46f802287870514732439388de496c236402380462be2082c7bd1e85008e08296cb15de2acc9fe8841020a008c4708af515b20e4c1bb8363149e436c5424393953a1074429885110821bcc1e18bab072a0e4c31d804d1e622a1416c90db149d0f0e54e841d054204e486d8d4c854708ac5de410595662bbc4718f2d108e2bd415180230a1a29ac7f5879d1222244c7718f41084e108c1e18af1031e52ac42f91ed036a04147d543c38dce1e743b281650bf64fd45a6895912ea279427c83c311b23dcc79d8eb300d22df43a386890c310f0e2fd88dd0842130c25787510cb20f0a0cdc19b03cd211e57a82a30046238c7968aef10962bc43ce885310a2212c42081650bf63e445d58039135229ac7f58faf108e293c0da8eb31ee643c44a648478416436c0f4847da50e2a1216bc6db00810a8e23e88e105465b3c5958b1d0c4e330c76242a388fa008c28686f311c20c4c5c28ac316562ba45978b1d0c4e2ab43fc879d0e62336c762830d2a9a32c42618cbd133a27c416b85d9108e0a8a16bc8a31aa60b5c0dc4b8588fa5b3a358c4c310ba2d3a265c89b195e301c26586b096a31ccc0cb49b19e82094a23ec8e30cde0e7423e487f9f5e2224129447d95f22bcc57a8aef2c0e29ac3ce847c82cb1aac5a8887f0dbe1b6c3f887c700820ffc07b8f8a81e70d8c6b4402395f22acc46f816515ea03cc011454d81ee00c2079c2390846109420e842711c2))) (q (q (ReplayFast.packedGroup 6 0x3aec47f42058bf617ca0efcb3515ba2ac45418adf0dde2b84572826305a21474266419f8eae00445358b65121a1d9443d81df0bf62b745588a8315be2d54572819f02d21a1c88c8bbb0e01067e30086030bf6236c46b87d1040a173c0cf85d51e561bfc3678682833f098c6488b7d0052252c837841f142621ac0d78097033e0c22102c2630c0217ec46b86570cbe197461a866712d221ac0d789db0b960a7a0efca6b16ca081456c419f8fa21fdc40c87ef0b9e092c4b881df033d08163ab82048d0737ac8ed45f39f5e065c46e82ff15122a4434086e7234108161028aef1566065e46c879f1dde3ebc39981971d9a0c9a1eed60711c2000c486862711c608145354263836e0f7468340f38006238c53582631d1a17cc54e830101e653ec2dec90d08ab23848ef42638006238c535890d11c2098c2de84550c4e2a74330c18f1d7516f613188e3000629ac48688e10c4e2a1417f93f08b631bbc46e4455925a58e422a8c512cbe2202035c5b105ca237459a97bd05fe0c14b4e806b151916c65718a8324022b82131c00316ca16f42fd82630b62238c2edd5a7079d16f600185b111c6569c48688e10c4e23840018263079516c649686830b7910be3708c51268e50ba209cae1149a54bc4fd92b2879f581c46e43cb95c63b1456f43bb9c0602f2157d133211503ce20985bd110a4d1a011cb89055d000e00188e11666238c00180f311c2008c46f8ae9162629ec2fd86810c26334c0348ac31caa2c740c88c9b085e0abe2fd861309863ebc75c8536823b1a041b7402380462384001811d01e61f4444a8aed055e2ac479c836e855f4f7444a87d1055e2b621b7c6cd0bf63b3c98086930c26198c59f902b09463dd2157c6810d9a17ec767866126010a0621193da81e7237c079422d8c16473c8cb40f395662be408e802301e608b420e83cf153908b608e802301e60f3c3e8889500063cb41b782af11c61d5c1e58a051876379c135822d17f6082c4ea8971133e26d41dd839314e21bdc5bb828087972a8c5318b7722321e2c7a08bfb24b2489425f428192e225f4319878b0e5e3d546488eaf050247c2157cf2d023a008c07983cf0006238c3ab85b114e62a941e582ae8b630f3c54e8b9311c628121e7c81d1aea0f3c35a8e4c879f1ddc9e283c1078a11441308041006215a435b88768543153c33b86b7006103ce00188e1166603cc57c422d82d20f3c23640f380461f4408e8895000623844718757054208b429595a70b6203cc55b8ab914fe299454b8abb0e5e0cec75d8de725124ea2079c7570bb6569cab0925917f61d1c4308b4d0ef2267c07983bb11ba29849d4833a845b0a84470800311c61d5c011811d045a2ac455b8ab914fe299455d82ff0f0610cc21a87678e5e1e2c9448f4121f223721abc6c90da619dc7f48cd0845b008c08e881d1aea0a84470800311c61d5c3b3925906ae1e0cb97842508462c149448975169a2a2c116878b0e5e3d047b584bf11ba06dc87884208f072074489891510821b244e5927d07361adc67a4357a4b22b7c5418ae10dde29a42118c3f244a2ddc94482ff06ae446446e89130d922754028867716fa3d4433f82808ecf2a245858a6f084648947e690fc8543238c08e80230fa222543b287670a560a823b3c023023a207443487ed0ac6272c6ba90ad24fa33d49e283c117fa1adc1cd40f38e5e1d9c0798a8a8ef329f455183630e5e282c48a86d10da627545bb89751e261d7446e93a921551d7646d912919491d1e5468aa506c60c1c68f86d306e9176e5448aa116160d8c1838a0b1c9516c656e8ab115062b84211836315365cb468f8a0d04d6379c2d8804d12e2176a358c3c50d6e1ad46fd46938d2623f2330c6810d9a2dbc7c88619931e14de2fd85368bb705ac4da83928047237c011442f9b722c4a18dc42f11121cc47a08f0311ba0c148458617063653aa2dfc7311b65008e0118af88a6f185421d905e8047008c9e58ab315de008c1b78f2d1c5a008c5798633235e04744889259108243cc4718a6b085e1e9473140238006374401144b5a75233fa217ccb10969008e1b786d30da22acc5798aef2c0e008c57888550f1631043b58beb179248946958f9d00721e3c4cf89ab135241cc7a98ede8047238456c8aef00062acc02786d30da20474471875714d608b42178d2b12262a7420a842512ea25c45a28c911dde200c46d84210986008a217cab30eae29ac02786d30da22254420885d121e43cc4b58b4d136a262c21787a30f4a3db452783930dee2e2404c835722ee2a12217c9f1196214dc7898c91085e32b42ed846d09923afa2a7c6b518c51306bc0887687ff1fc43e383ff1cf1047646f811c866f070c6c8872f0da61b444898c5d066e0ac41808c3c845b08b495244759f5234b208ecab306de3cb457a8af911c61d5c471811d15dd10be6568f130e0d0476319811d14d50ec63c38c1509e50dbe0018aec857332bc86c818c855329d46e58a6e823b1e743738ee324b242f47a08b4d097e3dac95240c793622c32011c8dd25c21d4a001caf91566008c06380031e5a18dc08e82a90046031c40e82b91afa242413085be85732074baf862f126e238415c411d8046031c46f88e3023a24dc3308b93085e1ee454e8a67159a2abc7508a4a80072acc011811d018e0dbc00182a991c61f4444a83b11f22) (ReplayFast.packedGroup 6 0x29bc3ce8889018d03b6470805d049e082c14995a701da0a8457a8a9d205e5b946f390bd109625d44d38c1d14d62bbc0fc8a85121e2b642948f4103d10c961ae876685df000c2328aa31552298c552884b066d0b462b5824285271f44470805d00060e741fa8ad905de00ae16882931b7a0be47018c4d00561fc43e342f98696213a177d4e10bf60bbc34086cd1d9e0dbc29b8911131e2eaa177c24f16122a2451a8a6f17360bfc8548cf885cb2a8c54d8c8715310a865878a8907ba2a82015c00307ea00ac07b8877054215a41dd429385a2000c47d8b6724420a4c43b856900810b4600186b70d6a2d9c0188261123d0a76a708b09161e28d4565820d14de2e6c30d882b225903b66fe93db121e307206fd1051541017657c88df00b90246572863715a5017606f809111c2017400188e10c5e576c0c180d505de2414076405d8122000c49d95db070e238c02e95a484775e3c52740ed80060e1449d87270e5a17a42db944901d9037e11d8b350122037c5428af5031e2bc47248a4e84770a7411d800311c2238c048862f01aa576c0c195a500060a2443e85e30fe2249211dc0910c5e000c49d88e101aa2a14aed818302160f3c355823b2d9a1c9a11dc00307ea060c49d86ab19c638c4645883b0bc6378c11d429d81be0242144c0031276378ca0690cd1afa0a2206fc00311c218bc06a95db00360bbc1c880de832f18bc00180d5032e576a048c8df012107061c881c085130a4c688421194e629843e68f7f03da2f4c67d81450969068e2648f63184e01a4849419f96d23d8c56841658006119447680691d660c9414183ec81632b8c6768e2881232384001893b01220594471819f0c4e2c7459280b10346330c75640b18e5e02c20cfc8e102ca02440cf80031276068c54e821111c60a22108c00311c6147453586ab04420844826867500810a263308a6a84231aac64141a380060fd421e89e900ba43346d58387070a099c101981a833f2bbc00188e315ea093c379819f11b62a1428e83dd0d562a741fa8ce316ce03dc260419f8006238c57a8b35049e119456c8a8514d6063c578841f05123c2c757884b1cf62a7467b83f519c61fdc5b38c21020e370a0b2caf9012223840b288e315ea29aca7d8b3515de000c49d819f0a3a17520cfc0031d76116458f8aa71b2210f44f4805d03aa0e1cc0d4197853a0bba0b2c09111c21bcca8a8b3515ea2bbc56c8e23150a48b4579866f086a3254265409195f2068c47188e1000624ec0b2819706aa017457a8aef153a14745358fd31d76489ca298415012224544898ad900ae1b5c351419782ca23840d188e3032e2bbc001851d12762bd43ce8a6b1f5e2b643cf82e505a2413454e89e900ba0e1c108913f033d0b461c29185020a514c54e8ac701223aec26480572126309a0cfc00328a624ec1fa843d281a242cb1582f91b922d9a0cbcaef02ca238428e88e315ea1e742e88a6b0cfe35f416886151712539413a85ca82cb1aac0d188e3000617cc538819702ca088455186012099065e58c8a710d56000c49d97d1162e244c20a819f244e065a0cfc00307ea067a2f9c6ab0346238c00185f302ca088454e95a30c0307dca2992270cea0ecca248bed069517ce57a85d58d562bcc0c6ccdf031a1b2457545d191c6068c001893b14d64f7c3ce800311b20c0422c8aa707ea4614485926114b111663fc887e85a32b8c22c82d114d1068e57c88e103461aac4718a8515de093c20f8af48b9701c48b341a383462be2110c221000516263fb874b099b3b1c48541a383462bd44718aef11c2093c2668a85083f14749fa922d083d14762fd8ad8883f29ac17f8fcd11ba2d347b9841f15b1133612786f302ca569c54e83dd1509107e0348ecd1d650f768178e5083472bd447188e1000624ec0d18af8833f067c48541a3950a068c1e7cad914d60ec62fd82dd85fe0f3a168c7311d7621fa0d1c1a30dca2a720d1c1a300050a4e00183f50882242c1e080ef16cd088636f854f0cee25cc0788b6683bf347c62186c920720d220d1c3f512162bcc0cfccdf1c521b2420a83492efa52f20c8ca9d03222bca0cbd04d2dc22a8c97c8cda83233c5c54241358b1215b2079c6271795000e46f800281331b3c09a87008047261c5a680991861000e07988e11666067c47180f30eae000c5358b6511c223b40c88f2d0bf60b940118ab71e722ae455d8eb11712184c0cb872f0f1656ec5b684c3157e3aec86981a311fd008e5778f2d01e6238c3ab8191033e000c5358b650046065e00188e316ca17ec0088d5b1d6e3d6446e402385ca17ec59a81df0d02334c72a8b890c262db464d820500463bbc0cb40238bf61a0430984c30f3e0b942108023132227ac36585d0840b0b9418d41df8bf6077c587419195de3cb44708003033e238c079875714d62d940c8892b002221c43c0915b0442112c172831b157a112c149831b05b9064630e875714d60644559887b076229ac5b2875715ea077e373819785ca065c7d78964832318745b28af50f3a077c3408cd30c26064466d8af283bf0b9418d8b0c833f238c079800311c223b41ee8b3300221d5c5358b65033e077c2fd820515722c24bde8a8b16322c543408e550b9e07945c4897504c708cc8a788dc840b077c17285fb166a1e7c1028ab71e7229fc55d8cd30c260bfc39795bb0322)) (q (ReplayFast.packedGroup 6 0x31e00180b101662a7404d95150162000c21e90cd016f092c5da8af28167461454e409b95de0004058805d00060a84470809b140a02cc1058465016e2bc40c78a6b0602070c62e40b794d242f48178de712ea278c4b889b50f3a3ea457086ef122227b467284ab1d7502ce105879d070e02b4082804f205e379c85e897112b6005456c8c2d158d026e02e82a101622a7419a800308ca0e7421e89e9018e43340278d2d0d9a1ba4133845d1082214c428884b122a30f40988139008230cc3828ac70b922bc428085c6800302c419a805d0006119447094e101662c2451b8a7115be01bc66980011546031cbe88b1719be38a485e86d3187a40b4158809b09e6295407488a104fa3ecc35c86f5171231fc6b585fd09ed026e06380ec80030dcc037865b205e379c6508301217a2d344b88975218e33e44c2895b13120f4c0dd8b7f1e26000430d809b098a02da063c003087a27a4a0690cd04ce117410840b380ba23840588003018e02cc06f8a05036e10f456c90cd0496059c7be8bb514e9059e3ce823b00061194476816716d229648fb8ceb036a23646ea90d30d2d037e02e88e1018e02cc058800301be1f4c07690bd2eaa066c6058f9f1356068c15c83731475066e02e88e129c2031c00180b10166037c07696432eaa42f41778f9f033626ac0d140ed80060e141fa843d13d2368c86683a5233e49ec13640df841653843ce833508ca1d948c290bd01da40bc6f38b4d12e226ac0d1819b01be0dcc51d855f0571066e3ce8de7217a40bc5a689ab03363cf41dd831b1475068e53a82a90571066e571973d1a5a0ae2076cc0b154e50740b38a62816753843ce8b0d146a29bc56e821d06e602ca063c05d11c202c400180c7140a066c0db83f5087a27a4a0690cd0346099c22e821101da11d2108c0fd01ee01045b380310fda17142a741b7847654dcaf48a471452298c67c806f066d068e02e94e1000627a40db86cd034506de07b841e8347000c21e833508ca244448a8b3f1082360465183fe83371e7411d8a3514de2b74529806f036a47dc74a8e90818f000c02e80b111c20e140d18211053a14340db820b066a42f40638c0b205e379c4ba89a701be066c1b9830114721cbc62e419b94e61f3462e819b1b21037e517837314d1031e02e80b111c2000c1c281a329c242f4108829d0a1a06dc105833506de1b4c177902f12ea269c06380df06021d9c1dd8a3881bf3dfc53987cd01be52aa1ddc3011e7a01bc86383d31ea9031e5178a6915c2328406342ef85de2a6a1b7d4e10f3a42f40db8911122a33ec7bf8fa9153a3e7c51c830100de3d047b58c7f0c2e20cc46e429d870a068c0db829d0da62a745358af115b228c47ac902f06e61d9a14ec1b7122233ec14e8f7f06e628e214ec1b7122233ec7bf8fa9153a28e4567806f1b2e44b2108c00307ea00ac0768ad8836f0e14082918514d62a745638ad9146201bc89683731b2d068e105879d066a28d45378add06e63d0414e810516163c543978bd3295633ec42f82b1028a47b20c8d53719b505961d08e28818f40bc3ce8e7b0e5e2f4c6c8885f1d9610c48f6880b248d02c657a8aef11c602c2059cf3d063502c602e8211049e1e7457688e1016229f45308a831e7a40bc6f390bd1e8212fc1e981b71aa902c6470805d016202b4108824f2b4e1e7457688ed018e2814a9b95e9148e298c0c591931d2a3acc75892a511ba068c05940c780ba084412795a715da23840c8820b0f3a42f491690ed12e22d344ba89c7131e269c0638a630316059454d41918d9a2f7c68f819119d9084657a821115dd094e2eb8c66840b0814547421191c61e74108839d049e238456c8253151e059c530425380ba0e7410e825311c22b64319879d217a48b46f4897112b22d344e389ef02ca0ae453a4253a7ca08763ce8b0d1ede34645378889176a3c040c9825284232bbc10888e3049d08464718a8500ba02c41b783bb073a02b41e788e107da107c3ce90bd245a37a410e8971169a18cc10889c702c9107e5b3888300050fb600183f50b25059617f8f411ed64a9446e81651ee50f3e1ce80ad27ea0644470821d949a087453443bb8f3a0e74056800308ca23b45448a5311c629bc17f81b5043a2144603889b101623fa10ed22d0f3a000c23288ed05fe3f340da91f712e2464c08a89c707da09fc1048027043a228c79085152cd90dbe542805d00560e741508f2d032318cc0c8402b80060fd401541918d9a0642150c05d15d906463408de90c32342a076c5fb0d02437a058c8e3016223840c8805d0162238407682a115162a0c5308a27148a01bc8fb83379d1e3752150c0b111c229ac5778ad9149e405c51842938cfe19da0c8cb191522296c5728a77202e28f20b0cb1510964bf2076cb0915122b7451a8a6f202e294a06fc19b18b9031e785929f1da20c1c2168e828163238c02e88e101da031c73480df0da61b440588191052502c60588ae4818f03b4470805d29c2093c1ce8ad9018e058436986d1052629ac5798aef03f2059a149c24f16322a445938a77147a1cc417f806f11ba0d748c190f882cf1fe444489b082c3093c0b08b1915222c9c53b8a3d05fe245c03790c721c233e40b389110506216c7aa4161849e000c23288ed19be2a3c51d8a7505fe245c8638cf902ce0a0c34b8160818f2c245878b0d1a32) (ReplayFast.packedGroup 6 0x16fc398800308ca23b425781b50ea22b143a78d331d0a131c25e82a505be23fc21089b88003238c000400ba9c2042c318400191be2384000802b00a22d940059527103a000c1fa8d750d622322005c02b001601445b2824f000611944768a0500d629a456f8a4d00f22b8a035c00b005601ac577802b01f2047e3d28a4e81f3093c027802b15e629ac07c92a5063503e652781b51d2903b636880df90b62442035c24f1612294c5448a6f15ba2c340da87a505fe1cc44bf40518002002c001851d00a218b400885da80a32be4576851d009e0004005800300a20e741fa806b103a232433f90de80d7000444a806b023a2b8a035c24f0056000c23288ed00d629a456f8a4d00f32a0c4ce82ff2e8601e484e406b8d9a244442d8b3f17be1a042fd8cd31b02417c3318ecf1a4a011c2a98b4e8017238c46f800a809b25b400989bb0431002e001800d127201ac02683f5087a27a400580f9070e44fc6d1835309ce12640d282f304d90136026806b0006003449c8051089223845f2851d05550136035800d00562d94026952680d7000c006802b0022207402883f5087a27a400588c91b561174090908d1cda37fc883814e80a300aca93404d800624e41fa843d13d203e407b80fd070e30140c388c909320bcc4ee402b91be0034001802b009a01444718af9150a29ac8dc88e116ae0bfc31394d880a30034026802b07562be2026c02b001a01344718af9150a29ac5b288e100220ec456c404d8056000c00682f5070a2be40018939174211246e6870a80570034001890d01da00ac026852500d640a4471824f00a20e744708ad90ca2046c06f94fb14d62bbc579836915e1037e00182f512721eec8e7871d01be24145ac411b80060fd416b8ce280a303b4006804d00061494486806b11c6093c01595a715de2a145798a9d2c0e29ac5638a310f4623746508ed121c20144470851c80a301444708ad919623d042fe824c80d7000c49c818e809b003407688e300d6000c17a893911c201349108af101be21cc282811a81bf000c1fa80df1bc63814020404dab4e2a74127804f15da2a14535842d15de2b6468f86d30da22d7c85783bb009901ae035802b032101ae0158765009e03b4486800d11c62384127806b15b2047c0cd878715de2bb453592a506362bca0cdc00307ea0bd449c8977180a241443b80f718ae16a208fc24f11b62bb45428a6b15de42bc7e6876680d7243454e8a8527462d7a015c00d00d62bc40768003001a238c470806b103a00ac033811f032f0a2446485e710da1c5208fc51d2b4e047a033c003103a1aac6718ea5044210246ff87c680570034470806b11c61f440768895009e00ac0338ad8805703b4471824f11c200acad38a9d15da2a145358aef15b2347c369832481db2384076800d0386066c0d1851d29f6065c54e8ebb2fc5068e001893905ea0e1407085250d5619d402085e70db65cc20cdc00d038603b44708003070a0bd449c819b0a3a068c58a8b0b15c21a048f18acf0f8a308c5ea93e11891066e0cd81b68387513c00141b78006513c57841a381da2384006819b01da06420cdc76529f6065c48688e3153a066c5638aed14d62bbc56c8f5919b223740d7851b1ed625720cdc0030cea0e1417a89390f8a308c4498bd517ea312424e94491b46387c0a4cc57048503b60068003070a0bd449c80ed1bfe111c0a4849a81db03b440e800305ea24e44688c2f1c1a42320cbc003070a0fd421e8c488323243457693a31a59063e0c18963178d059e2fd837080cf04745848a6f1616019c54440f980060fd451940ed8006207417a8939070a19d40708dff0082179cabc40e182f6111c24d40df80060fd4053cde3093101ae001893910d220747c6400d91c6000646f8001000629ac497890d001a029c03594fb111a2a74180845480d701ac05380030002003468d892f0892248c2e2884114d62d944868c8d11c24b3c31386c301be2c2456f944d146d037e06f864f003a1f2497284ed12922d8a06fcb0b15c2513451c40a795ea0004535806b00060034497844922fe2512006c003000200345ab80e100d6530a006c00d0002000c4708e6b01be569c58c80a70e5e2c82006c00114d601ac006894515e900360018251238a24bc5b2887b19ba0034aa7804080d7000c000806b01da0a3407c40ed800624bc1c280e98892151a053c5bd000101ae57a800111c2029c06f80e1032e000406f80e129f629ac5b2890d0c4e01aa070cb010005037e00080df049e000c5358b65121a013c3138e6b2b4e16c45778a850d02173c5c48f0501322bc43c4802281bf00045358b6516122a2456e80671615029e470824f0002000c5358b65121a2d5c31380df014e013c16e8a8b040a2a0a06fc00304a247145ab892f10f62bec7358cdd0f7a01042e0826f1ce9031e1c6817d010a0382000caf911be000205bc413150502c633885690d8900060008af480bb017404dd44922bd0006471800080bb4a0c510886f034d002e001843d2199000657782a1013602c419a805d00060004502820b00165454a7d8d2d205e379c85e897512b22bc44d389ef15e63b7c6c8400b9e9610549134001813600040588003018e037c21e800b219a545405b40df83225b82005c003070e0fd44f487610bee50649de8e3702fa07f42e6800b0a06159425b84b929c5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a44347905712d2276c4b689bb135232445be8b5b036a42740f58f5b11ae424c7e68be3169a011c36a90ee804b29ac071860701de009408f8813102a1d940258def16fa32444c6804907c23ed47c88425169a1b5448885ab149e06d467583230876236c3354049902a204c6f7896913b625b44dd89a9149207ac1ae81d6804b00040778a6b01c6181c59693ad14ba5834560832d073a3e440128109055601240b481170d9a1c0c3808b3f0c7a0b4a084c001158248540848d62804b00942c185850af21d448fa88d70e6a1ccc873866920ca2642084c001158229749d687f704ea200c90a917303a62ca420a81d5298221a43c291ef290101267c8821705560f7c8d98ceb06461d440248109021e236c1818dbb08da199425184250daa2d3a155cf911dea324414fd0f31dc2439210bc117055503be535876501c6181c232811f053e01340778a4f03af20546f7881312da26ec16f896913b626a45be87ff036a07ac10b91931f9a075c4778b4d1df61b54980429f866a1194535876501c6181c0268def102a204c4b68969135226ec4ed8a4f03d706d47ad82df042e07ac002886b0e6a3a1414f4117822e046419542ab9f421a920dec6450bde1eec00d81bd1092152c26d8031114e11e48e78bec85531fa4b0842a5882a3722151c05517e220ba12acbd111a600c40f4c5e7030201d209dcb7d21ae2694183842d253e42bc18481e8822304449d540278232202413188d90e621cd48768221131e267c4e489ad0d42009c12a83eb085a04ec76842a1885a43b41ba429d9a1a2024479811927ea41146d2868f053a435c6488ee31f2225c214ec79d05060b543aa88a30f5614547fb4289849644d213ec65d0fc109be2f787b92291098e08c874f186a4262128c7b90c8a3594b2a801d17660ba47ca8d98849b17bc3dc88ca847b0bfc876922d04432d345d58c071f0508762fd82628423448c28f420599a601bc85041e7a3ee155c02386d70cd507461888b7d10be301c46289a50e7641c40f341c39226051431b8037205a0ac445081ed0ee212b434586d8836f00dc81682a2834b000436e41a38d2a0c546ea419f90d234720cdc0012e09065e0008aab230a2a4a0c8cc8914a5063e0148c9113ea252c2ee84bd09de14620c3cb650d1605c60089750829f03dc6fc8d7482371d449cb82852b5503e60258aa281df0d7474c8a4481c7000447540a7956658dc542409380962a6a03cc3490ad60e6a03ac3f3014d01b68968ac680d724f443487b90bde36645d1826505da00c45fc8181047a1cfc1b64067a7a25a5a026c00115ed00ae49e82f5070a03841cf400d81fa22dc003d07717f1000e17a87bb18dd000646f88e311c200340158a4f00da2bbc0038003000201ac54e8067103a24ec01597e3009a06d404990251afa0bccbec849d0932105403c8a83072e02b428e83011aaa0c9c1ea833d00ea25f48498eba80f3000c6be82f3204a24ec40e97d9093201e438484470e2e37fc2b04093800601ac54e8301036a207449d84cc80d7000c40e8196809b000400197e300ce20748dc893b00560e74180804d0c5e01ac8128d7d05e65f6424e84992a7201e423183971e6e4a8406a4079800624ec384872b0bce5122035c81d000624ec48589730bda416c391817b1e3a121cb2b40078056293c003806d00d62bba036c02b1fa65f8a035c7a50002046c54e800300d62b8c53a8f411e7a06d47888d551d660f24845903119c501ae00087a502362a743558003127600ac398806b14d25d0c18090d080d71cc43d2800102362a74bf183012e41001e0038aee80af378c020805182f6125a003c00714d614741a38af2809b06d42fd87a51e823aec3cf8f1116a20c9a003c02b149e2bbc0008003000e24ec02683f5150a0e1c519404d809a2b8c53a8aa70602581c5df404d800e00ac75480010006060c026805115060e1c2038d6501a901467ac8e38809b1cc43d28003030624ec53581b5095e1d443a78a8315360e1c18084070b11001e000802b0006001c52a8a59148a290c52687310bf62374674843d13d200ac511801d00f20742003c02b04760004003804d162e2b8c53a8aa7147606d41808cf8809b0004003804d145e289451b87db145101360008007005608ec379800308ca01345388adf15460c04037863b0bf633cc34686891dda185c78883271f123e3c4cb80571a72024c0b88638809b00ac11d889500021bcc02695db0a1a5f8c3d285bf0e6206d425787510e9e2a6c400830119423bb46e0404d8f4a00ac11d945d0b7e01345348a670bf632c42648013226201b430b404d8f4a16fc398800308ca06d425780510ea22b1465084c70099001e015801d0006001c58b8ae314ea2a3c51d85fb0c7610f44f48079033d001e0038a2f144a28dc3d295db095d001e0038a6115162a0c3d2863b095d001e015801d000610f44f4800714e22b7c2fd806b00f317bc31d806f00060fd449d8cf30cfe232435f8c050c2e1af40c080ef0972139c24c8041117a17042a2406b95be000c21e83f512762b34679867f119230140c084810931001e001802b0476225449d806b2bb6143400189e901c624ec53587310f4a000c1fa839d08ca23b425781b50e9e1fdc400890b11fe19fc1da800680d7000c1fa839d005608eca2e805114d2299c2fd862b0992409c30940518f4a) (ReplayFast.packedGroup 6 0x1fdc4788b5b11e62ae41f49185297e2a2cbde889b021e228a0b4c00100ae047c379806704160134012889514d6038c3038b5d0f3a202468690e311e6098c1f4814d297e15cc2c08f8311461d54420885310a20b3417081a91c6a26d42b5856912e2424c0988fcd0086010479281fb2b3e11141dc411f81c6181c535802500ae013403386f315de000444a955304162d743ce8d0d0096438cab58263029a136446c857d157a3e0c45182a9021f214c42882e121da3652033caef00ce29ac012804d09be438c02b80e30c0e2d744048d0d04a223cc0a683e912d22df44ed810f05a618f41d18d2309762eac369834c821f038c303850d023d019e02680e300ae009453586070de61a9c03380010de6438c44a904d02d22a8c23e9447033e1fdc5ad88f111e62ae40a68573021d05a600086f309be438c44a904d1012343415188f3029a15cc2be90eb1136291c4208169021f38d441f85691bc65df2033c00109be438c44a80e30c0e554cab5975107d20534a5f858111364c84be84057804a29ac071860700ce013402b8aef16ba1e744048d0d053e1a143488ab721c653d45be9185047a2a2202bc4df27ea0a7c6f790e3057220246d2805709b232440878a5285730a7c5848b7d0d0a1b346968d9b1756225c50e40579b4a015a033c06715dd079e6ae88a080cf079c1058025112a019c11c804d053e29ac8718def00962d744048b7d136e0b8444e8bab1f9a2acc15bca9d230a2a12154caa7230a2a3a0f3c04d004a2254033823914d6038c0f38aee853f203c90641e7a1c637bc9fa86f30c0e202468680570d1e13646488a4f021f279c0da909d1eb6458c46b88d92126079c4b8406781c6181c53580250de614340268aef00af1e748718def27ea2d744048d0d0d1e25b45be8969137627cc4ed85d91b263e0c45181b505b5009657c8aef0002043c02b802514d6019c5968abf07c20a7c58788f50cfe3b4c62588f31f6a2aa454887f727a210540fb8c53215a0d4c06182f8853f00045968a6b00ae2afc1f080e3004a1a9c02588f32ad62aa43fb81bd88fa067e629972680cf00040878057004a29ac07187bb009a067c4a181bd00ce21a410b87f72d2d085e14f88ca837b012c54e8067037a1fdc6fc88f30d6621dc07b83c92f0106f626988690aba33d4416927d0d6619dcacb80c32ba9067e3dd80e314d61a9c15b847d176606f41548217033e37e412ac2bf10ed085e37980e30c0e4f4447983e104aa085a0dec0e30d4e11f45d987bb037a19142f782b90db601040fa82eb119e0aa426b8c692edd0ade3dd80e32b3e0adca6f8b9310d214ac5ff8c9c856f06f432285ef056e14ac5ff82b98d4e211c39242b78c8a17bc35381f7073e1b7c583872485531a9c23e839e821f000402b802514d6038c0878b1b16322ae45ad800116360aa44a1826e8553000458d93d10fee1a9c0cf80f8821f2bd40008057004a29ac0878943009a5a5c137c7f727a221a43f787ed04ca1ee47068e9d0edd09963f78265119a0adc17b410f8de629ac0718607009a09bc15187a5021d0a8e4788b5b20ae23cc52490eb029909be07186a70fee4f440cf808883d721a4137419f90d2314c4e590ad24fa0db41cd405795de015c0128a6b009a2bd4a27804b20ae07ac47888f30cfe0fa4151920f19222df45428de906ba25c474d8bfb082a2a74579819f103e37e443b80f705510a8e5768af5009a038ca2780ef0d4e0a8c15c87a3158d0ae635382a305ea1eec379860711e2415c47984d90792098c0a688d90b021d540d4808303aa07d45428af3067621a420a875e80af015c57742ab8fee067c9e84057800211940128a6b0eca038c3038057057213cc59693f914b62c3c0da97a920ae09446f88f5b164e32444b68969142a26ec4ed8d89043225c43688911108234743fb8f211b26145c15542d3afc2364a15cc057140a11940128a6b0eca038c303804f009a415c0f588f111e6046408f87a304a20534648896d142a26ec52781b52f5208647ad8d890557004c7cc4251a41e43ac529411f823e23cc478811920ae293c0da90eb201a364a02bc02514d6015c00080e3004a1a9c3798a6b0c0e13cc59693f914b606d426c905721d62c9c0b487f711e2045c7d141699a3a42b4426405781c61a9c30382510896013402581eb11e2415c025893d0de605a447983c9029a15cc26390eb2642291c43497dd0062060407b873f1996139ca28839700ad07ae3fb93d110d2347454e4169a0ae012c26c8a4b15a22a640da90eb10d237d468e8fa318f900965778af9009a0094535816903d62bd214fce0d0fd9095655e87a309b1085e5579637150107aeb4b93d103af2e4c0534169809a29ac0128af505ea1eec0b48dfd009e4f6c4878aed03a7366c34287f7199d05a682b81690f0e1e8c57a8def01c6513c17a893d01de23c4479867f0d1e0f24151848915022df4648835d1f9a2d342ce86d51bc6244424c884121e606049a88df915a105a6379804b01c6181c26c8af50f760bd449e8af3153a21a4bee825481df1eec3fb93d110d24d42012caef004a2be2024d0eb20ae37bc4ab899312d2012c0da91630026108443591f706463bec023c8ef21cd009653580e3004a013402384f30f4a112c0778049021f2d6c52441099f220a7a077cd9b14a5012668b8250808f1d943038a4f11e2)) (q (ReplayFast.packedGroup 6 0xd1e00090fe866f0004481432f80025c0a196c0012a810cae00094cc864b0004b6c431b8002545a18bc0012da50c56000963c860b00042474301800241fa177c0011c850bae0008e3485bf00044a042dd80022ca216dc001127d0b5e000894285ab000454942d380022b0215cc00114f10aa600089468547000451f425980022b9a128c0011659091e0008b22847b0004588422980022cc210cc00115a9084600086c68403000441e41fb800220fa0ecc0011635074e0008836836b000452e418f902a390208bc6a7110e0be42b1818e81cf25a481682b113c60842033c93d03b1010e0218aee80931b340e9404583f6053cbc2404380020094021804516ca01245918b0b0d0a34340b88b2080930004024806700862c4401280ca80cf1e2c0218049008a29ac071860701ce019c58740e796ca369457a40498002038c3038043008a2d94535878b00222bdc9e88d9b09b22c32022c043004a011400080cb250101160128af10002012402180e30c0e039c5988a7b16262b0c0258df1241e31e42918aad0cfe1a140a7867b0cee15ac2b480450082030c0ac957504b101160008b3100962ab41f0877704ce2a541e384150089039e000878b0e5e039c53c8a6f14ca1c7c92c97d302e5039e0008af70f161cbc44a871f01ce05cc57692591565039e6f883e9156e23d401c81b5022d0126026804914d62be43c5804b0e5e1c7c021954915da37c40b986d31bd2039a0fdc6af103e3932073cd21122a11940278d810d0a2bcc5428a9d029e039a0d7c6c90485043e2b4824281f318f400b40e788ca0cd46c0867f1b5a5e12021c04d0086038c0128a6b15e21bcc3038af50f16019a021c04301ce01340088a6b1566329c57940e78086038c0128a6b009a043c2d7801127a22254578872f16ca1bcc0258af3158e2a7407c80e71461043e00893d115e2340c5274043804a010c0d240678e5e415c4048d0d1eee222c4798c35035e046445c814c80b700049244043809a010c071805b00922be43c5889504161bcc30380670d4e00e4532804b09b22a5c55e847d029e19dc36486db122a1e9c02040398f16498c874872f0e3e00e409c842724862dec1c940398f161cbc42f926302e600e41f289bb142223d2033c78b0e5e498c874871f00ae2aca02dcaf90092019c02182f5127a0134071805b0d4e29ac025810f1539016e3c5872f0e3e217c0b48a6b1bde3bac09886d71f9a37fc48a841500b50766a9085430bda063e133982c80b70bd449e8a9d150a0e1402d8e33093505a608f813d87b645ba08fd04f0f161cbc42f90e91dd63b2c8b6410f88fa053c6ff86770cf61c4c36d8563137903e63c58bc3035e154444491cb0c8603e41828317031e1a4447b40e7927a039a07ccbcb1bca22e2073cbc711764f22033c04d0de6038c30380490f1629ac26c8af280930094578404395f20004012804d008629ac36e8025275e038c0248af120ae293c0da80670c8e37d40b98ab306d628c2033c1b5048e2aca02ac93d1bfe232c46685e71f29012652793af15e243a4397885f127a119444a804b0fa2181c0da8d030fee2a7402a87cb158e458c02486a700cd01260da90571bde32445be89e7136e155c024821880ab06d47d590e920ae012c303850d00aa37bc0b98c9112d21b5c4ef89db122a1dec831813d1871019e23e8d751bfe19dc46686db1f29015602a8a9c80af2dc48b88c9080ab24f4353847d23a2015436d8f1d0081010e02680250de6038c303804327a253ec9d7909d09b22962021d3d1004a29ec5398a7514864c14a5589110452076c0ec939713f223cc5d78913074226fa012caef004a29ac5b2890d0eca038c3038067112a1e740268b5d1012343414f804b21c636946f788f30cfe13644b48c910792276c0738ab729ea2c34745844310f636ac021820b230a015c544404394a606d484e8f211b26424c25c850d00c6010c73887cf146a1dfc2fb91210401039e648879d121a1d940738a87152e03e4524810f00ae29fa087c1f725260e2444740f9836a427479088d9212612e48fb806300c23e9451540e796ae2af2033c0f900ce01340128a6b01c6039c3c3810f0472047c5ab8b5b157d047e0008b650fee4f440818a8710f6604419797b50de21df4628814b09fe13942b6410f81c6009402680e70f46019c00889af27a2122447985af2b3d039e3798a6b0c0e012c26c80e715e9019e03380f9809a009457a8b6500224f442988d9b1ffa53d2033c02500ce13cc2258b570e21019e379804d004a29ac0718607009613640338b5b01ce2c9c5438abe81cf00444d78aa680cf00043fb93d100222a1c43d8a5b15522afc07387ef036a20b494e8db1076e304c5424025804a2be202bc2ff00ae2e3c44e405792da28646f58dc31b6a219a012caef01c629ac0128057009a019c07c820b0c0e2d743ce88091a1a012c87188f307d2043c08f920f074625b45be8a99155e26ec8c282e11502228c37a8d0a823f438c404879d16ba082ca7a8ab7297e46147c188a31512214c42882e11f9a3652087c80911e60fa4871879d16ba082c3de8aed241e25b45be89bb05c2228c44e86f51082342c60a8a8481f3019c0268057004a29ac08f8169021e0f3407c80e30d4e11f4197410f82d2047c07180570d4e1bcc033820b009a009453586070096438c551847d033e) (ReplayFast.packedGroup 6 0x2ecc0eb822d9072232c46685ed2029075e49e86ad07e61cfc5cf4199927a1f5c9e48bc682d71ecc2338b4681d7137426a93c92f0a5eac07b96010f6d01c657c8a6b0876012403880eb15e20134379889515b22acc1f0923916b631e4912909b2c6e161457988551ffe348484286210fb22dd44b689570f32269c4bc89bb133206640b7927681d70124021847700e2013440d975f1a5e03aa0adc77700821b7c0bc80a102b503ae02086df156631e433f82f8816317bc12e407195e2010c0248477016201c41ce83208163206c6978de308ba37fc23e86a901622fe2038c7d70f8201c49e486ad10722eb2057c089009901d60258aac80e30bd43eb893d27920b0c41c81810e7e01d2034c93d0e7e512424d405590360152024caed009202bc44a81d7087605ac366822d05720b4c12c863319a61a04767807100d2417c9ee8f4f01d6263c17e422d8eca08b2132d0a114d108b6342804f2e920cb20ebc049087605ac02680af0876075c02482d700861ecc53594d30fee08b4bae86952ab2201c558422d90d209920ebc0490876075c0b5c16b0451075e21d8049015e0134535822d0086075c18c835708e90c663d98c151686066c5d98d7f11ea03f488d422dadfa115434a8092840b0d747e68718814b1f649068c9080932bb40268465015e1d9444a843b00922ccc1968ae9040a29ea024c043015e0124116813508762ccc0528ae922ca29ec59586270c2a23d4478880506320a1c39e88dc814b29ac5798043014a0d5e0c48a84814b1ecc21e819b11ea0f24a2883bf01fa5fb45d980a5008208d428187b6826b1ecc434860b103634743f68a172f6a1d8c5a48134865b1a143668911167e3b3c7a78c7112ce327a116c04901124fea024c0af08762be40218b3305ea1ecc024822d055a0e7457982b7031229aa156c08914d508b617a87b310d2206c6c182ad1a3a08b43b1852119250ab63d988691c2103ce2328335078617ec28540af887602bc07994ff045105ae8b2848281e72bb444a80430e8210ec0b580af81e610ec0218741112a11940578b2515d208a4589916514f6297cac981ab0f3248e447888f5050e0f248ca82ad1656246c5e594a70fb22df47818f09136e4142057c0af15d90b7634585fb050b33cc85040af887603cc50280af08ca010c142832d0572091c0da92890f320b743cc86332512119444a87d11036122408e82d5029e0bfc0ee95f11f9a42bc936841512e22d344ac896b08ba26d44f2898b108240047fd89110ee2147c7b585111cae0d5a142c43b01e62814057846500861d0444a8c89050a29ac34a88f507920a1c31987411be20ab4578832188ca11b2142c6330d2a23d464482871e9e3b3c5028a4728ca298c3cc87df1be246d42c1925d0c26186c46b806f0642462c7e440af88ca010c44a8a6904b22b745708a9b149a1e646f887df25122b8c599828515065d845058fcd036249b44b88c912d6e265434c821b11e24974057816c850b119419a8459078503ce21d80430e820a145928ae904522c4c8b28a7b03563e0463c8aad158648e41da88f5050e0f248ca82ad01e62caa156c8950fa246d42bf85830dfe184c36485fb08f10a165768895008610ec156874102d72ccc142804d00861d0444a869519123b3c47a8f4f050e0fac5398a652476489448e8971236a25f42c1925d0c26186c0b591f087d74424559428594d209645708ab107d6534c6f8928907c2201c91292590d3225c48da897d246e0a140b592968127024c12c42ad855a2bb21e1c81b087a1202156c43b166611dc56c839d05ea119402187c10e8222541e1849d009a01241568a6a893b2ccc44a87d110360474026869511ea333c1e4848f8d9211e21e1c43b08ee2b64599839d08ca010c44a8335087a12240268695191223d47a7828714d62bc457983c907d20f0c48d929b00521e5c0ae8648891310f444a87d110360474240c45d029e2104bc289110ac606ba22ec14f2aea1fbc3f68cf51396099c2b483f31bb50ab6644869511ea0a1c3198f4f1d9e48e48ca845d09021cdc42a8bc9179606242108c3d0bfa279c1568ca8890318cc34a91b5151e160c92e8a0b0c3601bc7e44479829e090c2b485a888ef2a74535804b009910866f8891b084106266f8818888eb29d4b9a96bf157911b652787df15e50b7616e8d49078511766f88b1f151a06267ff891b0312324222cc6cd0d0a303c5ef445594ca29bc15c8a632b3e3b4cb7e443b91ca010a210cfff19210f0e5e48d210786331220fc47d029e320c3ac42c58d4e11f464194470082378c96a41e990d224f417a87bb1f1a234c0f48df8842f21a485687ed042e3834162433b90a62eac70d843506750bbe1778e70882743cc70a8970831337a4452400180020622204c0010ca9101e00088a8880b00043d740d1800203421ffc0012e9502060008080819b000406643f5800238821f6c0011b610fae0008da887bf0004b8540cb8002032a1eac00120690f4e000910a879f00043ad43cd8002355a1e3c0011c7d0eee0008e7c877300046b143b78002357a1dac00117ad0ec600084048757000427e43a5800211da1d1c0010b1d0e7e000862886b300041ac407d800201f21cbc00126dd0e4e000963e870b0004a79437580021e321b8c0011de10dbe000928086d7000498e436980023fc21a6c00126f9))) (q (q (ReplayFast.packedGroup 6 0x298a033c0d92b4e003457c824f00ce09740258aa515521e444258bd31bbe3ca48718ccc80cf093c02188e50096062a022c391001a01145b28a6b089249ec05780811956506471b85cd1102010449485670fda1fdc17780e315b2481c411405595463b5c550404594d62bb40268089009e0e7402a8045001a2be419a820b015a119404980d30392021c42095152a8e019c15a8ad90d2a3602049c04f0a1a239456c81a30d2a003457a8af111ea317418f928e80e3091c00682510f2208f457c83bb078e319c0684055801a0692022c00d15f201143b9804c808b010c0068af9066a082c232804d01120e7402a80d300e2021c4208f1500ce011456c4087aa8e244457a8ac704a62bb2038c04f1bfa116478a4067887a30a41308067104a1abc2708563170e166a033c54d2f0901560068089009e551c1ce833508ca14343e1808715b248e45768695008a2bd46c0884121c614fc1588b7d13c22bc47a787910a3d011664486950fee23d441683c928a100360068757008a0034127944f1d5101160068a6b1fd60154022800d2362093a02ac00d0eae0114006824f06aa24cc074404594d6011400683731fa63fac02a8a39001a3f4c7f58055127a0bd4127835500ce1f5c203843d0921019e00683731fa63fac02a824f01c628dc303872f0f160dcc1518355127a3f4c17a80e10de6101c26c831d087a28ec3fb8dff00cd015649e82f5001a093c7b88bc70306512413d85e70f82038c323840d0e5a475ca90404594d600341b98a31008a00343ab824f112a239402a809300e202bc21e8ad915da01340278af10d2a0b74ba788f504960c7c30a861b15e62b1c9d188d70bfa131421087e325123822049c00d049e1d5c7e9804500aa206c3e082f50126383a038c229164a2c4c574862700e22caa02ac04d001a3f4c12784730eae260c0f78045093e0154136801b11ca1f040278895011210f456c82dd077e59dc9e480fd08fe1eda038c1a317950156472804f112a01541148ae9014e01c202ac81b1fa61f0417a92bb0036260c24f88e5009e049c11e824704b201541ce80a10d0203ca02ac2590fa207bc44a8f69023a0152093c8e5009e22540448ad9014f0b74050c43d10361174049ce371bfd01563f9949b006215ac2e68b82808b00347e983730eae093c071804500aa28c2022caf9051e01340228aef27a253ec18e40458096013c2328335153a011422c8aec80ab1f1404340499fb6379c0b9400d801a0132015d1270055003e3428adc801b003c0068a6b135e0222007c04d087622540068b6514d614740278ad90d160a12006c00d087601240508049001e029a024caf9087600340478477001e003421d80550092010c0cc8135009a02b444a8093214229a45718a831ffe37bc10280a48127060c28e862f01aa2a1457991b7254219fc3648a6b05fe1f5446e400f88760034007808f8a3a01345358a3123fe2b62007c477001e015421d8043001a0124056808f0125028611481d714f5024e44a80d5009a071c132408f8f66023c2f7864b0eda14bc66b80a108a23a7a047cc1516860e246bf8d8e8057024c534400f8876010c02a87b3001a012449e802b001e049c0bd8447011e19440e78235025a102419885ed0b2a1cac5a981571b0908d60bd893d20b62e2c0a99784811f010c0248055087624f40078127088e00ac00e87b30bde023c0e781350c6a361412b913f28a2253cbc241cf8092010c02a800f0876003444a95db009a073c53541278f662ecca15930f046a194402085030b82509c391872b1196049c41c400f805624f40c18387192e003c01e85f6801f1ecc5d980410efe08d42f381fd0a06232c2e68839001e1042053ca6b014e013212eca7d0096298212ac06f0c2e4a8c67c41cf80960b7454d405580aa003402181cf14d5075e5d28ac2839f01344728ab30397440456c405595f229ac006889500aa013421d80d5038f0b7456c4179809a05ae06a889500eb428456c4055809a01240218477001a0154024844100862e740bd87bf127a3c7c893920707921fdc24c88c305e6339c6d58dd9039613543b1405595e21efc02a8465073a11b449e87d7210e0bd441793c910722104152891280e301d4114400d808601c43d9804908ee05e40b586df01fa003423e82430cfe1a9c356903909c6013447a88390ec60f24145400d81fa1b7c01e8043001a17bc23e86a90d5a2fe441c8243038e00740f5808f0add071e3d982f1038e360c6ac876282d705e43d98bb302d6075c3568bf91072073c14a804083af05ac5d981d704a908b60fa96e283af1ecc36d825c82d72ecc00687b30bde05ac5fc835f05ce0bc4bb8850508cd05ae2f781d7003a023c0b541d783ae4e7436d8c6d03e20e6a0bcc00d0f66239411686df01fa05e423e82430d5a40e427188390ec60cdc145cf19007505e60bc80fd0dbe00f43d985ef0c9614bc453872510721aa45fc907708a20a2c6c1856f048508b63d98bb3045a073c02082550d5a2fe441c829585ce233438d88ce84ab2ecc3d9804104ba09543d98839057a0eb20e7c00d0f66179c36d825d0d5a2fe441c835f039e0a2e14a828a84bb0afc1a4422d8bde192c297816b8a0a05aa0ebd1cf00810036472825d03ae110400641d7927a1ecc5d981d7030208b212ec93d0306075c23e86a9186e2fe20ebc93d0f66) (ReplayFast.packedGroup 6 0x3242838af521c642f451888e5006603342599244806700cc3698ec90c7e584a064c8e50f6a022432780eb1fb2152c95692db0b220d2433d81530179008e57c802315da01c4062c0d91509008e576800d00320b6c0128023018a012c54e800d15f2013c0388465015a07241c3801905b610f460b93bd0bee5c3c0fe822f0b9a05742b284b31a1103161c387b5011210f460b85f72e1e095c2e6822f09aa032406287691fb1008e0568aed009e00640128af911ca2b6402580710d2a025c85e82b71d9e2e2401140d9a45a3f3406640d1a40e2b72066d0e31be2034a05cd3f5053e2dfa057d0e3012e14fc022cbab014100660268af114d601141278019011202bc57c8c8d010102be022824f011202bc1b98fd300e2006405c8a31066a04a46f790e3158e143c425839d0f221bcc2328911122640ac36b8c3d205a08ac64889ff03863c7a05cc00d072d022e5b281a4808b29ac0228af0808f09845fc4045855a010c3a08071003202bc02280b921c61e4414f8def12d21194379839d008e2a1417f8daf1df62f2c04540b9815e006415684650de601c40218741073a011c421808b95f22c04579404588ca1bcc0218741073a011c0228af8808f37bc3c8829f21c6188c4258bd327ea24440a28b7d192225b44b489cf169a26344f389a3245a14cc0f082b101163bec0f681bb11b21ce419183270aae011a057cb6515f201c4156839d00321bcc232862310962f4c48884150d9202bc0338ad8815f045c57940a787e219c46d5839a80cf2f4c3c8884b12220514871853f247202642198a0311f2019a04cc095012f438c29f923916f902560a289cf140234a421b408b8f22212c5e989110dae10dc92281db036e3f1c289877080cf1e44425922d0141018e23e8c830081011664680cc806f0e440c18d4f104e42045fc83f3199500660268037001a1194033808b003201145378b0b161e12345448a53271628d417f804b036257c46ef833f012e02544e88cf71b5e1ce44a88969101e23c42be9400808b29ac5788465006e019c00c804516ca1a14486807101160262022c07101162be450280d9014e1e444258cfb17a60bfc36986d10866377c5a690e31e522df200cc03700ce022c0218741001a082c00c8b6514d601145858b0f091a2a2451a829f05fe08cc6ef90e312da25a45be89a3015e06ec0318950815f078c6d7833f012e42da022c01914d62d94105803700ce022c02187410d0a01c4536804b1be2438c6cd8dc50b9e203c4b6802912ae25a45be89a313de264c5788a850f22190417f8daf04663bec0dd855721ce0c9a00cc20b006e019c045800d08ca2be40228f7f168229bc5398a61197e289453b891117a610d421986d112e225d44ad89e304a6319c00c851f0df60ce405c404595f2082c2328aed009637c403890e315e21e444258bd3008a3ca421980a080cf00dc03380af0476010c5b2808f91ca023a057caed00ce29ac5b280370d0a23d41e4808910ae44fc609406794d62be40338a0500e22bb4232833515e2029e3c8884b17a6244436986d121c637c479480e71879019e1058af900e22bb4006954721c6119402583351be22bc4022d0bd0f22212c67d8f290da6094c5be8c3d13c20ac428f4037809a0114056800d08ca019c75180a7121a2d9453580af16162c3c2468a8914a64e2c14f81b105fe57c40258ddf046625b4014833f13a627940a089d108721dc401b8dbf1f8e13d428988a0815f2bc4232804500ce02b40538a6b00e22d94342890d1d46026647888f5053e20441f483d7009e25b40148b7d13a6279432085cf0f222a1452782ff03ba57c404c851f087236fc89140a79d4600345028af9014e29bc78a8b0b161e12345448a53271624445e982ff036205142198ddf0ee22314821829f1405029e00680a71efe2d045398a6114ee290c4888bd303ba1b4c368843312ea2d344f18fe71e5202bc28f8b7d0bae1a6c2ef88f4814f3a8c05380d101b32a3452b82ff245a377c0d88de901a742f48078b7e81a31e444258bd312221b4c3688df121c63ca405780e71f3102be36886d3109618f437c924518ce25d461e81dd13c6147a053cea3001a2c845488a5b0f320bfc0ee95f10362377c21a8433118a25d47e48b4d2d6e257c5be821b01f20d02033c04500ce0ab4224838701024a4c7278e3704062204749406795da2be4535804f1be202b4232804500e2438c57890bd0f22212c67d8f290da6293c7cc8029059e076c4f285d70a3d01160268aed08ee0e740338a6b16ca011412780430d0a01c40278def1b36216447a8dc50b9e203c014895713de264c78f80878bf6334c8ca861321ce12942ab4071801a2bd2033c045049e010c105800d08ca2be403383d3057208f4123825100e20b543c88bd305fe10d421989110da223945a68c671b5e2b6437a86f91712317439c894c80cf29ac23280ad008a019c00682db15f2093c1c8820b010e3c545858b0f091a2a245e982ff086610546ef90e3014215cc267822a81432df46e181e6810f1194056804515f2093c0438df1014e2b64644869501422a144078ecf21c648b47cc40a7808a093c21d40a1849e1a5447a83e71e9e3b3c6448df100861d040068b21152206245058cfd2369021e02186331e3d019e0068af9010e019c18a8093848e2f4c1284087801a29cc5308a771e16)) (q (ReplayFast.packedGroup 6 0x1c7c03380c580922bb205dc169153902e654e80b381662a12047caef15e22be454e80b9034a00343c5872f0e3e012457690e902d2023c9e8837f012a24f417687dd15b23bfc397878b10be43a438f8ecb02e6245409886c90696010205cc78b02d243a4397871f0092023c9e88aed0d4e02d40d2800d27a21a9c641837f012a4074176856300821b7c44340b5882a512448a86c9069502ce21683071a3e42bc5fd88b28157003449e93d107160bd404e87dd1cfe024a053c013224e381c892409987a22fa4921869d209e30ec695909b13ae11aa04bc63b0bf61a2c892916900ca3d7a04ac00d17e624f41bf80e101271fdc9e88dff11a1023e3c5872f0e3e23c4479939707b605342618c910c12300a038c44d15420c9454b818b2fb63f92037cb0b1a1e5dd2033c01307fe2a9454d8aa1064a2a8c0c588952a92322494488f51902205c767897080af55247c980568097413c0248a531daa2a22022c6851605010e474800c8057413c024401386260036535804d001a02640338071011e01141f080131fd6010c02588f516b6519c3fb806f16ca1a2c0158ae310f6040c8568092811f023c6ce406f80e22be2022c099009601140338071012a2e94229808110f601ba04ac067008a02641f0802a80e30114038809907c2004c7f588f50d22438c84d80899dc602e2022cb6515f20224006809907c223d45ad87f70cfe012c02281bd0809019e009806681270fb493e85bb2aad01be009800d25aa0fd2025c04d00de02640258b65039629aa047d10115c901be0098a6b00cf3fac21d404b801a004c04b8b3900861d04025822914f62c945978ac3152a1e441f082ff113223d48c98ddf21c62d6c0f2880f015625a45be8daf13422d340dd81dd0b4241c2025c09700de1bcc04a8093016a023c025808f012e024c04a806f0de602cc1f080131672212c3c88b3b17a6029c48888f5084a1a7434f896916fa410c5ad89a11f361dac838841720d5012e0098abb14fe2ac402580c500cd02d604b8093012a01bc3798607011e026405380b3ac6e2a32053c3e100262ce43c88b3b17a623d421180a7101e2d6a047c09700262ce4049808f0129025e04b8af8815727f409b811316f9025e02680130eae02ac19a80b500e201bc3798af121c6212c3c88bd3122202641f08c7916b648942c280a72476025c4ec8f9b016502d60068013168229cc5328a771efe29a459d8bd3084a14fc91d81d08167217c83891c920d502ae0268a6b0c0e0cd403786f300263fac04c807121c631e45ad858515e2029e1f0909b1dc6212c3c88057014e3e8c16c8cb6814f015c7d18ddf11b20c0c0f6885f23d902660098ab28127004c00683b901250256009800d14e62c149ac408f802600349c6973280df2be40268a6b008b003457a801321c62bb45598df11dc64964069402387e237da00cc6a9104a158c6978d428027004c0118b570031004e026801314d500de36d80338bc6385a009c013049e3f4c0198018804b10c48b6401395f229ac0228019004a023c00c80230de600dc0228465014e01c404a95db001a00945188a85149e150456c82ff1f9a48b46f08013012e01bc165853f0f6a2d340598f0904aa1fdc2d1409580e2008c3798465066a576c006904d14622b6404b806f2472265c0598fcf012a02d448981431755004e81490e314622a145638a4f05fe43849168de1002501165358af9008a01c405d800d006e01140118183014e02643b083c91d850116535804515f1029e00c88e5004901160388045006e006401288e5150a0264006922d1f9a008c379854115b243f404b8415175635745a689111136167436487f7080a351c8a1802f0ad6029a04cc00d2b49011600680370032008cad283870306305c2fb8761277a4f240fe86a918da173201bca6b15f200dc00c800d008a00cc05d8af4808b0064012820b0046119403880ab019202240688045058a0262022c101245a3f34871800d1bc20364022880f0ba63042022cb7d00890366916800d15a25f5c3fd8c751c7a0282068c019004a02ac54240c98032008c012807104161bcc232850d11ca576c8718ad9012e14fc91c8997172e3f3cb6d8a30806f29ac57c8019004a02ac0388037017702ec542403780e200640128023038202ac1058465001a239402580c915b2438c04b9239006e14fc0808045936e0b840688fcd245a0112068d5f918be2a3a064ca990f52034205dc2ff1bbe438c06440af827249aa009c013015e2df440785d311e2160433e40af97562d3480c89108133517487180230de6119410580990f522a045168ac5094e0bfc6f280970a7e265c5cb8fcf01750266105846515b2025c91c80991f9a48b40574099a472265c7e78a010096289c03780b5016602640a18bfb0db1034653e8a9b1f9a48b46f080ae819b1bac01a40c9a45a3f3405c40c5a7ea025c9168fcd169902ce4cb8fcf1222245405a81411755008e011804c810f366c0684023804629ac00c80b3049e013c04340b38032008c53584490166489c7e940b38032008c0278a6b010f003457a8aed16ca012c01288e51bde1a1442c8d9b11ea37142e7880f005232444f7898d010e2b62011ca6b0032008c1278fd300674614044402394d6008c576800d15f2031457a402395da008c00c800d15f20094027804b0166007419a846508b2) (ReplayFast.packedGroup 6 0x7ca4e8f69057e2ec2112c00d0cfe00dc17a8049042a2a140ef8324843b21a46b041e5860e0a82028c00d06fe0794629809a806f0034473821d16ca00dc02882250086461c34583b11506142454d42258026012401b821d16ca106409ac0430269087601b80510086461c6328051006e0894115930710120872115c04300a200dc112844d11e61bcc1d18a9d060e487c55f83dd1585089611280372a1508960288049043600dc9778829043a202445a9633163908760288af4843700341c0810483a7113407ac809065d00de047803681cf4f445ab8086806f0124028803716ca2d5c57a8bb9046d00de073803700a203d404781d281eb023c021805103ae0034028803707be012402187f706fe16e4478867f11e60f2402e8da7034e0ccc8f088c7299615a42b8405d801a0dfc02e809b066615a44634027a45a009a01bc00d00a200dc02180f503ce1a2c473975081eb003402180f511ce01440ebc1d7036d03d600688e70092014401b804327a25d44ab581190b722a7457a8205163a297c595862715d203d41878ec4840b0f6408c8af30407211466f8e29074215da0b2d7512ad601f4a77832f2ab2059487b41f395364bbc90341bb95f201145509045161d00de01b80e780a2039c57c4037801a239c01b81bb03af1bcc54e80b315f106de0db807c806f0034024803700860794473805103ad0796006837f18a651242b88e5f2e1e44fc0fe80410146055c1684037801a0144024810b071a38dc04d804303ca023c9e8803711e207be34581e7953a2ba48228ae4806f00340858049071a026c02193d111e219fc01b964883cb00fc0248051288e4f1c62981d795ea075c478868b0fce2ba20ebd2ef1012411458e405183ce0142096cc6511e1014600681d7009201440f281eb11ce04b20f2c1e503cf1fdc0f341ed801a17bc32588e7071e006c786854b0b2e08020f2c00d11ce07949e881e780a2542a0f0c00d0bde1ee4325838f00362124a4982e909fe07846128a9e83cb075c2f780490f72360c17888690fde3da476e41e19766506c020406b801a07dc1c0829a80a3075c0248b57001a239c006804903ae0144085804300d64f44ba888f30cfe04641e48181003a2a741ec81db026222dc345868f15c6324457490f32da9076e3dc8bb32076366418082ed05e600c402085970ed10606006882f17e23382035c93d008621a4035824d0fee37e447881810cfe1a2c5c58ae91536425c541405183ae0124047800d127a0dfc0e787b927a223cc1e48cd7088e01420ebc00d03ae2d9400881db08ae021a0edc1d7002223949e8823716c9075e00680490f72075c0ed81e111ce078e22687f7153a14ac16b804917de21a446682cd1d2e2aca0f0c1db153a23940db41db801a075c16b8049008611343fb81db11ce2fba0edc7b910d22e4c98788cd1c8e0bda0ebc0490086075c54e808f036d075e04781d1801a073c37e864f0f725d449e8867f010e3d9400e82e90ae244fc66341cf801a1ee41bf82571e32141466b84ff014615c20e5ca35191228ba0ddca9d036f2be45768aef150a2d2c8278de7241e3f6c21690af16fa0892024c0490099024604881a282272b9434596f680930034473804881971a2c40888f08093010c089804916ca032c07cd1870d160ec454d8adf29162b92065c1130086032c0248b6508ca03e40db84650226010c065804916ca24340e181c70376189c6ee81c995060c1c2d841c796322b94569809120d9070e0068183071a24d4224887918f506de23281130086032c0248b65038603e60db81c7053e06ec80480f9162a28e404b8ae081f340246ee80f915bd071e089804300922d9458c8b2115522b9414b8a9083870034085805f196507060068381069d03e600988091a1a222c564869116fa25a44d08a85085203e20ddc113166a01245b2829f154a2a8c977872f1a1a23cc34880f2836f003449a837f08923a1c43c95910929015602a94e1069a021c9e887d103121a147ed8bcf06b20a1c2fd91250c26160c648896913ce1bb410e830d07f60e9c25191ea8197003447380ca83631c1c3678eb4834742845724199801a2d940858e370086021c3fb93d11c9e22043618d13068d062e8c380550d0a2c3c55b948b1611032e08980ca83132e6458740cb81962bb20a9c00d071e24c42f787c50c96212400d8f1b0a9612c47868c5120fa411a089c1130099051606a8074828342845174113811e044a09bcb65026b04d49038a9a826b23c490f83b0825b4f44a854113809200449e881132a1504a62178931058d049e9e888f10d0a2adc5db8aa0822701240088043022646c4a7d8b650a3a07ca08ecaa315164d0c56f4117801a0bd41c581831ee220c4712411380860124081c01102034f440438b6481f34d0429440f380262a8c075c71f21ad03a6bd3872881cf2a748228af481c700f436d923d068503660278465008a2bb2068c00d127a0dfc01681810d5a407439f944880930034473804881931c3c77c40b9811a19da047c8e700190116009804480cf212c9144049809a2be40338049162a2ae4551963317a62fa405c921f179248542c291b480932bc4033878b0e5e552438f8a9d02d2012404740b9883a490a047cab315da0f4420e909b0729019e0268aef15f22bc405d8af10086023c23280670de602e2033c78b0e5e)))) (q (q (q (ReplayFast.packedGroup 6 0x12a034c00d11ce00ac17a809501b22c9458e872f0f16010c574806918e62b5a034c00d00060d54015806905ea010c068893d0f8a421c05c86a923ae14d42428ce12892023438681488173003401580d905ea000c1aa893d01c220bc6ff8b2b210e239c04a804300d202e42c6800d164a2c74001835524e232ec0d483c91af10366006800306aa239c17a809517e624f402180d911e223cc33f83c92e62080c72240d9927a20bc843884101b234f429a40d9801a01a449e8d9f1c8a512436d80d8834323cc1e481a08173003406894bb0172080e36d944880d3003417a81831c4a01a43548bc0835f297c1bd8a408343234c918849482db1bbc131411f95060d9c51740d981a232e405cc00d01721212025c8f1240e1a4454d8adf023e2b82015c02b02da023c006800323363a24085879b15e25e2c06c836500962a2a0b6c00d0056082c473816d15f2036606c8aec82db000c101812194520d9c53e40d980262bc4944804f08ca000c0568a9d1fb609ac6f389711f9227041a0837d1f320c1c2168fac80572be406c802b15f102d61bd8a4e80570034473816d00064ebc05a81e5153a08141bd8a570056295205acaed02da013c021800306aa2a7411280b50ac6207c71b93b0816b02d42b58569001a512436185711f86173205ac00d1782119409088c7016a0d241998e5f15b606820b6caed15f20034473804f00060d540b68043153a08940d7802f103e158c11741af835e15ac2b4822a845f0d3c9bc422b801a19d41a7841b0ae108969e880e719124a2457041af88ca0894090c0130cfe084409081af193d089600680b50cf644fc5ee416d8026082c19a804f08ca000c056837d1382270c4e2899b153a379c7ed816d18120d044b88b7d04d6413c58a42039856080c103ca8906ce28d2101cfdb1bce08141b38a8d04062a2a102cde71fb628e451b8203a51239720f7c2430692048473b41e594a60dec51a40e7a7a23f6cba888f322ca556434c83d91bce039a0efc00d0c6e0dfc02887f707be3d348968dd70352018433f83331782158c05a867b25da2f72073cc911d963be2001c0030099026608c8202809348a486b403780263b0447a4003801a239c0218003013200dc05940038086000c5b2809901ce0122079d3d1010d000e04c93d1006e000c11c956b11e2046407983171ade02cc90d8c5b108a337c30383712452332444d8659297d03ce04c93d1000623c402181ef00060264021803704725fbcab5846501e64f44478820515e90326006820b03a62d7c48980c9082a50f20e9c01304724f447a3973d2fae283c0f240c98bca081a001c099006e000c02180b3a7a223cc6b780b307a22abc55c9325156102ce551873105c9000e02180992ea2319402180370132000c22580ed08ca03cc02497510cfe0324379813b0165035e006893d071a08540c182ed05e61cfc24b804102aa1b7c06b9731010a5e6a09dc00d06fe2fccb9886df0db6440a076c0591cc103269e888f307b20f6c1e794ef2c260da43988c8704c630d40768de701923242001c00d008602649e8803700920e2c3dd82f50276021c0e9800317ee0ca400f41d3801a24f402487bb071600dc6cf81de8277003402487bb0716010c04c93d1006e23cc1e48f652ea204ec33f81e3127a389445b8e45003e074a0f1d4ef0f46584a09dc00d00921eec1c5820b0086119404c93d1006e1d9407988f307920f6c1ec813b127a077e7128ce11c8a007c0bd81d3ab92181209dc01327a223cc4788369073e0f3ca7796131cb2131c09d40f3a7a25d444798119154e2a8c3988c3501e5069ea458ade81e35e6454c8a9b20da2a8a04cc099006e010c06a851d15b22b1c8308aee801f1a2c007409981e22d940d381d300862a7404c8ac3165e522c58e4099a59a20a404c8b192c66194a04cc80915ca2afc70e809883a703c45b28037034e461c024820b036e4c1c02181d30de6075c05996b883af4bbc11241b78eea00320d3cb6501e200dc02481df0fee23cc47883c90cfe06dc3e7804303ae00341bf8257034e0ccc46387e5057d06de006801316ca03c401b823903be1fdc478867f11e60464024820b11d2078c0db86f3044a02cc5978b1d15d2016429f857a844b004c47888f3023208e45548a9915362a8c29f81e5899215ea0f1c00d287a111c30041df96ca03c402480510086075a083c08d090903c60f2803703c603c43fb88f3112a010c02482250de603546fc810707461ab45b28a9d03be3112083c107153a00341e4844b07a20f645578ab9156229242648a0f225a3d340148061035227d41998f2f070628aa078c04903c600dc43487ed0fde40e407882770f0903c6006804910d2272c01b87ed2072158c3f78c5303ca078c021822519aa307c54e80f101461b7c33b95d50cfe018461295d117d20dac5578d41156103c64e580f1006259c412f87fd008103c64e580f12c9e1e82112cb6505ae09bc22641e383ca01244348b65006e2e4c3dd840b0086078c6c386c9193907965b287d1006e012402182250456048c57c889503c9048e006881f178220846fc87f700422d941bf80d10c9a2be447880c70cfe369c0e680b502462302115c049112a2d943e8805115f207960248765153a07945424225801a00dc024804310d20e2c5c987bb05ea102c5e88bc1043a1fdc41088f1044a) (ReplayFast.packedGroup 6 0x3de456c40c38242000a05cc00d190615a435686a9020e090a04ec00d0056239c0268af515de3434021819a80ff0034473803d80560692016c00d0f765a1c0f08df903d900ae001803d04b600ac01e8f07000500ae006803d0056000c1aa87bb05ea00b449e807f018e02e400f809d11a623545d980d911d216640bd865120b502e604780ef1b3e060203fc00d127a0bd43dd805f11d23dc47128bc10bda373ca418bb302b25cc2016c02b011e000c01e807f009a00b41038043023e1a54041d75111e21fdc10e402f86ce2a02016c03d0056023c03f804d05ea000c1aa80430c9a04ec9e8802f005a21045d98913082a035c69f402d8056023c03f804300060d5401e864d027601349e8802f010600b42c68599017205dc0a380db2962055c0a440b9810600ac047807f0086000c1aa803d0c9a04ec02693d1005e00b42cc858d05ea1eec6e780c30c4a051c05c40c3801a020c015808f00fe010c0018355007a193409d804d27a200bc01685990b1a0bd43dd8dcf0146309405c94b1010e19ea05cc00d01b60374245833304461dfa017c0b9163900b604182f500561eec467859101ce01fc7db800306aa028c01e80430c9a04ec0178271005a023c02693d1019e05dc0a380db2962030c0a4c0870685051e02693d1010e231a067c7bb008207d485c8d67082a509c94688b11229020e006802b011e00f403f800306aa010c326813b009e028c3dd8bc1028e0c0410084850422071478680610106033c0fa88c108c60afc0ac815106860eac56c4147801a2f0417a88cf0be200fcae4827312f605f476d80308277003417a87bb043a37e4042817d0806036cc08859e80ff0034015808f007a000c1aa810b0086193c09d886900fd04ee001803d040e031c08f86952ea101fe3dd813b00fe13fc78c407f801a0bd43dd8bd11782028c7398edd0a5a088c467833300fe37e209dc00d05ea1eec5e88bc1011e52741168f0d05d23da4020803102ea2f6c09d84ff0fde13a445f854a8277152445f90f482474324006411b836a0d9416a40e790e6178446740d787921d12063c2d506ce0a8a05ccb2b15ae016478740a3801a07c481b403d800600f41aa802b27760034022c7bb03ee4af4a1e403d801a239c021802b00060d54022944f0172369c00e804b01c200f4051816b01e20dec82780971499028ea27813b02361aea01ec00d039e076c01e84470ae2407405184d109fe463a05cc0430056000c1aa8045015a1bf40bc80b8808b2be4047804d008600aca27804f08ca000c06381e501c2074454e80451fb6483c8278b7d01ae2fec073811b8246014206bc00d082a3e7c5ee859d1e9e44fc0618292818f010c015804f08ca22540018355015a1bf407f80d7122a0034364944f0dfa008432680c7013621cc71b811b21f648f445881ef0d75046e00686c9018e38dc04d811b01ba173497685650485046e00686c9184a550c28185650ab2084445840d7801a000c1aa809b082a397c5ee81fd01ae173207fd0a101c7011456e40d78a0616742b284b72cfa13ac0288573153a1c3c3a2404b836a0dec151402b8056012c068c25b00050316169836305a902ae27c8ac2809700ac001804b277501be1bb8a4c80970134015806f001a010c105804b00562254056866d011e0a3c578814515f203540558aef0026489439790e9153a10741e88c3b158e2b641ca923b099204fc08d83ae81572abc0098a9715722ac43978bc5141e413c77f8fbd02e614e476580050326245409f93fe812b28dc1bc8ab880e33dec561406f979a000a034c2d306ee06d2025c04d001a00ac021804b11ce01bc3c580fe80970034015806f266e012c47380fe8097113439788151026498c42f80c500e100ae026800d112a000c0348095005602ac744402b800601a401581af012a225404780432bb605041bd8a5714aa05a4523402b801a025405688e902d60254015806915f200344748d65011e060c49e8c4f0d92000c02583550fee0f54068858b04622442068c00d11d22f0480e8409289202145109283066502560068069005624f40018355012a3a248cd810b0306008405d8cb509362f0420a87950bda254a05dc00d11d20bb4179809317f23f7406b4095801a01a4015800306aa02e40d780bb00860344473800d17e624f43e58095034102ee001806906aa00ac05c81af011e010caed80d10176038652a837b146d034600680b901a224f417682f301262fe40188b8b116e121c020855b0686038c04681cc8177004c9d78043127a1bcc0018355012a038447888f30cfe04641e4816d092a182434e8415088a51244898093028e53ec54e95510e3e23748b4837b061e371a05cc00d17e624f40c18c9701261ca43548bf917820bcc10a40938db60db2034c00d0006239c0348093017230ac0a480bb2b6502e6006809300d22254055c0ad021623a40a24093801a01a447382f5005624f40018355017230ac04980ab0bde1f140d0414994720d9c54640d9801a2f04a5d8ce12b920b2498c40ab801a00ac47380b90126000c03482f5127a0d54147801f013a23cc1e48ce11c8a05ecae48463181a0b24120847b1b6d024e00682f5127a1fdc843801f013a02ac36f809281730034034802b00060d5408588e91ee2389420a8bc10d5217b475e973080d300ac0348af9001a239c17a80950086)) (q (ReplayFast.packedGroup 6 0x5f0458c405d802a000401781a4806f0034474805f01a900be00683ef00f61e4a011c8f511e20a1c000839d1026132401b4021801a17ec00083ef21be102a00ac04d001a000400a8125112a23a41f780ad00460084225802f00ba085403a80ba80bb22542328001073a00fc00190a101fe2ba201fc0132ea21d14a77961302325564398871f2396435a017c00d005723a406a4023801a000400a838d11d20fbc232810b087a0fe437e8c59275e00ac0118dab1bf2073488380c08057004c000839d27a25d44a7d88f329de30d408c80ea802b003400088e9071a0fbc056805f1c4a00ac00a804c8057003417a83ef17c2110c49995a8802b2b64105801503c6020c14740158c62225400a90a100050056009874527a25d4464494ef0d3e1a74106857a8007003400083ef029e2d8457c8415091e2452000c00d11ce0174001802b000200545b28095007e010c0898809005d0176000802b00060b4c1bc82a2807f0054021801127a200be01581370029000600688e7005600545b28003000201a401780431ec200fa017c00300560004021803f002a00441ea8069240e2d92000c02b002a2d940018001018a01740018001005600bc06280150022010c037402f800600ac00080c5002a2d94017805d813e4c1c4048134805f000c0158001018a00545b2801102a6049a000c00d015a23a400080d5005e0134015801516ca068c078918700ba0ec2017c00d005e04a400a406f805602ca000c04d001a0054017800111d200ac07c8b6480bb4d3c0d3402f805600545b2802f03160132017c06f009900ae001802b005e02d4518402f801a239c026802b002a2d94001804300ba32cc019868b00e200bc686963a80e3000c0158043002a017465981870065017600a8043015a1194037819900b901be00a804b8086040a015c00d11ce000c025802b2b6600545b280c70086047c3458d0d02e23002025c00d11ce012c02640558bf613c411e404b801a017c02580ad0086119400a805516ae017600a8b650c6201f40078091010e0d64686880f1022062456685d71ada3bfc0d84055801a017c0258043005600545b280f100aa14740e4868b160214ea02ac01516ca071c0788631001e017404383591a1a1f44407881103122c545458acd023a039480887390b9e4502025c00d00be010c00a8b650022045c47386310096076412c821902ce08f2025c101002900ae00688e7009a00340158043002a501c33c844916ca012c02a405d801e14ea025c935191a21e43378d9f106900ae009801500060cd4105846516ca02b41be89c30056070c0278043153a01340d1800f010e402447a880f07b62df2015c28d1c6e22ac02040158006005401593ba807f01bc558402b801a239c006804300060054025940b00560d5402e81f7287a50ec0aa845f057601c400f823f007e4db40d483b3070901c600180150096502c015805d06aa041202ec071076e0de41e6404b802a034400a802b00fe089c021804d007f00344738015036e02ca00ac00d11ce005201eca4d06f628ba019cd15149900be548836514b5009635486db0ab60d0a00ac00d00860054015800306aa017401281af00963a24070802f2bb600cc54e904f007a202468688f30cfe026401f94490ae25c3c89f8051812619da01fcc8315e500f651e837b14b500ce01581f303ce481c8278809012e4282012c00d00ba1bcc01580150086119400180ad004a5e2c8cd811b021637b4064402580060d5400a803d00ba00ac2798043013600fc0128229163a2ba45978809240e343404980510cfe00cc0764025804a0132028c0b91931009601e800306aa026c2ce80ad0056010c04e805103e6079c01290a080a3010c02e802b002a13cc01e800306aa026c2ce80510186033c29f8a9d1dfe40247658e29158e2bbc57984c903bd033e0158af481872b941ac80c30cfe320a028c03f0306192c2f18050818713cc5268adf10122b8cb9e943904263c0205cc87d0ad2287a04ec03d00060d5404d805d008603542f18a9d00562bd4317859d007e060c0288025827a40bc0128e27169a2b7c0c780b880a3024c392867f2ea223c43fb805080bb00ac00a804308ca000c57c805d00963a240f294e1005e06ec0b280510fee072c644837b14990176026800308ca010c0158015009e3c1c1aa81a501362be40dd81650ad2014443e92c3072623cc1e4805c805f012cb9b837b08b50056232802b0006082c04e86f3002a010c0678c2b018e047c0618c01011e56cc01788091a1a1e7428688f30d3e1a741ec902f1b862df444e88a313e621442ec402f8026300408f80c7047256cc4048d0d11e61a7c34e857b099200bc4b740cf801a010c04e86f304161194056805f011e0134015800303ae2be4064c01301aa08e40649009205e4114067853f1dfe25b44e2837d085a347c87e8ac715de04fc26488090af6362a067c013208a40bc804823906b22b1456f880911e60f6c21594bf1145032611c8ad316322b942648a0f209e3bfc5c040b9a09e23c409e923e802b013457c800d002a01fc0158043013a576c2dc88e7287a082c0eb841517ee245448986c915ea411405c97512ad65cf434f80c8802b0034009804300fe50f420a81f711ce0cd41058465000602b402f837d138a258400a802b15f208e406a891310821e142768ac715de) (ReplayFast.packedGroup 6 0x2543d2819114990256009873111e20464000839d1cb230d438f802912da435c4f789b3084630fc6208575061221742934091a75e2ccc012805527a232246b8408399ae11441de407d8086016c022d7510057010cb2440259562293456f8add15c249649dc8f93241e00ac0b94023809a008c012804480eb04240524045801a23a444a802d815a0512012c02515f2003447487c50bde192c00d854b109212c4630800d0f8a0e3c00d8f0d2d0e00c42f7864b0a96165c42484b1005a19b4004825b1566396c54285c30e4a108c467815d026500ce10b8032804b003401188e9112a02b45998074804701340118045004a01f403fcac70f462bba03ec00d000201a49e888e90de6082c06a88f32ea201bc03dcaef00e3004c34e88f3023215ec30497c10992130c3088ecd05062a0479f88dc80df2b7c4ce826280d300341d4814f17f2017633d80630ac60a9a012c00d0002008c1c7801b0f8a00b432585ef10923c342a584ed09622fe40128e5b073606fc12281d500ba2c746b98afe80bb4f4401680a9005a53ec3e2801b0c9617bc2a584b9109213b43a68b152a1e1daa012c00d0f8a0e3c00d8f0d2d0e00c4016814f004a02c2022c00d0002008c47486f3041619b402f805d00d200341c7804480d3004c9e888f32ea20464a7d8aef02da3c9c3a7871f190e1824abb8ad1159e06545e5405d801a0ea40a78c9902b5008e105800900460174021806700b22c7456b87a308160c6a033c05500ce078cba8406780264f44000839d11e600fcba883e507c653bcab9836906c6108c1848731241630d4abb40558002002c024c00d029e0122005c001029e002c1e28f8b078210545fe84611226090c0aa884100a901760068023071e00240218af900b6017202fc00d071e1e1c7a1828e80bb00349e8975129de584c1b48731190e0114019405b8002053c3bb800b002900ce147863115622b7c5628add0dde2b848bd920f1f7a49649318eeb00575f6c4324023801a00040048895015a1434474802300562c741e78a9515d22b0c0d58b1301560ed491d908311ea5d44409818f12d20f240a7898713e61d741e082e30e8610540b185ff207900ae00680230f8a0e3c00d8f0d001223a416b8001006600bc013802b045a524c13680d706b500ae0159750804f0034000814f009200040a78027078a3e2c1e08bfd08c2090c0aa87eb00ab15ac3f4812319e900ce006801300460024474820b005e00cc9e89751191253bc34f869d2ae60da455b917b06c6108c1849577241500ce0068001029e00cc024c2690522477440f87f280670034000814f001223a4011838f00163e2c1e08bfd08c2052c12181550ad60b02017c00d11d22b62011c00d11d211cc011402ba9de1e2c1824027801a00048ee85eb0002053c40f856311962f9c121402395f2002c00a819b2ea10056000814f07821054228891500821b24087400b801a00041e491dd11ea1d1440f867f1c99002600688e700020054017800900160132004c00d071a0fbc5b28be10886432c94184010666124c04281770011002e0068015005e00044748465015a002c62c810b00460244013868b00b9009e0098a4d15d22b7c019829c8047004c006802f0002002c62c86f3002a13cc4748465073a009c0158023163a2c6429f804911ea23c4ba887f727561e4c08a928f02c101260068013005e00040058c59002a23a423286f3004e008c58c853f163a13cc1ce869f00aa55ac7a3804880ab004c0068465000223a400a802f00161bcc62c80270d3e008c545810b163a2c64916853f14aa0d9456684f30f9e0e7402a88f321ae3f9c033928510822c540ea877e80ab00343fb88110f262c545ca8299086a2dfa011c00d002a00bc000800b18b2042c47484650de6009c0158ac7002613cc50784c908ca00041ce80230d3e01549e8956b00b65f0202ac013141e13242328001073a015440488f31e9a016e480857a80ab00340098a0f08ca00041ce8a5b152200dc59087930fee23cc4808f4c806f13240ee872f1f5635cc89984ef231100ae0068001005e3164085802a804f13cc5748adf00662b945418d0d101223cc00980268017003400a802f09e600044748465015a0e7416d80370216002c01f805500b601bc034805e80df004c000839d161253bc58c8c890bae23d429f81110e0d017e006801309e61194000839d141e017c3c987f711e632244788f4d0232435c0d98a5280bf0dbc34a802280b72b4c56696131a1901560098001073a293456f8ac515ba0d6457287ad1012483c34d90d711e500de006838d07de10f424a84012f5500be006800111d20fbc02f8ad9006e076410c802f16ca110c0378054805f003400088e915b2017c01b82190c6e0e9400a825103b208e4105838d07de11941ce8229065600bc2fd8e5307565314030833303520dd47a691630eca065c4068209245a02844ef8851112e13ec6a2402f84520764017805b048d00de006800111d22b6402f801507de1194056803716ca110c034806f926a2552034c001073a18c40438091101e20440534037801a005402f88e915b2119405680370d16024402ec05d0c6e469202ec68b0bf600041ce8d0d0c262b3426280cb014d00de0068013002a017c11c800111d22b641058465073a00dc02e80ed27a25d44ab5869f0d3a435c0e982832452))) (q (q (ReplayFast.packedGroup 6 0x2ee400d4037811e000402780c916ca005c072801b95f2006c075800700122bbc55993bb149e343416c869d0d3e45ec63b8d531dc621442d2802f8622380200dc0eb000e003c02186f300122ac45268adf11e223cc8bd8b730299001e0078b65009e002400b8001006e023c02f802f0f0e08e4325801b0186001c478867f01d61e7457e84712e521b2403c40078fee19bc07281bd01fa4ba4003402f80be023c1058b6500e603ac0178af9009e1d940048aef15662a141b1842311e2490c34e891911e645ec48989a501b225a419d84c31949017e0278001006e023c105800f00862d94004801705f6017c05f80d5082a113c22880e511e623c433f811900c603b40e9891281172b84574862315c5013e047804300e604b40274089832a032a039c08f177203aa027c017011500ae7c88088801f010c0158087008600ac28e804f001e005c039402b805623c4075802b009e00245b28af90086037406d88f5050e48b45768ecf01a6035c1f28ab081d7005c57a40d7809e03740048ab31e9e035c54240e181ea53ba06ec08f0086037428e800f002e002400082a901c22be404388f503120f2486f40dd811e000406e80c90086005c07280e7ac9223c2072c7f7033e19ba064c4510191037600b804f00860374007851d010e01ce57a88f5101e1fec4088ad9015a185408a802912d227bc4c086ed00e5037606e8043009e002400b8b6515f2036c55984232a8d037600b800900020aa4070808f01b90386229861f22b6032462640dd802e069206dc009002e29fc5448a9115060e7c76790071dc648ec06940d7815a0d8c211891301ae3b6200bc08f002d004e009829c81b3004c2bd400d8f26003206bc01305650346865800c819f07340064077802601da065c0132aed03261de800c818f3c3400640c58026435a061d49300190306a1d800c817f50f400640bba712003205cd1dd001902ce1bf800c810b0214006409d96c2003204bc0130371020e199800c80e7004c039407d87ee0032036c3ef001901860df800c80b30e2c006404b8702003201bc38f001900ce9d793d129f623c4345868f0d2223745268adf15062b8457197612416349c1858c190942462200bc017000226bc026804b002d00b69e8823680472fe402e4017811e01340118009112a02b4000803300fa112c0168043002e2c7452f8ac315ae01645748a951cc248ec31b90a1141e017401b86ad164a37e44348cf4802f010c004802300fa00b459e80330de62254056801700da0024056868b0d220ec43478adf150645ec7c889571922108c61f8999122605bc5ec4017800202cc2258009167a1bcc44a80010cfe01749e888f3023201bc34e80b10eca018400b8ab914aa2a2c5669729162e0f8c2118c4112d200a46488bfb13c627d487985dd0272050c779820f08dd005e009844b00122cf4000867f00ba4f4437988f300de018434e8119015a02d430480712f8245ec0d68dc7002e2a1489684230679018620795670c1e3962016c07d112a0184021802c80db035405f4061801a0e0c011807d089600cc000804301aa005402c8ae90c4e03b4309867f083d00563798001002a19fc20f93d111e601bc577800d07925f040d4833300c201b200ac015000101f60198023001200041ce850d00fa020c021809d163a2b0c57485fb0d16420c478923b012e204c0c78b250d82255c4f0872f1326169c46e84a900a5027600480b918ca0272041c07d00460004041804315f202e60048057275e2acc57888f111ea0f941438f9102e62bba02bc68b07621a3c5268adf00ae2b8203ec00d0066008c0048001008601f405c8e8114be2b0c5748a95247602ec0a7805d0d522fe48ee819c81772c749e88b2b1cc2182439885bf1a4a0aba05cc00900861434058809d002f002405887650de62254000867f00ba4f4447993bf02324f44037869d15de002459e80ad016a45ec4b4802912be286c00b8a85084602544898bfb14b2401443140b594fe025455e40b1800202c4059c8f52ea20f24023c14f008e0172058c013275e00041ce867f00ba544c9e894fb2e3a182461a88f30e9e1d3438f869f21ae25a46e98a8d013e2a3a02ec05d001902ae00080ab002b23d4ba883c9029e1ddc00a40aba75e1bcc000867f083e4f44479811900de1a7405594fb15722c5458b83e3013d02ae00993af27a223cca7d8001073a1c7c86b80a195e62bc404fc85f16e9027647880978fee07ac9e8405d829e017203ec001008600cc01180091566020c03e8af88107020c006407d80024ebc03e88f52ea20f240a7841f008f011c1e2407d95e21bcc000867f083e4f44a7d8af311e6217c5e4806f07c6109c48e403380122254056800105ae01f404b8043001e18c404380fb0fee4f440198ae881330a045444097804601f4225800905ae225402180970132024459e805504de5d443a2955929de026e04a957281332254011807d0896010c04b805b27a25d44aac94ef2c261cc46438ad8812f00240568b1d14be2b0c59b809680fb01f457c40979626483c1e78ae903560ed484188f52476063c648895d13e611a43a581ad1e06184a03ec02300fa025c0048e2e812f003444a80010086025c041c7b90105025e0078009015a4ebc02780fb004901f600482d70046010c03e8b3d012209bc3dc88f3004e23c4a7795732ab2) (ReplayFast.packedGroup 6 0x44fc10d83b3288e553c32890390b6a4b0c1218185010d004e0018007001e010caed8001073a119456c8019001655acba881190d3a031413f800d162e5f44a1c8b18801b581c38f400b8002006c00687f711e219fc03196488007000c00593d1008623ccba8811900261a3c1d8868b07c62ba457181091921004e00593d1000e010caed88f32ea20464001889500020e7400a80250de601bc34e801307c62df464889f312f2279c00e80ed15de001c01980351cb243642ba80de803b002c9e8800700865d4447980250de601bc34e811900020e7400180150026183457c93d111e65d4434e8119001e2bbc47983e31922279c003801d00020f2457987311cb2025425c84c3150a463c2aa8501051100d60038001073a5f0401987310fc22ebc0c98c84806728ec52c83fd15a100960058044802b002c9e880070086576c479975104160014379806f004a03b403d804b002900960058007001e010caed975127a223cc10580050de601bc34e811900061434035940b004a0f8c5cb802f163a2cac398804e805f4f44479975102321a741f18c91000e2a142118bfb005e28dc58b80af082500be04a8af2800b04649e88369079e53bc9058731050630d464880cb13ce00140c985548027292455c80131579009600180072816002c9e88ac3016a2ae2005c0070fa2010caed805f004a003c021800110d25f74001804900460b5c13788f1079e016c0054025800e010caed87d10006017c007840b1726000403480548007001c000839d08ca010caed800327a25d444798119004a00bc00c868f15be2b8c0098a4c805f001c0218003004a007400793d111e65d4408c867f08ca00041ce802f0de622dc037869d018a09fc14181db2f8228dc52a8e85159900be0218003004a001c00793d111e65d442328001073a00fc1b483cf29de0744744809a804b001c00795db27a223ccba88119000201b4232839d0f76016456c80a300321a7406282750e4203f43db8bb30efa36843bf8503181a0342001c007001e010caed80010fa221a4bee800300be008a001c7d10086119401c8002802716fc062400f80262d940078001004a00bc9e8808111e21a2c02180b6805f00940098b65001e001c3e88043005e183401888f111e6366c34786910d160ec45728a2f15be2b8452683e3159235446a9889116fa25a499e8515169a2604321815f00ed00c60038ab500a6087c4048072805f2d940188b01156a021a012c01316ca003c00080110102010c28e80328027003c000839d00ba4f44a7d8025002655ac47881190e3e1d3461a8b7d018a32444f3802f2a2a590cbaa80350aea109c2128baf04422c9a017ca5f164a2cbca5b8b2a804b01749e8800f004a010c017846500ae23c2017c02f004900d601a8109163d00be02e94fb27a200041ce88f32ea21a3c348802e804b2be401b800f0086021401280ab0161009602e93d111e20da4a77802519622b62012c00f27a223cc03283e311e253ec1b48025013e0c12042c0072bb5019655c94fb27a200041ce88f111e61c7c61a8119018901760d287d10086017400395db00bf014c56c405d8002053c02f805d00ca2fe202fc00300be2be2039c00728d1015e02b8ba880cb01f40ce405f8086003c02d80908073001ca70805301c62ba201acf9102e5003e021800f006a2d94a7d820b002f4f44ba8801723d100d6021800f16ca1f4400880350d1600e4029c5fb0d1600041ce801911ea184c1f283e3224a23c42c1802912ae27bc4c990e70946033201cc007043e18ec6868a36806b010c007801116ca082c5728ab515be1bbc14f8d0d16d61a4438f80cb032a147446e403188ca2d940038b0129c20062007c043041600dc01a93d129f6003c44a808b002600e4ab588f116d60f941f1869d01960654371400f806a53ec9e880370086082c4799751001e0464018869d07c6014c027c627009e2c72029c037006a4f4402188f30416003c01883e32ea21a74a7d80a0809f1d3c04488dc806b00d40d24039876e2b0a01ac03700861f441058001112a003c01a80690092013c0058af8806b001caed8001073a2acc28e868b224a449c578814124760f8c30988f100ca160c4e691b50052255c0028c6b0e8627bc4c980350b5a00e2027c043000201a402d8af8801f001c5178ab115d22b7c0078ae08073155c02940378086119456c8031000e010caed8ad908ca006400181a480331a2c00c88f0806353ec9e88001073a23c434f869d11e600be062871f04f22c5458e8b172a1e5e2200dc43f04ce034200cc5fb0d1600041ce88f50c260a1c2c180a6802f1a44347874f0e3e032c0ca819311ba1974705401396322c5458e8623162d003e1bc8038800f01340218073025a001a004c0131499001e00b80070a822d9457c8001001e002400b8007006e2cf402788f10cfe010c47983c9010a03ac379805f0a7e046400d801907c62df45278c7705b221440178baa80330e7452480c504ea3f9c01880191e89021607b808502fe04ba02fc119156229345b983e31f45013e075801b001e010c00b8009000e00dc59e800116ca013c37980ad0fee203c4088ad900be2b0c52895a124760b6400c819f12ae02e409880fd13320f040b78d3a80bf1fdc07580170012003c01b804f0de600045598405150a108c771819f026243f200dcb6501d6)) (q (ReplayFast.packedGroup 5 0x2c00f949d01464614036814f043a11e404e83c51bf259f43f48e6f113e12dc09140138002002c0218ad900da119400395db0302004c3459751112a102c0058765065a2bb2009c00100da002c0c080430556039a007c07f0005003655980991625002e047800a8013000c00087d1000a1a2c8508fed224e481c00485830e920a1c8da400b8152000e0478002801317ec31d85f4800b008c03e8046800701340038001001e000c5b28043000a00249e88081010e1bcc5ab88f311e20464345868f076228bc56f8ae515c62a0c1f180a500160b641b085f8801700249e8800f00860014001800116ca021c5ab88f3010223c41d883e30d162b7c08689a315c62b9466d8a83133a27dc04b83cb032609f2004c0070086576c0018b650fa2017a002c04300062d940008011135e03ca001c0070006010c002800b2ea200343458008801b001c007804300165d4433f80032ad60f240028001001a004c00a839908e211f400c808d002e020c36481a92e32482c595401595f20da45598a4f15de492c197400d8002003433f8007002a11f400c913f002e024c0ff844f06a5005ebd382df0692005c39393cd0b0e16cc29e980d0add00667c58050802f0b7c07440158cfe2be41b4832f031a53ba005c0050006001c02195db0fa2002c0298009807a2ba456f800915c9002e0028007001e010c001800b002a0e6400b88f311e20f2433f8001004a0004003867705f20d2404690ad0ac602ec0fd4017800a002c0038003008600541cc800f00021fdc07290ad01fa006c47a83c906b6380c148826100f2033c121812b19dd0056000800f002a23cc47883c90cfe006400b8c8306a2018a00bc0011c0602f400b87cf2fe1006603c834b16f236aa00bc001000e380c05e8c4d033e15a42db85c105d6165c99540158002003c3fb80e5215a03f422883c10792006c47a400b801e010c005400d800201b400380b322210016021820b00325d4400280170d162672002c007001e010caed8003003255acba8801305be005423893d104160014379806f15f25d449e880710a1a1a74ab58119000e502c00680b5172e00ba00cc013000e000c02195db0fa200640188af51566014c479917107c600ac57440198002003c00c8043003a23cc47883c90cfe01e4012ce03288e592403182671f1619cc3fa401d8002003c00c80130006010c16f80150fee039485680fd003623d41e4835b1c060f041308079048605545fc85630ad6048c108401b8cfe018c070401980c207c4a604015800e000402580c1017e070489f845126d6532c00a956b07920d14041401583ee0004003804b018202fc2288cab0082) (q (ReplayFast.packedGroup 3 0x23cc34583b10d220f8c574807515c5001e00280130016010c2058b93112a001caed8ab315b228c46bd800900190016007800527a2004c003800b0086576c44a820b0eca000c286806b28165d4447981192c921bcc56c869d15660f8c0148b97140e28243d8801516562a5431387311a4a44cc065908b0ea500560038a85084630fc5fd8a31015e1b62002c0130086082c00580030f0e000420580051726019c16b80268027010c56c8013002a1a2cba8868b0016000c00081e90042399a00ac2f500061e1c02c8007003e0924063800b10ea028c000806d002a1c84136803b0f6e03445d997fd2f89005600380590002) (ReplayFast.packedGroup 1 0x9a023c00093bf00050006047800103f2000a000c08f000200145b289af002200b2002c0430026001400393d12ea2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437587 : (runProg 6 (evenMask 217) (s2437587,get4 s2437587 0) p2437587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h43 h58 h59 h60 h61 h64 h107 h122 h125 h188
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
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
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437587 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2759,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z945 u67 67),Z3752,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1518,(R u57 Z2081 57)⟩,⟨⟨Z454,Z2846,Z454,Z454⟩,⟨(R u6 Z1073 6),Z4065,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1624,Z2330⟩,⟨⟨(R Z627 u69 69),Z3198,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1223 57),Z4135,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1778,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z781,Z3415,Z781,Z781⟩,Z1403,(R u6 Z1923 6),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2783,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z979,Z3868,Z979,Z979⟩,Z1540,(R u122 Z2157 122)⟩,⟨⟨Z506,(R (R Z2884 u64 64) u184 184),Z506,Z506⟩,⟨Z1110,Z4082,Z1110,Z1110⟩,(R u1 Z1644 1),Z2351⟩,⟨⟨(R u70 Z668 70),(R (R Z3258 u123 123) u125 125),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1286,Z4154,Z1286,Z1286⟩,Z1826,Z2480⟩,⟨⟨(R u65 Z821 65),Z3491,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1430,(R u7 Z1965 7),Z2660⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2806,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z999,Z4031,Z999,Z999⟩,Z1563,(R u60 Z2242 60)⟩,⟨⟨Z556,Z2900,Z556,Z556⟩,⟨(R u71 Z1150 71),Z4100,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1699,Z2376⟩,⟨⟨(R u7 Z703 7),(R Z3312 u124 124),(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1347 u59 59) u155 155),Z1846,Z2541⟩,⟨⟨Z875,Z3581,Z875,Z875⟩,(R (R Z1477 u89 89) u125 125),(R u71 Z2002 71),Z2686⟩⟩,⟨⟨⟨Z421,Z2824,Z421,Z421⟩,⟨Z1039,Z4048,Z1039,Z1039⟩,Z1585,Z2289⟩,⟨⟨Z579,(R u122 (R u121 Z2978 121) 122),Z579,Z579⟩,⟨(R Z1189 u8 8),Z4117,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1736,Z2416⟩,⟨⟨Z746,Z3357,Z746,Z746⟩,Z1381,Z1884,(R u122 Z2584 122)⟩,⟨⟨Z911,Z3644,Z911,Z911⟩,Z1494,Z2040,(R (R Z2725 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2764,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z950 u67 67),Z3800,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1523,Z2122⟩,⟨⟨Z463,Z2853,Z463,Z463⟩,⟨(R Z1079 u150 150),Z4069,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1628,Z2334⟩,⟨⟨(R u6 Z638 6),(R u122 Z3203 122),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u57 Z1231 57),Z4140,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R (R Z1797 u67 67) u107 107),Z2463⟩,⟨⟨(R Z789 u72 72),Z3425,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1409,(R u70 Z1938 70),Z2648⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2787,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z983,Z4018,Z983,Z983⟩,Z1545,(R u122 Z2162 122)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z2888,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,⟨(R u7 Z1120 7),Z4086,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1653 1),Z2357⟩,⟨⟨(R u70 Z676 70),(R (R Z3263 u123 123) u125 125),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1294 u58 58) u154 154),Z4160,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1830,Z2485⟩,⟨⟨Z845,Z3505,Z845,Z845⟩,Z1439,(R u7 Z1973 7),(R u60 Z2664 60)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2810,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1003,Z4035,Z1003,Z1003⟩,Z1567,Z2264⟩,⟨⟨Z560,Z2904,Z560,Z560⟩,⟨(R u71 Z1156 71),Z4104,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1707,Z2382⟩,⟨⟨(R u71 Z717 71),Z3317,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1365,Z1850,Z2553⟩,⟨⟨Z886,Z3599,Z886,Z886⟩,Z1481,Z2011,(R Z2695 u124 124)⟩⟩,⟨⟨⟨Z431,Z2833,Z431,Z431⟩,⟨Z1048,Z4052,Z1048,Z1048⟩,Z1601,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z599,(R u122 (R u121 Z2982 121) 122),Z599,Z599⟩,⟨Z1194,Z4122,Z1194,Z1194⟩,(R Z1744 u66 66),(R Z2429 u107 107)⟩,⟨⟨Z755,Z3375,Z755,Z755⟩,Z1386,Z1892,Z2613⟩,⟨⟨(R Z921 u3 3),Z3663,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1500,Z2048,Z2736⟩⟩⟩,⟨⟨⟨⟨Z141,Z2768,Z141,Z141⟩,⟨Z958,Z3816,Z958,Z958⟩,Z1532,Z2135⟩,⟨⟨Z474,Z2857,Z474,Z474⟩,⟨(R u70 Z1093 70),Z4073,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1633,Z2339⟩,⟨⟨(R u6 Z647 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1237,Z4145,Z1237,Z1237⟩,Z1803,Z2469⟩,⟨⟨(R u1 Z795 1),Z3445,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1418,(R u70 Z1946 70),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2792,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z989,(R (R Z4022 u43 43) u107 107),Z989,Z989⟩,Z1550,Z2234⟩,⟨⟨Z538,Z2892,Z538,Z538⟩,⟨(R u7 Z1127 7),Z4091,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1670 65),Z2361⟩,⟨⟨Z686,Z3298,Z686,Z686⟩,⟨(R u122 Z1315 122),Z4167,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1834,(R u57 Z2493 57)⟩,⟨⟨Z856,Z3522,Z856,Z856⟩,(R (R Z1452 u61 61) u157 157),(R u7 Z1978 7),Z2670⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2814,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1022,Z4039,Z1022,Z1022⟩,Z1572,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨Z566,Z2909,Z566,Z566⟩,⟨Z1172,Z4108,Z1172,Z1172⟩,Z1720,Z2390⟩,⟨⟨(R u71 Z726 71),Z3321,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1373 u123 123),Z1866,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z896 u66 66),Z3610,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1485,Z2022,Z2700⟩⟩,⟨⟨⟨Z440,Z2837,Z440,Z440⟩,⟨(R Z1055 u69 69),Z4056,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1613 u64 64) u160 160),Z2311⟩,⟨⟨Z610,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z610,Z610⟩,⟨Z1202,(R (R Z4126 u43 43) u107 107),Z1202,Z1202⟩,Z1752,(R Z2434 u107 107)⟩,⟨⟨(R Z763 u8 8),Z3382,(R Z763 u8 8),(R Z763 u8 8)⟩,(R u60 Z1390 60),(R Z1902 u69 69),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z928,Z3689,Z928,Z928⟩,Z1509,(R Z2059 u72 72),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2777,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z975 u148 148),Z3824,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1536,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z2863,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,⟨(R u70 Z1100 70),Z4078,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1637,Z2343⟩,⟨⟨(R u6 Z653 6),Z3245,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1275,Z4149,Z1275,Z1275⟩,(R Z1820 u164 164),Z2474⟩,⟨⟨(R u1 Z804 1),Z3472,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1426 u124 124),(R u70 Z1951 70),(R u60 Z2656 60)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2801,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z994,Z4026,Z994,Z994⟩,Z1558,Z2238⟩,⟨⟨(R Z552 u140 140),Z2896,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u71 Z1142 71),Z4095,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1693,Z2366⟩,⟨⟨(R u7 Z695 7),Z3305,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1339,Z1839,(R u57 Z2502 57)⟩,⟨⟨(R Z866 u2 2),Z3547,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1457,(R u71 Z1994 71),Z2679⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2819,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1032,Z4043,Z1032,Z1032⟩,Z1578,Z2278⟩,⟨⟨Z575,(R u57 Z2927 57),Z575,Z575⟩,⟨Z1181,(R (R Z4113 u43 43) u107 107),Z1181,Z1181⟩,Z1727,(R Z2404 u43 43)⟩,⟨⟨(R u71 Z732 71),Z3328,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1377,Z1879,Z2579⟩,⟨⟨Z902,Z3633,Z902,Z902⟩,Z1490,(R Z2033 u8 8),Z2713⟩⟩,⟨⟨⟨Z448,Z2841,Z448,Z448⟩,⟨(R u6 Z1065 6),Z4061,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1620,(R Z2326 u125 125)⟩,⟨⟨Z618,(R (R (R Z3184 u58 58) u64 64) u190 190),Z618,Z618⟩,⟨(R Z1212 u72 72),(R (R Z4131 u43 43) u107 107),(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R (R Z1771 u3 3) u43 43),Z2440⟩,⟨⟨Z772,Z3388,Z772,Z772⟩,(R u60 Z1394 60),(R u6 Z1915 6),Z2630⟩,⟨⟨Z935,Z3743,Z935,Z935⟩,Z1513,(R Z2063 u72 72),Z2754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2760,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z947 u67 67),Z3754,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1519,(R u57 Z2083 57)⟩,⟨⟨Z457,Z2847,Z457,Z457⟩,⟨(R u6 Z1074 6),Z4066,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1625,Z2331⟩,⟨⟨(R Z628 u69 69),Z3200,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1225 57),Z4136,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1784,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z784,Z3417,Z784,Z784⟩,Z1404,(R u6 Z1924 6),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2784,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,Z4015,Z980,Z980⟩,Z1541,(R u122 Z2159 122)⟩,⟨⟨Z512,(R (R Z2885 u64 64) u184 184),Z512,Z512⟩,⟨(R u7 Z1113 7),Z4083,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1647 1),Z2353⟩,⟨⟨(R u70 Z670 70),(R (R Z3259 u123 123) u125 125),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1291 u58 58) u154 154),Z4156,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1827,Z2482⟩,⟨⟨(R u65 Z824 65),Z3495,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1431,(R u7 Z1967 7),(R u60 Z2661 60)⟩⟩,⟨⟨⟨Z368,Z2807,Z368,Z368⟩,⟨Z1000,Z4032,Z1000,Z1000⟩,Z1564,(R u60 Z2243 60)⟩,⟨⟨Z557,Z2901,Z557,Z557⟩,⟨(R u71 Z1152 71),Z4101,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1701,Z2378⟩,⟨⟨(R u7 Z704 7),(R Z3313 u124 124),(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1348 u59 59) u155 155),Z1847,Z2547⟩,⟨⟨Z878,Z3582,Z878,Z878⟩,(R Z1478 u125 125),(R u71 Z2003 71),Z2689⟩⟩,⟨⟨⟨Z424,Z2829,Z424,Z424⟩,⟨Z1041,Z4049,Z1041,Z1041⟩,Z1586,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z580,(R u122 (R u121 Z2979 121) 122),Z580,Z580⟩,⟨Z1190,Z4118,Z1190,Z1190⟩,(R Z1741 u66 66),Z2418⟩,⟨⟨Z749,Z3359,Z749,Z749⟩,(R u60 Z1382 60),Z1886,(R Z2590 u113 113)⟩,⟨⟨Z913,Z3645,Z913,Z913⟩,Z1496,Z2042,(R (R Z2726 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2765,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z3810,Z951,Z951⟩,Z1528,Z2124⟩,⟨⟨(R Z468 u66 66),Z2854,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1086 70),Z4070,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1629,Z2335⟩,⟨⟨(R u6 Z641 6),(R Z3208 u125 125),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u57 Z1232 57),Z4141,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R (R Z1798 u67 67) u107 107),Z2464⟩,⟨⟨(R Z790 u72 72),Z3427,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1412,(R u70 Z1940 70),(R u60 Z2649 60)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2788,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z4019,Z984,Z984⟩,Z1546,(R u122 Z2163 122)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z2889,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,⟨(R u7 Z1122 7),Z4088,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1655 1),Z2358⟩,⟨⟨(R u70 Z677 70),Z3292,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4161,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1831,Z2486⟩,⟨⟨Z847,Z3517,Z847,Z847⟩,(R Z1449 u157 157),(R u7 Z1974 7),(R u60 Z2665 60)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2811,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1004,Z4036,Z1004,Z1004⟩,Z1569,Z2267⟩,⟨⟨Z561,Z2906,Z561,Z561⟩,⟨Z1158,Z4105,Z1158,Z1158⟩,Z1710,Z2384⟩,⟨⟨(R u71 Z720 71),Z3318,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1370 u89 89) u123 123),Z1851,Z2560⟩,⟨⟨(R Z892 u66 66),Z3602,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1482,Z2016,(R Z2697 u124 124)⟩⟩,⟨⟨⟨Z433,Z2834,Z433,Z433⟩,⟨(R Z1051 u69 69),(R (R Z4053 u43 43) u107 107),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R Z601 u5 5),(R (R u122 Z2998 122) u124 124),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1196,(R (R Z4123 u43 43) u107 107),Z1196,Z1196⟩,(R Z1745 u66 66),(R Z2430 u107 107)⟩,⟨⟨Z758,Z3376,Z758,Z758⟩,Z1387,Z1895,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z924 u3 3),Z3665,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1502,Z2049,Z2742⟩⟩⟩,⟨⟨⟨⟨Z161,Z2770,Z161,Z161⟩,⟨Z962,Z3817,Z962,Z962⟩,Z1533,(R (R Z2138 u58 58) u170 170)⟩,⟨⟨Z475,Z2858,Z475,Z475⟩,⟨(R u70 Z1095 70),Z4075,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1634,Z2340⟩,⟨⟨(R u6 Z648 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1269,Z4146,Z1269,Z1269⟩,Z1806,Z2470⟩,⟨⟨(R u1 Z798 1),Z3446,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1423 u124 124),(R u70 Z1947 70),Z2653⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2793,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z990,Z4023,Z990,Z990⟩,Z1552,(R u60 Z2235 60)⟩,⟨⟨(R Z548 u140 140),Z2893,(R Z548 u140 140),(R Z548 u140 140)⟩,⟨(R u7 Z1129 7),(R (R Z4092 u43 43) u107 107),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1673 65),Z2362⟩,⟨⟨(R u7 Z688 7),Z3299,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1316 u89 89),Z1835,(R u57 Z2496 57)⟩,⟨⟨Z858,Z3524,Z858,Z858⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z1988 71),Z2674⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2815,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1025 u5 5),Z4040,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1573,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨Z567,Z2910,Z567,Z567⟩,⟨Z1174,Z4109,Z1174,Z1174⟩,Z1721,Z2392⟩,⟨⟨(R u71 Z727 71),Z3323,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1374 u89 89) u123 123),Z1869,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z897 u66 66),Z3611,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1486,Z2023,Z2704⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2838,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R Z1056 u69 69),Z4057,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1615,Z2317⟩,⟨⟨Z612,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z612,Z612⟩,⟨Z1204,(R (R Z4127 u43 43) u107 107),Z1204,Z1204⟩,Z1758,Z2435⟩,⟨⟨Z766,Z3384,Z766,Z766⟩,(R u60 Z1391 60),Z1905,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z929,Z3690,Z929,Z929⟩,Z1510,(R Z2060 u72 72),(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z187,Z2780,Z187,Z187⟩,⟨(R Z976 u148 148),Z3825,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1537,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R (R Z500 u3 3) u43 43),(R (R Z2880 u64 64) u184 184),(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,⟨(R u70 Z1102 70),Z4079,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1638,Z2345⟩,⟨⟨(R u70 Z661 70),Z3246,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1277,Z4151,Z1277,Z1277⟩,(R Z1823 u164 164),Z2475⟩,⟨⟨(R u1 Z806 1),Z3473,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1427 u124 124),Z1952,Z2657⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2802,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z995,Z4027,Z995,Z995⟩,Z1559,(R u60 Z2239 60)⟩,⟨⟨(R Z553 u140 140),Z2897,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u71 Z1144 71),Z4096,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1695,Z2368⟩,⟨⟨(R u7 Z697 7),Z3306,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1344 u59 59) u155 155),Z1841,(R u57 Z2503 57)⟩,⟨⟨(R Z868 u2 2),Z3550,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1462,(R u71 Z1997 71),Z2680⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2820,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1034,Z4044,Z1034,Z1034⟩,Z1579,Z2280⟩,⟨⟨Z576,(R u57 Z2928 57),Z576,Z576⟩,⟨(R Z1184 u8 8),Z4114,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1730,Z2410⟩,⟨⟨Z735,Z3351,Z735,Z735⟩,Z1378,Z1880,(R u122 Z2581 122)⟩,⟨⟨Z905,Z3635,Z905,Z905⟩,Z1491,(R Z2034 u8 8),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨Z450,Z2843,Z450,Z450⟩,⟨(R u6 Z1067 6),Z4062,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1621,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z619,(R u122 Z3195 122),Z619,Z619⟩,⟨(R Z1213 u72 72),Z4132,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R (R Z1772 u3 3) u43 43),Z2444⟩,⟨⟨Z775,Z3390,Z775,Z775⟩,(R u60 Z1395 60),(R u6 Z1918 6),Z2639⟩,⟨⟨Z937,Z3746,Z937,Z937⟩,Z1514,(R u57 Z2070 57),Z2755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2761,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z948 u67 67),Z3756,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1520,(R Z2086 u43 43)⟩,⟨⟨Z459,Z2849,Z459,Z459⟩,⟨(R u6 Z1076 6),(R (R Z4067 u43 43) u107 107),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1626,Z2332⟩,⟨⟨(R Z630 u69 69),(R u122 Z3201 122),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u57 Z1226 57),Z4138,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R (R Z1794 u67 67) u107 107),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z786 u72 72),Z3422,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1406,(R u6 Z1925 6),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2785,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,Z4016,Z981,Z981⟩,Z1543,(R u122 Z2160 122)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z2886,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨(R u7 Z1116 7),Z4084,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1649 1),Z2355⟩,⟨⟨(R u70 Z673 70),(R (R Z3260 u123 123) u125 125),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1292 u58 58) u154 154),Z4157,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1828,Z2483⟩,⟨⟨(R u65 Z830 65),Z3500,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1433,(R u7 Z1968 7),(R u60 Z2662 60)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2808,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1001,Z4033,Z1001,Z1001⟩,Z1565,Z2260⟩,⟨⟨Z558,Z2902,Z558,Z558⟩,⟨(R u71 Z1153 71),Z4102,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1704,Z2380⟩,⟨⟨(R u7 Z706 7),(R Z3315 u124 124),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1353,Z1848,Z2548⟩,⟨⟨Z882,Z3586,Z882,Z882⟩,(R (R Z1479 u89 89) u125 125),(R u71 Z2004 71),Z2692⟩⟩,⟨⟨⟨Z425,Z2830,Z425,Z425⟩,⟨Z1043,Z4050,Z1043,Z1043⟩,Z1587,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z590,(R u122 (R u121 Z2980 121) 122),Z590,Z590⟩,⟨Z1191,Z4119,Z1191,Z1191⟩,(R Z1742 u66 66),Z2422⟩,⟨⟨Z751,Z3372,Z751,Z751⟩,(R u60 Z1384 60),Z1889,Z2594⟩,⟨⟨Z916,Z3651,Z916,Z916⟩,Z1497,Z2043,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2766,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z3811,Z952,Z952⟩,Z1529,Z2126⟩,⟨⟨(R Z469 u66 66),Z2855,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1089 70),Z4071,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1631,Z2336⟩,⟨⟨(R u6 Z642 6),Z3211,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u57 Z1234 57),Z4142,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1799,Z2465⟩,⟨⟨(R Z791 u72 72),Z3441,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1413,(R u70 Z1941 70),Z2650⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2790,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z4020,Z986,Z986⟩,Z1547,(R Z2165 u105 105)⟩,⟨⟨Z527,Z2890,Z527,Z527⟩,⟨(R u7 Z1124 7),Z4089,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1656 1),Z2359⟩,⟨⟨(R u70 Z679 70),Z3293,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u122 Z1308 122),Z4163,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1832,Z2487⟩,⟨⟨Z849,Z3519,Z849,Z849⟩,(R (R Z1450 u61 61) u157 157),(R u7 Z1976 7),Z2666⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2812,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1013,Z4037,Z1013,Z1013⟩,Z1570,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨Z563,Z2907,Z563,Z563⟩,⟨Z1163,Z4106,Z1163,Z1163⟩,(R Z1715 u2 2),Z2385⟩,⟨⟨(R u71 Z721 71),Z3319,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1371 u89 89) u123 123),Z1852,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z894 u66 66),Z3603,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1483,Z2017,(R Z2698 u124 124)⟩⟩,⟨⟨⟨Z434,Z2835,Z434,Z434⟩,⟨(R Z1053 u69 69),Z4054,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1610 u64 64) u160 160),Z2304⟩,⟨⟨(R Z602 u5 5),Z3158,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1198,(R (R Z4124 u43 43) u107 107),Z1198,Z1198⟩,Z1746,(R Z2431 u107 107)⟩,⟨⟨(R Z760 u8 8),Z3378,(R Z760 u8 8),(R Z760 u8 8)⟩,(R u60 Z1388 60),(R Z1900 u69 69),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z925,Z3668,Z925,Z925⟩,Z1505,Z2051,(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2771,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z963,Z3818,Z963,Z963⟩,Z1534,(R (R Z2140 u58 58) u170 170)⟩,⟨⟨Z477,Z2859,Z477,Z477⟩,⟨(R u70 Z1097 70),Z4076,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1635,Z2341⟩,⟨⟨(R u6 Z650 6),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1272,Z4147,Z1272,Z1272⟩,Z1812,Z2471⟩,⟨⟨(R u1 Z800 1),Z3469,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1424 u124 124),(R u70 Z1949 70),Z2654⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2794,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,Z4024,Z992,Z992⟩,Z1553,Z2236⟩,⟨⟨(R Z550 u140 140),Z2894,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u7 Z1130 7),Z4093,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1679 65),Z2363⟩,⟨⟨(R u7 Z691 7),Z3300,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1322,Z1837,(R u57 Z2497 57)⟩,⟨⟨Z860,Z3545,Z860,Z860⟩,(R (R Z1454 u61 61) u157 157),(R u71 Z1991 71),Z2676⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2817,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1027 u5 5),Z4041,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1575,Z2276⟩,⟨⟨Z568,Z2911,Z568,Z568⟩,⟨Z1176,Z4111,Z1176,Z1176⟩,Z1722,Z2396⟩,⟨⟨(R u71 Z729 71),Z3325,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1375,(R Z1874 u5 5),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z898,Z3613,Z898,Z898⟩,Z1487,Z2025,Z2706⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2839,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1057,Z4058,Z1057,Z1057⟩,Z1616,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z613,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z613,Z613⟩,⟨Z1207,(R (R Z4128 u43 43) u107 107),Z1207,Z1207⟩,(R (R Z1768 u3 3) u43 43),Z2437⟩,⟨⟨Z768,Z3385,Z768,Z768⟩,Z1392,(R u6 Z1912 6),Z2626⟩,⟨⟨Z931,Z3696,Z931,Z931⟩,Z1511,(R Z2061 u72 72),(R (R Z2752 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2781,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z977 u148 148),Z3854,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1538,(R u122 Z2155 122)⟩,⟨⟨Z501,(R (R Z2881 u64 64) u184 184),Z501,Z501⟩,⟨(R u70 Z1103 70),(R (R Z4080 u43 43) u107 107),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1639,Z2346⟩,⟨⟨(R u70 Z664 70),Z3247,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1280,Z4152,Z1280,Z1280⟩,(R Z1824 u164 164),Z2476⟩,⟨⟨(R u1 Z811 1),Z3488,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1428,Z1958,(R u60 Z2658 60)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2804,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z996,Z4028,Z996,Z996⟩,Z1561,(R u60 Z2240 60)⟩,⟨⟨Z554,Z2898,Z554,Z554⟩,⟨(R u71 Z1146 71),Z4097,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1696,Z2369⟩,⟨⟨(R u7 Z700 7),Z3310,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1345 u59 59) u155 155),Z1842,(R u57 Z2505 57)⟩,⟨⟨Z872,Z3553,Z872,Z872⟩,Z1468,(R u71 Z1999 71),Z2683⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2821,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1035,Z4046,Z1035,Z1035⟩,Z1581,Z2281⟩,⟨⟨Z577,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z577,Z577⟩,⟨(R Z1186 u8 8),Z4115,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1731,Z2411⟩,⟨⟨Z739,Z3352,Z739,Z739⟩,(R u60 Z1379 60),Z1881,(R u122 Z2582 122)⟩,⟨⟨Z907,Z3641,Z907,Z907⟩,Z1492,(R Z2035 u8 8),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨Z451,Z2844,Z451,Z451⟩,⟨(R u6 Z1069 6),Z4063,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1622,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z622,(R u122 Z3196 122),Z622,Z622⟩,⟨(R Z1214 u72 72),Z4133,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1773,Z2446⟩,⟨⟨Z777,Z3412,Z777,Z777⟩,Z1396,(R u6 Z1920 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z939,Z3749,Z939,Z939⟩,Z1516,(R u57 Z2072 57),Z2757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2762,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z949 u67 67),Z3757,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1522,Z2117⟩,⟨⟨Z460,Z2850,Z460,Z460⟩,⟨(R u6 Z1077 6),Z4068,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1627,Z2333⟩,⟨⟨Z633,(R u122 Z3202 122),Z633,Z633⟩,⟨(R u57 Z1229 57),Z4139,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R (R Z1796 u67 67) u107 107),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z787 u72 72),Z3424,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1407,(R u70 Z1935 70),Z2647⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2786,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z982,Z4017,Z982,Z982⟩,Z1544,Z2161⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z2887,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,⟨(R u7 Z1118 7),Z4085,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1650 1),Z2356⟩,⟨⟨(R u70 Z674 70),(R Z3261 u125 125),(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1293 u58 58) u154 154),Z4158,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1829,Z2484⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3501,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1434,(R u7 Z1971 7),Z2663⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2809,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1002,Z4034,Z1002,Z1002⟩,Z1566,Z2262⟩,⟨⟨Z559,Z2903,Z559,Z559⟩,⟨(R u71 Z1155 71),(R (R Z4103 u43 43) u107 107),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1705,Z2381⟩,⟨⟨(R u71 Z714 71),(R Z3316 u124 124),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1354,Z1849,Z2551⟩,⟨⟨Z884,Z3598,Z884,Z884⟩,(R (R Z1480 u89 89) u125 125),Z2005,(R Z2694 u124 124)⟩⟩,⟨⟨⟨Z428,Z2832,Z428,Z428⟩,⟨Z1045,Z4051,Z1045,Z1045⟩,Z1595,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z596,(R u122 (R u121 Z2981 121) 122),Z596,Z596⟩,⟨Z1193,Z4121,Z1193,Z1193⟩,(R Z1743 u66 66),Z2424⟩,⟨⟨Z752,Z3373,Z752,Z752⟩,(R u60 Z1385 60),Z1890,Z2607⟩,⟨⟨(R Z919 u3 3),Z3661,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1499,Z2045,Z2730⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2767,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z957,Z3813,Z957,Z957⟩,Z1530,Z2128⟩,⟨⟨(R Z472 u66 66),Z2856,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1091 70),Z4072,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1632,Z2337⟩,⟨⟨(R u6 Z644 6),Z3231,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u57 Z1235 57),Z4143,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1800,Z2467⟩,⟨⟨Z792,Z3443,Z792,Z792⟩,Z1415,(R u70 Z1944 70),Z2651⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2791,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z987,Z4021,Z987,Z987⟩,Z1549,Z2223⟩,⟨⟨Z532,Z2891,Z532,Z532⟩,⟨(R u7 Z1126 7),Z4090,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1661 u161 161),Z2360⟩,⟨⟨Z682,Z3294,Z682,Z682⟩,⟨Z1312,Z4164,Z1312,Z1312⟩,Z1833,(R u57 Z2490 57)⟩,⟨⟨Z854,Z3521,Z854,Z854⟩,(R (R Z1451 u61 61) u157 157),(R u7 Z1977 7),(R u60 Z2667 60)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2813,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1019,(R (R Z4038 u43 43) u107 107),Z1019,Z1019⟩,Z1571,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨Z564,Z2908,Z564,Z564⟩,⟨Z1170,Z4107,Z1170,Z1170⟩,(R Z1716 u2 2),Z2386⟩,⟨⟨(R u71 Z723 71),Z3320,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1372 u89 89) u123 123),Z1860,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z895 u66 66),Z3608,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1484,Z2019,(R Z2699 u124 124)⟩⟩,⟨⟨⟨Z437,Z2836,Z437,Z437⟩,⟨(R Z1054 u69 69),Z4055,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1612 u64 64) u160 160),Z2306⟩,⟨⟨Z609,Z3178,Z609,Z609⟩,⟨Z1200,(R (R Z4125 u43 43) u107 107),Z1200,Z1200⟩,Z1749,(R Z2433 u107 107)⟩,⟨⟨(R Z761 u8 8),Z3380,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1389,(R Z1901 u69 69),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z926,Z3670,Z926,Z926⟩,Z1508,Z2054,(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2776,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z973 u148 148),Z3823,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1535,(R (R Z2141 u58 58) u170 170)⟩,⟨⟨Z480,Z2862,Z480,Z480⟩,⟨(R u70 Z1099 70),Z4077,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1636,Z2342⟩,⟨⟨(R u6 Z651 6),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1274,Z4148,Z1274,Z1274⟩,Z1814,Z2472⟩,⟨⟨(R u1 Z802 1),Z3470,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1425 u124 124),(R u70 Z1950 70),(R u60 Z2655 60)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2800,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z993,Z4025,Z993,Z993⟩,Z1555,(R u60 Z2237 60)⟩,⟨⟨(R Z551 u140 140),Z2895,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u71 Z1139 71),Z4094,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1687 u105 105) u113 113),Z2365⟩,⟨⟨(R u7 Z694 7),Z3304,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1333,Z1838,(R u57 Z2499 57)⟩,⟨⟨Z863,Z3546,Z863,Z863⟩,Z1456,(R u71 Z1993 71),Z2677⟩⟩,⟨⟨⟨(R Z391 u137 137),Z2818,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1031,Z4042,Z1031,Z1031⟩,Z1576,Z2277⟩,⟨⟨Z574,(R u57 Z2926 57),Z574,Z574⟩,⟨Z1178,Z4112,Z1178,Z1178⟩,Z1724,Z2398⟩,⟨⟨(R u71 Z730 71),Z3327,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1376,(R Z1875 u5 5),(R u122 Z2578 122)⟩,⟨⟨Z900,Z3632,Z900,Z900⟩,Z1488,Z2028,Z2707⟩⟩,⟨⟨⟨(R Z446 u2 2),Z2840,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u6 Z1063 6),Z4059,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1617,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z616,(R (R (R Z3183 u58 58) u61 61) u190 190),Z616,Z616⟩,⟨(R Z1210 u72 72),(R (R Z4130 u43 43) u107 107),(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R Z1769 u3 3),Z2439⟩,⟨⟨Z771,Z3386,Z771,Z771⟩,(R u60 Z1393 60),(R u6 Z1914 6),Z2627⟩,⟨⟨Z933,Z3703,Z933,Z933⟩,Z1512,(R Z2062 u72 72),Z2753⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2782,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z978,Z3866,Z978,Z978⟩,Z1539,Z2156⟩,⟨⟨Z503,(R (R Z2883 u64 64) u184 184),Z503,Z503⟩,⟨Z1105,Z4081,Z1105,Z1105⟩,Z1640,Z2348⟩,⟨⟨(R u70 Z667 70),Z3257,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1281,Z4153,Z1281,Z1281⟩,(R Z1825 u164 164),Z2479⟩,⟨⟨(R Z814 u145 145),Z3489,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1429,(R u7 Z1962 7),Z2659⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2805,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z4030,Z998,Z998⟩,Z1562,Z2241⟩,⟨⟨Z555,Z2899,Z555,Z555⟩,⟨(R u71 Z1148 71),Z4098,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1698,Z2371⟩,⟨⟨(R u7 Z701 7),(R Z3311 u124 124),(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1346 u59 59) u155 155),Z1843,(R u57 Z2506 57)⟩,⟨⟨Z873,Z3555,Z873,Z873⟩,(R (R Z1476 u89 89) u125 125),(R u71 Z2000 71),Z2685⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z2823,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1037,Z4047,Z1037,Z1037⟩,Z1584,Z2283⟩,⟨⟨Z578,(R u122 (R u121 Z2977 121) 122),Z578,Z578⟩,⟨(R Z1187 u8 8),Z4116,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1733,Z2412⟩,⟨⟨Z745,Z3353,Z745,Z745⟩,Z1380,Z1883,Z2583⟩,⟨⟨Z909,Z3642,Z909,Z909⟩,Z1493,Z2038,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨Z453,Z2845,Z453,Z453⟩,⟨(R u6 Z1071 6),Z4064,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1623,Z2329⟩,⟨⟨Z625,(R u122 Z3197 122),Z625,Z625⟩,⟨(R u57 Z1220 57),Z4134,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1775,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z778,Z3413,Z778,Z778⟩,Z1402,(R u6 Z1921 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z942,Z3750,Z942,Z942⟩,Z1517,(R u57 Z2074 57),Z2758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437587 ok2437587)
