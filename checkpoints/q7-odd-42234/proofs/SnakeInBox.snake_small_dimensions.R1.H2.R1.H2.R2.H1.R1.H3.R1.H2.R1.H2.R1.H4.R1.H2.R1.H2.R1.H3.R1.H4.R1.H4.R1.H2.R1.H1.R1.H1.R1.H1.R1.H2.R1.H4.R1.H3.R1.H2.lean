import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2298459 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8523726942) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 136351925076026) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17248526513) (lf 68725718605853)) (node (node (lf 253969) (lf 3309861) (lf 253969) (lf 253969)) (lf 11745452195) (lf 127008023109831) (lf 59930162520133)) (node (node (lf 84023517438318590189256710) (lf 11275378728) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 417811) (lf 5436465223) (lf 132506789388489)) (node (node (lf 10537361557) (lf 12483436602) (lf 10537361557) (lf 10537361557)) (lf 279255615845777434) (lf 423386749323591702) (lf 140203907735759))) (node (node (node (lf 1597603) (lf 17249067261) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 131955757547606) (lf 56628540137507) (lf 56628540137507)) (lf 5570617411) (lf 53332690034775)) (node (node (lf 1433759) (lf 3244351) (lf 1433759) (lf 1433759)) (lf 11611234469) (lf 128106595147973) (lf 1892455)) (node (node (lf 1253401) (lf 15436128358) (lf 1253401) (lf 1253401)) (lf 30789681315860) (lf 14966972615) (lf 15973843146)) (node (node (lf 4228112411) (lf 16644186232) (lf 4228112411) (lf 4228112411)) (lf 11658900734477227884572) (lf 5973401625) (lf 4169459615997977296944))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 8486322024707362447494) (lf 17046683744) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 6778626117) (lf 105785658223678075989245982)) (node (node (lf 3422724115) (lf 3342667) (lf 3422724115) (lf 3422724115)) (lf 7449468967) (lf 1486237360290627659) (lf 130857387475110)) (node (node (lf 7969822186296669536392) (lf 11275395112) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954168982) (lf 114912858317001) (lf 16175177957)) (node (node (lf 1318945) (lf 138548666662936) (lf 1318945) (lf 1318945)) (lf 69823216672799) (lf 66526426767385) (lf 679987))) (node (node (node (lf 368645) (lf 3162391) (lf 368645) (lf 368645)) (lf 128105521160357) (lf 56630687899719) (lf 53332690018385)) (node (node (lf 1946361877) (lf 3285391) (lf 1946361877) (lf 1946361877)) (lf 62125695672361) (lf 6241755205) (lf 66527500738601)) (node (node (lf 120409073901723) (lf 15436144742) (lf 120409073901723) (lf 120409073901723)) (lf 12416639129) (lf 6107586579) (lf 69826572574823)) (node (node (lf 6644129827) (lf 117659958689846) (lf 6644129827) (lf 6644129827)) (lf 140200551866551) (lf 121510733373595) (lf 68726792364093)))) (node (node (node (node (lf 286739) (lf 141304358887647) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 119860189937736) (lf 125905692598437) (lf 125905692598437)) (lf 17248428193) (lf 68725987057741)) (node (node (lf 385031) (lf 3195179) (lf 385031) (lf 385031)) (lf 1417261) (lf 8486466157489704943750) (lf 486445941139456068)) (node (node (lf 118207768879251) (lf 12483338298) (lf 118207768879251) (lf 118207768879251)) (lf 3959840803) (lf 6375989323) (lf 136905372803273)) (node (node (lf 12684894365) (lf 14362484822) (lf 12684894365) (lf 12684894365)) (lf 104466222637210) (lf 122610110881991) (lf 16040911023))) (node (node (node (lf 172037) (lf 17249050873) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 14630518874) (lf 96218610196643) (lf 96218610196643)) (lf 13356277955) (lf 53332690001999)) (node (node (lf 1187857) (lf 3178821) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 128106595147913) (lf 61029808136231)) (node (node (lf 18143619751945) (lf 16644087928) (lf 18143619751945) (lf 18143619751945)) (lf 34638441930775) (lf 1712209) (lf 15973564586)) (node (node (lf 6375858207) (lf 17046839422) (lf 6375858207) (lf 6375858207)) (lf 139100906021037) (lf 66526426882121) (lf 141303419363561))) (node (node (node (lf 1122313) (lf 3178765) (lf 1122313) (lf 1122313)) (node (lf 2066251531580122365960) (lf 138553766936676) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 125907840311491) (lf 140202699612367)) (node (node (lf 5570256915) (lf 3342673) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 14698520779) (lf 57731273498697)) (node (node (lf 32437539397651) (lf 12483354682) (lf 32437539397651) (lf 32437539397651)) (lf 1515577) (lf 941365585509941392) (lf 16980484325)) (node (node (lf 10625473221738958618640) (lf 109962437656616) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11732696719070564040734) (lf 136903761928345) (lf 2072805))) (node (node (node (lf 630829) (lf 3162395) (lf 630829) (lf 630829)) (lf 8560118005452542083208) (lf 98530627489893313900199942) (lf 436900847076180000)) (node (node (lf 85771907383428) (lf 3187075) (lf 85771907383428) (lf 85771907383428)) (lf 11879702701) (lf 13758980293) (lf 66527500509225)) (node (node (lf 1286173) (lf 16644104312) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 6241689621) (lf 69826572574767)) (node (node (lf 11476983971) (lf 126456051843126) (lf 11476983971) (lf 11476983971)) (lf 140200551833759) (lf 999920078253801626) (lf 68726725247036)))) (node (node (node (node (lf 1204357) (lf 140754603065566) (lf 1204357) (lf 1204357)) (node (lf 1026915284316102788) (lf 131954818023496) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1153025970829394080) (lf 105181121531399715726917660)) (node (node (lf 647215) (lf 3309873) (lf 647215) (lf 647215)) (lf 7315234859) (lf 44535120453641) (lf 15906709733)) (node (node (lf 100615985488019) (lf 14362386518) (lf 100615985488019) (lf 100615985488019)) (lf 4094058533) (lf 7449862223) (lf 9150666052579048063176)) (node (node (lf 14832607389) (lf 1187936) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 122060287959190) (lf 140203773452463))) (node (node (node (lf 1220741) (lf 3162371) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 136354072559706) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 69825498701855)) (node (node (lf 663569) (lf 3162439) (lf 663569) (lf 663569)) (lf 8707709976289488486564) (lf 8560262142083443769540) (lf 495453140528185382)) (node (node (lf 3246879176145877762056) (lf 17046741118) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 34638307581975) (lf 62128917192783) (lf 62129722662957)) (node (node (lf 14966595743) (lf 109961363914776) (lf 14966595743) (lf 14966595743)) (lf 1135011022429847708) (lf 8120967257) (lf 9445818464107210014928))) (node (node (node (lf 79791760605864921497911300) (lf 3293453) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3837174995301750325256) (lf 138553901154406) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1026930679425286276) (lf 1144036915530088654)) (node (node (lf 10403111059) (lf 3318163) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 14698504387) (lf 62129454243881)) (node (node (lf 10404368998033204142098) (lf 14362402902) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136297) (lf 712787) (lf 16980484269)) (node (node (lf 10805813401) (lf 125355600674856) (lf 10805813401) (lf 10805813401)) (lf 17114325179) (lf 1794139) (lf 17249018073))) (node (node (node (lf 1679505) (lf 3178785) (lf 1679505) (lf 1679505)) (lf 32438613270563) (lf 118210990497987) (lf 6913040483)) (node (node (lf 47830433718291) (lf 1089543) (lf 47830433718291) (lf 47830433718291)) (lf 11879686313) (lf 14832771277) (lf 128108608659625)) (node (node (lf 6241361947) (lf 17046757502) (lf 6241361947) (lf 6241361947)) (lf 136901614182553) (lf 50583038361620) (lf 13503584176538181550126)) (node (node (lf 2751766563) (lf 139650191573046) (lf 2751766563) (lf 2751766563)) (lf 12819341473) (lf 6510321755) (lf 17249050813)))) (node (node (node (node (lf 1335431) (lf 1153061708313116862) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 119861129461846) (lf 30239724216359) (lf 30239724216359)) (lf 4765294659) (lf 121510666272924)) (node (node (lf 1695889) (lf 3277117) (lf 1695889) (lf 1695889)) (lf 4094009381) (lf 3837319128084159971336) (lf 15906676933)) (node (node (lf 6715326495144419672198) (lf 1089632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825508373) (lf 16040730831) (lf 9150666052578913616040)) (node (node (lf 2214846487) (lf 15436226662) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 1777753) (lf 62129856946225))) (node (node (node (lf 73735) (lf 3227907) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 15435874400) (lf 127005875298467) (lf 127005875298467)) (lf 55530505150531) (lf 69825364451407)) (node (node (lf 1712273) (lf 3162443) (lf 1712273) (lf 1712273)) (lf 7449485359) (lf 8560262142083443769480) (lf 130857454854342)) (node (node (lf 119307817394327) (lf 1187975) (lf 119307817394327) (lf 119307817394327)) (lf 279253966913847318) (lf 62128917192777) (lf 68726792429613)) (node (node (lf 12819095703) (lf 125354526933016) (lf 12819095703) (lf 12819095703)) (lf 69823216705591) (lf 8120901657) (lf 9445818464106941382832))) (node (node (node (lf 7379454313395251101828) (lf 3244303) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289447) (lf 139654083887216) (lf 128104984289447) (lf 128104984289447)) (lf 47833655337027) (lf 1144036915261587614)) (node (node (lf 1677893651) (lf 3309923) (lf 1677893651) (lf 1677893651)) (lf 16040583343) (lf 5167996997) (lf 66528037642341)) (node (node (lf 120407060603027) (lf 1106016) (lf 120407060603027) (lf 120407060603027)) (lf 8120639513) (lf 6107619411) (lf 139104396091597)) (node (node (lf 2885984291) (lf 138549740404776) (lf 2885984291) (lf 2885984291)) (lf 17114325167) (lf 414381199000682522) (lf 16711884985))) (node (node (node (lf 1417373) (lf 3293473) (lf 1417373) (lf 1417373)) (lf 102815948431523) (lf 127008023060679) (lf 6913024035)) (node (node (lf 47830836371475) (lf 1187973) (lf 47830836371475) (lf 47830836371475)) (lf 8855234388183685070992) (lf 15906611405) (lf 136904835915977)) (node (node (lf 4093878293) (lf 11275477032) (lf 4093878293) (lf 4093878293)) (lf 34638710399003) (lf 52232641470487) (lf 16175194287)) (node (node (lf 3020234789) (lf 12483035194) (lf 3020234789) (lf 3020234789)) (lf 17248542881) (lf 6241869901) (lf 16980353213))))) (node (node (node (node (node (lf 155655) (lf 8523726910) (lf 155655) (lf 155655)) (node (lf 95119098552483) (lf 138550948364346) (lf 95119098552483) (lf 95119098552483)) (lf 17248526497) (lf 6510321741)) (node (node (lf 385041) (lf 3227943) (lf 385041) (lf 385041)) (lf 12550791339) (lf 7896134315035445444742) (lf 59930162520101)) (node (node (lf 84023517546408279781031942) (lf 12214255621) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959873587) (lf 6376005711) (lf 132506789388457)) (node (node (lf 12684861595) (lf 13422362641) (lf 12684861595) (lf 12684861595)) (lf 103916399583387) (lf 396364601467912214) (lf 140203907735727))) (node (node (node (lf 873787397950718084) (lf 141304358969585) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540203047) (lf 136353804124246) (lf 56628540203047) (lf 56628540203047)) (lf 6644359235) (lf 53332690034767)) (node (node (lf 1695903) (lf 3277119) (lf 1695903) (lf 1695903)) (lf 12684992683) (lf 119311039013063) (lf 61029808365639)) (node (node (lf 18143619768341) (lf 16107044869) (lf 18143619768341) (lf 18143619768341)) (lf 32988704571412) (lf 16040714439) (lf 15973843114)) (node (node (lf 6375596059) (lf 16912449553) (lf 6375596059) (lf 6375596059)) (lf 12685107373) (lf 53332287348809) (lf 508967238280806448))) (node (node (node (lf 1237127) (lf 3178761) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 126459138850916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 97926681079912863791333380) (lf 122610245099727)) (node (node (lf 1812127763) (lf 3178833) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 113813212455107) (lf 1908841)) (node (node (lf 7969822190145161576584) (lf 12214255623) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167352037526) (lf 132505178595533) (lf 16980517101)) (node (node (lf 53328528793629) (lf 139648178307096) (lf 53328528793629) (lf 53328528793629)) (lf 11732412989545260630046) (lf 136903762043081) (lf 6577340466))) (node (node (node (lf 630789) (lf 3211543) (lf 630789) (lf 630789)) (lf 6789194545579406164104) (lf 56630151012419) (lf 53332689952801)) (node (node (lf 204821) (lf 3309935) (lf 204821) (lf 204821)) (lf 11215841098488869093392) (lf 7315497029) (lf 57731139051561)) (node (node (lf 120409073868947) (lf 16107044871) (lf 120409073868947) (lf 120409073868947)) (lf 16711622839) (lf 6241804357) (lf 62129856897103)) (node (node (lf 3615787041520735256611) (lf 119858981978166) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 140200551866543) (lf 122610245001371) (lf 8389492828)))) (node (node (node (node (lf 548883) (lf 141304358887615) (lf 548883) (lf 548883)) (node (lf 774711505958748292) (lf 13422559304) (lf 774711505958748292) (lf 774711505958748292)) (lf 855787295642878112) (lf 68725987057693)) (node (node (lf 647175) (lf 3309867) (lf 647175) (lf 647175)) (lf 3288703019) (lf 1646665) (lf 486445941139456036)) (node (node (lf 100615985504407) (lf 13422362629) (lf 100615985504407) (lf 100615985504407)) (lf 3959840787) (lf 7449731147) (lf 136905372803241)) (node (node (lf 14832378013) (lf 14630469649) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 122610110881943) (lf 17114718415))) (node (node (node (lf 303109) (lf 17249050865) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 125358956118106) (lf 100616656707747) (lf 100616656707747)) (lf 13624713411) (lf 69825498701911)) (node (node (lf 139273) (lf 3195205) (lf 139273) (lf 139273)) (lf 12684992677) (lf 128107668906181) (lf 495453140528414790)) (node (node (lf 3246879176145877778452) (lf 16912449541) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 34638307680295) (lf 53331750412365) (lf 1941613)) (node (node (lf 10805829787) (lf 92369177608216) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 48934106505241) (lf 141303419363537))) (node (node (node (lf 40134926082057) (lf 3195149) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837174995301750325284) (lf 139653278580836) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 125907840344261) (lf 140202699612319)) (node (node (lf 3025491222364862709779) (lf 3195229) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819243183) (lf 120410416439491) (lf 57731273498665)) (node (node (lf 50031738724379) (lf 13422362631) (lf 50031738724379) (lf 50031738724379)) (lf 3825655849) (lf 1080978823360118928) (lf 15906676941)) (node (node (lf 10625756950164884652048) (lf 117659019165736) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12819325111) (lf 136354006221000) (lf 16913465572))) (node (node (node (lf 9887797121271134814212) (lf 3195163) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560118009301034123400) (lf 98531217785703672605851654) (lf 436900847076114464)) (node (node (lf 85772108734596) (lf 3219847) (lf 85772108734596) (lf 85772108734596)) (lf 11879702697) (lf 14832738507) (lf 132506789404901)) (node (node (lf 2214830107) (lf 16912449543) (lf 2214830107) (lf 2214830107)) (lf 12416524441) (lf 50583441129540) (lf 69826438291535)) (node (node (lf 93469629776035) (lf 131953610063926) (lf 93469629776035) (lf 93469629776035)) (lf 9371806279240076607646) (lf 120960977551514) (lf 68726725247036)))) (node (node (node (node (lf 1335429) (lf 140754603065534) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 136352864600136) (lf 1368103) (lf 1368103)) (lf 1153025970560958624) (lf 139103053766861)) (node (node (lf 9961593105864873607174) (lf 3227961) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288703013) (lf 44535120437257) (lf 130307766132933)) (node (node (lf 118208171532435) (lf 14630469637) (lf 118208171532435) (lf 118208171532435)) (lf 4094058517) (lf 14027448523) (lf 9150666052579048063144)) (node (node (lf 8117414157133615939732) (lf 15301640209) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124077) (lf 118761685827734) (lf 9372026984762097385646))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 138553095848026) (lf 127005875314855) (lf 127005875314855)) (lf 4899512387) (lf 52232909938767)) (node (node (lf 1187977) (lf 3211591) (lf 1187977) (lf 1187977)) (lf 1433647) (lf 7969930299079227113608) (lf 131407277777063)) (node (node (lf 88520954929301) (lf 139271) (lf 88520954929301) (lf 88520954929301)) (lf 279253966913945638) (lf 53331750395977) (lf 68727060930637)) (node (node (lf 10671579287) (lf 117657945423896) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 6510288921) (lf 9445818464107210014896))) (node (node (node (lf 110512261243017) (lf 3326221) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837174995301750308872) (lf 139653412798566) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1026932878448541828) (lf 1004422578034032798)) (node (node (lf 84672462880915) (lf 3342687) (lf 84672462880915) (lf 84672462880915)) (lf 16040452267) (lf 981897982156300482) (lf 66527500755017)) (node (node (lf 102815008792731) (lf 14630469639) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136281) (lf 745555) (lf 139104396091621)) (node (node (lf 725166411895472272) (lf 126455112319016) (lf 725166411895472272) (lf 725166411895472272)) (lf 12819292335) (lf 51133398278171) (lf 17249018041))) (node (node (node (lf 1286277) (lf 3211553) (lf 1286277) (lf 1286277)) (lf 1342097980676988962) (lf 127007083520195) (lf 6778806339)) (node (node (lf 30238650343447) (lf 1106053) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833321) (lf 15906513101) (lf 136905372803303)) (node (node (lf 2214830101) (lf 10200743953) (lf 2214830101) (lf 2214830101)) (lf 1116994424628641944) (lf 50583441014804) (lf 16175194343)) (node (node (lf 55528088969251) (lf 109963645616186) (lf 55528088969251) (lf 55528088969251)) (lf 17248542905) (lf 53332555817037) (lf 141304224653533)))) (node (node (node (node (lf 1597575) (lf 140203706269886) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 14362083414) (lf 56628003282983) (lf 56628003282983)) (lf 5033730115) (lf 138553297944732)) (node (node (lf 1302663) (lf 3309885) (lf 1302663) (lf 1302663)) (lf 7315234853) (lf 3837319128084159954952) (lf 15906676901)) (node (node (lf 7895918115861830975622) (lf 15301640197) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4093943829) (lf 13893198023) (lf 16040960203)) (node (node (lf 4228128799) (lf 16107044881) (lf 4228128799) (lf 4228128799)) (lf 68723570860061) (lf 6510288983) (lf 62129722695761))) (node (node (node (lf 188423) (lf 3260675) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 16107044960) (lf 127005875364007) (lf 127005875364007)) (lf 6778560579) (lf 69825364418639)) (node (node (lf 1204243) (lf 3195211) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 8560262142083443753096) (lf 130857454854310)) (node (node (lf 6789122479188201341064) (lf 10200743943) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 279253416822489110) (lf 101553310987325458780586000) (lf 13429734148748914294828)) (node (node (lf 14966579351) (lf 126454038577176) (lf 14966579351) (lf 14966579351)) (lf 69823216705583) (lf 66526963769417) (lf 9445818463007429755056))) (node (node (node (lf 237585) (lf 3260687) (lf 237585) (lf 237585)) (node (lf 128105521160359) (lf 138555109113976) (lf 128105521160359) (lf 128105521160359)) (lf 56629748359235) (lf 53332690051161)) (node (node (lf 1946329107) (lf 3178861) (lf 1946329107) (lf 1946329107)) (lf 8781505959783715651750) (lf 5436448837) (lf 62129454227529)) (node (node (lf 120409073885339) (lf 15301640199) (lf 120409073885339) (lf 120409073885339)) (lf 66524279021593) (lf 5839151171) (lf 139104396091565)) (node (node (lf 6644080675) (lf 139649252048936) (lf 6644080675) (lf 6644080675)) (lf 17114325151) (lf 423388398255423514) (lf 141303956185305))) (node (node (node (lf 1679517) (lf 3178789) (lf 1679517) (lf 1679517)) (lf 11611234467) (lf 118211393151171) (lf 13060754226330580041762)) (node (node (lf 47832446984211) (lf 10200743941) (lf 47832446984211) (lf 47832446984211)) (lf 450611) (lf 8707854109071898132676) (lf 136904835915945)) (node (node (lf 6241361941) (lf 12214255633) (lf 6241361941) (lf 6241361941)) (lf 279256166205636650) (lf 52232641372183) (lf 140203907735783)) (node (node (lf 55528357437477) (lf 125356808634426) (lf 55528357437477) (lf 55528357437477)) (lf 12685090993) (lf 8389369947) (lf 1153060608667254972))))) (node (node (node (node (node (lf 286727) (lf 8523595838) (lf 286727) (lf 286727)) (node (lf 125905424130211) (lf 139650460008506) (lf 125905424130211) (lf 125905424130211)) (lf 17248493745) (lf 8389402717)) (node (node (lf 647185) (lf 3309863) (lf 647185) (lf 647185)) (lf 12550758563) (lf 8486430125394151096454) (lf 55531981545509)) (node (node (lf 87421443301523) (lf 12214902838) (lf 87421443301523) (lf 87421443301523)) (lf 3691405347) (lf 7449747535) (lf 136904835899593)) (node (node (lf 14832345243) (lf 13422960712) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 423386749323493398) (lf 17114718439))) (node (node (node (lf 1089541) (lf 17249067257) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 138552827412566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6644392003) (lf 69825498701915)) (node (node (lf 1695919) (lf 3309887) (lf 1695919) (lf 1695919)) (lf 15906218155) (lf 128107668906183) (lf 61029808365607)) (node (node (lf 18143619768329) (lf 16107217008) (lf 18143619768329) (lf 18143619768329)) (lf 32989107224596) (lf 16040845519) (lf 130857723052202)) (node (node (lf 4228112407) (lf 16912621692) (lf 4228112407) (lf 4228112407)) (lf 12685107357) (lf 66526963769431) (lf 508967238012370992))) (node (node (node (lf 1368199) (lf 3211529) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 131956697071716) (lf 1384489) (lf 1384489)) (lf 112713432342723) (lf 140202699612375)) (node (node (lf 3422740499) (lf 3211601) (lf 3422740499) (lf 3422740499)) (lf 4058562945784431853606) (lf 13893214411) (lf 62129454243941)) (node (node (lf 7969822190145161560200) (lf 12214919222) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552431766) (lf 132505178595529) (lf 16175177933)) (node (node (lf 53328528793625) (lf 100066832859176) (lf 53328528793625) (lf 53328528793625)) (lf 11732696719070832541726) (lf 119311441666201) (lf 2072825))) (node (node (node (lf 368669) (lf 3227927) (lf 368669) (lf 368669)) (lf 8560118009301034123428) (lf 56630687883331) (lf 436900847076180048)) (node (node (lf 237589) (lf 3342703) (lf 237589) (lf 237589)) (lf 11216124826914795126800) (lf 7315628109) (lf 66528037642313)) (node (node (lf 837756402579759250) (lf 16107233392) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 6241804309) (lf 62129856897071)) (node (node (lf 11208532131) (lf 12214599734) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 122060556427466) (lf 8389492796)))) (node (node (node (node (lf 548899) (lf 141304358756543) (lf 548899) (lf 548899)) (node (lf 1026913085091496068) (lf 125357748158536) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1153025970829459632) (lf 8389369933)) (node (node (lf 385055) (lf 3178801) (lf 385055) (lf 385055)) (lf 3020251173) (lf 44535120453701) (lf 468429893160960036)) (node (node (lf 118208171548823) (lf 13422862408) (lf 118208171548823) (lf 118208171548823)) (lf 3825623077) (lf 6375989319) (lf 132506789159081)) (node (node (lf 12684861589) (lf 14630920282) (lf 12684861589) (lf 12684861589)) (lf 103366643761306) (lf 122609976533143) (lf 17114718383))) (node (node (node (lf 565253) (lf 17249018097) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 126458467762266) (lf 127004935774371) (lf 127004935774371)) (lf 13624729795) (lf 53332690001951)) (node (node (lf 270353) (lf 3227973) (lf 270353) (lf 270353)) (lf 15906218149) (lf 128107668971721) (lf 495453140528414758)) (node (node (lf 3246879172297385738248) (lf 16912523388) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 34638307680279) (lf 53331750412361) (lf 68727060930661)) (node (node (lf 10805829783) (lf 100065759117336) (lf 10805829783) (lf 10805829783)) (lf 16980091053) (lf 66526426882073) (lf 141303419347177))) (node (node (node (lf 79790579942186610048679940) (lf 3244301) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3837138962656239321096) (lf 131956831289446) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 918844288368394372) (lf 140202699579599)) (node (node (lf 10134659219) (lf 3162463) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 13893198019) (lf 66528037642343)) (node (node (lf 50031738707987) (lf 13422878792) (lf 50031738707987) (lf 50031738707987)) (lf 3825655833) (lf 1080978823360086160) (lf 15906676909)) (node (node (lf 10805829789) (lf 119858042454056) (lf 10805829789) (lf 10805829789)) (lf 12819325103) (lf 136354006220952) (lf 2039929))) (node (node (node (lf 1286289) (lf 3244315) (lf 1286289) (lf 1286289)) (lf 8560118009301034107016) (lf 98531217821735768159698950) (lf 436900846807679008)) (node (node (lf 1237015) (lf 57349) (lf 1237015) (lf 1237015)) (lf 132503030849705) (lf 15906480331) (lf 136904835916005)) (node (node (lf 1946378261) (lf 16912539772) (lf 1946378261) (lf 1946378261)) (lf 16711622825) (lf 50583441129492) (lf 69826438291503)) (node (node (lf 1351717) (lf 136351656640566) (lf 1351717) (lf 1351717)) (lf 12819341497) (lf 122060489179290) (lf 17249050861)))) (node (node (node (node (lf 1597573) (lf 140754602934462) (lf 1597573) (lf 1597573)) (node (lf 30239321546787) (lf 138551887888456) (lf 30239321546787) (lf 30239321546787)) (lf 1153024871049330848) (lf 139103053766813)) (node (node (lf 1302673) (lf 3277113) (lf 1302673) (lf 1302673)) (lf 4094042157) (lf 3837319128084159971396) (lf 15638241477)) (node (node (lf 118209782145171) (lf 14630821978) (lf 118209782145171) (lf 118209782145171)) (lf 3422855189) (lf 14027448519) (lf 9150634525732254580904)) (node (node (lf 1302559) (lf 15302008932) (lf 1302559) (lf 1302559)) (lf 4094124061) (lf 999917878962077846) (lf 1974385))) (node (node (node (lf 1613957) (lf 3195139) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 139652607492186) (lf 100617059360931) (lf 100617059360931)) (lf 55530236715075) (lf 69825364451415)) (node (node (lf 1319057) (lf 3227975) (lf 1319057) (lf 1319057)) (lf 3288719399) (lf 8560226109437932765320) (lf 128108608413863)) (node (node (lf 119307280507029) (lf 1187847) (lf 119307280507029) (lf 119307280507029)) (lf 279253966913945622) (lf 62127843418185) (lf 68727060930605)) (node (node (lf 12819095707) (lf 119856968712216) (lf 12819095707) (lf 12819095707)) (lf 34638576148527) (lf 8120901705) (lf 8892402629997261095088))) (node (node (node (lf 6198790635083801870468) (lf 3162383) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 136355548954736) (lf 101716168335525) (lf 101716168335525)) (lf 1026932878649892996) (lf 1144036915530088606)) (node (node (lf 1220629) (lf 3195235) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 1679437) (lf 66527500754985)) (node (node (lf 120407194837147) (lf 14630838362) (lf 120407194837147) (lf 120407194837147)) (lf 3825541145) (lf 680003) (lf 132507057823949)) (node (node (lf 1335331) (lf 131952670539816) (lf 1335331) (lf 1335331)) (lf 12819292319) (lf 423388948615282762) (lf 16712016089))) (node (node (node (lf 1417349) (lf 3244321) (lf 1417349) (lf 1417349)) (lf 1342104577880981547) (lf 118211393167559) (lf 6778806307)) (node (node (lf 47830836387863) (lf 1187845) (lf 47830836387863) (lf 47830836387863)) (lf 16174686381) (lf 14832738501) (lf 132506789404873)) (node (node (lf 4093911069) (lf 10201735192) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 1761367) (lf 17114734831)) (node (node (lf 55528357404707) (lf 117660227125306) (lf 55528357404707) (lf 55528357404707)) (lf 12819243169) (lf 68725987057755) (lf 141304224522429)))) (node (node (node (node (lf 1335443) (lf 141304359002361) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 125358687682646) (lf 56628540153895) (lf 56628540153895)) (lf 5570601027) (lf 138553297830044)) (node (node (lf 1433735) (lf 3162431) (lf 1433735) (lf 1433735)) (lf 7315365933) (lf 114912455614661) (lf 15369543845)) (node (node (lf 7896026205551489900678) (lf 15301910628) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 32989107339300) (lf 14966972619) (lf 15906463915)) (node (node (lf 6375612447) (lf 16107315312) (lf 6375612447) (lf 6375612447)) (lf 8389107757) (lf 5973401673) (lf 508967238281003088))) (node (node (node (lf 319495) (lf 3293443) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 16643981408) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5167980613) (lf 69825364418591)) (node (node (lf 1543675923) (lf 3244363) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 1663051) (lf 1071984270166769830)) (node (node (lf 7969714099905612644488) (lf 10201653272) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642742935) (lf 101553901283135817486237712) (lf 13429788193594314162220)) (node (node (lf 14966841503) (lf 131951596797976) (lf 14966841503) (lf 14966841503)) (lf 69823216705567) (lf 53332287234073) (lf 811091))) (node (node (node (lf 368657) (lf 3293455) (lf 368657) (lf 368657)) (node (lf 128104447402121) (lf 139654620758136) (lf 128104447402121) (lf 128104447402121)) (lf 47834058006599) (lf 53332690051153)) (node (node (lf 172051) (lf 3309933) (lf 172051) (lf 172051)) (lf 1450033) (lf 6241787981) (lf 62129454227497)) (node (node (lf 102815008776339) (lf 15301927012) (lf 102815008776339) (lf 102815008776339)) (lf 11511308765289750265880) (lf 5839151123) (lf 9298240007367613317292)) (node (node (lf 2886000675) (lf 102266795671606) (lf 2886000675) (lf 2886000675)) (lf 105015911309487) (lf 122610379350219) (lf 1153058409375531192))) (node (node (node (lf 1679533) (lf 3195173) (lf 1679533) (lf 1679533)) (lf 12550774955) (lf 127007486173379) (lf 1876069)) (node (node (lf 47832447049751) (lf 10201636888) (lf 47832447049751) (lf 47832447049751)) (lf 483379) (lf 1695823) (lf 128108608430249)) (node (node (lf 6241624093) (lf 12215001142) (lf 6241624093) (lf 6241624093)) (lf 279256166205636634) (lf 423386749323591750) (lf 132507192058063)) (node (node (lf 6778331173) (lf 126456320278586) (lf 6778331173) (lf 6778331173)) (lf 17248526521) (lf 6241869853) (lf 2089087))))) (node (node (node (node (node (lf 548871) (lf 69826371108926) (lf 548871) (lf 548871)) (node (lf 125905692565667) (lf 117661166649416) (lf 125905692565667) (lf 125905692565667)) (lf 17248493729) (lf 6510321693)) (node (node (lf 253959) (lf 3162411) (lf 253959) (lf 253959)) (lf 837765199746654370) (lf 8486466157489772093574) (lf 59930162274341)) (node (node (lf 100615582834835) (lf 12482723845) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 5302214727) (lf 128108474212521)) (node (node (lf 10805813397) (lf 14362001425) (lf 10805813397) (lf 10805813397)) (lf 104466222637226) (lf 423386199232135190) (lf 16040911055))) (node (node (node (lf 73733) (lf 17249067249) (lf 73733) (lf 73733)) (node (lf 88859811084653856798556166) (lf 139652339056726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 3615931174303144902723) (lf 53332690034719)) (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685025453) (lf 119310502125705) (lf 56631493189671)) (node (node (lf 48932092846103) (lf 16643981317) (lf 48932092846103) (lf 48932092846103)) (lf 1499191) (lf 8781650092566125297862) (lf 15839346858)) (node (node (lf 6375596055) (lf 17046683665) (lf 6375596055) (lf 6375596055)) (lf 16980091067) (lf 53332287348761) (lf 508966138500743216))) (node (node (node (lf 1630343) (lf 3227913) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 136354743648356) (lf 26940786663433) (lf 26940786663433)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 5570224147) (lf 3293521) (lf 5570224147) (lf 5570224147)) (lf 11879702699) (lf 13758980291) (lf 66527500755045)) (node (node (lf 1269787) (lf 12482723847) (lf 1269787) (lf 1269787)) (lf 104465886920854) (lf 132505178579145) (lf 16175177901)) (node (node (lf 53328528777241) (lf 102265856147496) (lf 53328528777241) (lf 53328528777241)) (lf 11732696719070832476190) (lf 136903762043033) (lf 2040037))) (node (node (node (lf 630813) (lf 3277079) (lf 630813) (lf 630813)) (lf 8560081976655523119240) (lf 56630687948871) (lf 3579091739248066953248)) (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (lf 11216124826914660876304) (lf 14027432139) (lf 66528037642281)) (node (node (lf 981871590655615122) (lf 16643981319) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297257) (lf 5570600981) (lf 69826572574799)) (node (node (lf 11476967587) (lf 125356540198966) (lf 11476967587) (lf 11476967587)) (lf 140200551833775) (lf 122060556427418) (lf 8389361724)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773386943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026915284114751620) (lf 126457259802696) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1153025970829459616) (lf 8389369885)) (node (node (lf 647199) (lf 3211569) (lf 647199) (lf 647199)) (lf 4094009387) (lf 40136939708425) (lf 486445941139210276)) (node (node (lf 118209782161559) (lf 14362001413) (lf 118209782161559) (lf 118209782161559)) (lf 3825623061) (lf 7449731143) (lf 136904835670185)) (node (node (lf 14832345237) (lf 786449) (lf 14832345237) (lf 14832345237)) (lf 104466155389082) (lf 122060287959238) (lf 140203773452495))) (node (node (node (lf 1122437) (lf 1157564759124410608) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 131956025983066) (lf 100617059377319) (lf 100617059377319)) (lf 111063963566275) (lf 69825498701903)) (node (node (lf 401425) (lf 3342661) (lf 401425) (lf 401425)) (lf 15906349229) (lf 128107668906121) (lf 468430992672604198)) (node (node (lf 3246879176145877778440) (lf 17046683653) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 30239992635415) (lf 62127843434569) (lf 62129722662989)) (node (node (lf 12819112095) (lf 102264782405656) (lf 12819112095) (lf 12819112095)) (lf 16980091037) (lf 6510288969) (lf 141303419314353))) (node (node (node (lf 79791760533807327459983364) (lf 3260685) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3837174991453258285064) (lf 136354877866086) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 8412634141899923931268) (lf 140202699579551)) (node (node (lf 10403094675) (lf 3277151) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 14698537163) (lf 62129454243913)) (node (node (lf 10404224882845128286226) (lf 14362001415) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639543) (lf 1080978823225868432) (lf 16980484301)) (node (node (lf 10805829785) (lf 11275075624) (lf 10805829785) (lf 10805829785)) (lf 12819325087) (lf 136354006106264) (lf 17249018089))) (node (node (node (lf 1417361) (lf 3277083) (lf 1417361) (lf 1417361)) (lf 1400875) (lf 113812943986883) (lf 436899747296051232)) (node (node (lf 30238247673875) (lf 1105925) (lf 30238247673875) (lf 30238247673875)) (lf 16174686383) (lf 14027432133) (lf 128108608659657)) (node (node (lf 4093878299) (lf 17046683655) (lf 4093878299) (lf 4093878299)) (lf 16711622809) (lf 48384015106068) (lf 13503521126143398363182)) (node (node (lf 24741763391523) (lf 138550679928886) (lf 24741763391523) (lf 24741763391523)) (lf 12819341489) (lf 1810525) (lf 17249050845)))) (node (node (node (node (lf 1204359) (lf 1153061708313116862) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 139651399532616) (lf 56627600613411) (lf 56627600613411)) (lf 1597507) (lf 138553297944780)) (node (node (lf 1433745) (lf 3178813) (lf 1433745) (lf 1433745)) (lf 7315267629) (lf 3837319124235667931144) (lf 15638241445)) (node (node (lf 118209782210711) (lf 786437) (lf 118209782210711) (lf 118209782210711)) (lf 4094107669) (lf 14966989007) (lf 9150666052579047833768)) (node (node (lf 2214846491) (lf 15435874321) (lf 2214846491) (lf 2214846491)) (lf 8389107771) (lf 122060220711062) (lf 62129856946257))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 15301640288) (lf 127005338427555) (lf 127005338427555)) (lf 5167947843) (lf 52232909938719)) (node (node (lf 1450129) (lf 3342663) (lf 1450129) (lf 1450129)) (lf 4228259887) (lf 8560262138234951729288) (lf 131407143297191)) (node (node (lf 88520954929289) (lf 1105937) (lf 88520954929289) (lf 88520954929289)) (lf 252231819058266134) (lf 62128917192781) (lf 68726792429645)) (node (node (lf 14966579355) (lf 10201333784) (lf 14966579355) (lf 14966579355)) (lf 34638576148511) (lf 5973286937) (lf 9445818464107209818288))) (node (node (node (lf 7379382255801213173892) (lf 3211535) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824393) (lf 138554572243056) (lf 97318121824393) (lf 97318121824393)) (lf 1630279) (lf 1144036915530023070)) (node (node (lf 1677893651) (lf 3228003) (lf 1677893651) (lf 1677893651)) (lf 16040452263) (lf 5436448843) (lf 57731273269289)) (node (node (lf 102814874558611) (lf 786439) (lf 102814874558611) (lf 102814874558611)) (lf 8120639529) (lf 679955) (lf 132507057823917)) (node (node (lf 2617548835) (lf 136350717116456) (lf 2617548835) (lf 2617548835)) (lf 17114325175) (lf 423388948615282714) (lf 16712016057))) (node (node (node (lf 1679493) (lf 3277089) (lf 1679493) (lf 1679493)) (lf 11745468587) (lf 127007486189767) (lf 6913024067)) (node (node (lf 47832447000599) (lf 1089553) (lf 47832447000599) (lf 47832447000599)) (lf 16174686377) (lf 15906480325) (lf 132506789404841)) (node (node (lf 6241394717) (lf 11274616849) (lf 6241394717) (lf 6241394717)) (lf 34638710399019) (lf 52232641470535) (lf 16175194319)) (node (node (lf 6778298403) (lf 119859250413626) (lf 6778298403) (lf 6778298403)) (lf 17248542897) (lf 53332555816989) (lf 16980484317)))) (node (node (node (node (lf 1597587) (lf 141304359002353) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 126458199326806) (lf 56628003266595) (lf 56628003266595)) (lf 6644342851) (lf 1826911)) (node (node (lf 1695879) (lf 3211583) (lf 1695879) (lf 1695879)) (lf 11879686315) (lf 119310502125765) (lf 1062977070777794724)) (node (node (lf 7896026205551422750854) (lf 15435874309) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 32989107339284) (lf 16040714443) (lf 16040681643)) (node (node (lf 2080595991) (lf 16643981329) (lf 2080595991) (lf 2080595991)) (lf 8389107741) (lf 8120901719) (lf 508967238281003056))) (node (node (node (lf 581639) (lf 3326211) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 16912449632) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6778593349) (lf 105784551419033653416149022)) (node (node (lf 1812111379) (lf 3260747) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 1486230763086635074) (lf 127558852591782)) (node (node (lf 7969822190145161576596) (lf 11274616839) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104465954168998) (lf 101553901350691461298487312) (lf 13429788191944442740780)) (node (node (lf 8191210140627843104918) (lf 136349643374616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672815) (lf 66526963769369) (lf 811059))) (node (node (node (lf 630801) (lf 3326223) (lf 630801) (lf 630801)) (node (lf 128104984289445) (lf 139654889193596) (lf 128104984289445) (lf 128104984289445)) (lf 56630151028807) (lf 53332690051105)) (node (node (lf 1946361877) (lf 3342701) (lf 1946361877) (lf 1946361877)) (lf 62125695688745) (lf 7315529805) (lf 66527500738633)) (node (node (lf 120407194820755) (lf 15435874311) (lf 120407194820755) (lf 120407194820755)) (lf 12416639145) (lf 6107586627) (lf 1957999)) (node (node (lf 6644097059) (lf 109963377180726) (lf 6644097059) (lf 6644097059)) (lf 105015911309471) (lf 122610379350171) (lf 2072701))) (node (node (node (lf 918828892453732484) (lf 3227941) (lf 918828892453732484) (lf 918828892453732484)) (lf 102816082649251) (lf 127008023044291) (lf 57731139264581)) (node (node (lf 84022336846697872777953286) (lf 11274616837) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 417827) (lf 5436465227) (lf 136905372803301)) (node (node (lf 10805813403) (lf 12482723857) (lf 10805813403) (lf 10805813403)) (lf 270248416591036442) (lf 3468384250458863616022) (lf 132507192058031)) (node (node (lf 6778363941) (lf 131953878499386) (lf 6778363941) (lf 6778363941)) (lf 12685025441) (lf 68725718605901) (lf 69826438225983))))))
set_option maxRecDepth 524288 in
private def p2298459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26240598c27016a30d40a189750b4217bc5ed4c3787221f9a61ac9890bde30c41b78974986707f41904c318b422f6a617c1fd064930b63e289a0985703b46114c2781da26242a8861f1856309c4d04c2b8c3e03b44c48551185625d42d08580985702d4059806d11f230ac083836901d20512615c0b50166025449c811f019a0dbc0a24c298f0a204a613c59f0b0130962cf8c238aa21602610c0f70b01307e0a18c1d81da160260dc0b9016e1dd460cc7430f6d305e21f856a982b1d7c3da4c138aa215aa608c75f0d552f0e05b80b306ce2f0a607c5510ad92f7605b80b306920d4c5ee4c0d84721afa605c0b701661b0c370826d12f130263158800960f10fc5834c0786060cd2602c5390f4d300e05b80b30466098a600c3b3077210441d3898097ff156c5494bfd86161f0a5fdc56f17f3181c5fbc5550aae2a325fac93511ea02a406c80e115192fce1a48bf185f60cda41ac8eb10692fbe05c80b30dfa2fb623c84b4952f2a5c0494beb8a721e725f4c2fb06692f4e05b80b5069e2f4a5f3c0df063d2cce0718b3297cb24d447a80a901de03cc53a4be38dfa1ae2424c84900d52f8605b80b506920d3c20583cb12f92f7e1e8841097bb09ac119897c97b715445e84bd98dbe2f2a5ebc301152720cc5494bd588c215f25e9cbcf12f92f46071856c979f0f5c2094bcd81c60c7a5e5c43f0d112f26049876f10ba234447148b991d222e25e3c42b09d2114a5e2c35f178708cc1354b0b875e2c2a5e0c77f046e1aea5dfc35f067d2ef623c8a12974312045d04bbb89ea114a5dcc355176f012c0984bb58d921b2c4e44bb38b22128c2cb4bb1835a06e42084aa78c2a2a9a40cc3d90f0620625d7c7810a8a1ee25d6c3d710292eae23b86b8975311e45d3c7730d712e9617b840c963b0d3c58e4ba384560d0a5d0c77d0d712e7e3af8800973b1bdc3da4b9b84261b025ccc59f166d2e5e1098332972b0ee459f4b9384260d0a564c77515912e463b08800971f024c1e18b8d90b623844514b8b84261ac2595c4610d552c361378722824f049c595892706b200ac01483210f822c325c4c86111d221c2282c5030a09233647488cc90bf234c420c0931082217a5c3c3b3167d2e161cb837c970714e43364b818ab218842eb4b2b824e2cac48b4b7f963a240a5bec42909092dee3e98340965300b40148b2896f3187c5824b778a722dd630f866c824f16840934b7182c60e3a093c12716e12dce3aa807e92171d043da4127921e03b4093890b12052d463b588009217242c5a8891e921716642c9847912152d462cc8b5106ce23fc3e3891b0d962bf2093c12716392dc62dc892696df18bc4034b6d88f2164a5b5c7590f751d6e3ac875a96d319c43e14b678ec22d9633886aa96c719c43574b618ce21d8436286ac96bf0f2c1a04b5d84661aea5adc3e107112d663b6880296af19343c7881096ab11e435c4b5384260d1a5a8c8f511de16442c98343068206f42908b4f85aa029a5a6c4570d552d2e317866d0a0b1414400475b8eb601fa5a4c39107112d1e181833290d323a4434490b8b6e242a5a2c8050a22200a5a1c6450bcd215e049815110ae21ae475886a96831cb43628ad2967f18ac4024b3d8766201259dc57d0a1e200259cc76710012cde016802916652cd63c58810966715442b74b318c862cbe26785ec965b0e9c1c44b2b805a00a43e2892b165318142b94b278c3e2002592c77b10252c8e17e8320964308cc1a14b1f8c3e201258ec02b00522c6e17d8320963318944024b178c8e165a58ac77510212c4e1b38342962313442f64b0f86da0bdc1354b0d805a00a42b74b0b875a01fa584c91b15fa247a583c53909352c1622b859696071d844014afd8ce22bf2580c70d0e0e248c396891a95ff1ef42b74afd805a00ac3464afb8c8a165a57cc5f50fcd2bde419888704e5220e473888295eb1dcc35d4af387ae0d1a578c2fd15d92bbe3e0856e95db00ac014832095d7119c2be85110d552ba623c86be95cf00ac013825295cb2164571c8e711692b862ac863308ce15f256fc02d00522b762a9856e95b70bf41cb831c95b319dc2ad87c295af0bec1a5832095ab10fc3464ad38ce21a2a565c52315952b461428728959f08b437d86be959b1dcc3944acb85b2029a564c82310212b1e27685ea958b08743564ac388ae10c42174ac18f022afe40f8810957b03f407d8a749577038c4db4ab98f9228da55bc3e50c9e206a55ac1630bcd2ace1e78388956303dc19a4aaf843a0cca556c4f90e412aae3f78810901f203c1c44aa98eea204a545c00f03fe2a2a553c61300fd2a961f1838e95470eac5424aa18e461ca415784ed00fd2a7e16a81ea953b1f1451f4a9b903a205254cc78d0e452a5e42b884b80d620de41b884a952b20cc06e8a939062003a548c4d10e4d2a3e0728a8d801e2a2e035883111d22122544c6d90d152a1e42a88e911852a163a8874f00fd2a0e2678a818c92179253fc3b9100529f623c858e94f710fc505446f88de29e6265842e94ef1fbc40a4a758442088c539c00f012620d4475885694e3215c0494a6f88561c82536c365028529ae087859294d308cc35f4a6794ce286c2dd8a0694cf16942d48a0a94cb29945238a4f0d8a2952532ca6514861b345224a658d8e1b645264a6194c2298e2d8859f14352986511859b1479) (q (ReplayFast.packedGroup 6 0x2dce5b986aa9a0f1e7c0f682dd04c534161c887e49a071cb43f24d018e1e1f7267fc5f50fc52dce3de858295430e3c1c3818315411d5e3ab8b72916323a44584cfd84660cfa67dc30307720df267cc239068d33de230858499eb03dc2c24cf38c161f9c0ba866899e30f0431e880499df18a43368ced8a0215f2675c59b182533a636386ae99cf0f54672c10b0681338e2798548979719c45e54ce1887e28225a7c045169d337e3c183e3102533764f989f913ee336e2d78553182d336617e82fb13b9333e1f4864f1029326e4b480a690ab23a442a4c278c4215f25f4c77b13392aae1e8881a916b266441989a5184e26844ca8b670bde15442cf856b087e26143f1872d133a21d637a8cb6906726545f48833184e26445b385510aea298405c80b30bde15ac43a8431087e25d42e689850966115c2c1857d01ee18ac4be8c95135121d64cc8b670aa215d46138a61132217bc2b5843f087615b443a862b155626a243ac121126a02a42be85810cca19a4280819902e611ac45a88e710ea0722555c8330f0a2aaa5f4cb67193615442ba8c2714c226444d08995106624d405488f50bde1b1c3388ccf0b9a04845f4856b087615b43558aeb0d5e160c2be82c1157a02f43168cd7812603fc42d88e110cd2fa622b8be898030ecc40d4be99936309c5b385750bde20cc4d0899114c2333c2e585cd0d42154405c80b501662fa44d4862b0ad6160421880ed096a15b406a813b06c20dac4be8c010e252fa64d086a1017202dc05a80b31042334c2b68c1b0ad6035421884b50e260dac209813b179e0ecc0768be912f9335617e831c99a720845e94ccf932a333c4d486710d8e1a842a88575126a02e405980a9012a01b449c88f5013215ac218843f0876324c4c284b315d61abc2c18489042603b455e801f085a25f42f6816519a30f841a34ccf8aa218ac2b58431192615f2666c81d1021324e05c80b308ae1184649490b817202dc3b9890a96cf2d9c4d08c278f8a309a65fc6710d96317a5b3cb67184d32461d98c90980326a44158c01135230644014c0785f60d3c19a4b679312301c5b3899d0fde3062603c989180e26a465080b7016a1fbc3fc841099430ecc4014c0796ce267460d8c2697df03b42cb4b6797de25f46138833016e02d45b3859701da1fbc3fc834f05f60cd41d9841096cf309c4c88c070b32115c5b38479130a1b9465f4b6788ae309c4cc86cd10662d9a5f7cc2710662fbc4cc86cd1942115c5b3c7ef0f922d9c4ca89a90ce230444084ca18bde20cc64d8c07184e2fbc2cc87950f9a165c08785cf1942165c087897509a210bc2188ccb81c615ca650c7cd017202dc05a80b311f201c43e487ef0ff2114c25a871306be10525f7cc271322301c2cc883317de171408789850b2e1b9429c84571941322621f849497df301c3e68c270b9e25d42cc85ef06b21f244ca80e3188215cc3e0843106422fbc6444cc98ce2331e3968bca998b084c5df4cc38ebe1c8a660c43f0ae5301e6038c2698ab0dac2054c07980e26a441989910b6231542c7845716ce266423c8985197f14e4650cca109292d9e5b38c9e997b025449c8119197703441c44c07906631542c7859101da32ec087897d104220545e98c06997703b422b8975192a25f41a98821102220543af87850766266419a87bf0d5531563728c551309306605c80b71831300605b80b5180132e63628b669893168c6244cb7817202dc3958cb58ee61ed2659c22d0d7532c6025824e98ab02e405986c30d9a315425c4caf88c232b629c8494995710c42b54ca986621ac2653c335157a0cca5e9c34917a5216642c8092994b1dd440b4ca388c2160a650c43f193f1f244ca4c9d8f0a204264dc06d00e2186264cc81f162930663af8c18992f1c0c4bc4bdd86b62f744bc4c9590422eb2649c4b3130932460768334991f0a141c74c8d8bda322e38f838e991307f44bc4c8788ae03b42c24c85904a02dc05a83d706c6104a640cc8112f1320e1cb87e699032f144cc4c79817202dc63c4c0787660f4460389808fd30e5c3f44c7f9332087419b4c7d8e5631ee3ba87b698f31dd43dc4c778ebe1cac3db4c758f261c82639c391081531c639587e298df1cb43f14c6d87962602635c36902852f3e05b80b510422f3a634c5390b761992633c2fb0639319622b8c1098c704b407685929837207c60d4c6183fa2b4a62dc431096520ce038806d1066316c322861898bf07f43464c5d8de61ee262dc9a9184e01c403686190bba187c3fb8c59973e1c8262bc72b0d11315623c899898a711a4572cae50125314605c80b308f21be42e184b8989f038c1904c4d8ce22b12625c5af189314e43324c47816a02cc622c10f18870d840a14c418b722f4261dc5d5100212f43af8720984f01c4036861c9067026404a865900e201b430e80950132194c2ef85dd13122644613861f0bde02dc059809700de1f143e487ef0fee1fe460d85cb0b9a1c8439381210f0a203c143802103aa079c0f48c3b0e26098c1b2897d0b36154449a88f5015216042be856b181e02f407e841901ca003c418883310e207243344c3f88ae15f261ec55117a930ee05c80b3013224e403888f90912114c25a4c3981aa04f40718974986b050c4ba4c27931230d44d0859f184e17bc61c8bdb12e930e62cf80b5016604f406a8c0e986b) (ReplayFast.packedGroup 6 0xde66d9880513c227944e289e713c615441ab82fd03fa17c418e83790bad37666ec8ddb145218d450d4ddb8c4a18ac50c4dd99482289c3108a349baf1934327801a9bab145c29084b89ba70a145504dd1924e28f44b3899f14aa26fc3348665038e07146e7c5370a622a5a6e6cdcd138a0d6c4d64dcd86a60d444d54dcb836e059a6e4c35b0096094a6e3ca4b0dc2276a6e2c2d305ae07aa6e1c2370d8137064f68a011b6629726dfcd7b0e4136f6052851d0e5225441434dbb8dea1ae26dcc0470086164a08ec1bb023936de0db81649b6b028432b4db3877220126d8c9fd13d20c0c1dc837a9b5f14943c9865581421962328c655014619426d6c09f013619626d5c7a90f5a1c826d4c1bb023525b66ce896c9b4f1b743738a4680b302cc02c4da5946e16fc4dc4d9d9b3a286c2d689b69b4704541a04da185f20aa46cfc29f0e4536762d285bf136534de49b85a5128125c646a85f5126d25b651e8a230b4e26fa4b4c07b02c9259602380450d81258639089510eb925764f6891503d20cfa4a6c1e7129925660fe8ada92ab134421749518e420a94394494d8542082a4a4c1fb15a525162ce8c3c8047249401149419222251249ec905128124e6496893c926f246449c4915925224da477c93111dd23ae48688ea91d323f447448e79242239a470c91d11c1236648088d891af242446b48d5922a235247cc3cb1659029e47c80a691a323e446848cb91ee232a020c02f008100de4788036914f009445348f3806634da02cc02f00b10156017805480af00bc02b404f8156013a026c0ab009901460558050809f00e4027404d80720132028c03900a1029e47980a68037006c05340198032029a00bc017014d008e4b28022928b25440114941928a008a49ec96d004524e64ac8022926f25a401148ef92e2008a475c94d004523a649e802291cf258401148e192ba008a46cc9410045235e4a4802291ab255401148d19272008a465c9370045027604e80228137026c0114047808e008a022c045004501060208022806f00dc01148a791de008a04fc09f0045010e021802280d7229c035400f914e003a049c8d1012520f6468883c918f2344463487991a221e2427c8e1109d20fe470883e9077238441d48bf91c222fa42dc8e710b520e647388389127239c449487f91ce21fa432c8e710c9211e47388468cf723ac33d48bb91d6232a44ec8eb11752226475888890fb23ac43e488791d22272430c8e9110d217647488608cf7235433d485b91ae19ea429c8d90cf5024e42e8092909f216c049406b90a601aa426c84d00d520fe427806a801f20fc007483d907a003a41dc83b001d20e641c800e971b1d845c64cf78b5233da5e5c6c917952af601d8abc94eb00f453a4cc98d9e3322418c02b106133a63388ce89a770dc469d4d2786e2349a69cc36119cd31863658c609033209c40c410180760402172c0af05c90b9e05782e6839302b40e441cb815a072a171c0af05c508060158200820700ec08140ff807603fa113c03d044d089601e822488d300fc234446d807e11b2235c03f08d5110e01684428a7702c429d404f804e013a026c027009914fe058853e8a7b02c429e4051804e014269bc2a11a6d338e05c8ce292171bac4854b7d808e2df25e1c6fb17852eee01a8bba8a9b02e42a64489808e1222241c0470905121e0238486890b011c2424451806a114202cc04100b1153e05c854e8a9302e42a4454b8172152a074c03101d10be605b82f880ab010402a40578082015a0e9c0b503a52b2e0238aca8233010c08c411b8086046a08ec043023909060228240847b011411e411f8086047a226c035089903ae01880ea842300cc1084243808a090a11fc045047d114e01a8452889f00d42274455806a1152107c033041d0836019820c841700cc1054d09816a34225e3c0311a7121ee01a8bc6906319c433b8679001e080441888e910f5366e2d68c209b33014c0a14d9789021b026cac4cf0e41364e0e884149b23149428b87b89b1f1ecc28c87ba9b1b133c6c5c7870e41362626785269b0f0d345584d8580a605126c1c71d0bd536060bf840e9aff111c2174d7d836e0e226bdc7450e8e01fa6bcc27d070d35de0bd87e690ab21540494d7588c22dca6b9c5290cd935c614d831c9adf182c6b6c39f0fcd35ae16182c1066535a61e08d678c6220126b2c0df073e0c7a6b1c20904fa0ac26b0c2fb069e357e1cf87e71abb05ec18f485180d623444284d5b8c6a15642be4d598f7a1a226abc5cf0b2135563d984f30f71354e0d884129a530bec07b8d289aa303b419b4d4f8e5a1e725f7cbef066d353623c8be29a97211441ac835001d352614182da906f0b8c0358837111d22b647388ac9a8f0adc15a83329a8b0a0c1c34d4383da345a6a0c391070d34fe1c880d5063d22ae47588aa9a7b0cdc3e085829a771c3c2e487dc9a73033c0c080e89a6f079c1074d3580a604ea699c1c1081534c61d3882e9a5f1e1435d4d2d83d20e1a695c4570d7134a61a683369a4f014c2e481429a4b17bc3344d238f0a206a690c75f1035347e3af86b89a3b145c2c74d1b844219e43564d198fca345e395869e971b1d8c3b28093171a0f1a68ac70f0b861f72543c53d150e024a689c6251001344614283869a1f06cc1c44d0d8c3e163a685c645103534260d5817f03a5))) (q (ReplayFast.packedGroup 6 0x1d0c4ea4e7f83fe38ea73ec2fd072a039418f4e7b8362104273cc01b002e011273bc04b04a104a609482509ceb02fc0a84e738426092a738c5331cdf012c24d4e6d8e5e39ae29b879c9c6307f43388c610eda38c2734c7f7154e1c8439185e1099e134414f827704f6259400b8bb101a5398e0fe8cd4953b07f434748bf94ae1d845284857857a215a0a6c14d117e28fc54e8e631479399e3af8b269ccb19dc33c8a729cc728a44e78e6195720d5c2a9898f122e255c17e81fd0dc21f0c72c83210ce619d433880e501ba28e454988490bf211042b5868f0b6a1cbc5058a3b1cbf11e437a8ba6953b22fc54e4e4794721d8451d48bf917e24bc4b789a713b6297c51a85530f8a29741ab85b11bca37f63e48a4a9bcb07f46f748bf829a379472388bf0c4a37f272ec7c91455396e3038603109539661ab8e1585fa385245fcde50b6222fc6fecdfd1456395e3e48a329bfb0d5c2d887cd05fa07f43708dfd1cab0c84729c7bd0ace1a3245fc80507760ef41bc85530be2390c6f585d50ad615b433480070116136407288be9c8f391c5198a5b0c4a20146d983b31c8627bc4e083631c2d39463e38a489c8f391c3128e489c9f1d8453f4e4d83e207e45fb4e4b88ae32e2723ce471c931f145184e47900a0ecc1ba87c51b82390c722ce19137d390e2f885531c6d39062aa8557152538fe3018e1c9c7b14e42de86649bcb0bf44ec89cd0f8a275c6f28e3b8f9227426f2c625100a0eec1de85b10aa624fc47f89771bc938e6087813e9c6f16cc5e84e358e563012719c561107138c63468a7109c6212a717c73d00d6237a716c41908d938ae4cb895f152d38a608785909c4f157c3e14e25839219ba711c21b042e29ca710c5290cc9387e2f98e1d8a66199270dc1c1082138661b08e17821e0d0270ac39303f20c72709c8b1115105366ec814d0f9228cc51f896b1346289452f85510be2166c40283bd077638462b680e31bd5383e2cd859d141538361dc83349c1730844f54e098a2a15220a6c65106ea0532702c2df0f4937ce1de83bb152d2e26076834095bf14e424c44ff807e0eec400850f15ca11aa1bcc0b1015a19b20a6c37907662e240a689f9120e251c4fd89f713ea17c42a9859b0c4215ac21f843b0ada039406e84d78bae38242ea414d829a37cc56f8a6109ae28a450c85511bf9135e2a984d70c42288c4e5890f130e253c27f4df3946e28743108a2a95bf37cc54e86211be126364c6801b002e006446a414d829a298456f891b12b628dc50e8a2b05fa15442f887c30afa33743324adf94c22b7c51189cb121e261c4a78a1914360d5c0fe85531bdd2b7e2a884d70aa22b7c6fec91312a6262c4e68a3109ff07f41ab8dee89af0bf43e184d7102105366fe814d149228dc50e8a2b199a17c417e85510f86175427f857c9bdb110c00788ae89ff17c42b584d90ada0374212895b1236141c6f6867909fd37b63c28a4299bb108c280856d0ad6037424684db1c0905366f9814d1be1135e33884d69713376466e8b89100a37b26fdc2fd0f8533766ec880514092e266ec8df31be22e244028a4a971337ec4028adf14810de61bc88151bb22e244fc8907128e27ec4fb89f50be2154c2cd8cdd0ad6303c2eb85d5091610ec07280dd1c1315f42c08df5033e1f0c0a782ff107221b2703c199018605ac0a74df58ce219d46fa4b8997121f145244e05888622a44588a930cf211aa701c3bb19ad3806432885897132e246f84dff8f8a27625c4cb891bfb37cc6fdc59b15392e266ec8df3029b2b7c54e414b8332052c0a681c9171203fa6fcc1c91bef20fc43b4adf8be2154c17e87c315be15ac60785d50ce219cc33a843f01ba37d42be48bf839212fc45f88769beb00fc283846b001e22da6f9c7c5144937c63e28a329bdf0bf43e1832119aa19cc33a80e501ba0e4c54988491bd3180c220856a89ff12fc41c88bc86f320541bc44d78f0a28e21bcca611bb237b41bc8a3d13ae291c5188a0105fa07f44cf89671b8237a41a48361189e26fa1bccded1bb2298427f8ded1bb229841bc84d706920d8440283bd07760bf45788def139e27444bb893f139627342ac8de49bdf37bc071832103fa28dc50e8a2b0be2303a6f7c93b12e626dc6f589b49bdb37645308a5d14962904497896f134e276c5028a27146a07f42ac85f106ae0bf42b587c3088210ec2b6831d0bae19d405f816d07262a3226bca6109ae28f44eb8967133e291c5188a011bd317c40fe8805077a0eec6f483551bd7154c2f886650cd214144278877039205ac2eb4de98cd207042078de78722335226bc4d709ff27e44a3897f13ee27d42f885531a2615b42eb85d50b022014332866902e602fc0cf814f09fe0b0c4358a7089af135c1ab89cf13a2272c4e682fd0ab224fc47f8977100a0ef41dd8de58be21f0c2b685d70baa19cc33a8665017e13fc53944d7900a20041de83bb05fa2bc426b89cf13a225dc49f89cb139a15642be85f10baa16043e1850f0ad615b420d80bd1bc719d453944d7900a0eec1de880105fa378c4ad8993146e287451585590afa17c43e185d50a1e199421284d714e2227425f4de395e20bf440283bb077a1b840fe831d07220e541c9840f081a070416e824b04a6084c01e80ab068a03b46ef8a29143637862a985809bbf19a45a58603152d37761ab834f1389) (q (ReplayFast.packedGroup 6 0x286c6ef89e51c02069c19a4de38a22154431e87c30cea19cc73f4ddf9a720d844c88919021e165c1a0834308ae0f4c1098eb119d228e22b3ca3d0dc2263c48b895707660ef41dc83bb13ca0d8420682dd0496084c1a280ed021e298450d85510b02160c3e1863b0846378a1bbc14d0ace276452f83771bbe270274ece5b1c6e39462aa85571069377e6ef8a5b1647394407183551645377e07183550b6624ac4d1896b05fa17441ba8e991cfa385418f832114920e440f88ea31d3a0ecc1de83bb0ebe1ffc74d8ddf16a21d9c0e08a5114ae104417a82ef0e821bac39186bb1c0707a41434de5877a380a1bbc9d906ee0d5c52d834b13de0d244d28ebb144a2cfc2a8859b0c560ecc60e834086ef17444ec837714b63794728c1fd1ca1379666a85d113b20ddc52d836f1256268c4b582fd0f8e292475e8eb5167e28942e387dd1bca1f0c2d78671142a1be45284ebb86de171c75d87dc9d6b24ac4d1896b1d6a28942cd8de49d7b17444ec837714b60e541b789a51256268c4b582fd0aa215542ab8a250b8e1f7475a8ebb13de0ccc40288031ad208543178e7e9d7734e408785910b260d041a186430d6a0f4c00c823e9d6b0ecc1dc8e1713dd0dde090892b134625ac7598cd51256268c2d88e1512d604847598e6907760ef473e8e8d0c5e29c472d88551092210c74d83b913de0d841d982fd07220ddc3e1840d03be0b74124856b087a013a759ce151cfa07c47518e9d077a0eec3ff8e8c86ef154451287bd1c2a39f4090892b134625ac17e8e6907660ef41dc83bb06ee3a344f7862f06c2043c74d83450426078a2b3c567029932ae4238217009e093a576c5ef1955159e2b38aec9bfb15445134aed93b62bb43e28a5c95db0d5c4d3896f125e3a646fe45678f8a159c57689d71bba1f247598eb510093ae62a8857d08ae2e9a75bc10f16d93ad64e88359135616c430f862b1396043c2cb859108ae17144e486df087e125432e856b0ae61ef418c8ad49d670d644d585b106920ecc1a080ed021e272c754c62b18452bb62b383490f8a0d2c1ab83551d5227b44df8aed10093ac675582390b2e190c73c4b6d8b8a2db2576c9a11252187c3158aed14460f4c1ea810f0b2e2b2c1a18eab047e00640f484cf0e513aae11c84811cf13aa64df89ed07662bb4753834101da043c6118a229d4f385c5304e459082216445b886501fe03742358dbb887e15ba576c62b1c2e288a2b3c7c505fa17446dd8ea90ace16c45768e7d1c2a0c8406e80e31c8a3a947538e69077a0eec746862f0c563a6c42a8a71001a210c438888d1092396c0e4866f0a6614dc02782e50492094c1098e230d861f2450e8e9194862ba45064e8d8b623a340e48dde9cd30bf42d8832101c6037470a8e7d15da200c40286310c5e39a474d885514e2210c438888d109221ac72d81c902a219bc1c085330a6e077402782e5049139a615c82bd058209241c0824b02a21ba44368847009d391617e8aed0dc237bc74c8039007a093a6f7c0ab015e094a2b3c56707660ef41dc83bb13da26844948ea91d2220043af8def16a21d9c5278a550e861c842648b0b0ff618545538e6905ea03ac1b0840c9bdf3aa47488801133e259c42a8dee84e309c41bf4def93da37bc4cf89271cfa38547558e451092288c2208cea9d2327b43158a231c8b0bf419080e31c89159e75482fd0ace1664530859b0b5e16cc50989bf100a200c30f86310c5e164408789ed1d222b5a2b3cea910062cfc2b34e919446267c4b380dd01c626fc70085c51d213abe21f86e30ad61ef456a456794461d7c17e856706413ab615c82c10495159e6f7899f12ce249c6f287bd0ace1a3436186e30d96284c5aa8a4e9d5717bc4cf8967124e385466a8e5b072229c43fd87690e862952754c2fd0ba200ac0fe81f103f237bc2d88e7d1d4a3a9c74e8ea30ffe0ef41dd8ddf1d1a07240718e9b0a0a2d4433286031c9a2144429c7c30ade107c4294e9b8b623a6a753c7c912b53a8e2d888050c5e18c44018e7d03e200ac17e8ea303f207c40fe802b05fa180c72d8e4d10a229c43e1876d057a214c20f837b063615ba752c7c913253a8e74b8e7f0aaa15ac740c41f0f8539fe41d883910de21640a88ea29bdf1f245234dbb85fa25dc4bc88ff120224fc4eb87c90b62274473f83211bde038c3de85510ace26ac4e5868d0d861b1c36f86d913a627244ea85c508f236ec35f858f17421dfc32380191cf139fe2d887c913a224fc47f897705fa174473f81f71d3a3a0430f86310c5e1ffc74785ef1cb6179c53881471d470af41c04e8f83ee39f417e8e971d3e0c6c7474e9f8ada15cc720844110913a563fd85e707223a52740c97711fe24fc2d88e7f0f9227440fb8e9d1cfa0bf440283b3077a0eec6ef8e8d03820724071831f0722104474f87fb1d421d9c7404ea190aa29c44248e5b088215ca74fc93f120223fc4bc89770bde2a9c33282f51b9e275274ec5b11cfa200440186310c5e0eec74dc85510b229c44248e5b086e3a5c41c4e998b620bf40fe86e11caa37ba74bc55701ba15b221bc555086e15aa74ac14706f93a4e17e831f01ba259c4cf8e01866a35ac70081009d2338a44f64e8f86fa215c1bd4e8d90e221cc42a8e5b1d1714143324e898a722832743c43f0d1d2bde57b88489d0b1e7c3ce82df1b9d3a0e13d87229d03) (ReplayFast.packedGroup 6 0x18bc315827112ee23fc49f89d7138a16c46ee83b914fe3a5c7008b471ad6038c71b8a710642075c7284271977a17442d98f230112296c4f683b904e229fa044c62f0c6205ac1dd8088977b2ef405880ad133e16c43374bbd8c5618bc318861f0ba2389452d892712ce27b451183b9069629fc7498395072620ac52a87610ed2293c42a8dcf10e2072433785990b5e2ef42c74e2585fa16c47908e251cd338ec01d803d0676250a71dc35715e239a2712c35715e218bc31883b9077627bc4a1882b10aa3b944f588710a6e3892030c2fd029a018471d8805077a0eec6e889d912ee23fc49f89d706b216c4071882b13aa39f418f86650726373a6e8c355100a0eec1de8e8f14b620ac70a85b302423742751c1f106413a3e2d98f231d1605aa71dc5d105fa18c43178ea313b225dc47f893f13ae0d642d880e30ae639f418f8321072620ac4ea8ec110063a3c71d4ec18c5e18c41dd87ff1e2e21546e7884b111a138c17187a297cf0bf41ca8be69d4717442d98f231d82200c0448a5b04e320ac52a87690c3e17442d98f230112249c49489a112ce18c43178a7104e2259c1aa85b301c63c8c538892705fa0c840f88e9c8113038c1aa862f0c620bf40b580891d460c82760c3551cfa18c431783bb02d6249c4b380e30b660d54760427185fa0a241c98aa71c6e179c728814704e13b0617e8e971c2a0c840f88ec082d7038c2d9835505fa3964578832103e2038401d8039025901860a6806113b225dc4bc8901127e275c2d88f25100a20041de83bb0ebe20ac0b589d49e4b26ac49f89770c3e18c4317862b1396043c2c885970b8a115c4e48b0d10063c9441589d49e4b16c429c86e50ed221544218f1f809a1262586c62b1e36272a030c14d00c220141d98ea706f220043af880507760ef478e8a5b125226844b3882b14aa05ae3b3885510e20bf433481c902d20e540b58a85161a0dfa78ec80507760ef41ab8e591e422bc474686690cca25ac0e4882b10e6258c29b884a80c3187c0a68f1d00c2200c7918f1e80c3187c78e80611e4702c4056866e9e3b16642d88f1d14c13c7e3af861f05fa3c7c1ca8f2106f60df452d826f028e179c3f987229e3f174478f89bf11f624ec7344f1f8c56174478f8a23121e253c7344f1f8c5e18c430f85d1021e16442cb85c508ae3acc52d8967142620ac52a87690a72215478f4eb386ae2bc4734803912d6252c41586e915be258a734c3571d6639a2030cf2300c13a9e2d88ea7137d3c8e3158f21137e3c6c5114f2186ae39f278dc3b31c3101863158f1b00c201a47908a2314c6253c1ab8ee49e43187c791861f1cb2259c4df810f0b2217141dd862f0c62215443881c90cde3c841ab8a5b142614e44158a549e4301a40308ee49e370eec315862f0c623c6c5128a2314c6243c4a7882b10aa3c845104f1b8c3e3c6c791c5990b623c762c8810f137d3c6e78d802d005215ca78dc3bb0c5e18c478e836112763c6c42a8f219b9e3c7e4388e249e3b0ecc78e8e1712753c761dd83b30c5e18c442a8871039219bc6e78e171e37270441589bc9e330e643f2829106f538163b48e049e2f0ef41dd8a7088bb14b422e84989e2b19a433281c909be37da789c5050a1e1262788c739129138361818e0c9d77139c2a441298b621814538885501260384425888d11c60024006873309be138c172876f0cde15cc36a8e23025124ce74588551de621c426f8e24829b3aec0a689331e1f28a4786c5fb190524ce761814c801f12fc460806b1266003a785c7c712b53c262fa8c82833f067c06181509e0f06940cd812e9e0b06a43148a709e0719c4365868c9e030aec1394eff8032236277ec01912292c7658e89029c3b182470e4efb83b20a341394ef9817a15742c04ef390963bcc5384ef785ea1eea77ac52d0cd93bce3178e8b0a0a18246fc866c824f00a4013812702593bc608781409dcb0eec1de8ee49ddf00fc01d89670b4a1612776ccd51c2a3bae0f88a8c9dcb38544258a710c5e3b92774c9590e753b9e43781509dcb21cc5388505039219b275dc14d1d763b8e7618a409dc3066c3344edf839233ba75dc14d1d763b6e17e8ed3872e1f941bd88030e56330e1378cc29d8f171c7144e7585fa39f473a831e9d7705341d983bd07720eec7638ec31322273c4f28ed306aa26dc75d8eda9dbb084c5b04edb93ca0e5c3e38a37190617bc306860f136e0d8c4c88919131e245c4ab87e50e72212442a84fd06820cfc69c81070cb217942688043046a006276cc5c90df21f7276bc7c7146d3b5638487dc9da7273c3e38959146d2cee31d8b3a9da3143c2be4ecf8c762d42766c7390e6e2a32765c7c713713b1e7638ec3139d3b2670b89ca9d8f0eec1de85d11d86245c4c78a3d1d8b0d5c17e839719061f9472c8cd51cfa0c7c27281f101ba2124434886102a209cc1bf4ec38c0a320a753c3611d4d3b0621b8e8b8c5e3a2a21bc855086e29c275fc43f08ae125275ec5b110aa29c472d8e510ada15ac220843b10923ad606d88349cff10fc24b4de38dea2d52070c5b110aa29c472d80e11ca215b2070c0e101b210de42484371069377e23c85968acf11e436043778cea19cc41a414d829a0ddc51f8a41139e1f143e48a3703fa263c48b895705fa174451e83571cc60e441ca832101ba038c4db8567100a200c30f85111bc6)))) (q (q (ReplayFast.packedGroup 6 0x3cb630487330fc53cae305839b0fcd38ee29c85bd1c7a3874336860b1c750b8617087a69e530e64793c7350fc93c963af88029e430a6c3f24f1d84a2093c14982e49e3723943b74f0f824a09425dec5b106060cd47008557017a030c5de856c9ddf17147144ee58cf2085c3564edb885613a42274e9980c23b8c74c4ec78aa6175274cc06114be1f1474c4ec1908e213274cc06113b6269c4b7892f148229741ab8ec11d32292a762c665033a19ba760c0610f92297a759c53709c61e72734c5530ad5116622c8dfe829b02f40804111856e0942030c14d00c220b408841e183c209ca088c11114760444030814d105228fc1cb87e50e5a3b5a61fc551187d044676181109c230d545e64dff8ab615f26e7c0b11b9d37ae42881fd1abb237439d4b23872e320c6b787e50c121ce4424411180c237fc030814d0f8a0442496c5510af904464168a571256268c4b581110c3e18c4317862b144a2c8c4e08e110b8e27bc2c7834b14fe1da43b08e151cfa29c45288dcf1cb62bc423c866f0b5e2852088c82d14ae24ac4d1896b100a36cc40083b3077a0eec4f78deb0ebe1d9c3b0884f14a221dc0888a150b5e39a44e08e171aba2892088c9a5125a1be435c86bb08e611dc11c823b127239e408883409d4f22cc2344c6b821e171c6354e939ca21f0a747c42308d5357629c866d1aba0722746ce7d04e139d639087f30bc939a61aa88010ece3c5c7478c4a9cc3170c53e4e3b838a2a5a716c5150a95384630f862b1d8e2892586cb0d0bc937ae1b1882913dd01860308deb1bef3b0c51e4deb80c237ac48b898f139e3c3c2e88edb077a0eec7624deb9d8601826f2c6690cca06640e485371bed37462d18d5d8a7231240bb866c961b06dc2f54af18392213c43b4ab98cda137433448cf84761b0242bc04b10a71264716849a8cf700fc01c8adf1295196e41589ea89ff20ac508428d843a2d1a044c2fd1619018617e814d00c2255c51f898f139e28f41ab80891b66201440083b3077a0eec4158a3b0ece1d8478b828d13ca0bf44db83611c2e263c4ab885910ca298c50d85510afa16043e1842301fe3914004867a8113273c1ab82fd01120a36071832103fa2ae2044c9cf029a02245148e611bb105ae3778b54811326dc30f89cf06ae263c48b895705fa05ac7908e59011220ac51d86e70f9228dc0fe832101ba15942b487c30d1e19d433984e5151909c617e831f06fa0dec06e81a310ad05ae2cc8a630b6a282c71489e514fe20ac51d876114fa28e2044c5d1136e187c4e78357131e245c4ab82fd1e42396474b882b147602244018b450ebe1da40b581a30c7a069c1c08a1b066a09bc4f287231cd21fcc5e385e682d710dc538884f10d6233c0a8863f070215440f087c2811317444db898f122e255c1d983b913ca0d84044863b1c2e286a044c3bb07720ef478b8de5086e2164427884b001a2b8c467863f0aa2160c3e1856b0cf210f42354061829a01840448805077a0eec0b58977127e27344eb85530be216c4708416b84e2390c6e88a310c0e180c0b54271900a09c42f886070c06244c4a9898b14620d5c2d88ee484e320141dd83bd100236cc1388a5b1462259c4cf89ed137e20ac52a8761149e37ac2d78a611d6e284a138c5b106f23c72044c6250c6218bc4898953131627345198a310b62022472c8f211c760eec78b884f1cb621dc41581c9145e373c337406185fa05342e880610cb6201440083bd077609c44ec897711fe24fc4eb8607105627543b38a7110d6396c27f8359051913fe4008db3138a25dc40283bb077a24fc3b3884f10ee16c41d989ab03920d8470b89cb0aa220043b08805077a13fc3e1428d87260bf466a8e75051a0dfa138c27106aa20141dd83bd1002181c301816b14b6249c4b3899f105629543b38eb282d7038c2d98355100a0eec1de82fd1cb22bc4190837903fa07c40b5885101162d447268852961b0e546ae4271900220141dd83bd076636cc17e860704e2296c4938967133e27b44df8ea7105629543b38a711cb63c6c1c981f91446154419180dd1bca160227fc57d0cda108c29c84fe84e320141dd83bd076636cc1ab85b11cb22bc41bc8e8d12863bbc138465b8bde0bf430f86310c5e196c4bb88ff127e275c2f38147161a26ac1ac80e3063e0e4c72d8f171d252c3649f88ff12ee18bc3188b0d1d27200c5dec38106fa0a3c15e8e5b14e12c361dc8b0d1389196e5de83550cb6197c0718e93015604c2749c3550c5e18c42e8808914b6249c4b38e93100620ac52a87691d673a3c5384e938112259c49383550c5e3c5c747ce151cb539a60878e8f0b212ef632d865d0c56187c2e882fd177a39a4055899f134625ec4b9898706ae0ee419a8b4701da08744cb882b16da266c2cb89830dce115c24c4e698c5618bc3188e6914b6249c4b389ed07720d2c53f8e930726396c4158a710ed22952734c62f05fa0d5c72c8af11cb639a41dc89431e2d2ef632d865d0c56187c2f78eb3177a02ac4b98987021e16442cb85c508ae260c37484989d6726fc511810f0bce16445e38e8f8b8a01640878361027638961fc8e16977b196c315862f0c3e17441ab8e5915e2396c5de8e3b007e24ec4a7810f0b2217147594bbd87663c5c138c93b1c32253a030c14d06ea01841388db31b8227144bd85b11ba23c72138c2fd0c62) (q (ReplayFast.packedGroup 6 0x75c0d38d6b01de29c41bb8e92a05f00440098015203f2fb47e6c7c512713eee21f8fb09b9718343f14bed92123b0c48c48a391462fb46e583d107b20f6c05380131b79372e7dd8bed114624646e5864b0c92029c7e68283071e178c3944fcd8022004c00a90351271372e48c80110026005449c80731b9625c481a8c3707113eee4518bed1042004c40983d107b20f6c6de80a69edb00c401783f107da04ea5f6c8a317d93b863168ee09e2b03f42c04bed8026004400a881b10220f44410890912323b0c49c48a3920a005400980111f9a407c817891507b6028c3af88f711e2009403b82fb114625043278919102a208441389390046152c5f6878511ce346c78a89710f8635bc3f387e30cee0e74399884d107216c474b4f15802a004c00886051906235c646c16119192fb601a802f002a004c00886c30d9a1b944908bed11d5228e4828fcd203e228a645c161191617a269bc0510259228e2ba8015002600448178915069e0bec1ed819500e600c40178077206623f40e788a3102a187c32581bb1a6e04ec1b588d91e2a24e43e4891d0c323eec37081fd0d160c7439583910ff53c5600880150026246447b802512e233cc3f387e3053a3c52451c1cf0aea0d3c17d83db0ffa00c401780150026004441088271012246469b89390046228c2c0857d01da03ec09d81bf06d6051c46c8f6d11ae058446a89710bad3db647b88f1004a0e5c66a87c31e5e07c47b648a3839e0d3c17d8195002a004c00886210c52235445180ed037e058481acec31211228e47b88f1004a3e4c4518334a06700540098011205e24541a782fb07b606543fe88f711e200942d680f71f260cd481988151042209c48c89390046308431488a3909e21544518f2f078d40ce30f8d9aa05f0f6c00a80130022209440a861f0c9e06ec0d88919122240bc7e288e8a05f00c4017836f0275407e482875f1f9a065481783db002a004c0088815104e008c3c288e72066407c48e502f802a004c008864b0c9e40ba819c6c50f8223c400a8013004a00444108825123224e448a872d069e31bc3ce860b1f461e7c6a38dcea03f01cc00a801300ee00443e489390aa6407c46a89190c3a3b0c2f3816111ad3f363c68fcca03f005400980110aa6154480f5031874e0e1a817c8d50ab22442166c2cd05f13fce076810f1fe5359e1de8d66a05b0d645e64b6f8ece2dba815c59f181d40a60be8179181d409e2e285909f7719c47dd50258aa63102811c7670c5e2002810c1f71ca1407e4a0864511a9407631d8b3885b70bac16d501b8c42312280cc791014d405e1cb87e4a02b08bc1e98344a0271c741c550119ad629c2807c84b201b29c4805c3bf1ad6200a804c2830e45401e2bd85971281401634087e2a0071f0c800c6850add3ffe54e81fd1ffb15a419046818f861a042b54ffb86421a1c2b94ff98a7a071c3374ff5805e00cc7fa4ff78dc207f43454ff585ee09b27f9cc2512213fc63c18781014d3fbe2f388d49fdb07f447b88f1004a3d1c7ef8ad49fd719cc33a8a929fd3155c2aa8a8a9fcf187c64a89309fcb005400980110de61c2c4738cbf11b13f8e3b0879e9de300c40178ef09faf3f5c0114fe18c0a24627efc6731fbb19d45464fdb8df224827ecc6b90d7e1e2411e4fd7891a239a7eac5511fa716846104fd18e861c827e7c035005e01dc716c4b71c5a12ea7e6c78b014d3f2e1e8882510293f2639680229f8f110421d8a8c9f8b166c7e1c55118413f0628e85ea9f7f00c401781cf021604ea7dec78d10253eee3c289209f731d343a5807e9f6f087433b833701f620e27dac46508ce29ca7d9c5f11c6d3ec62a885a11e753ebe21484889f5b0e24151838e9f571efc18e4fa987c20e1a7d3c9910032005c49b4fa58bce17b40c884eb00fd2a2e0fb8a8a9f470e7439c87e49f4319d417f87c2891b19c43628761091a1aaa7cfc03f1f4112363b088010a1a123401f88031f3e06a436286710e5a3d543ce88551082230c45b86890a1a106426d84690c5614ea7d0c84b1f2d12363b086c50ce21cb43ce848d0d113e7e15f8b609f3b1f0c19a83330cee03bc0798a749f3719343c7881a9f3306cc08c4f978a1a3e560d48a709f270cd415f83369f2308cc1b382689f1f035c180831e9f1b1c1c02984b69f17006400d80429f1318e45a84e6386ae398a7c3c1fd087e3c0a5dcc5b717713e1605880ab0936260a7c1c5530bad3e0617a87b69eff1d0c3fd4f7d872e0bf46418f29100a1834307884b06fa3d4c5a281a314e13dee36c89d083b7076c1004f79816202bc7b88f738dba3dca7bbc7611ea93dd6071812c9dd30e5c64187e50c1a183c70a885111ba3ba27b9c72d0f4d3dc63e38992854f0a9c17c4f6f89ca35764288d5c9edb108c5494f6b8b3e24b27b4c6e704a138e61b08e389ecf19dc3e1444f894210a42274f659e9e29c242fc85f0c7d3d8e216851b09053d863de86aa9ebf1f1452b4f5d81ba0dda7adc0d50add3d663cc824a9eaf00e401e895b03fa093a7aac0b1015e1e927a9c3bb1e613d466f781fd13253d3e1bb87c29e9b00fc01d85829e97210c0274f4980d623227a3c4410e5e2a727a2c391081d3d0e17e8f3c9e8310f479fc5f90ad53cf60718c329e77038c2b74f398b46118479bc6ab1e6b1ef42be4f338b7a215a798c76910053cbe7948f2b1092) (ReplayFast.packedGroup 6 0x23f483ac36120e7043c5af500f8022004c00a87c9127218140718e370ae61f042aa843d201e0c82838c3e1103541be00a801300221f1c8318914a0db00d401986eb20d71d0434f50698022004c00a87c912720e441cb838711ad419e16a823ea0cb0b5c11f50638b622462830c3010f85417e11f8346a0bb209c82dc3d7102541661eb8930a0af0c1c82ac5570f85414e280853e95ff10fc57f8bd899171e2c3c68c8b014d41462fd87e6a09f154c2fd856ca09b1d84358504b8a721e92803c391200d41265a28e00a08f16342595045909a21fc10050438a1a1aaa80cc78f203141061678722a07f220c113503d85061ca2552c283154940ee3e48938a01f23dc47880251dd707e477550078712235a7edc67310713b364028b4510bd3306141838e952b038c09849058c42366a451c5b71981019e00a80130022019c4948fcd1146247403387c71251228e0098011002a019c49488a31262241454a88fd06de3b544868ecd120223145f64ecd887e0bec47b88f1004a0d2c0fe86e315aa30cc54e86750ce6039406e8ecc9dab0dbc00a80130022172471a80231f9e12347ed4e35905a3b5254ac9050026004400a80671252228c4988a95124238d444d88d89c6b0054009801106da1bec7fa8bed80461cb456bcfe10fc52a562468925113624041b688c58e163fd244dc0e303fa2b5a297ce5114e10b1611e86ba80cf2fb44828035002a004c008803300ce2364162891d0a5e1b0c37388c50d3d14be48288a312622fb400a80130022019c46c82c5123a226c49c834f05f623dc4788035004a00cc81b8a950d3e14bc473821d066e0ccc1df8e350ebe1dac3b0872314e224941378701121a16d480386790cee20d406e8e970642183430781f91095401e47880250f8639440f881e29c6b03b400a801300222004358861f08ae401a297c033120a228c4988bed002a004c008806711b20b1448e8035113624e454a869f05f60d3c81b88f711e2009437586ef0046243479385b51c6a200c40083b3077e403c302860d0c1e3e7c297884b0fc229c418f85050ad21252807cf2711ee23c400a8013004a00443f187e70e660e441cf8389070e212c1418a7109fa18e4053816111a938d65f68015002601dc3af87210e460a0c11e86c10a36134c0538483079e191c0b083890bce0e442f787e6952b0bec1a7872b0fc61f94302860d0c1e0e7429788c58e822492297c8f7004a212c4629037152a1e7429785050a752a5647b88f1201d226e00a80130022236471a82c586ea0b1444d889703fa1b841a782fb06420c740bc83a1052a0a741298a9d087e210c071804e913707f4370834f05f623c40128321063a226c54a8ff6913705e447b88f1004a0a741d0889b10a2138c3468a958cea19cc54a503787820cd40d38804a06b1cdc54e8fff89c21f8a162c1fd0dc20b147ff5011817e053a7ffc34f05f61f8c19089190b62394c34042c5869e07f417d86e1063a1f847ff406780ce3f84162500f8ece4042793c39d1e4d3dfe1e080f3066914be37288f711e2009440088030f3a06a41df852f0a6a2a5a162c067114624c448289191efe00540098011058a16ec2df88eb11fa1c3481a42c59efe0d3c17d88f711e200943f387e31ade35a4745839d0e560b1448e8737201d3dfe17d88f711e200d400a8013004a0044019802318de24747bf890d0dca1f9c3f1839f073a1cac399869f1092213437888e70ec216d468d8e971c823d9c41c4f7f802a004c008802318de247401a80330e0e31c434f4b778e820b1601a80330e061a7a033c245120a0d3c17d8bed06ea228c49880150026004449c83a716ee23a481b8925105616e40718f7f0bde24645e6856d0ae60c846b48e8b05320b1444b88c30742019c0ba866f0262124c29e503786ea40dc48c50398c4a20142eb83b3028e0e2281bc5bf069e0bec47b802501c62f341908299206640dc3038603205d40de6b482991d160b144218897206e071c1d050378cde04c429c8050858b23dc47880251c8221540eb81d9077e351c6b582c4a067038c2dc88f7004a31042b7817d09c240be1d0883f11313a4e34287c29c6b1f2448e4b77802a004c008836b205e008c451893112322fb41d38905069e0bec3e688f700e600c4017802500663a4c09d81410382073c2cc8b7705ba0fd41758389014e1f240b384fd099e247436c903304d238d447387110ce21d845b086ab0b8a24443158465157a308a71ac6fd0f0e243471a8720a0670b7401a802f002a004c008825904861e1c390872b0f4e14a429c88eb08ee12d25bbc01500260044817802312322fb41d3890500e600bc03b803304c609b4109833307660e241c38167059e029c12184cf0dfa1e1c35a890d0a9e2ddc293502f97da0e9c017801300660bdc7fa8ba504c61bdc1e68242974b20ac5d24e9386d624645f683a7120a0d3c17d8073006a00bc00a8013002200cc0768335066e0ecc1098389070e098c0d982c705ee047c0b380a70046190c26785e50bde16c474981c1027219bc294853911d611d42594e93874e1fbc2074bed920a228c4988015002600444848bed205e2454749834f2066246281ac36b1fe940ce1dc88f711e2009459f8d6710062d145de4e93802a004c0088915127224c43e4891d01c60d4c1dc830311ee23c401283211b66200c5a283350666))) (q (q (ReplayFast.packedGroup 6 0x54018830d00ce0c3c48c890100e60ecc1e589091d321c3437e80231606239a039c07303a623c400a8011002623a4033833f18e624344844c7380ea0e9c1c3840f08160b3c415825905f1243617e8e99179a0964639490191e224c403383d5068203b408b908a91e3019c1eb8c9511e206ec1a0430f80ce3efc18788f180ce0f5c64a8821067e204c16b901e861f246403389311daa0d04076810f211500c656b891d00ce00c401780150026004448689010d860c3c48a843f1de2244460989190b9623c430288fd127205040768ff31d523f9a7f4c2870e453bc648689010d8600540098011061e24540338fed1de223a448c88f195ae247421f88f711e200940718aff0ae615bc27286070f7a3fa456a4fed861e019c7f68341021e173a7f6ced50b9d3f962fd856a8f5f103c20587af105d3db62ac908c861f2404486830d0026004400a830f11b22b5c48e843f0d86005400980111fca248454e802301ca03743988fec924307f461987bf15a9240648689011252246456b891d087e004400980150f8a24e418788d9061a18142b58ad7123a004c00880150f82154479e8941203223f2462c60518dd0c3e56b891d002a004c008830f118a239c7b680229203243456b891d00ce00bc00a8013002200cc36f8921120209a411782331fea084c473802316c233a4338905912621184356834112821d7c08b80a70c9a206a490c90d21220c3456b891d0dbe10fc56b891d03fa2a74781872b12421dcc5d386bb08ae084c24a824b0a520b743da5091802a004c00890910045425621a86730d19424e17f8a92a1232b5c48e86df087e2a7456b891d087e1cc40fe8ad50f7a15bc06e80e51fd9423e29484b4972703b45c9508d8c6a1602845cea91221422656b891d0ce2019c0088213045e1ab45b0875f1262206c30f81bb1fe6029c3268da8a10f181467550859b522052841c7c11c6d420631a8804a0ff207c40a50658ab218842c0501980ce171c7784ed5a0fe2462186c013002200541a4830d1252019c76a893107ae20941a0901911d20d5448090810376205280cc06706920f5c19f88251f7e42044098ff18026406483242cd80ce3efc1eb8341104a01d43ee81391026104c7f882cca103019c1a483d7067e209411788151026407e29280a69f2310fc3028c129dab3b540098011002a0c3449480670796407a76ac01300220054186892915ae24747c888d906aa07f447e8fcd12322b5c48e8ed50c0a3abc4864f9180ce0c34494834915ae247400a8013002233f47c888e72102008c2468fcca1030d247fa507b899e1ddc3905059805e00cc134821315ae24740338015002600440118b6120b13e4656b891d002a0044009830f11ce1c2c3878023121a3db66648fcc861f019c01780330df63e42186c91906b223f47b683490026004400a835712022b5c48e806711ee23c4012907f19fa41ec47387bf0f820c0417f830d061e1b1c569868d0ada139421d86050c0e20e449c884d174a1cc4011507f80ce3efc0398015002600441d983d707960f4c4988165014e201459f862512822cc446a4f6d86b223f41a48015002600441ab89011fc224e41d3890905fa41ec033802f00660fbc7b6833d04c541ee56b891d00ce0054009801119fa0d04473810f0ce22444803c5510f853f861c88f7d8c0a1f9a645c82715512dde2a8858295af005400980110f8e24548318f7d002a004c00887c9127201cc7f080a315ae23540b385fb1906401c3f34ad7802a004c00887c912722b5c0098011002a1f2449c8b7700463f8483d839f099e3c9c645821311ee23c401a802500661cac39987e10d3e1c844268e970d861d7c35988e70d5a41f633b8679107141ee26787e70fca17bc395906f8bca41a629287209fc33f84834506d9f2e2002834c013002a00446458f7d0f9224e40338c830fce235c1c8906907120b3c0538d3902c241ba7f7c78b0c92206a7f0c011002600543e48fe11271322e7be8015002600443e3891500ce0d1c19f80ed1fde004400980150f9224e464589311efa019c19f8349068e03b43e3891516ee008c47b8025021e23a407185b91e4e04ac836860f0c0a1834425907990e6072c83bc19b033a2012836c015002600443e389150f9224e45bb80231efa019c19f83490b72038c47b88f1004a15b43f387e30f820e7c3998bbf0642393446c4c8b9efa019c1a38015002600443e389150f9224e4836810f11d2038c2dc904f11aa19147be881b002a004c00887c9127201cc03b89190c3a3b0c64588d6a0db005400980110f8e24547be8067067e0d1c0768fef9222167c611861f1fde0d8408d4fef802a004c00887c7122a167c3e4893900ce042c0d988e901c62f6c82785ef1fdd41063c286c09efb0ecc00a801300221f2449c8b770046019c47b88f1004a0f5c1e589311efa2422807c23f05ae4102774c3e110361ea440a4b77802a004c00887c7122a403c488906d0aa21f2449c806716ee3ba448c86051c6e23f41b08341067e3fcc11f861f0c5620644984ee9802a004c0088b7711b241dc3ca87c91272019c47b802507963ba4484500fa01e41de00a801300221f1c48a835716ee2402807d00f123141be47488d501c6413a807c015002600445bb88d920de1f2449c8067006a00cc7618d6f0c0a235c3f18e970e561a7c380890d201e) (ReplayFast.packedGroup 6 0x12e43808b911339325e49a80b9016e02a447a846117aa161479b87bd0aba156c3af87610ed62014357899d034a1d047118c970f693b862cf8995219617bc41989911dc226927d7c6a1017202cc04c86c30da63ebc4c250cf8c562642865c9910c5626442d285750ffa026404a8659219543362f3898ca197025c04a80990aa215f4649843110f615ac2f890c98bca2632770c62b126a02a447a8cf30fc630247678b3f0e721cdc3b68ee1152d431e34687bf06413ebe25c8faf09754316244842d0e41430e0498885044943063a58449217f1c84291842ea17b0bdc3d950638de2418a85dc3af150942e623588b3116e20d442081f3056e092a85bc5b5182d419e1a19067068142d61428726a1670b0c3158ea90aa206942be850f1791239642088e4a16318ac400857d0a1e11aa54fc71b055a2a7c55050af87c642b63c6881a9e630adc79850ab8fc61f9c399839b109142a61d2815b032516ae2d58bd4a14f191c0af85e69c6713e40c8807e8abf157c71950a582fe059a851c3090f85428631285b11a2615ac220843f1f062014745866503420b0c543509f8dee427611886baa1370e5c1ce83c3110e212284cc64f212f0f6c40a5091904242363c8908b87b2204a844c97d0032005c00d893ca10b20ac17b87baa0c71bdc3ae4aff8b6a2bfa82cd057060a20e2819c4e31ab9407e3418faa97370ee453f83330ebe2e6a7e0cfc10bcd40664ba80190036005c4744ff585f62da27f9c5370c0634621f6c391076602dc05983a707da0f5c4c0897d19b2335419981ed03fa084c13189789bff10646ff4fa58f0a1ae2008c0111f493e2e0088f8a9f7300447dc4eab80223aaa73cc0111cf13ac60088eb09ba700446e9409d802202726d6c0111b5936fe0088dbe8137004404d40438022010a04fc011013d011600880449b7300446dc40478022011a4b2c01112c91d5e0088756954300445504d7b802235ea3adc0110eb52c2e0088b0a954f0044553407f802201fa542c01115092a8e0088aa29fe315447f3c2fb0f853a4e22b89910c0a269430186070aa2167c5e98935017202cc05488f51fe215bc4c28431083212d43618fe70b3e2f4c2a8856f1322180c30380a911ea0c04190831f053201ac4578e9308853fc660785510ade10fc4ca89910c0a3fb63e489a49fcf3f9c1c887fb0f921cac4ca8925151625e456986fd13313f9e49a80a911ea0c7c19282ff151637b27ebc191030a0e2a7e7c63510013efe3af86c09f2b0a841434ed580223b52633c34f18cd3bc62818f949dab1d7c3b0896511cd35ce1c081dd83ba089a68cc62b0cc92a2e220843b1515309e3b986bc92632bac23284c1084d24a6338893112522fb46134c738b0614342c0492995a625244944c279c4629c4125829710952fb610d8ead0d592b5e07a8581033a04aa498c1fb125307cc54649258aa215bc0fe88fd08760c8419287bf060240a43458839053a2132490c0e306b20c940f68d18923b0d7c1e58cfc92330044022804305f60bf449e8cd111ad23f60fb82ff06410c361eb806786be0d12012c0e311e1005608b834080271c2c3ee4011802a004c0088067122a418c0124067804a24640338015002600442d9859b11fa25041b49018804b019c012830d06c223f2488c789201124361d98c289213181433749018ee61c8247bc1b302350c3656b891d004a0c34033801500260044071836306be245446c86e103fa0c8419287bf0f820bf4345856d053a1f8481948f18dc62482359c4610ab2309a166c6470b21029e242859680ef03b41a340739ae612ca01ac0f50c6e308a019c5530f8500c61c89050805f045c1a3402580ce005400980110062009449883d706820cfc0198073122a0b340178813102a06ec7f8402f8426019c1eb8ad7123a00d40178015002601dc0088827014e239c11f8ce9014a115c35940a79f9e24640338035005e01dc11d80a710361adc3c786b38a9612d2053c0ed002a004c00881bb0b1623c405342cd80ce009449883d7002a004c0088031006601cc1a080ed067e2b5c16688270e26246411d86b3103606ec0538f9b11e31924488906511a90b36033802512620f5c0098031006601cc19f88f1124a1bd416648f180ce0f5c19f8ad70f2a1c4c359881280e7004c03383d7067e209403986f9059b08fc16b881280e7209403383d70682004416687dd0b864212019c067004a24c41eb8341006200440198929104a34ec68a908480670054008801300ce009449883d719fa239c018807300460cfc019834080e71c347fa403395ae24743639088804b2b5c48e8073006200540098011004a00cc38686fd1fad0c3e2468022804b01cc56b891d002a004c008802517d901d630287e2804b0054009801111b21e540398031061a019c00a8013002201d446b83cb16be0cfc0768213061e245448c8ad7123a1b8447b802503fa40d47d18d6f0496214444882e505720adc401430f9c6a170c845891880eb01cc56b891d061a2562039c30d15ae247400a8013002224e4478893100e60c3c474807512120bf40198f3d11b100ce56b891d00ce00bc00a8013002200cc1348ff50466084c480802280eb0054009801115ae24744788931061e019c03a83cb11f20e9c1c3833f059e084c684840f081620ac17c8023046624065b088e680e723c449880130022)) (q (ReplayFast.packedGroup 6 0x23d43ca872d18de20bc3f286090722212c60c841112fa30cc7bf90ef14e1223e122912b1342108c4ba8359016e02d41d38c1912fa311c648841110562674071888e9a7f14c43b3879c911f0bec89589a1084625d41ac832103fe23f47bf89910b7e24d405488f51d3a223c69f80e105c614c43b387a49a7f0bec86887691a8e1e7c3d2865d1ff5324617d912b13420d647bf867d1066264449a80b7016602a447a83b307e60ccc3fd82130e56313c07181ed03fe07dc57f8267130a1c3437e899d13322dbc86a4c47874e30644be82fb016e02d4059840b07660ccc109826303da313a60cc0b7016a0d7c1e5840a8847448c21189892166048489589a1132224d405488f5183225f41a78d69188e0dac4bc81fd0642039406e8e530f860ddc4318873020207247c98b4b14e1311e89589a1069e448c2118989216602dc05a80b3192207b40fe897904c6084c1998337076603b42058d3f027530662118989225626443fe867d016e02d4059806f00da0d84623810f027617145af80d501d226144c0801d087e3a6410783410ae6300c13683b30c0a1c4440189a510563062859cc3305f638644be4423a25626844c8862b0aa2309459f88011676108c19681a505860bf488144238aa22644315893501522cfc40087c30ce2108c8594c9185f602dc05a80b318ce0c841c880d50816324409d5123a256448c4d05121a256268433e806f0d861b844bc836b2242302a640d12b134202dc05986c30dc21b1c6404d8785f6361a895c991225626643e289a5223201d2895d107225612344ce882d225a0d241b1836d06de25f44bc897505f63cf2896c0b7016a3284209512b817202dc3af8761133a20b43db87b90e561c245e58984a25323144d251278c5624b288fc991012e025404c861f0c4a263488f85e6a24b139426f866ea24716c44c84ef58c5e3bd2890d113041d447e268910ea23b19c4356511b8be219a288cc72d133a1bcc65b4ea98b363aa288bc7311091445633886cb1589444e05b80b304da0794135511184da09ac0f2820ea21f0254036910f003a0a140b2510f812e01bc4688163050d44362168484a217075c345510981a2179a883c7c5134944163b487a4a20724d40548b8ea20300740b250ff900a06942c050fda1de3c9c54b50fb8c1e1f9a87cc60d087a15aa87bc0b5016601b40a28143019a03a2649c0b50166167c6498c0f0b060354076813ca1eb17543f184bd21d1317605c80b70ef63172879d005088543c63798ba6a1df1da4876c3bf100543ae1af8cfc9da3144476850e98e561c82873c72d18f92fd63de86730cea2fd42b750e5887e1b7c5ec8aff0fca1f8c34786730cea183414c8bf4a1c717ec62050e18a0614443ce50df89a2179286ec0e315fd42e63b48a709c8b014409844238aa215f42c08935015223d43388423100220143b48767034a29c41bb90b901e23912534c6f114d1436e36086b904b61c6286cce030e452f3636f8ad495df0d645e680e315dd435e0e28668a1ab088c07050d382fa0c7a867c34704b60d02866c3ed1025432e0b1838ca1931cb44ce4faf91ea02a442689351e92085c41c4d77873e35dc1924f49926a02a447a884d109220e443082ff1e6f09d40f14ea382e63d2429e4c978c3e18848644c7d8bf61f8a636c1630bd5310e05c80b718f92f7e05b80b517bd30e620983d1076130ce17d82fd18da25f25bbcd2d0479216e2d28575016a02cc04b809501321544302856d01aa04f4076811f0b024194068861f21991ad62f7856c882f167c5bb40f58b3e105c4c280f5219e116207acc3301da02d40598c39219e3cdc61980ed192e26647d786f112f21ad433e893511ea03d459c883910b6157406287c296730bfc75140f5986603b464b89991e6e3ebc378897901ea1ad605a80b30d6903d620b8985192e266479b8faf0dd6267459c90cb0de225e43618c33126a02a462180f5009621643b482df100e0afc1284c4392fa03b405a80b3188625d2865cc9713323cdc7d786eb133a1bc44bc8c3301da105c4c28935016a02cc05488f501ee03f407d8975027a035486590cf08b22ce48688a72a1970d4486550d1877e1da440350cb860a3a8a7d7cc33082e26147d78994a17324d447a8f4f81f60cb47a74faf81da10fc7704f37992e266486788010ebe433c2a88d2b0af93b8605a80b30aa230e42b74c35828a050c066811e9867433c612458586ae30ca20bcc97133224d405c80b311ea122c7708995219e3cdc36186fd0dea25e44ce84170b0a160440084570f7a15742ad8767096611ac21888b30d1a07cc41a4417992e26647708f370dfa25e405a80b301da105c35ac34906b630d220bc0ed13321bd44ce86fd12f21b0c8678995017202d4059841712ea04f435a897d01fa03ec7d78431187e12ca7d7c0d51f5e15ba35ac0b3016a04f406a86fd12f21b0c05c86b5096610c40fe90c6882f03b44cc86f5133a1bf44bc86c3219e265424580b9016601c407b80f501e225f435a84b308623ebc229857d082e266449a80a911ea2004402875f0ece1b0410990b88d6b1ad459e83469f5f24d405488f50f7a156c400868d0ed21d9c0f98a729e6f3b8405c80b300e212e425d842908a53b8664b8999017202cc37784b908ae1544867857c992f15d405c80b31f5e433c2cf8ee1192e26142a8857d08ae) (ReplayFast.packedGroup 6 0x261410c8435134231444c4828b12f22f0c694897c8a6703dc5f8428b81be26a421a89a105162674591835503fa1b7462787bf0d1510d606f89a90f0a038c4c885b3049e261410c81210cfa1f341ac84350d861bf437a8979133a07f47a390c7064a313c125843b052a1efc3e082fd06020b7c2b686071e9110d605c80b300e21ae45aa84730b9a114c25d43ed812e01bc04c80710f0a1c8c39086bb0d7210b41168e030906234426981631685093e12789a107da037c4d48423904a30a21f6c24f13420fb44bc80df135232144be834d07a23d0c4c043ed8cfa02dc059806f0df60db4889820f04d9093e4c8824f133a14e4211821901be26a421a8cd310420fb43ce875f10260ecc1eb83d112fa2d1c4c043ed81be26a433e86a1116a2084669872b0ff60fb46144435934a093c4ce872d21c9093e12780df104e26a2127c0df13520a2c4d0877b084626442de8219017202dc3dc87b70dee1cac4bc835b0096093c0fd8bd9087e39c45fa442381be26a436f86db13422674145c82318b9086606f89a90426108c4c282190d861b6c5f486ba8433160c4be834d1322108c4c285bd04262b7c36086bb08ae2ea437b86f312f2268410a82190096126424b852d0a6610d4539828b025d29ce49a80a911ea03cc0778a72851726442de804b01be24d405488f5038a071c5388093109620d445281fb01de0c1c6e4812d066a0a5414580bf06fe0f1a5eec4d30c8a443c2f34ba9884626144c885bd133a14e41098adf1d7e1b02472c67522151dc64728770964744648834adf81be223e3c289a88b07037c4d48785084626142c189a1178625e402586e3132216f410986c10d76115c3798adf1339160e447821301be26a41eb833f03fa09142c18423130a1b7c3e681211e862604591839107fa0e9c7d58b25134a43243454b2381be26a41eb83470cfa1a8445a809500da2f7c7d483891976209c0b3811b0e3219142f2871f0d75223e4bc821301be26a4442c3d7177d160e1a4835b12f20f5c67e44238426108c4be899101be26a444289a10b7e223c2c180ed15e5223e06f90411351160e23c89890aa2160a211c42301be26a410980f7111d108e06f89a9069a084c4c884230f8222144d085bf2082160e22b84790b062622211c2130845223e4c484792081108e19a83b30845221606f88851351108e06f89a908462684442c6f91a5d108e06f89a9132216fc3c2881b0d82187c22b847919ea262206fd12b1342037c36186c7190244844cc897d12ea2f7417d8c4f01be44844ba8c8112fa44ac4d086d9133a1b7c4c286c713321b844bc86c3016e02cc0f68c0b04ce084c5f980f71752262206fd12b1342108c4ba8359110a25e40fe80df10eb1f0462740df81be2664442897903fa44ac4d08991126a02a447a888f134a35bc7d190351f42213459187bf06023fdc41c872d212a267443a8984964723d4054912b13422644211897506b2223c4d28fa31ade22144bc9035109a3e840fe893506421f0c06b8fda911f44ac4d0888512f207f4211897506b2313c89589a113221ff44428e9913020e9c4bc81fd084625d449a80b7016a02a447a87bf18660c0417f8ff70d1a1044271882b133a10ec71b87311526181c42440dfa25626844c887fd110a3a644c0897903fa108c4ba83590cfa24d405488f50ce231845f6872b01be223c4d28833074e1fec415899d1c6e1d8465c87311cb641b4401488f81be22144bc8c6103fa44ac4d08f0309c619c42118975132216fc49a80a911ea35bc7d1848d1f421f0c424806b06022a4c4648419212a1aac3b58e310a7a0714318866c81bf22144bc8c6103fa44ac4d08f0309c6108c4ba83590ce22fb43fe8e990f82107418e8321053a037c06b8fae910b264433e8935015223d444283751ace223c6018be512fa311c4d28b23201a2152623c35f0d4202dc05a8c47100a20041d98761082620ac4ce4c479066264405b80b3012e0254037806d0132187c3158625131226342f385e502ca007408a820f0b22165c13684a522192f9689589a1110a0bf460186710f862644447842312ea0d645f38d67126a02a41dc8db314fe0cd45a386251ad62f94538841d10d62224346819f1df60e02601c99122562684442888f084625d41ac8be71ace0bf4122893501522664601897d077236cc53f8335168e18946b58a7110b221ac441819f1ae5300e4c8912b134222144478d6705fa108c4ba83590cfa24d405b80b3015201bc47a835f178a300c37e86f703da083c4c2899d064242540ea8f5301ae29ca447c991016e02cc3178b511b6620044cc897d0ece2f1437b899c910b44ac4d0842312ea26442df80b7016a02a447a8981111e26946b78fa3110a023c048862f168a2d2c7458b5110020ecc30489990ebe143c3b38851133a229437b83c3196e33d43f2898907222d5420586bb130a084c789812517e5221689589a11322108c4ba85bf06b2223c4d28fa31ade091449a80a911ea311c729873700d6214442588c9110a32444be835f0796306467e83911332407c8068a71038a18c433688050a7a3c1c24984910d1a1abc0fb8224a01b1db440182bf223932461ac893501523242729c9911ade0d6449a80a911ea1f943f183910c123064425897d19230bec7bf900c988f44ac4d0899106b226947d18d6f0ffa24d405b80b50152))))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc39a86e5204630b4424863110aa216e79891048a5b26a4296828b0e5603d406f8995017202dc34a87b48a5b264407a848b012e025404c80710ebe30244008d1316ce187c4c685e507db10ac22640f581be26543e389a101ea1b94369899d1216266207ac0f501be26543e489a505161cac34f89910c0a1f1c2968989091602e405b8c8313020fb44ce87bb0f6a209c3af89a910060ecc3f388010722187c49943ed81be26543e489a50f8e26844c8860501ea0a2c395869f190626042968b671312122c3ca8c690c3e0fb442d83d1102a2484499c38718662532490c0df132a0a2c395869f03da0e441fe892118ce25d44be810f1685216e04b809913521e4c42bc723223e1c821f6c99101be26543e389a10f9226942dd860518d214e4337819d05161cd4399872b0a5a2d9c07a848b126a02a447a885707da26a43178d6f17e621244be90ef10a9215e350899101be26543e389a10f9226942dd860518d214e4337819d05161cd439980f50e561a7c0f6852d126a02a447a8979129a0d5c3918d770ebe1e1403587a5135222dc16f862f10ae24ca296c5750916037c4ca87c70b96037c4ca87c9134a264430285510f8e2684038806d0c3a31044ba90f706c2216a07ac0df132a310c29680df132a2f6c375899d132226243e6848b01be26543e489a50b9618142a880f5189231044d487850c3e25d4408881b07e643da5edc52d131226442d1848b17b626625e9c3d717a6306e1f0833e97b71f344c480df132a26443e489a50b9618142a88bdb192625d2296c0df132a306c4ce86ff0e0626844bc83571836267406f89950dfe26843758999132216ec38189790d8624d405488f5188e25f43e489a50c0a3b0c74b8981079638644ba8c5101c6012c71b845702621ef42aa86af093207142968e2298a326444d085bb091625d42e780e30096318a623c0df132a267437f86eb13321c0c4bc821d05f60cdc19981a50766264460189a50c0a322c4c889a505160ecc1938935016a02a447a89a9077e35bc3f38391053a1ebc499812106e5306e06f89951836310e3e389a0987318146344c1b9836300c4d287350e6626442dd87cd0a721e542458935016e02d405488f50c0a312c3378c830c3e06744c08c39135220bc3178d6f0fce212c1c88a7108221da46504c39932218143e683d110361e1438b8c37186702dc05a8c1908160dac65e8d56985b26448118935015223d4679866d1002212c83b90b898370a2c605c9a51807037c64f4bfb817202cc2e284ba97eb20841d38bde97e7037c4ca80b701661bc45e24be581c60d3418f4bd38762102a5a6c62f16a1038614c82950495037e5a689a501be2f4c070897506de43da5e9c0df01c225d44c885990b8e17244c48f9113092d363e280de9687025c03783410686202c1f090d88b7b03b409ac5a520c9037e06f89a9026a20842de4b239086013c1284833969a12ca231c4630d5516f64c889a5118a267406f89a9104e04d22c1c2850e45086630287ea826b268409a86c30db2160a09ac9a1026a037c4d48bd3134a03844ba85bd06d608644bc45bd816e02d4037806d1872105210ccb2301be26a44ac82190fc904d64d080df135219f449a80a911ea20cc2de899d168626145e9813512f207f47a38be512fa0bec63383210722037407287fb17be1cac4c0868f0d160e4c21d8fdc97cb03844ba80df13520d845e7413581c225d41b581349787212472087c2826b037c4d48bd30cfa20cc5e1813517c92fa6115833e826b037c4d480d501c225d44c890f70b62171409a89890686303c109823313323a4c6744be581aa025c05b80b300da25f417d832103da09b413186fd04862f7600e80e89787026404b8095132219f441980e112ea02d40598d35028a03b42cc85c51312308c832861f131a2f0c884811e9787037c5e789a8968726844c885bb0b7a267429c867d1066038406f89a9126a02a447a843f17a6126c5a1872b0e621fec1c8901f15aa07f40fb804d108621147208ba99cb615aa5a1c43f01c224d447a8bd9153a2bfc33a8673009a03746a545838b062672591c0df13521cb4621899c95bf1cb46304a738bc60e2245ac775104e10d61e8881281c303844ce80df1352306c21a45bd81be306c4d44435886a26922c1c0df18f226a221ac0e1133a037c4d4828b104e310a145c075132103864c880e1225108664c0839117bd038661680df1352334c145875f01c21cac21a40e1843226643628991223a19c45ec879d0f3e14c415a80e0886b26442df80df135219f44198435072220843fd443581c62bbc34383248517264410c89990b7e19c449a80a911ea038c47e828b130a2f6421f88a30e5e1cc45fd428b932208644cc85bf01c623f414587cd01be26a43628671024224d405c80b30152025c04a88f50132122c21a8c6115a61a240ff84311d3a12cc41088450b9a20440288645026226340e385f11d3d10d606f89a90cfa20cc3958821219a1fea145c991043226642df80df135219f441986c50ce2026403884570d5e1aac1608763051610d4245847101c21cac3918bdd0e41038610c8999132216fc07188fd126a02a447a8c6115a607fc74e80e1108a07147224435933219c404c8985221a43a45ec428b9312154422b8991012e025404c8989091215f42168c96849f35642b54219849e) (q (ReplayFast.packedGroup 6 0x147451287210e5625145ed45ab8f8a294451f8a5717c227bc1eb87c70f8a29245288a3f14ae2f844f78b430d8a204c40a875f0f1616ac5fdc21322392fd61f38fbc96872cd45a188130f1a2fd25f0c7c50f8e29245f08a25166a2fec601c78d21152fee3e28bf317e92cd63268b3497eb1f1440a8af10c9e2e6a5f0cbe1179f2f3c40a4bf387b62e6a5f0c59b0aa2187c2be846708ca187c5ef8a150b3615443628671134624ac6108c2313822af469d86ad13b20d2c0fe8f5918c12f7e2cd8c3c97b728547ea89c11a7631844ec4bd388ea163a5e7c81105b20f6c3c58b9a975733643e14b9b80da006400d8017127116ae036861f0f8a28942a88a510f8e0cfc1a383670fb21f5c1b48055138236a42d5801f142a12245b3c4b7097213bc2294b4f83722b2a5a1c06d07d20f9c04b80190036005c6dc8f8b0fb20d0a578c64d102a206c3e885230b1d2bbe029826c951b014c1354a8b85ae02560368094935301b43278dd70032005c844804500860d1a4d2c303173526863de8cdc933b0914030461b86aa3cf230bc61700f6186a26bc55909ad26661bc8de4932b1efc82c4991873e426a4c4c2451d31261636d8bea930316e4577497d8db6331a4bcc02b151525d636a8ac4929300fc7da493580563932030c7fd00c124ce01e8e228987130c8604921815a2bc2485c91f1c5523de36e8f4691eb16bc71f445d8b461172468c6cb129110962128df4911f14946de48578d963c4234ec77f213d14b60588ef087fb00fc7cb42df86be40520f0c29103c10a2e1678e0283cf146c886413d83ce3e52094c0d11f31037e25b8515097502e60368019002e006c47340b7975602a205ac0d111ed02ce1eb8821185102a60368017003600644b2409993de1f144f6409780da2d3a04ac0191cf101c652f8ea9144901b606f899500da310a037c6051c6d01b606f899500da25e47f689910b62037c4ca8071130a1c1c05b80b501660a2c302872b00de02544be82fb012e25d41b5826d04d607b4109832101aa354469a409781be26540718c4f0ae607b4218869e812b320c4c08c37183101be4c886051906260461b8be080db26441ab806d180626942d8899105161cac302824500e2261406f8995017202d4059806f0d3e10c44858ceb0ad6035407189890f8225d42e284b9188a04f423c897d01da31fa037c28b0e5626443028071130a037c4ca80b9016601bc04c81ed0d3a082c4a684b500421c8c3af809512ea2fec4c484891812223a04ac9912106313a036c099012e01c44c280df132a1c04377899d133201b44d487930ec23fb44c8828b18121cac5b38857100101b609480df132a01c44c283570dde26644c882450f9a24d405b80b5016602a447a806d12fa0dcc10e82fb066e0ccc07683b3034a02544d2882117ea10444c083911c2a0ed4633831f03e2035405e813d0b3217144c480e51d3615447da86290af9025606f899500e22614380899d06ae1bbc4cc8991025201b44be82fb043a0cdc19981a50ffa1b0c49a80a911ea0a2c39a82df0e662e347728ac50d6219dc6b7806b109a212c45b8fb7113e11a404883c680db037c4ca8071130a1c044ce8097012a1bbc4c88245015201b447a83d706c225d460189a505161cd46b782df0e662604426852d07fa2d6c1c38285047e0d1c65d811b11a2059c238844712a914b64c885bf01be2654038898506ae1bbc4cc86c3126a23d45ef881307221d7c7c78ee5107219dc355841915dd0b7e76189908253037c4ca8071130a1bbc12280b7016a025c037806d025208fc16f852d12fa2f3c5e9452d85be037c4ca8071130a1c044ce83570dde26643618935016e02d405980a900de01b447a821d05f60cdc19980ed0766069420584130722208418f831d134a0ec406a80bd03f207c4145837502761ccc5c68975158a359433b8a8c85bf037c4ca8071130a1c044ce86ef133209143e689a91d321d844c08ca1016e02d42058d31082504a600e802103aa0b7c4c889750b7e037c4ca8071130a1c044ce83570dde26643618935015223d4071852d0aea242c0948419124201a47598e9d0ec63a9a490c0e300e2037c4c88935015223d422188a9115e39045498e370602181c19081f900d504a61ab80df132a01c44c28701133a1bbc4cc89910b7e1b0c60189a50c0a04a47b08c409217264449a80a911ea15bc2b987c10c06181c72683208a5b26444ba85bf013202543e68071130a02e405989890912173408d8c5b1dc10b7e00e809500e226144c880b7016a02cc03680e921ee04ec2e280ed023e262475489a907ae2f3c2058fe1134904a614587351322181449a80a911ea1d8c3b287970cca19bc0ce81c70251091e1dc8b4680e3037c4ca87c700e103d631285f50cc901c660589a1017202dc145872b0a5a01c44ce882718f501c6145872b01ea122c03882470ebe29bc2264247932230e414586e50e6a1ccc4c885390f4a35bc37289910a7216ec07a8431092a143422b849b126a02a404b809511ea0264428884910962204448884505be21547cb82e30c4e18b40d383571cde091c4c68989067225d44be810f15f50b7e22b86e501be265416f82b512f201341ac890b13321bc47d2490b81be24d447a845b0d5a1efc33c82011526035e06b83208a5b26444d0828b0b7624d405488f5135235bc296899d0a72) (ReplayFast.packedGroup 6 0x50c0c380e8a34315445104f439e86273a8cfc55113e9463652f918d1481317e4ed8c5f149546764af8a39149e3cf450f519b94be28943158a3ea30f461c50e5199947218ac50f519793b6292c56f8a52a32b2964510862b1475464e526846114214646520859b144d463e513908714814636302856aa317288c3158a3ca3130bc415851878c5628da8c2c605146d46068c091838b3616844db5181943616cc4d9517f85f60cca8bec2fb155d45ee34a8452a2f30eac03f444d89de11327cec349069e0d0c8444e659f3a1f0c1df8e64a2ef29d4199430f861e23828bac07f22e713246df5171837206cc1c7516f8366034408f516d8d8e44728b5c5b1148145a61da83b714e1447e00c911ea2cf1cb4345516585ee1bdc135516380fa152428c85130e412a3e56a8e970ae62a3c2b55161954e0eb430a88f907960584206841106c2074a8afc7770ef2310a8aecc130ad6154c50c515b888a12d4273842ea2b3156431085a50af944d61169134a2af1ae436086f1047945560898596a2a71e145aa51518f0a05aa8a7c58f0b2212040868c42a29b211402643c9812622941e4514b8de21aea8a4c2d50479451e43d84b4a27f193c3268094a1ef209c409473f80d6237c39f50cda19a193487b880d101226a489cc23b068e44e42c68dc2a1ef4334326864f0f0a204c1f380a8a19b43dc8668baca1ef007488990f707ce0fa488250f7a226206c35b8e70a19b43dc40d90cd19f244ec2cb50f787ce0fa440590f7220a02a404f913f067a1b028a2c1610171450e087914186c20d1289fc01b08f6375a89ec10b068944ee23f8046a19b045c8665139805e0d1c73890cd2262010a017c3e9005d44de54586bea26b1bc435f5133822e0f541a3510f89020f541e9910ea26311fc360512f86be2c82896c3cb071144ae119835f0dee448a894cb0b0ff5448e5a790eaa243045c88642cb85961eda88fc017003623ba88cc525037a0b6400c5113822a165a887c019220944363c487871885442e3be877f188521fe43f884ca2131adc2cb510789a23a4a882c47f0902440e00b8046a1ef08e400c878f1b2d439600d801700322502755c23b1d56165a829c49720a6126a86cc78b103532c61ad8cb0a1ab1aec11d80b6a19b1e3c3c88c429baf375c2cb50c985920be2860c36116bd42ee66f88130f02310a85cc5fb0bb142ce2f385e502b64286264807e9af30ea46bc4c918be2324284fc6e70f39426e513880314fe0ecc4f08bbf1312272a841c7670c722002836c05509650a061408018a0b31e444095035874a0e8c03f50158dde02da808c3ab075201fa7f6c3cb067d2f264018b4517913f761c286d69fb73f6c4e886d514853f6e36386e113a53ef651e85f1146101b603690ba9c6701b4719401180da00427c5c06d1f153ee60368fb89d5701b47554eb180da3ac26e9c06d1ba536fe0368dbe803301b400c401780da005a00dc06d0035375e0368dd68eaf01b43ab4aa180da2a826bdc06d1af51d6e036875a961701b45854aa780da2a9a02ac06d00a9015e0368056959701b4565407f80da01fa542c06d15092a8e0368aa29f6b3ebc52487c5148d3ebe3e487c714b53e662aa855714e93e5e0368387071209f40ad807e9f2b1b1c0ff8ad3053a0c727c8c06d012a005c00d8019008e1af27c7c6710d8e1a22651c5a919453d66155820e9e930d9470b4efd80da006c77e4c9b80da19243258c9a9e8f204c5458346823b163408e4f4393ca087451c4f3d8c5615442d28605181235bc3348c411d16201483b82c312413c4e0368a850e453c462c785970b8a046277fc06d00363bfa5a7c06d06861afc5a786ba9de3147c770c5ed15f6179475fc18518b935f60de8d7c9d77007c00e845300fa083a74fc5a317a93a4e393872105a60a1a73cc06d0032005c00d88d68daf0b441434149843a1b5c357401386da20b400940db8a3610b426940cb909620d406d814901952ba637e8ae89ce304541a34e6f840a3712729c7911035393668985f10aa61d848504c5d83663172722c2d905a21c8a71fc6eb0d7532262da86df191138c60ad838c9c5701b43fb8aa71c4709f43914a8d8e1a2a32701c1bd036a179a6fac5d90baa068c8084de58f0220426e4c26f056136f6089809a9b5306e40694d778c0a31c26b9ce210f7135661dd8b589aaf0dc46c24d5186061f0a6a5c5131d7534c6082809a9a5f0d8c694c1bb037a0d0266ec22f177d334e2e181e6998f08b41344cbd84761aea63dc5c318f532ee0de86bb0d7232de2908096995b18f440281a50b0d2a7e03684d10992056c0b1807f153e027264fc80510021754161850b1791325e2688482992711843648b649923166c3108664991727fc4fd89c715be27f2642c9fb03fa271a640c5ed0bca06140b24c7f80f2187263dc58f0b2231e64128c5a98c727fc39689fa98bb03440b24c5b80da20545a7881098a3283c623c6db087e16bc6564c4380da005c7c54c398c0a17ec5144c33821203a40a24a8f8aaa07dc5474099904a0262616c5230e41306660585ed0bca0614278861c9817144c273854a97c31b14230843f19592f6e43d85ed0bca061427a861c955308bc19f45ab80da0a0c55040998f8a29442d5809915512d0e2a88ff481331f343e283d701322b243ba81bd16860f645cd4b438c3e1f143e38a49166a))) (q (q (ReplayFast.packedGroup 6 0x2efa948c2f706be102a228c451085645ea91bc5b5141545ee586906f1b5b491400d4cdf947628844f58fc5137929ce4118cde894336e46d64451a54a12846db89690f8a114495185e488a325a46db8d1108621144322929d2521114694b89691b6e3444250869514e631b42289284894312846db896922f61a5495492ab08624a1c2749011254e4a7c94e9236a557128434a92a912d236dc8bd92a7086241bc9558c6d25121c8440487fb246d4aae4b48db714e645ea954d297254b25a46db92a522f54a9e85a85e3191d4a9694384e9250e178c1c7827d074a01fa94bcdb712d234448bd8db712d24a5c3ba8a730e414a5e30f9297254713a47cb529fa50e178c647861f071e09f4141807f031a4a8c94f91daa547239c0118b9111dd4a865399288a52f31b494b8720a50f4a1c2f5529f8376034a94ec64b02c62a948ed529b84560cfc13081eaa3cb1e0c41391e49203010c0228349069e0d1449e44a19b6e25a46c689110d2a2404250828500323e2e0b0838e92031bd448044a189421a546db917b0c3e3e2c01188ef25333b54400517b8bca13a48bd5297973e23ba7c5c87b18d912866c689691f161e142508d0b09054a5629085250d814a4e0fe89d884f309e403f49018dee2402948c939126e421c4a0528f94c2292450e9185182548de48a809d013e026c91b427f84fe0062946c77522e94a2e85a809f25131c849228792a50f0e0c3934655814a1952942c09d013e026c18751158ec24452941c48d13f54a0611d833ea3872b7c4ed4c75a48a41bc63a44518dda1be42284e0f9c1e470c503527fa4a2289293eca570c0a28ea923d24714a136de34a8db6a4f728f452e8b3f144549e69018d0b0a46121292fc39724bd32be5288a2514ae28fc6578a148217042c6215277834a29c293ac09518860d12939cdfd0add49c603089fea4df0344021526d940618144fc518d9bfa4632935d18b14b948f691e8800a4b3294c50b9259144d41be267906e85d309dc17482b0a3d30a048f4526980860114033526793f218ac4fa4ee799b2281452c8a5f13e2487477380bf063d4996051922f0c8e179a8f4c723151647a43c9526386f649860d08150a4bf27cc4fc8caf13f949763d282970f392cce50d8b33136d3c061bf8f0106f9496e4fa92511905496623086b0a453005c0ac92289dcf3ca43f287e706fe0dec27283b7107e3b9a6c0c1831b01495e12c840aa4ab01e40ac809d050d494e1bc898ea4a3181450d524f881a10441b58d08a49b15bc0bd856aa49702a46e18964a49303ec4a440cd819a010a6dbcbbb10f636dc2f252478c0a28e2922c72105a61c9a921c2cf0d8149061a78359135948fe4fd8a7f13cd48a6914807ea47b48e43b089eb247736cc4ff523993fa36cc4f4430f802e2e6c05c8019061e447a6dbcbbb08a621ec03d807d1b6d48de00b8b9b0172006447080230e5a3e3a91aca2516662702919c761181148c610181eaa45f02843c991a4a45b295c5288a5f241a2c0a915cc8313fd48a63c6922784ee1c8a912c15f0135488e39690169f17348c6c68c290c9620248208723059e02a208dcf8b045e0cfc1a38365023548863c882310d81487e4f3848d13d548765028a5f24370e5c1bf521985021c8a6dbc5eb1b6e007474951a582aa057c90c807e9db717948d285ea92033b6c48087149cc70e5c73152199d06026a90bca2514a22f5450a521586820cfc0218235188546960db91a4a42711942be4f8b802e3e2c04a8346a42328f42d989bea41f27cc2dd89f8a41b280c1dc89eea3cb0bbc3db51af802e05924b4d1af12d210ac3938e4514de0e142f681bd23c9482e1a789e6a41309f439352078d1a292a8d8c9f105f646c2902c1290b29480e322858e92d325a4900c695177547fe722827d0e461c9c2678792a35f1a548d751fda3a6289a8f3c55123cd47ee2ee87210a4a1e4a8fcce991cf147de6418a00965f2cbc00b51f586a22aba8eec01f09a247728f9ce99140947c62a88a24a3c7028c8f151ef93ea03dc4d751ed94c247ae74c919f0ad547a60f5809ca3cf167c2b551e58a4a006a8d7c96923ca17748d781bd17760084447801aa3cb25a443d8bbb003e4772146ca0313de294414689d885970b6416551e3814a0faa8f0ca3f0b4a28928eed1dd0bd9477e17a91bea3bb06140da816492d31a544b45197a32e29624b4c96910f61c9c1c285ea92d31a544b45119802e47724b4d11912d146b650282fd063d25a643d91ad235e25a444785e492d321ec4b485eaa3bb2c7c47751db802e147463651d98b2e163c2e38128a3af167c87251d5940229744ce89d687db13a41f651d380c227d28c9ca212326161a8e8c12711f5473e1a789f0a39b11845b251cb8c86472600d80171b71471e621811508f6011a08dc0d10235471600b8022a38716bc50d51c180ea27e24b4c01b002e25a422951bf90561eda8dec1ed04c5469606791a4a377034409491a5028946e62288455003e25a288cd1191c06391400c427f84fe07aa8dbc3e307ca00628dac805100646543b09198a367280481689aea363276c52e835713b6294c55789f0a35f0b6439051ad837a06d42f45119899e1c8488c85e4a357469c8d4ce991405469e74c8a0513f627f424689fea34b06040b250698a3a41a28d1ca671426288c2d18a3c970b0bf45c241878282) (ReplayFast.packedGroup 6 0x200c76988be892b114c66c853f0e2e09143618907128e25fc50189f313fa27fc4ee8761069e20047938d1b100643bc81b85b5092a183c3068851109622442968cad85c61e9224acf270ec23a5c3f387e3073e1ccc21b884d1f3e141441c86ab083e1252654c5a908c232a46ba4991869e277a29fc4530a7e28143818e988a7f114c381853f23a926260bd8f6e8a7f114c3a0907b0e021c0c3ca86c3132214fc65690c31312274a861c3270ba2262449f897713b227244e5839719060bf47678e8d0ebe1c8c1378db106fe1ffc78b817119ee21ac0cf4e8d88c2200c59586b107760ef433c90c29b630e5c17e837a995b1744955875f0e4609bc6568a51072e36c2656d2ab1bba1dac4c4893f12ee27644e2839707723a346d9453f928e25fc50189f313fa271c4fa84610b523b3c8898327256a1d7c3b6872109a2467c20b8cad1082213c464886725763cf429f52bb864e03fc4d780bb1a72486446b52b59d9e16a42308d751006200435881a704362e3a889cecf08c20d5c4bf8947120e33644ee8aaf206e05241df88591c3b19e47db4991a35226445bcce9913f926465bc8e99064e241c4bf89f3256a1d7c3b687230e4213440f385b52226187c40289f924da19a470e87e703362642889d1130b2e235c08b8280a56b271c4f9897f128e0c9c4008803076627e495a8e19135d4ad631781a906ae012c5c78111843604425bcce9916f227f2955ca7f131227125bcccd91bba15d44a3897f138e277410e8aaf206e0cdc1df80ed16f21d7c3b58721109e13440f388670b262c5c90c88d70b9e02ec090810096f303b44008b790d6114fe02584970932136c29f52a1938e0d444ee46938d26113a229c69108a54a2e81a912c854b0e8c1528386a3b728547ebc60514153bf68ed8ab48cab422405c8efd0caa3bfa3d7c6491bc9114e3e4842908a64a2c3d7927b11de4aac8348fd71c8a06f488f529f9c8a06f495f528ba16a0a1495984c9099e1c8c103807f0f26056c7228c8e8f5f114c3d79069251217742688fd71c8a06f405c91db0032008c85fc761164d3f5e834928909a21774264929f25411ebe2148453217e49ec955928b0f5e13242678285040e1c8c859807f0f2639147eb52ab82c6446455a85ed23fe391426484cf00fe4aac00b47af885249ec04f809d2516239c011879309921d84391880304fa25341d990b300fe09840c8818b0f5d49ee268842f0e42148c94450bfa56649ec85f52b3a16a0a140f584cf0e460b5c3c9527b82c644642f68e45099e0f3c00b50bfa4f6133c85f809ea4f74a2426880470136027402188e70046165c3b0894118123e9a8d8c471085d44660b18ab5071217b40c884eb0c393a7e7d68011071111be237809e88a71c0c380907b255e446488f8a53142e114c30f86471482289c6fe8e9e88a741ec957911f02c2114c64685e707123eb40c8917488a70ecc1ef91b084172534229820aa23349ec30f92b304fa44646be88010ebe0e948ba5119a0f64abc959828504fa006c593875f22321c848ba83b30bc60e941c452b39cce1c8a93dc7010e064ad493d52ab83724aea93dd07b255e4afc95992c120f64abc95f81610bda132495580111f2e0ecc93d52ab84fa4aaa960c161129a1c9c96084c921662534960807f03220e32960c2ab07194afe00b8efca577063c06952b5a55e41ec38092b514ce4aea95ec0190036005c87285a911d54aee95d81610bce17b426492bd144a154490bd19b242d4af62f787e707220f3c7cb52bb8172006400d801721ca23ac2a88bd50c563e9a95cc34712794ade7228d44a56b1c04959d07b255e029c0b085ed03ce163c958c597021a173a957ce45246d490e0f38596a46f1de42d540a78036310c0535141879645028f6c39d0fcd47ae42a888d05c9078e17f821703c54636265801a98ff01f463f4db78b6248da54dc34b14ef0bec6274969927a239c48a88d90cab0d448be445385560e2a228d187149510a6227842908a213d49214429889e19544b48d23085110ae00d81610bd910a62278451256213d434a84550dfa4acc6db84290c2a195421585ed18ba007c0b28b1723d9113e32a89692562113c54d92b1089e195422884f50d2a114c8c6887b0bda185400f92b3255d113e2288655256225a453b869510f6114427a84530caa4ac42f68615003e4acc0b280a325121a5422884f50caa4acc22784550956163c53085ef08621c348f552b38d2a21ec22892b124122a9a958c6950caa2f6a957c16501464a222cac04700861652956d03504fa344410692ab85ea40d415852438dda1be422a518d8dfe490a32ad18d08a2177495586550c8a190c95686f925114ab632a86430c8a463495584510bba13d422a86ed251147ee81a838a9b5b27cc61e89fc8cab1954325864908a2177427a91fb1b5a114a8fdc7c723191956955918d08a213d4956865508aa1be48fd52ada556463422885dd0dda36be6d78720a55711448c686ff09ea490e3848454a4030b4c921518da402008422885dd09ea25a42188a6f152241a4922875f2552006c32581b1231a3a4c151829f25564a2434a84550dfa47b62f7843123d94aae6d58410a31b2984325861f04fa2a9c400918ca40348042285193a342464a954c6430c8e006a952c9d91492186c4e052a38c0a279294ec387058e103294bc35f24ae)) (q (ReplayFast.packedGroup 6 0x20141d98b0b1f2e430a746c0171dfd14f63a184290d8614f2711c76b0a021aaa692c5ef154e15b4334866505123a8a29ec8c3091624a433888010eda467429e48c38e8613242a3861309f514f640283b316a219c43a187951a4a16c429e85ef105644a229ec6690cca41dc42a88c30a7a110426f86889a4b2c2c7cb8b939d3227e247fcf971af245e22d4c0c502361c5424587950b52246c4c9895b149228dc8c285b119e601d43f3880116a2199414e876d09be3af22d4c0c502361c5424587950d8616a447f893f12ee27644e785b119e63ffc03a900d16a21ce475e45a9818a24a433880c502361c5436188010ebe1dac3b68afd233a201474685a91a4a20141d9848b0d862e4c51286430c8e2e6c8d490351a8916a606288010ebe16a4692c07b22e516a6361811b0e2a122c062867115fa4674400876d0ed6201474683b30f2a2e4c51f85b123524a4c6308f030e56138c21d92ad0b5242cc0cd8d24972719c48ce8b929253494c484c5b1131d031608d87150c3e43ec48480c516f209d63a18f6f04fa0ea483d92b7228a0e32062c61f018a09d4468ce99138d09d63a18f6f04fa0ea4865907b256e0e340b08efe818b0d5c36191930d864874338919d15fa187c245827500ca01a414488d103f60a5c78182530876388c31786310b6224a442a85571086013c06c856d0cbe1f0c062812a9c473a647b789f884eb1b0c338919d15fa187c3a1848b1dce3a644fc82751ede1d7c7114bd79af22a9a484d0fb0c3e046c38a848b0f2a1b0c484899712be247c4e98a511472491c8cc80750c5e18c42d887e70e6e1ce45eb81f31d5a0d441ad89e91dde26ea756cead10060adc15f824a83e707cc34385730ad605e45fb4bd792be265c42a8bd71215242687d811b0e2a122c3ca86c3121223fc49f897713b2273c31786310b6218147ff8075201a1ce453888552226212c4618ff8921343ec08d89090e29444e31786310b62181442a8ef30fce2f5e46181750a7a19ba484c6c3243a19c48ce8afd09161e5448489a3147e18bc3188ee700d223440fd868d087616a2484c90910ae3ffc361921d0ce2467457e848b0ba23b9c8898b4517ad3b9e90e8671233a2bf4315862f0c62314c7738858921302c4056898f0b62242290ec21b0eda44728e9c27d00fd3ffe39b8fff1f1d467601f803d0d5d2f5e5eb8b938ce22bdc42b8afd03fa3c7c346884b1092213421d88b3172639048308838a22719c457b900d15fa1ffc0d4911d0d5600f42869112a3270d5c7a8511397ae217a87dc61f02361f2c83490c39d3227ea834c7431ede09f41d48a9121962384688907b255e0e340da80189edf2a9c8594f67899213ea78fc39f21f53b9e5718b929d7b01ac42588c914e214f483b866c98af1b0c2188c57089d3a36612859f200e15440d280c50afa0cb40498949114a0c241e14bd78c7a167c538884b0c1e2f5a629c6311d792f5e81487e69727003410b84690d5d2bde22087370d1125762868577084211a246dc3a70ff520c61ab873d11b6237442880e516722f5c19045a986ae215446d873d00ca3e54180892884eb07f41ab868d08762fb477286ab0d5a2004401850d03520ff44998e5120c1078e2d886051ade3a5c428884d111620e413a81e28a7f0f2c1c3445393a22b144f3411b8f92046c4ae87071062297c2298a050a7e2964529896f125e269c36182fd15ee3ca480b8c830e561ccc1af85a90ebe1d943b1872304de48746d881a102e22a5a2d4ca1714a6289c52e85a924b22e4c6ba4af788a614fc08d895d1062297c5028693202e320c39585ef24f641bc63a84c924ca1a5c78f911f1c8a433a4aec11b08a614fc52989db14be281452c8a5d12de24bc4d382fd06ae0e5c18f80e501ba1f9464187330aca3d9c77648318a7e046c52c8a5f08a62814529895d048a27c41818a5d12de473c1cb831f18ce3ca464180dd0aca20c43e1495d88a6046c29f8a5d0ba2257256dc60f0c1a21224aeca59140a297c4f889db06a23ca45298303155e0ed449789a719060e5c80b8adb01121ccc0f88af71dcd046e08d8c53149e14fc52a87611d1a0d7c4ae926b100125767468c53064e046c527853f14aa1d84349880310020ecc30f8da31ede257494d92689edf134493d90df1da717b40c28fb89d1b046c527853f14aa1d842298a0118e329fc4f64c538236114c0308a00917f041c02144958cee1aaa08dc4530a7e046c38391a900c21b0c2458707092a49c434989fd0ec2200430f86910d2e31c445f91d3181227e245fcf1f094b165c2528590892b49c466c8ddd00c2251c4bf89fd138e27743b08975043a43bc81b88010cee0cdc358857b0a1a314a08dc53f08a61a4c38b84951da61a4434b927b064e1c5c12286c3117e0ecc86780ed1e3e3a3408d87ff23261d848ce411b848a0c9c74688bf0766200430f8c830bde179483785e7099248bc08d4f1f822a045c02191e9099e41a46404e8d92d6268c5288a1514ae28943b08ecf1d1922fe17e88be9da71a4c36189f313fa27fc3b086910d2e49ec2da880310020ecc30f90cf01da35d44fa8115022e235c64084cf23d131c686f927b0bde31c224ac53f0e2e091422986c3092a336445f920d07720eec4a1890312f627ac4f489df1e521d841cb9017190616d4816860f100213946f9884d1f3e14144238f1e917f) (ReplayFast.packedGroup 6 0x45ac41886430c8e447c4988a051482285c4b7892f134e2f64395827509aa15243bc91be84eb2b540ff827492630e9c1e6924f071120c650b8a53187a289a0f9c1e30fbe046c0628a4b14a619c452e896f125e269c3ca86c313b620ac41841e3823603145258a530ce2297452f81e30e1a285c52085bb0c0a10fc5e687e7063615ca0f1c0c514be046c0f18a41140a18140f987e683c703144ed8a5f14820dd408d80c514a62974302835703c51fe608d80c514962974498882b17f21c3450b843f0ff20ea25fec82b0ff610540e8875a8ff30bdc52085b1105617bc55387f90fee332c8b189c323be0dac5d284150596073c3bb911e97f3031452e893110561f7c08d8a4b14a619c44b7892f134e1e5436189db106307f41ab8c610d1a1cac220843b17f22ff45028e1510612ff61d383cb0ff60e1c553829f22c12fe652589db03fa294c33889f105f60af2498c0c517f228147718a5e86132ff4424421792622a4a0f9ca410d8629747958a4b14a619c457b892f134e0e6442488b10fc616c44b7871513b6122c0f9920708762ff410b83091dca2d8c802850f0aa211a25fece4117fa2a4a5fcc0c518be2ad45fc90df206a23bc3a2914498bf17bc0628a5f186e17bc062837514be046c5258a530ce229743618a4118ae078c8e783cb225a34440c2816318ca24020f1ca4b0d8629743388af70b6225bc49789a71f462a3c50b870d13b6317c0fe843b17da078a5fccab521be23bc1428d11071a06d40ad8d7b24b12ea60de8e7a87531d0c83d83a90ff617ac5869287248a0ebc8d747a980363e9a15ece550f8509d617e81f7151e2fe43e141a3908a45e2062c1a31dce031413a82bd0e861ea215ecaa70bba20043af895084eb068c7738743018a1c34400875f10560bdc13a87fb237e0af42f247a990021d7c41582f70ff646fc39082bd89ce2c2a0d1c1a32316046c0d18a47149e3b9c30f8743018a1c3415e90df0bce179426481e717521ea48d29259122a03442cb4ba98bca0ea6264874322510af630f8613154e0af450083a910060ecc1dc92c113d90ea630f8aa7147a18c43178671133e259c3b68a71057a28043868a13087e259c49386c305fa0ea213acaa70c261d0c13a43a98f86408434642bd85e61d0c87d83a92555068e08d8ee70e8610a4062870d0d86068c8c38a0d0b6a290c4ad89931236187c83489fb146e18bc6e485ef154e2ea414487bd0cee19e42b6856b087a0af44018f171d6a37ca6e4c61f20d227ec3a190df1b920ecc3ff88c3247d372617e882b1d292ea630f90690c2a319415e8803247e0ecc461c35f0e7b2fa46d19268857b2a9c30987430ebe09d68ef907b0a91068e38686c304ea468c361870d04ea4664361870d03460af2297c2fd13e913fe17e89f887fb281c3158a0a857b2bf4338852f09fe200c355911d2576473415f8a1b179a0ff40ff88c283471c3436185ef034613fc21f91e684eb36dc2ba8ba912be247c507843f147218bc13a87bd0ce615bc2b5865d191211b47ae88b284eb18c4317843f0c3e09d44fe891f12be265c3a18795179a2f6414d82bd10063c5c72d873c857b257c4cb861f0ebe1ffc5e482b3057a372486f85e70bca132426791a5017137262f7856b0ae61f0418d837a975319c46db919d15fa15d42e884ff034614bc40186ab223a06a415f850d258610fc5e68bd91f0a075c14d8a711ca22ea2297c61f0bca132426785490e86179c86f84ff0ce2467457e875f0a221db48d2852f0c6210fc5e68bd91f0a0a6c53888c39cb63722297cfa705da46fa0d1c4ff0c3e19c4461919d15fa17bc0d188030d5644740d482bf0a1a10fc5e68f850ad6075c29752c3931e217a0d1caa705e617bc338919d0e8617443ff85110eda068c3188f230bde19c48ce8a711b9319c48ce8afd087e2f3439ed0210ad5068e4fc898f10be10fc5e681a30ad607b43e0837d07020e446e444ff8c3e19c4461919d0e861e544c18a0b13e618bc318873d05fa1f0c27f87ff07761aac42088b712b913fe17e84ff1d291cf64f98613154e1cf44018a7f0766277c960cb0b06be2e9239ec2890c6218bc4c18671233a2bf43ef87950eda210453888b711be0bf43e1895d1ca22d8c0eb88e50d1a138c39e48c38e8643ec7b783a905e609f446152bb816202ac4c3846109314ad616f91caa55b182439b87e2951f10fc5474bf78ae615ac0728bf6a55709f4865827b12294a6e3f1901724d9496683d92590031441e0109106a4b31de490c522f949246146414c6589a210bc6328dbea363320c4fc427b840609ec1585179809a126a8b9cc8311ad451626490b4a227181449b4da9a23236a400b50fb89a241ec957842a9ff3056c2f64f038ebe2fea77fd2af0031230e15890cb03da080c5e688ea818b031408d88c30e56291c4eb8c61149d388e55382f522c1230e08d87151dce10a446180c510562c2c3fd907b154e01847118a009ddf058c88c8b31071e191c14180169dcf046c3e54ea3a16a344426490349c474ab439cc3cd079e4afa2d4c4d1236114f681a8f96818b046c38a80c50a7a290c2d487430852230c40283b31d3223fc4fe45a994a2247c4af899709161e5451c92470b6233cc03a8801100a3a2c39b873905863af229ec0c502361c542d487430852230c29e8ea29a4b16c42f7856b0cca136c7118d249d47)))) (q (q (ReplayFast.packedGroup 6 0x15ca254cb0b0ff63e5c95b83f3012e47fc00c8efd00823d7207cc67100e63b9c08d80c50e261b0c2f78613154e0a2407c8d9d15fa467458582f109521d8465c8f5510ea20046ce850d11ce286c4d989f50c62038c1ac8f531cfa3a82473cc310c5626da43ac27d152221d2257cc0b0a96146439040f99dce2a9c14486130bde19c421480730236031438887130d8615d42d48b0b05e203e42cc84af09521d8443a88e71001307e71b89ae91cf2d8410987611eaa32e4338919d15fa143447381ed03ee098c1af8761183e3d4c53f8c5313c9307e4fc89dd0446314a473ccb90a1a1d847aa8b610ce2467457e848b0d1a106423488b3116e3a5c41a821f100606a4420487585e209ec13e8937056223a40f6835910ea3102254ce9711cd03e606284a91dce184c585811b018a1c4c55382f104f61c4421485a90bde19c403986c30b2a02ec47380f91a392ef62678c4295cb0d644d7493784fa432a473c99b12c626f451d83590b7e038c62087c1057a15cc0f6897905622f9c13e89fe8953190c2ee928881f312a42c740cf859e07a4121407380e6293c338899f12ce3b9c51e86c3019e288c07c872b0e9e2a140b485511bf628040ad928b13da1a24569897901f63aa207cca230236031438987111dce014c21480f9095a15446fd8a01074e113c7b3825f1f2e133c39c444f874e2a9c178927b255503e6511918b01f229842a8857d08ae12cc605825f1bf6280212fcc6d216a49ec48a40f99446462c51e85ef14c215442be8457096614a468c40cf8236031438987111dce0dac02985c504be031408d87130e223b9c0398a4f0852033c2e28ebd14a9033e2d485c514aa1d841b580530c262a9c58582f104f64aac48a8a01021205040a18bc7039e2cc400b82df18e101ce08d80c50e261c4477380f9147229344af899706d6048424580730b3212b425585c52332287c2a8858111ce03b40678a8503a234d406a856f0876408c8da88012162069457240cf86d63d9c585906f019e48e41a18d39012e433a067cf97256e0f3c05c407394720dac02980cf2332287c72a8073089e315c54287bd03a2307a039cc230aa203b42be814308ae070403948e7923e17bc55382891d29033e1b58053019e097e3a78a850c2a07440a2814303023b8a067ca3906d6014c36184290b52033c12f8345874e2c2c1d784c90bd63b6c62e814084bf15d448f895f132e048463a906f0992499405c8e45256e385c4fe89e92472359c1a78a7f077218bc5de40cf86d617bc3098aa716160bc42d8827b11ce04240a0814301aa033c0e7856d16621ef43e080b905d20b7c0f689e9069e0af207cc0f90236031438987111dce0dac02986c31cf6166425684ab0b8a2d8410983450e56097c58586131ecd097e3b086c316c2084c57e8671126e097a1a2c7611a0e2b4a12fcf6724f641bc3fd86c316c2084c65c8671233a1d847aa8afd06d609144a0834500fe05a40e88f5d04be23cc1408263032a055416e85e70f4a1e7c30f85310e62201c15f8cac84bf07ac391825f0f260b642054f5d841e098c17583f70f2623fc7f443458ec20dac090828905e209ec13188f30e460d143c984671d2a18ac75482b31cb649dc4034941943646d42a883b31bf623fc4fc493786d604842f78aa705121d44178827b04c623cc54883451d2a24da1a2c941219627d453f91b513c20ecc08383449d2b18ac754902b0cd205cc4cc4937926e286c86585511bf627e273dc0f902360314389871100a639ec3958e949dc72cc42a585eb0bce21ec8234e7b9cf603e408d80c50e261c4475ec053085231d46058e4b09653a0e622810f07f2433a73dc0f90236031438987111dce0dac0298613154e1d441788b611cf6084c605854b04c6146447987249a4b38a40e792b49a3b32e473d84571a3a152a07cc11b018a1c4c3888ee701f22c2c0368613099210a4543c4fb1067150494440f981f220cc2e29195100120ce07c8a3b0ce20dac02986c310661d3c54281d1028a050c0c080ed18ae1aac7548457144212cc598854a906719c43618429150e31d46058832950f19c43098aa705e24474355821308ae098c25988f31816152c28c872481f328ec4b18923133619c424586c30ebe1dac3b68a870b3212b425585c5232a28848d08d251bd23aa46fd89ff1d061cac542868b1f1e05a40ff8979109603e45384e839ece49ec391906f11e63e5c95b92b3079e4712543c76d0ed61d7c51d89631246266c338836b00a6122c3618a871d061cac542816903a2051406a85b10d1607fc7508f8f0c62110475e4e838d8610a493d8c750e4641bc60584c911e612cc22b90c50d5e4994109828104c6008c1758016950f258c4cd848b0bde2a9c3a88e830b6210a454380ed1d5228842d4810900452a1e0a0814301aa07042b986690cde11043188a869d6b1f042b64e3185060e3215ac6710ec21a2c0158f8f1eaa1e7c3ce8b6105260ad426d88369b07056c6c18e309d2b1d84361879d0a5239ee36186710ec2315c4194ae58ed22b926a0c3b31a8132b60498dcf112232b272aca390b4a287a6e4ca3f0b7e2702632ca390b7e26ea62fc48d14752fe62c7847106be20c66d18be925091fe626a8f9684eb23cc13141f38c121f8a0f1ca21091a2892062c11b0d8603145298a5d149619c43fc861f03c607cc38682f71056) (q (ReplayFast.packedGroup 6 0x2044324908b11de2e6a4b4c36b082523be80b8e7891cf0f8c6e9809c90eb49540b2434580e61dd41a2870d104e0bdc3db881710672c543248548902f01ec03e928c8e2b30f452844a989a245ea1a2c0730e2a12a43ba882704c2496440b910720ba1ebc40983b307b20d1240bc775104e098492c8f810a8a417440983b307b2006c1a244a9916a01ca1a2c01712d10c26322881084c30f6c325881682130424021425d901a3f742f6411b87220e9c8d640c585fa2812039c0730236292c529896f134e3b9c36180c50e562a140b480f98ce203e210bc05306d617140c340c5885201cc52080c514b2046c5258a5d14a625bc49789a71dce1c442458713048a1b0c2d882171386038c1ac88fd04ba098450291ad05fa2f9c1c98c4f1d3a07b4422927b20de31d402884c9025a0ba415a80bb01e223bc513926523d10ba639784a9109109764e1835901c623f44b7892f134e17bc3098aa7188215cc585828910ea39042208a0517ce212210bc429023601cc52e8ee7018a1c44389825d04c2085c17487fa842f097410b91cf20de34e488f8e4519b9085e50282fd0d86292c529867112de24bc4d38e7d1f2a085c3458f8f03ee110421d8308842f29043618a0505fa294c5258f951cfa09742d8842914b225bc49789a70e5e212425480d5068a085a3a8c4ad0289085e6fe8a2714b2294c06e8a4105fa292c7ca89a7125e39f442488b90b6219c44b785d110661d442b481f7042d0d161b580530b5217141a2814502820744204810918ba23bc2f5827b214112a647e83211c821a1c2b7425d86d61b0c2148a591496294c3098aa716160a24178827b0952281412e8415081a073c722927b223e0fac47784cf020e2544781834284bb290436185b10bde3a5c0908429149619c44b7892f134e20cc8e788e70ad615b421d80d501ca09745138aeb128237a415a884b109218b448f8a9314e2087c88e49419332308a48fc7650f2e3b14538425d8b52097447748e780a637f42e28e82906729042d88e97149625bc49789a71cfa0ad4397875103ee1a1c5fb475185fa292c39cc671057912a613e8937152223ba227c0dd12f1097e3978bf681f30ad4180905480e701cc08d80c50e263b9c5238a37148629143b0895b1326246c12286c301f236944dc835904be113c395874f150a1d443cf8d3f02d212a44fd8f531ace32b41c9829319a912a60b4872b0f3e0d644ad89931236056c859928b0c3e279c17d8f7f21a232b414a829318cd113e361811b018a1c4c7738073148a291c5218761146e03e46d2825f13720d644ad899312360914214826113f60bf47a98d6717ce408c65683932059098693d894084bf26e41ac895b1326246c2f78613154e2c2c144875101c621d42b989fb1d66408c4018e7d1be503e6039811b018a1c4c3888ee7148629143b0805301f22a140e887511002187c8c385c5188a3dbc91f40f98236031438987111dce01cc5228a4714861d8451b80f9148629143b08801148629143b0861f230e437c2e28e290bca12a491f40f986d6014c090891b0bde184c5538b0b05121d44178827b0b6210a474a8a1d0b8a16a44708109126e050c692923e80e703e45278073137e3b9c3618a3d04be2a143a8861500da05a43958671133e259c1308a011bf6155c15ac671089d09862d9815b216644b430f89ed04c23f0c5114261966217ac39c901284bf10a407c8a4f018a19c4773811b0e260ad412f8a0104c2177a227cad312f21a2212fc25f09a2113a130c0c501f2295415a8429149e1d840398ee702361c4438985a904c201ec1d79265164e314a130cee7018a0984174cc711615098608d80c50e2210a42d4871318ea41bc264926500fe074c62992bf05e24a7c17482610815113e254825e856b01cc07c8429149e031452a87610ce23b9c08d87110e26184c553861501d62c2c178844f04f6280453f89ed056a177e51185778aa237ea15ac5a9122a097608a84a50bbe034a07cc2b500e626ec0628ee701f2097451c8a8506b2293448f895f132e038c47e8577106627f215ac6c3023603143898ee701f21cac1228a8502d20ad40628ee700e603e433886c304ba2a1447388339546360a12ec751154d03e621480731dce046c062871109161c4c12280f91376097456b8a1f106628e4526891f12be265c57e89fd05fa401c33a857695fb40447cb8e451c0641bc05c4ad78236031438982450e22122c773807301f226ec1ac825d149a247c4af8997085216a407188fd147215dc4fe8941a0de4a24254c4c9095115de1ac82fd1ace3d4c5f39023205a313c14c8e9a84bb26ec1ac891f12be265c2f78aa7051228e463280e3188223f42b98e511c821104422884900a2071c09840f98852046c062871101f220cc361811b018a1c443898ee700e610a407c8c570ce249ec837896d0a9612242e684b304ba2bf425488e70ec232e45b08f5512822b5c6fd909b0aee200256bc9af13ea467c57280e30c563aa456b88fd100e03c415f8948895341bc5858f97079e12a2419c4c910663d9a62bc0f900e63b9c08d80c50e221c4c62b8c71899231d262bc4290b5219c43619265161641bc25488e7217e314e83785e7094a34240948c431c8a4a5a473c99b1246258c4de8a3b13fe0d642dc80e305fa1f0c15e831f0aaa155c0fb81ff072a20e44bc884d0c06) (ReplayFast.packedGroup 6 0x296c51e87138c0a47da0afc71701f201cc3c5878d257e0f6c0af8697904220520afc07301f21c5c3c5878d257e291c0a4871314aa296c396869721be179c2f2815f02aa132438d891500fe0bc4682827a8d2f03e452381490d2d113e072844e8e2f01cc24480f9029201cc40d87171506179c0da83d9257d1c5e523869794aa296c39686938bde1f8a243c3d907b64afa1cdc3e710350596051801f099605942f640f981f21f240a4871101f201cc36184870ebe1e2c3c68821192a2a8c1cd8cd9102a0ecc1ed8a8b002e006400d8c4301723e9c73c90e521123e7446588e1006e229c8b685511a36088c60386711f2a39f407e8aeb1d3519564f28e37135912264108810890f03e4039881110361fbc3f68e750bce437c5418e030e461324914921910e90d163388576851b148c28f842f013d044e2918ef081f319543af80f90d26052403986c30f161e341a287070d2e30640898a610e2e122458a8487144a24ac4b589a314a2280c51f8b9b13b2065469c855106ae33644f7828d043a25d41da833701f63002243ca610f1a1e2c3af925b0d2234e412084870bde17942f3871f02be2c02243cddd19b248ac8d887e70fc63d54662829d0e66320c5cc8947138e277477290072052121a58ac5cd20d9044e2d484a5188606cc0898117008617b4120871f03d51c5e86f871598fe2c52348c01b1d05121e7db884c868b1954039878d0f161d7c07c81490d861c5c1228db7068a121c512871514a22e6c50a89ef1aea0fa46c4448781f21a4c32a80730f161e340a48717068a121c4aa86910d8615343af8e8324b630f42f791db248e17942f38f6708c21c7c0aa815f0d6201fc04d8213246130f63618db724b631943f3922b23620e4433d8c3d198a497c6418ca6998b3b0c4fe4ca7805a33646db89f31b5a27742198629069e32a46534c3d87b6221412c8c3c868b33140538c7f0bca179c0d983449b1303b48674cc580e6029c3d68b15090a4ac493c4b1589a2437c76991068cab19540398149198a27bc58a89d906a2294410e871714060c0c51f89a312d624ac6c48aaf14c628941db83b50aa20cdc07d87c3180319dc33c883512923c142be4b158caa01cc0a48cc513de03e436182450e0e39b458a8715942a2944512846114ae28fc29c85bb134625ac495841701fa03dc07d8caf09321c54219804d0c5229d442186af0cf22a4a32ac0f91d2a1c1c0398cc51802206c1ed86549803133c394872104de1cac60087e30bde49b495185e90606051c1c04d89962a11d460c8d889d2b03e434980731cda2c5424389550d22206c72283db1d07006400b911322e52c5658a80729cdb133c3488720962b342c58a87ad07b212940534da5899e2542662c3d710352f5616c88ef87b620ce73c80b90036006487280172112238418188178aa22da207cc0f902921c4403986c3102e295c495896b134629445248a03147e19c4408875f1cda4474355878b11de27bc1818d1b04460e6c512855108ce119455e8c250c5a20cc538439b87362052477c81505b223ba580c1eb0135205e07c814900e6205440882d90f160f6c00d8b0087370b643d684a515963bc462141af835e06e40a140f98292205c388871300e61b0c5ea875f0f1a202c1cd8a57125625ac4d18a511492280c51f8b9b0ce2447473681950d56084c5df89ef01f20c0c68d8223198a28942a8846708ca29c455e883381961cc4345829385261e7a07cc21308ae2efc33888330bde28fc2d88a03134625ac7708597177e132408689ef0c3a2704181816906a603e40718ffa87370524388881700e62f543c6880b0ebe1c4c6ce8da521be2c046928cc5073649f473dd22323090e6e24586c307361f9a662c5e703661292580c017003239e472a91130fd10e6e1cd83990fc62c046628993148a4a3c399884d115a110c20f84190d553316338872d223a331469f4e55802e00647e488e09b4b17bc6418d2593f627fc46289f897ab205c0398d250292205c5ea4d9d949a290c4fe92471b071cb43f44d3fa34235444f54aad89922ab25eac71300e61b0c5ea881a9a4b206c5f9c3d917e532b6178840a987b0d7c2058bdf835a0d025eac3d907b60fdc1f9801b002e02e404a801911c201040118671237a459a58ac3d90f5a310a419ca03144a27bc2a88d50902f0524039878b099e205c4b084f90bc9205e26780730f161c82130cc31144905261308149149e01cc58a87010c8a468c511861f187a284a0a4c26100e6205c3e481490c3e192432586450e021d046568eff003643947d3801701722f7c475414984c2205c0398ee90e021c0c36187750e8242bc87d872320f60a144198d07257a439400b80b92112232c01b88eb11b2229c230821d06a2154420b8bd5034e052435887bf0cf23edc6b5851110b1341e1f29119013520ce55b80a6902f01cc58a82610e02192c3248d070eea1d0440b88330e4648647c091e5050d19561d983d707b2195258ac0731a0e2c5268ec3971cf1341e4138072995b4abc6bd815b154931d63c1881298e335ec83d4c65932e4aec4c14c578032006c4704655802e1952629cc5314190cbe357832f0f85314e5218afd987a287256bc3e710252a8e2cc8a612406191462d859091df0fa45cd47ad8c8a06e40da85ed068b1294921426180e61dd41a287ad0e8622d403982610e56))) (q (q (ReplayFast.packedGroup 6 0x281471b89af21622a8a85cc6490c9631d473c50af8f8a42ba858c36f0b9238d2857c5772157496c5124c7587b2208c63a50a58b92014c3878dd50cb206ec0d88d26a143159418f48eb802e006c00c88eaa1373a5c15a44f389e6152a847c7c713f53b8e178820915dd334e225807e91530d145008a4f19a6423a438ca9310e222a477184db0a72110a669c671148e1f24669508f868a177e2ef8a0096d7151c5b5506d81ca181c2b650699bd2411c4258e5b20ab03942b650478e6207fc56950219e5242aa654c6d31951404e3fe91b4a01b16d46654ff38c8e472a7d3c3e71f4d32c63748cb09fd3154c85c43098f0a0c246148b571022193c04b86c101520b443948e4509da036a7efc33501fa03ec8bb42e98e620ba2492cb37124909c628882709283166c4a040cb9ca2032a742cf551d093f762d290b09b53058c6d449a1807e2682498c2eb12612cce8c08b329f9302bc8f54fc3879a4a727dbc1b323750c3e00d830e9f4f1e4489c4a9f8e3a2a7a4d4c64d13513e76363900c9ebb166c7f9421f8cf2087a72ac01b1ca92efe1ea8bbe9e0b1b2c90e4f038db2459a770c6451dc13ac611d8eb0875320ac1d448e78f1a239a77fc15b24a93bf617e921a8d67477486f45a38b461aca59cc35716713bc60d590a49c670abc7194ee990962124538821f15252bbe1b58aee9dc7154471b86650cde18b40e44e0b90923a6c549862d24253676759844288c71b347ca82b503ee1cbc74d88490ec6118c5494d5781ca181c815421f8eca087c35644c18ec629c2213c4270afa18a42604cd398f228f2653c74120f5322e3638de91f2a38bc15a4c799d86296a1a2c7c5068931962c88cd30b2d317e22b908e983346048d08a21137a46547054be194b2292c5138a5314822f8450b4c018f76363c2a443458f8e0d125ffca8b04d52fe62ae8bfe81b303645494bd58b92355a5e7c3710fb92b263b28920902f4914774402586aa00921a2c345179e205c564836d17aa49f492391850c0a1cb463089ce97ab320c6454ac9868a31941a2882501f21f7440a83d90766204461e8b85028e17b428f8bd50b86029c0da81b9248617b240bcac9068b0d1454d8345102e2ef651f8a371472317c5204a9b86da46aa40bc817068a2a3e6ce8a50902f0d148d58a9b1406292452f8a571d2a19c43628817106329fc4f74817868a280c6008bbd138216cc52b8a49134625ac4958817142a26145ed8c190e561cc43978a8f21be17947b38831099e49941e98b9a951f17bc5474bbd81f2171c30d887495370d1430289599906331240bc5c30b22163c5fc811708ea11c41e9830e8c3717240298bdb183212ea1a2ca9b068a0d241b6836306de2de430d8a3f146e27e44ac89ce8c37336440b861b0b2204a42f3461b8b32170c95286050c35205e63c8605194d0d1654d8bbd102e28dc4fc8a39068a286a40bca9b177a03e441687dd0b32205c4fe8a511486491c50f82fd0aa24012769c75f18112ef607c882d0fba170c2f385e51992079c2cb811718ba36041e98bbc902f03e454d87cd0bce3b4c93682fd24fe181440b8fb49da720b43ee8ed304c234246d6882d190627d4315880510020ecc3af84131b020bd48ba4ed38b3217247718ed319062a8a54dc82d15353ba609e87269dcf46c451f4ee3944a466c4a28a14953703e4771836d06c60dbc74c8c85138e26bc54d89dc9dc71f7476282f716f216642f78ee30b86171c30d4ee38bde3a644fa8a051546172476dcc31135d3b4e5e58a4a922b27c44ef891513c13b16762819103161052762cd7b0c3a13c43dd461b9d32186c4fd4e6d943630c44db4ca79d32307e8cf8c1e98f3289466c881714910b665e3813a81f303e43e282d88c373a644e389f3135e10fc30d87c10ad52f2e50b8dfd182d2bf606e8fde85b30b6437fc9fd14a2491c64144a59886005c0c342d981f21f1c07c8afd0dfe0b6425285c318f2163a16cc2d901f11bfe7628afd0dfe03e45e58bcf01f2329c07c8cd91cda1cb4338870f200e31844e54e6d8ce234fc4ff4bcb8dfe1b0c7368afd01f2329c37f8afd179603e2762cafd187a03e275fc01711c12bf607c8ebf0e1e1bfc3618afd0faa21d275fc6ff1d7d33262f385e503ce476257ecafd1cda476c93e8cc923093afe75e91a9198a01848e18a4a9d7b49c452c4e9d85aa090a74aca570ec2297a130c26113813a0e27c875c95fb2bf4736ccaf14912bf657e8a5918de292a701c9d5148a27ac44d89bc9b5b289c6c4cc31138535d617c84128fb748fc52547ad8032471216cc8750fb6205440887ad166a0b640534d05887e285a662cb15140932be51f8a250b36285421f8cae979f20945e74ca7904a205440883d907b61e2c62bc01718ad2f2e412881510220f641ed878b002e006400d8e55179623aa632c825102a20441ec83db0f1639e261ec82517592c5694189fe95fb383c58a8a0d230e2bf258ac7fd03c61234508919512891bfe37f80f9159227f458a80f8980315dc51246ff8dfe03e45018ac9162b1c2c74c4b018ce237ea4bac1e500891bfe4ba86fe954727d44f9891513f121d643a859092eb03e4564870b0e121b0c74c890712fe271c4a389f924da27cc42bc8570ce22bdc2d78a8e8dff03e437f8ac90e16430a48ac62b128921d62c781e702bf179475f85ec81f3057c3e480f90e2f) (ReplayFast.packedGroup 6 0x61c05383450c8e190c15284a116f23a642c58bb513f5162e5bc91a91d322e4c483894712fe49b44f989c710ae27ea250c82d06da004c17b870b0b8e2a8c02b8bfe854b1f1c3e28187014e0d14323864315360c3c15283d31b460cfc90a82cf05ae433a201c1fd05790a965de922d0c0a2564547427f81c60c8a120c91b12b6264c54b40cd808e010c2cb40a78f8a162c0c380a70b8609fc85880cd0c86191c81e82410c3636e2066c59117a62f2c09480cd1d3e00741e7811884ff061c05385c30f8a100c15286430c8e09043e3830f079a0a0c2d5853d151601f426482110e4e09fc27b85a909410a962e1858f0b2211d423880cd050a45c43e3830f079a2e8c2d582a504223712066c595019a3bbc1e68da8814f1f14201858b030e1f1c54f80a70c86191c81e824103d6186e00c83cd246d07ae25085c703d5090632386431dde0f3400b41eb91b2238449e889b11d1029e0c38cc918fe029c30d8021050a3fe4108848503d6476412080111c61186e0c3861b09921d1463690fb008d2a7e3e287c7030e3a8c3e28a9e8c37061c6328cc88807061c30d86470c861f1c3e2836d0b163b142e1870f1a2a38d45de830f079a0bac14185ab070e14f41c78a8b0722100c2648bc704ca2f5494481ed0e5608648b14ec5830e186c32386430f8e1f141b68ea300260bdc385903d0b8e015c135826d012e3bbc4ba4ea38c8e190c5de830f228a0f342d590cb254d186e75187c7030e1f141b6858b0b861c3c5e98e350b22186c0948e9f079e0f341874ea3830e1f141b6858b19923b1454fc7c7030e42cc54f8285216a3a8c39184cf079a1e4a8b1c9ef05f627bc4e0915f869a313a8a2cbbd061e0f341418eef250a1344548872921971cac3af90caa253294492387e2a19701d45248a57130a2852762c82d05ee1c2c76250b3830e2f6c2c58cc9218a49ec94280a79dde058c1e783cd1662029a632c61d02b617b463284d10085162e1e5818706c62d7c08b833f0b16190c93a8a8b0b55162e1e5858b06c60cfc29e807d099242cc27c90b5201d162e0c3836316be045c1e58da3067e162c5548be9012a49a4265847b0bda17940ad87c50c3a13d44aa4915821e0da448a42ed85da08bc1354915922a385a81ec4d125521de481e50a5822e310a636d1d90bd9162e1b38aa918da0d9c554858a9fe715542b98d8980d631d64578442962716bc2d989b0896f12e425b84ef0a95162e32186470b1602545894c6d8c86191c00c8ff295530f745544bcb8b1e164421681290bd92e8e95992b70556084254fd0c50bce17940b084cf153e029a5c3c2af158d29ce0878ba28feb1fd480884c918d9245604b834283c7010c0228342830f1f342bb818703c60f443e2917a8f5f104c206818903a5078e0c381e3143e1f1c50e86710f9a15dc6c489e105f644a44e581fd0d960d2c15e41e3830e1f1c50e8a27143e1f140f14187830e20b43ca87cd0aee24541e88c750f5e20548b180b90c3e33443d489451f8a23ac8588a72922b061c3e387c51b122f2c2a88915168728dc7fa89e4922b15443e68577030e1f1c3e28d891796166c852860521962d0c302859b105a18ac48a870918121d7c6b982f522ea01ec1d28b871f2d44a63e2882d05ee1c2c1b68ce31d8a3fe485985e700fa01e43a383a302c24abc3dd8415012a152454681d2979728e45218a51248e27a42a8859b23752d0e5e58e372162270a48acb431229432e2cd89e7149618ac7e289b92162314a852c59b0aa2466c5f090b1242d36263e6857707960d8c19f83410a7a01ec03e8745228a45d4807915f0e16338c6464be193de3f544e041878f8e1f342bb87c517c220941e888152196239c8b191790c3e44a400d87a91886334400b89451f8a0104475901906de17240c34be18f8a1f1c3e68577177a166c8d78605236a2f848cb90a51b1146d63e28bbd236a470e1b18b5f237b03b475451b58c0a15442cd91b5148627a48ddc2fb200946d690f9233168629128d7ca5114be466c8d6ce951001429638790a50c35468e1d28fb89a0f44a468390e4a253239c00c91b72251462e556807e958f1d747418ac6a2f7239c7f7912921c9412e367904aa2f3239c7f791290171334604a8c4319a2422212ec25d0e51459e6188fb101e2459a24ac465092945de4218849009e07e41294a73937a29cc41187af22c640628b3c6031bd9458e32583e5102939ae3998e6aa2c3181c0e38668a2730f948944aa59d7e44a462b88e791ce058c552512982c2323c6834ebf87c646dc1f2801b1d7d341e050864b1a0e10ae268842a91cf1e3414188e7219f134439450cb8c923fbc267878b150217b463f8e83070a1c92862cc7f1d05430e402880107661d7c6e950bf889e0c727fcc4cf1ff231c285cc1e3143942be90f89ee9b2303f4924471381f62a4c79745df84da09a416482428aef15dc52785df0ce2291c51e87c90e26296a2efc5770bbd34061b68d008aef15dc3e286ff0ce21f1484786710f8e48ba671c82d06da0bdc6c88659037a354a662c7c524d92a8e3dc8ce30f6522a600b801b00321f1c47045779152287c2bb89fc915322a430f8aa3215e33145138b91144133168578aa30aee1f1450187c7198942be412864b0c9242bc6018e78a15f19243258825215e300c3d450af9d860262551c7c5215e467c4fc926d2172)) (q (ReplayFast.packedGroup 6 0x154452b89ef13b2308407e85511e9a41b472c8dcf1d0a19b47688920a13b2cbc51f508d966e27e44ff8a0324da277495089c70fca199407e902901c2373a81ec821180502ee2a880bb1df202742b7843112a9118e33884629ff3173402a8b669fa7311c5094189881a104c81a82af03120ec270dc7e50cda0e4470d41238332048c4904fcb94721b4c5054bdb97b6283c36f8a4291eb155c2aa8e411ca220e445988f508d214c4332925d0c06213247ac53911ea497442441f588ca03f407d8ee912921cc40fa868a9893312450786e514993eb664189dc9f1716943364f39825e25ca11ac3e7046a0d1a797c36500a60bb2777cf5112ed3b1637089d49d4729245b28a508a6728944e089ef06b214ca640c0a3099e320274fca51202e27f2729ca01202e296a6e1cd09081536661b58d989b53295c1cb89fe838b07146e744db89c2136c3324d75a2724afa649c9f313f6324c4fa4ce3a1be17942f384c902aa35ec8d24ccda1be179c24281b315f5332642a8f2e98db49841bf4c5592d628fc50a8a2514ae3ce42308cf71ba214e43b184990cda0664092892098931b343698a10982b14a460a4bdb8d8e1b4c50642f385e609b415687b497830f6c0544b878dca2832158c6db148d0956178840b04aa0ac25b8c82721192cbe80b89f894f329e400d4ac7839e31523c7c2312295178e324864b003516263c4909c86cf08cc1b3912288ab2a7c2168bb4851b27d48cf89dd1fa626ba0b2c5ed0bca06140b24237814e07ac11b864b07ca348a11bc1eb014e0a343228649046e1be42f184550b11178e010801909061e446e1458983d60a34053864911ce006c1f1c095008e410211bc1eb051a1924053823707c611564738016846f00648db8791046d0f8e0f5828d0c92029c473801b17a50a360f580a7058a0f8c1468e9f014e1bb41f180a703d60b1422a84a18f0a02a222ac1eb014e1e3c04f8a79199a2f6a1f1c0a703d60b140b18b2e858b0f8c729428d851a006454880a6851b07ac0538bd3051a2f54729801a851b1e3c23e86b883d70a340f580a708aa1bcc3238ce3037a05840508d2f0ee6323c16241eb814e0a3422a86f31b0e07ac5e0801883d7029c22a86f3105a0a346c38bb50cb216243ee83630f8e11e4250847f17aa31b46d481ea88ab0a342f181bd02c2029c0d880a108aa1bec7d687cf0fae35d222ac7c7051a178c32387c50146187c5638455090610b458685ef18fe3a0c390875f1891115614685e30c8e2b1c70781bd02c2323c05381bb0c3e1ae43af845501362dc4069871f01aa2c342f78801181e289a22ac4d1085e11545864ac7851a178c32381bd02c2323c3e281bb0c3e2e1c04d80d30a7a3eb406a84c9158e2c3439085ef0ebe20045139191181d31264008a27148229646248a1688ab13d422a4b8789a20a342f180a7037a2c34239842f09ea14f22f1c7c5051a029c5c386ed0bc6332474fca9100313326053828d0f8a2e1c37685e319921ea45cd86051cab39543f14cc98f8a1bb42f186fb252a14742928d8d1b4a08f43948da1158e0f2c1b1838319912e1e6c38bd5176a196423f85891dde36e43e38b869b8b27842d4857c9b530b4c5b84d878a42149435c4b878032178e488878905061ca42f18b871c6131b632c910517690b4e16782d30d752f9650e89e71b0e26e25dec27d0e8e1c8a568c6b70f690e1651f859b14490a361c2828d014e1bcc7fc80a7079e2f52548c4cf0f0e2b421c2c3850f8a029c3e38d8d099e43142f24385851a0e141e783cd00310e1614680a7079e2f5405386f90dda1f141468be502c2058c1c28bbd21be43145484be5814e1be437687c5051a17b42f384eb09a2431430e8e45031e36a404d8bbd819a2ef25eacbb5012e2b2c35d4965831e38c46d4428d851a1f1488c80a70de625943be86b908fa2f524b2c0a70de625943b9823692cb1f1405386f312c92f4e02280470d7d259688c8be50ee635ec4b2815b16210a3605387c522322f4c63680a30902163c2cb85c702320d8c19f87c70faa08e45ed828d0d7131b63e28bd30f8e44640538c6d218a179486f871b1ba60332664c7cf081929e623e8a7897c3466c5f08a2498db4464187891117ff006c00c80cc97a72f4c3e380a717fe36345eb90c497ff2f4c5ff80a698cb0bec4f34bff956a1e1c86f8bd59ba6027a5e9c7c7014e1f145ea86f917a643145f24bd58f8a1f1c5ea8bd38f8a2f4a5f2d119061e244400d8bcb8032011c5e54bd5a18a44643e380a7061e244400d8bbc97a744643e380a7061e437c5de86f91796011c6e9878900312f2e89b924a977b120c925878900321ea45cd8c57118a008a11bc6bb046e07a47c58f90976b1afc54586b897471e1c05b4a9f8a3e146c35c4a9b8d76148c35f495982c206e474f48e98856270246cc46f088e027a42bc2ad041d1ebe3a092ae8c3709f47dc87268b5315444f04595a172287a2c5c2fb17c910ae4dd89bd091a26e21a2c9f1215e27a2187c18702c24464647809a830f0284051842a814f061c05386451f960d12152c3d11029029e0c380a7068a187c32186470f8a0a942e1830f105a42c4384801323f23a641778b9324da26bc2d987791ae50c3e3e387c50c3e2a6c187858b177a48f45028ec314bd162e2e1891507a60d0419f858d045e0b2402a84b70f9e1eba152c7c70f8a) (ReplayFast.packedGroup 6 0x19f440d875f092a09bc1a78fde84df295c3668495147e119c4f78a0312d624ac4d183b5195209bc6c8430b8606346c24a8bf918aa2a4c11183b501f60cea065c3e5030e192c05d80cb0d660f5c556881b0ebe0c2c93f8a2513ea28846c18a1c861729945308a8f170e03e424a855105260c2c7618a6114ca2e6c5248ea3195e447422b82130fe62efc69c8ff88617154459b898f147e28dc3d48a3b0ce206547948c6f15ee1f0c575860f06163ba2149caab13f1032e0c3864b154a23bc0c383e5154a02ec5568a8f019649fc51289f505262872065caa507ca02ec3258187155a29845328a8f170e154459b842708ce2aac06588330c0a421c3f38f2b032a3c8c3f1839909c6212c5388293148a279c48f821f060645a411184950e260cea149c67118de34fa065ca61030e0f945328a8f0aa2109c5558467166e2e1c05d85d11346295c4f78a4907c637a455e8d91108229c4460839b082e119469083031a36032c398829315a52af63b28c8a95572aac5014aad904e3292555c9fb118a27fa552c64b01762a46691878517812a060f4823c87cb0f944aac78b0176133c73a881087cb0f9432590e50d2f0f6c05d8696926f0f6c69143e587ca02ec64a46b39a461e141f480a887cb1f241f287850ebe02ec64c818714c2192c5328b370d2e0ecc1ed86b3211239e400b80190f5202e41a78c07168e232c233849515791fce86f8aed12a9122610e825087cb02ec24441878c9602ec0c3825d84ba2a046ba425d8fe64afc1f28c8d192d061e32580bb030e24dc12e8d0715031e2c2678a810bda31fc0ad918a926f0c9c1f08fef061e334247fc78b155509761e8825c8feb2ab430e425d830e02ec88c830f0c96097453091791fde206c5cd9089003600643d4875f0eea229c01b802322261b3424a8d1b0fea19f443847f59736231455241878c9602ec3fa87f3030e43941f288fe8fe71e2c3f9881091ff3fbc40d8c8d21c91fd619383e11fde35e447f8cd1154e13240b085e8830f1f24548878b0ebe02ec64c864b04ba2984532818707ca24dc05c41878176192c12e88150fea061c49bc495166e15443d49089002e006c00c8c5708ce0f8c4658671223a415c53a47f58172061e0c38161191e026c7b787f5126d2a463e480bb192e192c40d881115221fcc2a8864b1d7e3fd48444a91992e097405c87f3899e2a047b787f304fa1c9212ecd230f0a0f9440880a9099e2a446d2825c9c432bbc0f282429c370d3c4f04e0b869e27aa6d3c84d109220e462a80fb1f2535460a8837e99370c7c1908393208921c66ab8e9710e2304a314c8271021119e2338628992f0f9440d4c8b84464472639c2332295315642a8a9301f631ca314c62912592e1e01f803b15e7105c4a74a7b8dca1b9c4e448e78af629547628a448af7369c7bd89d685630ac452a8a450dbe2842158c57b0562284a467ca13087e291a38bca7b146d192e05d83d9215919263f68e448a03007c28046458b6227e22f1c9f913f6311c4f9457b8db22e1a280c4711e21109e4fc8a3713ca19c46a8442394721b3451d43e38c5a3c521cdc62d0ce215442bd80fb0d5e29d421d842684df18b44208a71115e36748f3865d24ba396a0facc0b228d05263c6839a8177192432580bb0bc6025400b8019008e052482080a68293192c32480bb0032178c00b87a90c8a439430f8c9b04de0f8c5cd9113029233447618e78829302e400c8017008e232c4538037008205cc01181490b3615444a2856b11d610c471084b482e7166c2a886cd18d215ac6ff84db181e30944968c211df219a407e846702e624840fa821f1bd90f8e05d86490c9609bc05c8c9b0f52310c04a8af30fbe1924325864521ca166c00c85e3002e232c45380370aa2187c84483e3069e0bec8368c2501f61f246458c5687c71924325864521ca166c00c85e3002e232c45380370aa2187c612892d0f92315c83681f581f6119c23280fd14ea1b342cd85510ce237a40fa8765223909be05d86490c9600642f1801707c5065e04a9040817702ec0538197084508d637d8588832f029c3c6864b0c92191416a82d117aa410439486f9192d02ee4738645207a42ac0cb88e70c8a1c5c2bb8a610566187c13781230c3e1914530903d0e2e239c2bb819704de15443c6905d0566295c4d18a51125625ac50186cd18aa122c4968c2508ae03b411a82df0176276417e8e590f861544836892d08ca119c61286710cf2459c7058603133109be3c6905d207a239c51c891712ae263c51f89f9147624b4612845708ca03b411a82df01762cbc8d889cf0e661f8430783571dd9065e47386450e2e40f41ec8a610f1a0acc30f8501143627d493f8a2513c2065c4678a20832f0c0c4a7890f19e61f8c79486650cd21cac6e78723076e065c13783808a03239c32287170aee40f4530861f1c360acc6c881238c0a15446798c0f125a30947a686650cd214040914d91934629444958a031b2227ba70dc8e70c8a1c5c2bb8a610566187c51c8917131e27944fc8d9186062dc62a887c30cf224b46c88c24919f209c17781490f661ee439585291c351c5e81e88e70e2e40f432288e721561914530878d0c3e2dc461f88ce96e315445b8903d0c8a29843c688e70566192c324861f166e24b46128f4d08ae41045da922104260b3c36187230e56423484e8075184a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9c615834086cf166c31082ab149a25146118a1101da34ec1fc8d2685571bec1b342098376194a0fac841116e1544611857d19ae002c23540d99dc6334a022c05306d621d406c85990b8a011206cc4b9035e11cc88140458412014c1b5887501b2041404a81cf008a0bc457782ab0829011606c820f15de0fbc029836b10ea041404a83cf050e06e40e7813b01aa06d40de83db041234ec12a869b008a063c23986b903ea12d43af85e9086237641d9880724e51a6e06a81b5037a01fc074801f0d363c4c3e5469b8d6e07d425a84f717761fec2f488ee820b09ac13482f1041d036606c83db17a90366771895500a625d41b5887515063e441e7809b0d36041403f844b01b12a0e771895500a625d41b58875150612d4218844b00fe0114134869b0f920f3c5cd87a9210e4392022c095020a0112541c95506d6014c35b8acb04d609a41e782f10d3525565ae8a6907aa2b2a34dc1ed041234ec029897506d621d466c83eb039e06e409d80d50136039c03f87c90d363a4c264895506420d3c40489e484130954029836b10ea0fdc1fc826b15de02540d781b9079e0f6c2e4813b027a20bc10487c9041d25d623984470969082603c820901d23aec25a86b71e250956029836b10ea0bdc8b28aef012a073c4ba82ad05420aac12a81af174e1adc25182f292eb014c17b836b22ca2bbc1168a83039e2f1443a807f041e04144ba8473088e12d454780f9082a06e40c6813a951f1eac8ab410586d6039c0824a8380f601f42a3820f08961d5c56884b492d320841ed840e92ab288c7de8c0e926f0dac0298e2104d5194e32980430cb124160e88d8491ff010c03948ef91de202647a88090ad923d62a98551143123be51d8a3f146e30e4637487584620bac135487188ee150425a48338c4205ca3d6c5f10c421eb2404cc390be228ca3fac0a501420bac13580970815041608281cf1a691fce67e8233169d035e1ac830101ad1eb62cf8ceb22b219942188c5e8e8f154c51a471b8f8a297a38ac9790add1c4e02189f68dff156448246bd9012202c0df46b384261af21f1cdfd07c6289a34bc19b03320cd2348c5bb1421192e6828a4a893f1d1c6cf87b288c7006c3d6440782a23c021f2d0e119da1e7212ec7331b95044e2a8834f1f2a355c6f4846707c62a5a07cc1cf12d102ee3c18ad68087010c05d80a70f0a209440840cb885a120a021c04301f2280451e8c79008603e451e80cb01761f7c64c8a550d22133c770845708ea3f4c7da40f98086192c05d825c808702ec02180cb07ca044c07c8b31150632040ac87f487cb010c05d88fe840f1bac35c40f992aa010e065864b0176061c34891390d2e03e402183e9022e205457d85910f96118c37f849f06820d1c1af8407047e06fc0f2815501b33ee434f40438d2e1a4405d864b0196061c06c8463052602ec065864b030e1a4489c869701b2118c37f848b07b6342c3af8aad0cfa03e40ca8575040e45547708b170992134438d80ed0366010c2f381d50bde18740b48ee707ca1acc64189c122c607b4071869f086215ca359c03f1e46336448389ff13ba280c57289af13fa46cc7c986cd073a38dc74d850d11e90f961f286b2840f032c05d864b030e1a4489c869701b20f6c5568d0b0ebe118c37f848b0cfa03e422b86b3040e17bc1f2c3e50e263b9c36686ab0d621ef433b8679007a15ac0168eb31d2e37b2389cc8314a1081e23890a70bce2c3402381b302aa132438d859100fe127c103869e8d6727e44ff926d135e27f43668f611c6d118e89c810d084e2bec66687150909036634b86910176192c065818707b62ab435980d9052716e42d889b681b3032c34880bb0c96061c89c869707b62ab43598d0b0ebe29940ca8a8f01b200fc22b8ee1162e132407681b30bce17bc30e816919b20a4c1f28c831eaa24ac51f89ef1492458c1a78f931d2e118a1f2d22b14ad036654786ab1d461ac41f287bd0ce219dc33c803d148a246c4c9918513720e6406c856c8dff173c43a46b3a27204342138afb199a121463f8e83220d1a5e05d864b019624dc0c346918176032c3258697030d178e5268c511485109e086902687cb27ec5b289fc84c3178c4ff4187802e2ffa065c0bb030e032c51e85770f0a20441f284cf1b1a369413087290e56295414586c108ae11dc509842700ea296a213cc4707350f960c380bb019615dc3258a9087371f7c7da426fa17e15aa130c4cf159a36946d5828b0d75032e05d818701961e2c7f784cf1b4a1ca436b801d1901032e1f281870c9602ec065826f0d660f5c556881b0ebe42ac53080f90dfe09841cd86051d8639e476d836119c90e6e3d491b1165e13fc3f0902d1a7226da130ca3f14062e6c52b86cd04c219e477286ad13b2084c5df42618aa241b417e86cd032a25ac49589a30cfa09843018d39138248d41ac80e3205a313c2188c9b072607b468b8e8484c334e4130430b81aa34d2137c3e5030e42ac3258a61030e0f94065826f06160f6c348430b94c2061c1f280cb04de02ec3258a910dfe2ab4185860519062ab44ee89ff1a4218143668947120e19f468d849510e10c2e2a8891712ae263c4fc89e50f52108c51d8303032a1f0c33b867907320c2c3b28c5487333ca456d902084df02ec3258a9117e62ab405d86ff147e295c23386cd140627bc181892b1346) (q (ReplayFast.packedGroup 6 0xd4436a86ad0f7e0cdc19981a50cee1ac47728ca901ee03ec4a48a931e960442011c1e3257e006c00c801700460d3c063893c8047031c844802300820e442c540418046010410b911f1002085c88f80a98f52187c3158073830e4392020c7a903c6085c88f80c721120bec6b5875f0036005c00c80cd0152235c46a8f7f008e232c02088a7006e02540c083b30542118c17b8705051e02e40398b9b0ed6099c6b7885503da0c741ce87f910910a8610b911f0032006c00b8ed4851f38ac1d4418195624394402861f030d02a617d8f7f0036006400b88cb006e29fc70683b917ce2d1c3af8d6b168a29c4054886b111202e40cf8221020b0e0467d828f04e5008e063908905f6005c00c801b0082310c04a901900460dac1c8831d063e07b406a826307fe04ea063c7a9042e447c00d8019002e128493440238032006c00b8181127240641b580cd11aa078c10b911f008202540638ba5004629fc46b838707123bfc1508aa700fe1f24542810511fe1bf4214854d1ecd008e10b911f0032005c00d901906d6031c5d28022818f0bec00b80190036033446a87a9042e447c25283b3018e18c434b88070cd217bc1d480239daa008a063c3b3042e447c3d482fb06660cd400d8019002e232c01b8803167e2d143af8e010152031c05c86a50f8506063d48217223e0604250c3b31919060610b911f0f52006c00c8017119600dc934908905f640dc0c088d71a3a128453f83b9172a0c7c05f904885430bc415082628303006400d801724d242243d48217223e129406688d51f2e135426481808943006c00c801711ae347467d418185f640dc6b788cb114e00dc88980750fce1cac1ce87211de61d7c87640cd8f52085c88f84a50036006400b8041006e310c2e886251632195c40083b3058649a484482fb206e36cc46b80cd20320dac2508939074e0e247788167030204ea250c6250bea0c366b78e8b124219a2066c1e3257e006400d80170dfe033210bc7a90032006c00b8041012a010c4c682170d8622a423182f704d60dac4b84217812a006400d8017008e128410b84b711d6010c4c687a912e2310c021898d0f52078c95f801b0032005c0208d9906d604ec2e280d521ca17c48154217896e23ac6218095061a07045b390190036006400b84b711d624646218095061a42243d481e3257e129446588a7006e29dc4708833042e1c348728113157a008a5b3d089008626343d481e3257e129400c801b002e011c37f90e51e22187c88d4a77808626343d48707106625c6721901890671a846218095061a4224021898d0f52078c95f801b0032005c46588a7006e24dc10b82f721ca008c2f88832896f010c4c687a903c64afc25285a321ca17c42a9856b087e315c0c3861f18d2118c17b8703096d22a60f192bf0032006c00b8047012a1b0c36686bf01711c1637b8c26896f006c00c801700820254135826706920d7c1b581ed211229dc80c44a1a08202e20f1c7a91796078c25080b883c72d9c47581e30032006c00b804700821c1425b8bcb008626345b388eb0be2172480c88a921ca156471b470596ce23ac38286a11796010c0f180990036006400b89711ca92f2e5b388eb0032005c00d81e30046447c5e980b90ec22f2a5e9c6f917a52f2e45490e51812447a5b3c019002e006c0f180230a7222a48728c9111aa010c88f862b253122a65b387d50f52006400d801703c6008c5e580a7131a17c43e28b9b18de22a25b3c0192391078e64d81e32112439465288eb0f5212942a88b670b924064666911f008632bc4c64b678032006c00b804700823294475870916cd326e65288eb0e12006400d8017008e010464d4ccd81ee3aa2657c6211841329600c801b002e329437980a7131a1f1c4708fcd0aa610fc2528fe4994b006400d80170f8e238421f84a5194a26342a987c51fca2e6a652c0190036005c0238ba7014d326e2e18b66961f1c2c58741e38036006400b836303c512962cc80190036005c0208ca521ca168480c84a51936329487285a106de4062652c01b0b32005c00c8db89937006400b801b0b3236e48eb92be96cf1f1c5b34bcb8036005c5e54c998c6a2e4264bc07904fa3c4a646c01b0032005c4028b3f0c3e033606690e49917118465c4c818c0a297a63fcaeb1cd228ca63cc58d03762ed2635c5c318bf11e437c8c558b1e361c5da81bb0b2531465b68de3021a442a54dc7c106b20c7a46fca6908fe08cc3788a9b18e639c45e98cf91cde429234dc98b0086269a060c55320a21f8c2b5829d02f2138c424806b115e237c62880c106261a6c3e140c1801603048794c518aa615ac271843f0e7530ae1f78a928a13002c05f8fe91f06142425f4bff8c5618845fcc9f10086278a5f9c9e913e22f163b08d129783297c3128a32977f036c3904bbba54627ba597c717150615aa57dc55114352bde6fe804311e92bb65a391ef06712bae50a843f14912b6e75489f4910b46b452f445f843a117c3b186b0845f08bc4424ad393fe27ec65c89fc95a327e44f98e3d13fd169e07b85a720c92b367f58aad8e5e445a555ce2518d52a963ce86ab0a6214e420c846895232914526899b12c628bc7268a3a951f30e451985f1147d2a0e5898a0b0b6e26da477c2fb00651a6e7f5873a87df3e8439d4367949a0d9c4f585591fe90d9e310859b06e2) (ReplayFast.packedGroup 6 0x25b464a48d9939e37741e5834906b226ac70b89cb0b4a19644e690c111a303b4832465986b226ac6ee834900863a644e383cb1562010c6ee8e99138e0f2c08388d10cb244b40ad8d7b11b1196646880431bba3a644e383cb06920d644d58e17072240d41d389d90cb21f92480c7b508021ec232cc4c90e56010c2f285eb161a196429283830e4923460218e99138e37741e5810711a227641a483591356385c4e589db139e24fc79e48d19056388a083c359135637741a488d114ee010c74c89c7020e27641d388f902b6058c6bc8aa7150a236668884a91201041e4e783491bba0d644d58a770086276c4688e99138e385c4e5862b13aa2e444e992811a72430419f8017020e08e43028c6918de272446c89d094ef234470b89cf139a272c31085a511a229dc4ec8b571d32271c1d38ab496af208464a8d39159724644094ab591f225f47788ab1820e0d0253bc5f50cd21f9c64181c10722271c4bec40b12fa0a7c1c3497da1920cfa468c3d7079623424b8c3190add25b682e878104120d020e2c669038a199249ecb3517ea333c00b4939837a194a499c75f1e25113624e844c9233149432948eb8376005a470c3652279237e3bb8779002d0ba6365884d19563f1a0bec5b901c60d64398817d0ade26043e082e882fb038c1ac88fd0d0e035c192817d1f8d10e641a84391095147e391851f0e4d235e3c38d9691ab1c8c39484ed09a5234e1af8b5e87bb0f7466048cb8d8a411a454c7bd0aa628bc5198a0912fa28aa453ca1119b62912450cb57102a4164444c64f002d22162b587c70e2d20ce17d915e900f18c466447f9a1be2ad404d47a9910a29423bfc28507191db64f28db313f11d1633b8e26806f0f6c1ec80368e77164c63c858e8e0b16e44de42938526484237fd10d0e42244426280168daf361c5da42a18f0a0a84820409d813a28aa352c7e314bd1a8e3c3863f8f12005a2c0c6d705a212de1e78016894b3764400409f8b2e164423c85ce813b1b64517409b8136027c04e801688bf290422f872b0e86297c64087e288bf1bdc17b84a1225627c43b98a5d0f6a117c10986b908ae14542a482551bc6270c4b68a2706a603dc69e44a18ee61d143da84e70e41118e0aa85ea85d305f4174445f8dee2bd2214c36f0b8e1f7220cc77f0efa005a201c36119420d0219cc63514650cd659884cf0c8617940c287871b1a25446388a851d0503fe2c0857d01fe023c235432f9366272c503802514390c1e4008a5c860b292436e89d885f30a7c17c42a185161ca20f7cc7311be08cc5348acb03720d0a0cbc64f0c9a00da063c03b007a2fc44a140b990020b0c40240a98b4a19a2023c3e9002d006e21f89b0803320946018b352132078a00bc0a9223e006400d8017008e00dc0cb80b88153031c0548800834f00dc05c80190036005c023877324950606190831d02f20a7481740c78032006c00b80370172011c3af924a812b136c2b540738d46401a01bc0190036005c06388d703c64afc0118e8d06ae310c04a803722fa060201bc1e3257e008c74686d5002e006c00c803712720d5c6218095076601cc17d92b8818f078c95f80231d1a1b5400b801b003200dc49c835705fa01ce3e488e10ce2100a01bc0c7223e0a3c03980190036005c25281e3257e008c74686d5018e447c46588a7006e07bc4018805168a1db419a8351043a47d419c80cd0f7e0c1c1828995065e069c20c8949108215ac46985fb085107be00c801b002e310c04a8181018e447c0f192bf094a0a84400876d0032006c00b88cb114e07bc612832d16e107be0f192bf018e447c25280231d1a1b541508b5110021db400d8019002e232c01b83c114e208741a88b9100e62b8c43288a708be1abc82b84630f8239442aa833708d204040258cb104a207bc7e44463894a078c95f80231d1a1b5400c801b002e087435788a7006e1f0c4ca8419222615aa22fc8a7006e1ef43df86790cee0cdc41c80bd222615b2150c0730032006c00b84a503c64afc0118e8d0daa031c88f88cb114e00dc3ff81a91dca0a8419a8351043a03345628041042e1efc33b8841066e20e446980bd209e15b4214c6050c7d0cd600d8019002e310c04a8180854312940f192bf00463a3436a80c7223e3b9403988ad0032006c00b88a7006e310c04a8f0504360efc356893d0f7a19dc8a0883920320d5c06e8e97022215bc306804b088501ce00c801b002e078c95f80231d1a1b54063911f1196229c01b8c43012a0d5c78f828f06ea01cc150880103520cd410d83bf056e1ab449e824b0f7a45040fc9019109a18346204335914221641e1821d042d0a86063911f0032006c00b828f00e6232c01b8c43012a1dac3b68859078206060c0893c851f008c746801b0032005c4ce88d680e7031c88f801b0032005c4658037100620145a2876d0c3e216431e8072842f2d443b5850d0d61061e3df82ff060220e449988590eda1ab20c0c3cb068d03363e087bd0daa2b143ff91f4818f006c00c8017018e238433881e3257e008c74686d506ae246420140c78036006400b903b008626342fd80c70032006c00b8043131a12940f192bf00463a3436a9051209e05e42fd87e3053a229c46585530ad6138c42888dd109222e4434884d115a19f41ba8cd11bea106c221873b08be12fa063c01b002e00648b94041843a))) (q (q (ReplayFast.packedGroup 6 0xf262dc8f3a856f081413182650e0e015a0b9c5531e8100463a087490f8e296c0b9857514ae29440088a33134625ac7dc81690e5619f42a98a3f151e16c42b5871d0ffa1fa41d982b70eca1d8c690861f18d219a426d819b171a0f24538830311561d1422142b78aa616c4366856b134625ac33e879d0f3e14c415b87f90cd2066c62089208ff31e7c15b879d0a622fac313852d10b222ac5718d9d0cee2a923f4c74900222a3c51985531f721fa40e88c9a8fd31d240088a330aa6296c51f87411f7231042a985b10ada035452b86cd12d605a439589c10fd22854634853917d614443138ac90cdd1fa62e28e3913de301c17d80ed23ea36644ec41738e92004451f81731382390c51941738e9228943a08a570f8e296c52880110e9a1fa451f89a312d624ac54781728fd31d244f787490f8e296c3a080110fd1052605280a10ca605223f4c36123c228fc5128a330e3a41941eb8b888f53014c53646378c6e03f607e8c248f1731f450c474d946628fc3108a248e3b2f043d4469380c227da237c3091379078e4128c03102220543c583db03c5118e5c88a5083233204520415994be3a544014011802205647d741278b1213e2008c0430e921d043e6882f024e00443a68fb90e96056452f8a3f140646a417e9063032229a45ae85890a46008c23189c112aa07341af8f452059118e119836503de289459f83b311c106465018a5f241a27bc1a78803168e1d7c109914a82b31d24008872b2535049e02187490e8200447dc874b0e5606440ac81690e56118c74f87cd05261b3494d8a5f12d628fc5018e951ea6359c3ce89c105fa0d64093902d0726373a231c72b22521cac231846f140a290464087e888df118c36687cd105e1cac58183b308de0dac74c91c088df1cac0c482dd1fc5118e36687cd105e1cac52f8e9523521e7c40182dd06d60ecc0c44371972218bc7a9880683231d24008872b014e394a0acca571b521f92069c159013500463e380d300223ee439587e502b60e443958b49037a1a4c7e08e31002d034e3a4874100223ee43a58a57147e296c4b5804314be24ac30f81690b62064406989ef069e434423185ef0c06268c495837502d20dc414c902e86e327bc1a782fb22c60c8406a837088c70bec33486650d2e14c46e7829910662482069c15b03220e443bf861f01a5064630f815b0ff2118c4f780d383222cc47e08a250bde063c61291e718d203b42188a1501a611ba231c5b112d6010c52f816905f60d3c81689c1063e434406a83710bde19a433286970a6224820c8c15b07ba005c6be83df03220e3c38e84628ff340d43bf40119f72056c3a687f900221dfa3fccfb902b62c443a687490ff22a4404d8e3312c92a463fc84cf105317b40c2816300fe130c04d48098aa2167c59d44f99746005a254c7c1055316c42b640d185fa27fc17d89eb053e208452c83cb206223e41d38a550f921fbc3f68b5f067e03440d98d2d059e005c04d84a9099a362c548429f879640c447c83a71f8610342078d8105f20a7c03f8b5f17d2034404d8ef10e9e2f5c254418b89f2103c206818b055201fa1b3c5750c420d9c8ca42a192a20a8228cd13522ad048e2d280b902450dc60e890a8866b0e746b887e486131f140f580a7145e295c2fd8309066a28ea1b3c043145d0c260f5830903d629341b389eb05f61f1c52280338ce200ca1b3c36706de20941eb833f102a204c69c852515150d9e3e381eb06ce0dbc3e28a5714b20dc48d38b5f01da28ec7548a2086e30dbc3e2810f16be46aa1b3c7c7148a07ac69d882514760dc41b34309814e28ba0f5c30903d628842cd8a3a896303b47b64309901220a452b81eb0612465451d836f14b2288493e9087181e10c406a87c7148a10fc50885c90df23aa449680ed08ae04fc35c84b1039e14645da480983d628841b787c7148a1f1476c8a11087e295c8438a3a86133d7c51d81eb1442166c02187df145e295c51d85f51336258c49180c1101107ae63581eb061231ac41281eb922a27ac39b89d5069607aa555c5af0ad51cde1b88a3a83d71f1c52287c514ae24544f582fb14222aac1cf8da91f46266c4b1892303d610fc51785fb0aa631f42b887c30e6e2bf2555cfa31336258c491831d0fca1f9c18f81f709ca407c0bd8bc2922b0da42e38e2914d624546d18aaa922b171c53584811c5206f448a433da21e0f5435f86d7067a3aaa555d13b0b1a33e2453c1bd17a90dc665883710f8e29141668a2f0aa6229c3878d1500a62aac53b89eb1fea2932453c2cd145e17c419ac7c7114d0b363e380a7059a0cd411a8016996326f43e28a5724fa390c51781eb24550d9e1b38a20995f215c107807d18012ffe4f28bff13c10b362e3810d059929de53b8b54995711fc35c4acd81ba2b32654c76924b92c4e4e78025146d006e5898e370ad6006c4dc42a385ea0a8c5d448e991d2270a652c64d1bc9326e4e08e37147d00be0178c8d8f161e3400b4c79845a2ba262bc9f71c8626ba621c2ef237d309e673801697a706ec85d4b9b9736278a5e5c2f518012e6e51589cd113626d25b3c0d301351ace22b86b2956b204c0de881095630b5c16487b294ef170c37c84791cc225b6292873a91b3209421a4659902a0f6c00b410786b226ac6ee8349020e19644e688d9138e3a641eb8ec907ae273c2ba8f0913b2) (ReplayFast.packedGroup 6 0x48c4fd87131d7227fa091c62b0b9228043e4812314051c4e50289f90b9228044fa862b21a216946b4897f128e467c8368c251faa1c4c4398edf14e125564fa895513f126a62ac85c91402241c4bf894713f61f24501859f0bf63fc42b691e701ca107c82887e303a60e743998d8892ab172450080430f0a27dc35c845722b124e611990eb06be2d3a2e4d08f0b9227fc66287c518de280a468c51d127117262e488d10de620b400987dd0f8e32141b78363135e20cc4ee45c9998a25542e485c3183e27e24aac9f312aa171c4fa908f13f21f14501843f210d25564d789f301c63314451908e91a31f1c4684925955e1efc56248d18046029c4fb89fb064e27f42a98671175521760478a028fb327cc2d189f48f3307dc5648fa08e2b167c483897f13ba33645b84713928e241c7a78b3e87cb3b441f245098c5e188c3898a04811f241c2a985f10ada1f9c0bc856b0fc6138c4bf829d109222e443485d50836154c2eb85d50a12053c04784be867b0f5c1af840c82cb18348f384e30fc503fe7ff8f9d152d008e07f8a0113f2277401181650477209461e83d7102634bc48c416587ae2bc40b283410fb21f4c2c8864f1e8d0596021810f18ad008e01187df01fe280493689f913ba281438a89f50f020d8c19e8341067e315c08b80a7047608e473c81150c8646340b2433d8766201430f862513ee029c19e910f0faa163a3c0c369122a171c0878e17014e164c7148521037a195a38aca05167e0ecc61889af06d246f41a04403a0ee072214bc63120ee19a2117c63121ad03fe01189f913ba03fc117829705d304842d886050f9a1f7c3e58ae501c615b43e08c570ae61f8c62788ff0862350a14bc7cd0fbe1f2c147c6f1052d08be2d889af0c0a08bc5028d390fc61cac4a38f3d13ea3d2408783b307a6100c58c828f0ebe36544fb429792aa43aa07fc9c706ae008c07f89dc83a7030482740ff93f216c43ef89c70c0a25fc4a380ff0f82154c8cf929b1ade27dc39581d3135e038c627857309c624d20e9c043140a0d8469c810f08060d0c3af8eb120ce07a439140ff8b62181474b806f0ada15ac4d787e700ea138c18d80ff0b6208bc50286e703a508be1b0804307ae27dc70b834111a227d20e9c361128e01d479e89f5021e100c1a187991ce503fe302856b20da241c4bf89470fce01d41ce8313109221443e188dd083e30aa011c9f913ba280c3e487c513f628042d880ff0046271c64286e106ae2b246f4906d06ae1b84478890712fe251c0d3843f0376038c0e9868b0cea2bf47d541d3887610fc478890712fe251c717829d052e0c74849917683770d5c59c8321064a3f1c3df829d1fed069e1ab86e1153a1a34717829d203d008e4ff8a03034e281440f80bb20ba0d7c1eb8bad0f020d040dd8022834f280c3e28a0113f227fc3e489fb12fe251c1af882b05ee44ac4fe8e4d13ee23fc0d389f5045e3d241a0840d0826045c1d781d2845f20ac1e983d5002e1d0c6c741a78f9227ec3e28a0112fe251c89589fd1c9a27dc1af8ea901da0b7c1a0874307aa41ec0d340ff940627e43e28a010b621f244fd89dd120e251c36c80ff138e08bc17487c10aa6467c56489f703fe07dc0218e41140a225c50187c50f9227ec1af871501da043c4d791b301c60e840ba812a845f27e407f89c70f8a28044ee8ae510ba281411783d710422eb44d48b5690bb1f145008ae506921f244fd871501da043c56d4715a25e0d0c76e89fc85d3280c3e489fb0f8a28042d8906d1bd2271c483897f05d207fc41f88990e2a0c0406e83a1063d1c564bf8a030f9227ec3e28a010b6241b44838de905d207fc42489471fd61c5418ac3150f850ba650187c913f61f1450086d9120e25fc4a382e915121a34556843b11e2217454948f186020374190485d94061f247d089fa85d31f244fd87c514021b64483897f128e1efc3388321189e27f406e89af04663fac1b28aad067e3a1c5a786fd13e503fe3e489fb0f8a280436c85b113ba241c4bf894703fa0d5c47b8abd140a2b248368ad311e227d4492862b1d52037407f837720462cfc05c927681ff23dc1ab81fd0db23fdc5e6868d0e622ab421d82e910ba22c407f4ac98f7a1f0415e48f186ae27ec0fe86d90f2a16c4483897f128e41b456989af159227cc74388f1159a2b52569c35703fa313c62087bf02fa3fda564c10f0b8a3adc2c9845715a52af61ab88f713ba241c4bf8947008627dc2a989f90c8a17c48368e431d5e15ac74b843b157a27d44ac89fd11960ba255ec62109ad15ee50182fb0f8a28041ab82450f9215ec64289fb120e25fc4a38abd11ee0c84419817901ba2b245448a9d1d0e19d457ecfeb1f8e0a548bb4ac9940609143e48c850f8a28041ab82fb13f623dc483897f03012af63e48c8518cd10e61bb868b0d1207dc21c4aa593ce1b644f54571888615c2548ca3f0a72295a536d19d1dd129a62cf8b708227167c08942719cfa09c2362c6c520d125963df8e1c92b30c9c86641738b6a05ca150c785054123862dd8b8288cf166c23348ab8f0a02da2d9c5b322c1201e2cd91268ff31dcc6df47e98d8a2af20b1c7850e41055e0dd89588137055c04d415d82ba026a08ac1150135039e073809a81d3058c04d401f803e03a20b3c01f02cd007600e81668233007408c411f803a047a26dc3e9012d)) (q (ReplayFast.packedGroup 6 0x15542b680d5128219a44cc8a27038237e42e28e390336301c4f8453d8b62038c2b68f1f1fe5072630f8a410b62064452f87350e661cac4d3892f13863c7c424886911722f0c64181c90c8214f400b84cf20de482485a88288a7b0f3492284c90a79190652f8a350e8e413c3118df50ad6106c25f41c98c3e0f3c213830f1bb1055e6158a5914be1cd4399872b0322290452e8a170a7216ec52f89a7125e31a4337861f033a1f9c1c88175109220fc4668877039204842e78bc31c6e390c6188dad256e1d1c320859109fa055c00b4c3d9afa06fa615c1910d49307e37788fe97d719d485142658466099212fc25f049d2f5e41f884d10de20e420d8df497ab07f43738357205e2c5414a8feb22ed042e940810b06812f0e6418a04977f1de4391827722e91c6e2468a2c80df1f1c5258bc3177e1c6c52088c514b229040538747216201bc4e14bc3977e31ac5df8a4b178642c43e28a5914be2f460c88c6e978729044e187c514be2bdc0374bbf8f8e1f140c88a4b14be290450b8bbf19b628d25dfc237176b320c2e44baba02e17225d1cbbf0d710fa69228016858b02940508653058902de5c18cbd016e1f4c1f48d2910352e865128c6f14392e264128b83902632ec4084b7190de053c2ec4b6d9d2a29425a8cb5118722d5e11b8b559d3217225a8cc39014e17bc5a886fb046a2e8449a80170ee6338a5a8c7df187208dc2e4927d0f8e39ea5a7c7730e452d0621d868c96631de43914b21873a3c847d54b158e622a2257ec5f523d914ae31185f30a561992578cb6d0b8a11e40b586ef021a163c29291368ecb180442644c18eca130256dc391072e0e1c2e44ad395ee1f0a566c0e313692af603085c883a717ec0e94aaf88ea12e2160c6af05821aaa54bc5c500a63cbc62281cf1c52375400b48898c9a222253ec6011ad926a62ac87c292ab063c30e49358c8e190c00b471586ca1c5246ec5930b1e043436b485d89e215223b5c4190f691c560878b208a1318f487f443987a60f5400b4435904e1dec21a4315862a06cc00e4315a4de06cc0b341df90922ab40ff868e81832d443b59042811f2d3c19f40238b922804483897f128e023c4f985b50046077c3e489fb0dbe10fc1f7856b079215bc06e81a3062a251c4bf8907011e27cc2e48a010b6a008c0ef87c913f61b7c21f83ef0ad60f242b780dd03461f7c0ff8bcd0d1e19c4398829d13fa27fc0d38c6701810c564248feb062a1a320d1c06909ca137421c8a9d03450fbe21f86df0b6a1ef43468bd903fa07fc0fb8e411086212427284df0ae6126c071804c83bf280c01185c91402023c4f985b5120e25fc4a387cb24da14244ee8cd9069e3a5c3f387e3073a1cac38a885d21f215ac3e1884d109221442198865107221a446e83ef03be19e4199833713fa0694080814f126a2814021816313ee12f47f44935901243f242eca030b921f2c936850913ba280404789f30b6a0d3c3f1872b0e2a1f9c1ce8cd90046251c2a989f70086281481b900b10ba137c4fc866f1d16248242ec043140a008c2e48a01011e27cc2da890712fe251c77989f88e2b008c2e48a01011e27cc2da897f128e038c4198573209e15b40f68431087a27dc34f8935138e1bc447f4023804627ec3e48f1f1405008e2e48a01011e27cc2da843f004603941a782fb21a615ca2bdc34f05f640da287c8270eea204c40887210a3a00da140c28102290d4e3b982e995ea127c14542b58dee0bdc091cd4b0f6903064e3912b13b9023e091808f13fa1bd44ff86fd138e1bbc2e487cb0fbe15ec011408f824603044e3870d13fe1c1c4fd85c90d4223fc4fb82b5140a023c1a989f51406156417442b582461c3438385c90d4223fc4fb8b15056a280a060c0c10a130c9c01140c182461b0c2e48a0106ae1a8447f89f70916277466c821d155e2fc40d2850913fe15ec56f89a9018227d40478a048a13172450083570d86277466c8aaf043a2fc40d28245128e1e5438089fb190a19c47ca916d19d22fb4125850f1f910d4e2e481230d4223fc15a89f685d3318c33887c316820c443f2412385d227d409189fd0b9228044fc85a506a6281402189f70c420ad442e43538b9228044fc8023064e18ac05c871485d3048c4fe848b0b922804483897f128e15d40478a0513f2008c193895505d227ec3638cd90ce235a45a687c30f3215547cc8e511d4e1aba174c023064e172450089f9120e25fc4a387c90c8a3364501926d00ea0ba474b8f1f0fce35a4745839d06a60efc779892122490d4e700880281833c7c19389fd120e25fc4a389ff247a1d848778f2704ba200c42590fd0a5a085c3d2821d106d023e1a9804313ee008c15a89550b92280432289f90046154c50185f5064e241c4bf89470ada0304047825d19fe2be430f85090c4e0a740bc8591109603b45388cd91f250ad6011832713f21724500890712fe251c3ef87c919b227ec322834f0ce21b1c2a985f10ad615b474b844101ca113c15a8f9510a23f1c717888b0442087c79b4353808627dc2cc85c513f20d4c4d74197806e065c40a43538be2154c5e84123824625b41a99153140925b65aa847912da29f21a9c12316aa11e435f82130ebe171401185c9140226bc1a988010c3e027c0768bf092ab17241a78a008e271a147fe412392aa281401189f50b9228044fc85a50c56) (ReplayFast.packedGroup 6 0x9fc05780b10e5a1b7435d875f0f410eee122894d0776266c1dec741169d0eee0f683bb0f8e267a1ddc3570dce37ba1aecea506ba0dfe3e2899e86bb0d5c1ae899b0dba19f47a8435d84fe20ac1a9c7730e861c8c39087b30f62127c163851309ce005c585807f0ff60614559835284ff0214041808100be016c02e86c304fe09041ae9193133d0df621f8f8486bb1b0c37986f90f8a266c4c189a30e5a10fc54e42918ebe3d5213fc27f0dd6266c376899f0d8602bc055835704a2084c7df8f5484ff1bbc4c186ed0d86115c4cf85b504cb02ac058849883c33cc417141db9466356c51241d9819228120e4c12d033204c20bdc36d105a0bdc3858b0f04da07946574171872244b2064c2e910fe022452e80c9072e0bf429e831f02f6276c72c8e6300560aec3a3901713121f9a064c1c9048a21fc044817b00561d1c1cb82fd14822be480b87e70536139441f81db10de1f0c0b880c90012076463641c990fe02247958a4082e30e5c3f3817b1b622e140ec85d30191022615d808902f600ac3a38397202e1f9c14d84e502e207246d881d91bd6405c1cb87e709ca05ec14d802b0e8e2134174896705fa076c2af80c90f8507260bd802b202e0e5c3f384e505361d1c3b2808902e220fc44a812105fa0ee44ce81db06ba0a420b8c2e90c1628f2044c76502f607b415d82e9072e0bf480b87e70e560a6c27283bb03c2182c3008171011209fc1be8efd0692041c1d981d905ee15944ab8a290392385c1368aef04ca286c0248a0b14ce3f2c2ad8a3704021a7c4408431118e414a0f0d017072e1f9c272817b053600ac3a382fd107e2144437888b00c209140ed87c3080e0784064800903b20dec1bf83bd02a103260bd901705360e5c3f384e50e8e00ac428888b107e21bc17e8f010192054404681a11785101e0018087000a255c57c84068ab70a6c01586831e021f0c445855d0ab620f23b2c2bb05d20e5c17e876514aa40b44de47658f5e0ba43b28061072e1f9c80b872b02f607b40e488610d3e10c441448618eca0e5c3f3901702f6461434388298c0a26044db476585d237da132c35f04c911be33987c2852342843e1427f82f6405c14d83970fce139401582bb0e8e398c1ab80891ab907860bd901705360e5c3f384e500561d1c2af876482f70bf41cb832300520aec3a390170fce13940bd81e10cfa357417e839706461f9c0bd901719aa21fc17482911e320dfc0d080bf0bf609fc0a8886d112620a452e83b908dd20a617e839706461f9c0bd901705220dfc05f8f19034217ec0a8886b04fe18141dd8cd510fe1d1c1ab81070aca26dc30283b30fbe29044ab912b1e2e491c7a48ecf24a115961a789e488df26741ae41e185fa0e5c19187e70aca0bf43e19017072e0c8c3f3817b09ca0eec0148cd5057621fc174874708de291c4ad8a4b1aba0d5c90582911e32041c895837f148602fc33c8677107620f4437888b20a20782237c3970fce05ec80b84e500521d1c17e8fa31f4220fc428886f11163c042fd882887770aec23743998fbe49f43f342bb8e8e0ba41dd892710fe0e6443088691e3e297478683970fce405c17e899d05760c8c2b280dd10521f0c0f0837c87773c341dd42bb8056405c39683970fce1394793874705fa20fc42881db10de220444587c304020aec0648a8887770eec01590170e5a0e5c3f384e51e4e1d1c17e8f1f07322144434886111020aec414831f06ae08040048a8983b2498a414cf1f072e1f9c80b82fd0aca03743e18151034220a21ddc39710fe1f9c80b84e51e4e1d1c17e8cd506460d241ab802902f6041c41f8851109a21bc445856501ba1f0c41483b303c225bc8e78cfd20fa294a0f0c3bb077a07846a848299b622e1441481e08abf0e5c3f38601202e13943a382fd0abe2a225e1cefb1b610aee1cb82fd06fa3bf415d8efa9513076c3e148cd8ce2287245cc7032179157e2e9855f03b23bf243fc0430f5d076e14d887f03b522c66c388a6905302340a842e985d23b0c76b42e9a44611bc416922305d211be3ef927d19050ba617e83970f5e029c911846f06ea405c395877305d21c8a237c6f30df611bc70889d48f5f1f7c5478c828f371bdc85e4747990618144c74507869e25ea147c993051e265a0edc68303b513660218952883b10747404425883e175449684d9084a141c235c4431c2611aa320c2ab014d188e69c88de8a7b01bc4ed835714b914c618984a8889f0584559430f994e1ebc00b83cf1afa0c3a0e4c6f711fd070e29886230cc9019652e8a590db2290454486890c82019429485390c0e285c2188a5d1482269c497896f03fa07dc4ed843b1aae113c2b68e97106a289c3a3884500a2070c4e180530391070e0e3853c80cb297452c86070db21e743d382b900ca269c4b7866f0cca070c870809311223fdc171464194b2297436c86890882297452c86d90d122a244d3892f12de07dc0ff884912f23904830453d86b204c20e4c5c5096612ec23c88fe82af296452f8bd102ad06461cf860b0fd5055e0ab8c2b14b2290452e81910916297c39a87331496269c497853d0392297c39a892f0e66269c5208a5d1496122c0c8853d13863c7c42488b10b6219048c7856b210e17143de87470aaa199460f85310f361e5c4b684690d56294a320c92f134e122c29e89c31e3e213445685b10886)))) (q (q (ReplayFast.packedGroup 6 0x25dc7aa875f0de234ac1324489851e02ac056849f15e213921bec27f133602bc058872b06fa265c24486e513061e8c3af816b09cb261c148898e89131cac13f899b015e02c43d3437d8e5609fc4cd80af01621b343d3433d876645fa13fc98f067a20ac13f89a2867b1d044c7807712ee0bdc3e489a3067a0a444c38703041a363c85e8ab10f7630045458489126a2ea41be898a89132ecc5d8903509110cf6148898700ee25dc381820d042604c44bd828f0eaa355455887bb0a8e13bc4c1869f0b7608141bc82430c3e1adc17d8bee841b263c19e89830b7608344c980b1015a19bc30287c913450836106833d80ee25dc19e8997131e0a44574898685231694148444d8db23d5219ec0af015a02c419e897f089a266c36687a50ebe1d844d3869b07a2204c40d88210c3e268c4c785f50cd5127e4b985b91529113603b897706ba25cc2dc8973051e02ac0568a9486bb0bdc226433d86ba02bc04280830102017c02d80b100ba0cf43e482410d8e127c4cd87a50ebe1d844d388110c3e24a224fc0ad0162263c2d8866f0bde17c41d4898a867b20ac410899b067a269a226c36b15190cf605780b10ec21b343d24211813601fa098c211130e04c4148898e826304c4108c98f0b6201dc4bb835f051e02ac056821113461d1c4bf8b5f20e60fd2108c98f067a08444cd43f581da3ce214fc35f053e0e9c5d2435d8192268a108c0ad0162084433689a70c3e325219ec0ad01620cf44b984e5089a19b219ec28f015602b42df8a9485230de4310862b0d350a3e19e899b06ba268c1488821134e2424283821184220a3a1aec33d1336263c1a7897b042216c41ae828f0d350a46148898f00ee25dc1ac834f12e625ec27283790b3216942dd89871306043c7a483f50f510a462838291131e02b405884e5093e3e2c4c3428f851e3d5224fc98f09ca0cf44cd80ad093e38a42e288e11305127e03b8977093e269c1a48e1700ee25dc08782df126a262c4c783b31631127e1eb8c95102603e429289191516450a19ec98f06b225cc1a7897b067a268c24f84e5810a020c040805f00b602c402e861f192a269c3158987021e38a43e485970b8a090422b8c8913050cf61a7897b06b225cc4c78349067a269c272862b130e41cc3028c8312fd13964c7835912e60d3c4bd849f86f2113603b89770b7611343868982889b01dc4bb85a50b76261c54b8982867b01dc4bb82f70ffa209c19e869b06fb0e4457c435d8bea3c8a148c35912e50a3e3af807712ee02ac0588761132e08cc3608b5d08ae1bf424c8982842301dc4bb86d90d9a0a3a106c9830dbe0df2098c59f130d01de1ae899f06ae01dc1ae899f130e08444b985ad01c604c203bc08101060174042805b00be083448580770ebe02bc055835d133e1b5422682911346094410e897b0426091477780c90e8225fc1e58dd315421c848998347022a0a0c266801684230204041805d010a016c02f820d121602bc055835d133e1b5414889a304a208744bd83610422261c8398489819225fa108c21109122014315898e89130204041805d010a016c02f820d121602bc055835d133e1b54108825100ee1aa410e897b04260ecc3ff91431ed6261a03bc21100ee30244c7407784220204041805d010a016c02f820d12160d744cf86d510060ecc05780ab04a208744bd8213130e450c4b985b90102020c02e808500b6017c106890b015e02ac1ae899f0daa094410e897b042602b403b812e889b0844040808300ba021402d805f041a242c1ae899f0daa3ddc4cd429186ba12244cf421186ba267c1ab82111346269c34d898f0be20d744cf85b10102020c02e808500b6017c106890b0daa02bc05580ad01620944333821d0c3e32544bd42118422266c4d3808101060174042805b00be0834485835d133e1b5405780ab06ae0324148825112fe25ec10983e1068e209c5e982a48423269c040808300ba021402d805f041a242c1ae899f0daa02bc058844d134608440648213043a25fc4bd83e10f4a1e9c1a3875f0e561c8c39090710506147447544898102020c02e808500b6017c106890b0daa37bc0fe8ea4889b269c040808300ba021402d805f041a242c1ae899f0daa02bc05888210f4a0a443af905b12f50d761ae84078f8a268a1ddc0e317710d761ae8f7913350d76040808300ba021402d805f041a242c12287c704821b2c1ae8983216225cc1aa8eee86bb0204041805d010a016c02f820d1f0e242a148c08101060174042805b00be083448580af01560d2c2444131815602b41ad813084ff16c43028f22849b16644c789a724a63c8c3158b51130d09261c382831a223e5c074816114f2005c27b8d8c841b0d744d180af010a020c040805f00b602c402e820d133609247b98240849308344cd827f0f8e267c373821104260a4435d4211815e02ac1ab8f68841b08341ae827f0ee60934124821113261d0434f8e3f174e0b4c3908a6f03d213a422680db0f6a0c3c17a8286855b360418a4249841a09fc04280830102017c02d805d04921dcc3a0869f174e29bc2268900849b017402f80810106021402d83bd04930904108c211042607f405780ab049209341ab83550dc6267c4b990b11305084613f8af4841b091404280830102017c02d805d129a0eec120820d042207941568407169e266a203c35d1346) (q (ReplayFast.packedGroup 6 0x255a0f5c1eb041b259c01d803f082d07ae35080a682bf12343e2896a81d7016c61280fb1012201405c832d1ec9036e142827d02ba054c263807e815720ac3a1839b015607ac07587fb01b61c8439388df041a2a9c11a844f054615dc0af8bb2841b20ac3a187c5073602ac10640db81561f14527874310560e6c0f580eb0a1e29743fd85ef097a036c7248553147a18942ea40db90561d0c1cd80ab03d603ac3fd8aa70c2a31c45df82350bba0bd400b8bb1089e2ecc2bb40ab90561d0c05587730e4209fc3fd84eb01b6363455385491f01036e3a187730e4220ac13f87fb09d61f1405582b513ae1c8c509839b01b61b0401281e9059e26fc11e8d39257e133428988bf1f024304145427f81561dcc3a18721056a01643e289d70e46284c1cd882b074e2c2c1d683af0516131c26284e70f6e1b0417783fb07fe00942418287002e26fc5ee810d027507ae3e2882b0e8607ac3fd827f11fe184c5e58aa684ff1f143a1882b041b07ac3fd8e490aa6083417d82fd13da280489692af07960614688829f062a417a11ac82b0f8a23fc77b8aa6841b2da452741eb8f8a0e9c5008b0b03d639242a98b01149d03ae3e287c9148e1f1458583a7140207ac724855305fa03ac3e141eb8c260ea208ec70d217902ae41580aa81d720ac3e28671149e02ae37a83528107021403782350df61f1c3e282ab015607ac27c827f01061f44106875f0d721aec22b8473045a0ce419e80eb023a2a3c1bc807d051e1cac148437981b6258208ec237244a2d9c08e815f0bce132430e433d83d61bec11a84f901061f4404287c70f8a0aac055827f041a1d7c35c84730d7608b419c807b00f21d741474339839e34c46cc420d841a01ba041c085055602ac03786fb01060ce435c40838df60db43ee81eb1a76021415580ab00de129c04183398ebe0832041c1eb08ae02ac3e2808504fe1bec11a84f905560db43e3806f0d7608b4041826d05e20a3c3958e830eba13b45868a8f05232f843c588071cd90a3e37d86bb045a07ac23980ab0f8a021411a84f901460aac3918581051608dc0ae8a8f07120e443f38be084ff07ac1b686fb0ee638d44168ba705ee128c3dc41eb8df607ac3b9882d174e0bdc132caa30a2a1ee212bcc6f1371093619c8a2483d702ac3e287c7010a01bc0f59187233637648ca872d046e2eaa0f5c7c5010a01bc15580ab0df608343af86b908ae20143e381eb0b920ba490641eb9c1e08dc47a8a8f003607ac124c57d1741083625282370b9204c653f80b197fe2002055c36d0f8a02143e3806f046a1bec53b80ab0852171c41688dd059a120400b810d039e16440a1861f114e2004547875f0d76095c563839111521f9c51f8a1515d62aaa055c6fb14ee0aac3e287c7010a01bc11a8057015611fc240801702f602c411b8647026208343af86bb045a48942f685e716ce13244aa420d8f8a172441881cd85d21722098c7c70df629dc02b817b0156120411a8017055602c432387c5046e172423f836d025236f42f3822d0bde09a40f68c8322c501de03b89ee81631f143e3801b951e22a400d8b2e815f09ac136822d1eb102ae37d8a770f8a0aac3e38235159e2e9c35c8787002e1cec2cc80ab151e22a400d888481572c5c3238129162236f204dcbff1b89021637d87851711020e47988570e4502067078a250e9a24b203bcc6f13cd017e444914e804f016c0138ec100a1016e04d899f0156029c4c5805b016101762f88cda80b70204041805d010a016c02f80ab1216026c4cf807712ee0db405789a70f8e20944c782411a2a260c364843f0b5e3e12057c0af134601dc4bb809b133e04c44cd870b002620b421485c30f8e015c0bd41318136267c040808300ba021402d805f0156242c2468f708163261c0588c91131d02ae4c780ab015e268c3fe809b133e093405789a30136267c03b89770c0a0214041808100be016c02e87c700260904637899a815f026c1bf40ab8136267c20389a70136267c03b89770df602ac056c8230ef62e0a055c69b0136267c4c785f5133631bc7b8409b931e017402f80810106021402d82650482026c36389970dbe260c14780ab015a0a444c384790b620de430f858f0b2e17141fa409b815e266c147805d00be0204041808500b60994120820d042604c44bd809b121645b43af81cd12fe091c5a389a7076643da0e6c28f041a084c098897b067a017402f80810106021402d826504820834109809b121645b43af81311ba616ac121409b815e266c1068213026225ec147809b12fe091c5a389a70766209c592409b80ee25dc37b82f709422e9c3b9820d045a08c45de903500fe263c14889871956441404d83cf039a36f461e40af80ba017c0408083010a016c1328241015e02c422687a70ebe1cac39689a304fe265c1be828f026225ec1068213134e091c4bf83a70ebe1c8425e849f09ca1ffc1c481470492262c2a985da89cb0a3c098897b041a084c8bf449f841a084c098897b051e0cf21bec20d00ee25dc1188213026225ec147837d07662d1c1e8897e86fb083440d913f09c909fe02e805f0102020c042805b04ca0904226875f041a04c4350848884cb083409880850106020402f805b00ba09fc4cd837d04ca242c3668f550ebe1226067872284cb12244c182650b76263a132c27f133612244c186e500ee) (ReplayFast.packedGroup 6 0x1c2c17b882d217a10341e788de8ee31f143f38a32885b10b43b8477b8ef632723c5c81311a21c823bdc8b118511dc623d92888ecb02940508652890f327461483d1090e147429082a0844b0be444182248ebb2c2c8c4475595c60be23a6c06b115d16b62d684be86cf0d9c51045ad913a0c321f3cd6b0b59011e1f380468e8f07e41ce8c668e7f2fec1a1473ba4820c72380ca3d144649ac310804314611bee6ee89d7069627b2241c7bf06a201042418d6b05f11bb674b8ecf05f62b644d48b290cf20ca467880b905f11b8e19482f88dbb0cec43746d3919a287a364d0e714851b1618782348d6f0bd411a46a985ba03ae81a840c8007000c075405b80b6357234dc05b1bf1097e02d800304bd1a0e001805b17ad19ee02d800317a90fbe001805b07dd068e001805b0345074e001805b03a5077e02d81de8ccf000c02d8ecc8983000c02d84c086e3000c02d8370834f016c0d341bb80b6000c0dd463f8006016c5c740ff80b6000c07f417d8006016c0be460180b62ab22eec00300b6426a0e2c0030389174e02d80031dd50106001805b0081061e02d8003030d16b602d80030ee107d6001805b03e9161e001805b1f8d060602d81808aff016c53445778006016c6d3426f80b6000c13741138006016c089456580b63f7a2afc05b0d89156e02d8a6c8a93016c41b452d80b638ba289c05b0e7d144602d91768a1f000c02d891e8a0f000c7e444f980b6000c42f44f780b6000c5fb44ed80b6000c5e444e780b6000c8b444e580063faa26cc00300b6399226bc05b1f31131e001805b193d129e0018f3c894b016c0018e4c8947000c4ca449f8006016c4bc448d800614b2241c00312c9113e02d8948889b016c7cf44378006016c71d4407800639421fdc0031c810fd602d8e5a86ef000c1bb427180b6000c13843a98006016c74d439b80b6000c750437f8006016c78b437d80b6000c6f9437b8006016c7794379800624821b2c00300b610da1a9c0031b9d0cf6001805b1c010cee001883a8673000c41a4329800620e2187c00315250c36001805b14e10be6001805b10b10bd602d800310a90b1e001805b10810aa6001805b109d024e001805b01250a8e02d883e853f016c428406b80b601aa148c05b10990a3e02d884a846b016c424420d8006135a0f7c00300b62e320cfc05b14e905be91c8a5280cb294c525867100c9049e09392011501049e394851d0cae235405080210479041637e8126818f235c31f4005904e3294002403f80b6000c1818a7f1b660ee4706900b206e144470080930186222c082403d858e0be201dc00301720c3201cc37b070205bc0cf40378aa617c415440079eda0ca484040059032005a001c00712ce000c002400f86be07ba001c00312be003c49f823503d6252c01b895b06d607bc01d4037800e259c2da8039007e00da01dc943018e001c1a78966801f003c49d803d0419003e007800712ce1ba44a586e712c6000c4af803b007e31445794235800e2e1c4b340899a72106486a403d800e0d5c4b3400f800e259c5c3800712ce0d5c00789431eae083449d9075128e00f44b78089051d08360038967007200ec2dc8f74807b083449f803d129e001c4b3800312be0d5c4ac80c6841b255c02189530be2001c4b3803d129e154c001895f188224ec38a8943069e031a0f5c6fd08f2171446e403d800e083201bc6df1cfd001e01d803f000e253c4ab85510b3615fc754823509b225ba003c00312be020c49f800312be31ac4a587c712b61b8c003893b06aa3d5a003c00312be001c01e803b122a171c4a182fb006e24fc1a58336806f1bec5e740078f8a001c4168962800f25ac3e3895b0e5a01d44ab4003800e000c0f5894f052200dc4ad86c90d96252c49f85c31a010a46003919d0ce23c2a043c8131022391444440378f8e001e4b3800303d6253c003896f006e021a045c36107ae385a007c03d001d00de3ba8036810f001c4b789630d9a07ac4a78003007a00ec01f86af0d621efc3af893d1026250c1d9833a806f2cd401b8812800f001c4a1834f007a001c4a1800f80762fc2003c08703d6253c0028957001e0ecc0038f49127d003e045894b0da6003c01e803f0cf62d8c58c896312b6329c4a94007801e0d5c00340878522021c49f42918116252c369800f000600f401c803f12ae126433d8b630d6214a44b1895b0ebe1d0438187b082bf0d94539408b800a07ac4a785c514d611d4043893f08723d22043c00f000a07ac4a78007069210e470b400f8b62255a003c6d5000600f401c803f04a20a445b186b105ba258c4ad875f0e821ecc3db8701129614a424c4005927616e41ac803900763dd2001c15f12ce0a7c4b780030d9a209c4b1400380b60a7c4b7804312a620844b589570bea209c4b1808b000e0014043800311da21fc67f8afd1ade4674399800f107e1ef45b8429f82be259c148829f0d8e256c3e4896b0192251c02d896b1e3e256c4b1896711da255c2d8860500ea1f9c14e83911aba0c3c26f80f512a50a7e02d815f12ce0a4401f803d11da2d8c8ce895b0f7a1f244b58f1f12ae16c430280750fce15ac14e9032852300f401f86cd2099057e3e3895b052225bc416815f12c50a463e3895b103a208c4b58957118a258a147c7c912d509fe18b87e683d707ac4a98559007600fc2c382358c42))) (q (q (ReplayFast.packedGroup 6 0x383c3ef8248829f3e9c44440bf8b3624b459b89a11921006e009801b0475026640a8d291595006e04c87c70026006c3e8893c8037004c02187df017e053c2c78c5b104631ec00d414f829e004c021836d0c9a2224023833f059e2b6c828414f80261f4c49e40bf8b221934327804716f63d1a04cc01306d2171c0878e291c2e0d0c32684da8027004c193808100de181417485c9046e0db42a98625100a026440040a78c4a201405c8b4d0bae068431f4099817217542eb81a10a1618fa009c7c70025020e05f816d029d004e00980810c0a020c1b6809900de02043128db30b9220141d985530c0a175c3f38147169102664ef8cdb13cd020e11b85c90f9a029a009c7c70102004c053836d0aa6181404180991c6e26e204cc0810026020c053836d0aa6181404c8e371375026604080130106020400980a706da154c3028ff50ca9020e858806f014e0db431287c701060c245c886c881071f7c2a986051c6e23a2009c6f914ee1be4009806f03c62af411b836f08ee11cc40090c30ebe1aec46a82830479004e0418099010201bc0e6823706da18942a987c70fbe181400983450b2a0bec2cd86ed200a290a009c08100de073411b836d0c4a1c3c302801305ee20b42cc8b9f1ae50266635808100de073411b836d0c4a1f1c387848b100220143af83b3218602642d5873704861d844628e908133170c00940818f8e28dc04080a7187202646378a3a810302041b680991476439c51b417b810a2092040c08118d6010c037823703c609343b64099810202642e187090f8e25b451b80a7147219c41b685530f4620b404080990e12170c1b187dc8133286c04080992162460a04cc7b906da02048588abb209d020604c882d0f8e1c5c51b808102f6171c21480130de6273c65f8a3882f702645058e0f1436078c0bd86f31d71026651d8099147602040fd81db143507ee11b85c900860b3474c41db846e1724021806f0f8e28dc3968a0b0db61c5c48b857518de078c80e860f0c1a20143b6837d0c82273c0fd868e82f7076c51c408181021f1c0bd4081947602043dc836c82f7015c4db8a0b02f62c4a0edca1b03c62512040c5fb0101026661c808198de3b5a012c09903b6009404087c7149242c441689c118d6038c512919b060a276494983551faa27bc19087bf05fa280c11b82ac860b020c012c0a7013228fc54780250aa6076c0408e37216227020edc0810132076c51f8c6b014e1c72156c099004a154c6fd832514060e4415641db83b608dc04c91a90106029a126c2370c822af20edc09914be289452b8081004a0934182870f070a326452881db0963115c1b7cd1f10010c1604c8a5f004a289452b87c714922764182836f138216842ce8a5116da20644f7836309621cfa2cec08101320dbc4e08a2523e2168452f824d0afa115c37c8d1f0132297c126880086df020404c8a5f049a0094512836f0b3a16dc37c8abd1f9e20143af8d1f0766374c2d58477021608f22dbca57013216dc52f459d8132295c52f824d004a28942ce85b7993229422ceca2501021be41c28c3f0d7d0aae0ae8388816f02e41864081810216dc1b482ab00b202dc2ce85c7021e385c5358e29068606bc65b459d9052285404c8a5f144a09342ce8945125a294422b90f0816f026450a8829016d0aae04082ab14a216dc4148081142a026451f8bc1128a1e0451245b7813220a401285530f8e2bac50a89c10b6e3cea414c099010219045ab4081810208dc2e4883101323a62040c835105202642e3919b144a2854040894508ae294487880b7816e295a418c083106e270441a85990f8e2bac4184837906a285404c85c7144a466c041894514a120d641a88370106276241bc83510520dbc41b882d0de61f7241bc837046e295c04c80b7142920de122809916a920d64f78099014e00942a987c714923fd4528483181c620c2414c9ef138228542db87c715d620a40718083106302640538add004920a63e38a491136276240cca5116da313229dc53b00d62322403cb271c5102de51f8a8f1782312a04cc0b70131009e013812e816f021440388190f0a02dc412c0430f0a1aec35c847708e6235440ec2cf1501206640386f901310a9e153840e900f285451f85af00862a3c3e38c7e8f9b020c74c41e38c3e078c0378dd9046e029c0418abc8f770d9c51d46c581ba039436247b9846e0732132c2f70dee099435c47b387b603e23d8cc2d0909114693591950db211423d7c70d0a8e12ea3d4c36b12091e8e7f389e48f4303244fc471b8486033c598470b853e22420d5ca25143a23145104143835606cc0a1436d9be21f7c5478bb5004a1c2c517836d139a1f1c51588d90f0a2b7c516470b8f8a28cc01288b510fe1722012c02514510ab61b18b5f07960ab489646cb8ece0c32012c7cd1c921f1c5158a33151e1c2c3658a191bb228cc01289e30f8e28ac7e289b52162338484346cb804a278c1b689cd0f8e28ac17d81fd06961c6c3d08a2d0ce21b2c15e47a1905a0db43e386f308522e6a38dca33151e1f1c3858a2a804b01bc1b689cd0f8e28ac3d087c514661e044da802514120d8c2e18e35145e317c38d47a180de28641b68e99238617221b6c7c5151e0db23b8c84705f10db63e28a330ee20e441cb836d0b911c2e6378a2e86db0db451987c714561f8c395872d145e) (ReplayFast.packedGroup 6 0x16c40d38a33092e0dd4489823b03de1f24515911d0abe0afc18644b78d5a1ac433b8468892f131451584b7087e28a41b68a310b7619c436389f712262b540ff81f708b6210c42283fb07ea15aa22dc6c70ce22b540fe843f08b601341ac83c917ce0fba22dc6c70ce22b540fb81ff17b210fc2dd849b092e137c22d84f70d8a181c1f7856e84bf10fc2dd86710d8e14e45e68f8f03fa07fc0fb825f093605f41fa914c89b71fa408944b793ee0bf42628a2b0ce212dc47a87c2896f0db45188a291412131451586710d8e27dc0d38a330aea065c51a8e991bf635646b38b4d096e15541638a2f116e20ac3a18469182204720cbc821166a300c0cb44b7972235646b38b4d096e32e2262c1a71cad12de3aa895c834f069c18244a38c1211ce1bc866e8247048c39042cd8a020422160ca2906da28c42df8a6320ea26d20d3c4c506da28c451482e90c0a11cc2d884a3145e1a8448987e30fce0e7425b88f5000a069c16082cd13c513161b68a31145218142d884a3145e1f8c3f384e30ae6457418d800505830db451882e9145216c435081a70581128e12e836d146228a436682190fbe2a3c23985b1122613144e680751e3e08d414784a3096e3b941fd4219873a1cd410c44c586da28c451487df151e11cc2d88f1f0d9a244c03a825d1e4e31bc147823500ee0dac25184b711ea0fec8398d1b13c512de3e1856d0cf219dc36244a38ec6143a239c5310fcd11561df8b58885302f419c4005904e0014444878321150016413909700090f867d490710506222200ecd11191e06dc0c1801c815302cc54780a8829f3e8c0fe823501ae139478140a986da28c422a89f707c210d4214814f016628cc50c861f145202a40e0878508e630c44da4473a1d60d844be810b0722147487487ea88ab02cc43f8a3288530f5c691423b834a08ea1c2c761203a118459586b10cf208921bec5c1176d0dbe1638f1a86d3115c7b543658b5627da0d0c55d0f85042e1b0810a80ef26d41b68a3112262b342dc856d0aaa06842b98f1f00ed0d8e17d900a865f0e1c688832f0e410d0e3df8712866b0844390432f87120846141827d01b6005c26284cd04210c96877830c862f351400b4313879a12da171d0e109f10ae629c872d1a9e301415c82e28623342494842e986da28c41ac89b5069e278c1a482e920e60c12184c2bf0d610c1606489f685d31f7c5478a1906da28c43f3831720550b5619d8876808f41fc5608046859b0c4418d8c39019227dc78f89130fc63a5c16a856d0ae63fec2aa84e320ea0a444da88ad0342110a160c9e3059a03244fb88f105821f8416a9075159a3ad419042d586da28c478f8913143223d48ae8165181e0a4418987c3083a0b4633c8328859b0e74160cc390fcd069e51682fb055a0cd41b68a31146a0bec805857b1e3e244c1608221059a0c340d38e9706c90b361668a348583244c1b68a31146a0bec805857b1e3e2fc416082cd969a28a2160c2f5061a0aa411a81a710ce05943f18e9709c6332c08042ad86da28c42d88a2884af10ec34284a30f8509365298043145909265158043149508ee0d48c24846f2cec0b286b682770dac073813a822b1bbc23c8117022a111c22a842e840b08143788cc683f70a5c745863e83c70f0c31f88a51dea21e420141db852e00ea0ebc5f518d107363388b63058208920e4c72b19fd06ee01e838a83571f244f7400b95962eb2000c00b000201da0d3c5fb1226183414741a192260db451880e3034228ac1ac87c10aaa155c6b28321035628bc0d3843d0376174c38189cc837707b4218906a8357038c1b68a3106b21f0419081ed15360e746b285570aaa1ef448981a1145616d4372825d034e174c14782910862158c4e683290fc6075c395869f0de228b435786ad091e072426041a786da28c407185b50fbe2a3c2b941a18b6a10fc2b788a30c1e0fba070c73501c21f920cfc35b1ced05ee0fe8607034e15a40dd416d8f1a222209fc6210151032e17d8f92815b024c448408586d6364a040c55d033d017e54f80ca803f007c08440598efe0e241c6827d0b01006e25f8df48033070409f40138026006402c801300860db404087df03c61f1c00d879503562314521891b0b46021200dc7c700360164009804306da154c056805f06121f1c00d80590026010c1b6808102da168c3028cdb148505b60b690b1141d05b6858804306da154c5068ff513bd02b64f086d31fcd02162cd85530c0a3c7c2b58f2704ba175420d80778e9a110a02fc05f0026010c1b68e430101017e02c89bb003626b4009804306da154c7fa8eca80b301dc00d801302f601dc3e3805f03c6016400d801300860db404080ad02da337a03bc7c7010a016402f81e30036020430287df0de61be466f832f00ee3f143028256810b0214009405f8032004a02cc01300b21be400d817a80b30164009804306da02043e3805f03c60684184816d0f9e30a20d0c823164905b62a9860502da115c7d2405f80b2004c02185c711423e6c02f87cf0f220b4c65588d480b3004c02180590b8e017c052879105aa0b4489888d480b306843e3801300860db42a980810c0a078c02c882310161f3c18486b908ae05b202cc013010a068470781e30036004c040860500b207343eb87d5035e30d40e08668839b22c464e41a18036004c37c817a82db)) (q (ReplayFast.packedGroup 6 0xab451a80b91e4e28a46b78913013a0d4c14786090cc902861e88d22813b28a451a9023016d007606d8a2d013a03840638a3306da28c400e8a350c9e03244fb8a19015206f40db80a10c3e323c3c2836922ad03860638a33060a1ff432880c7013a00740ca861f06da28cc06d8a2d146228a448980e1145e35bc79388010172408c3af830d02d60a3c504860918d103863fe8651013a036c51686eb003a06f40db8741191e1dcc72f872107da0ad4105869e813b00740de81950146187c1b680c714660ba406d8a2d145228c44898a2b013a03244fb80e103fa049c51a8651255a20147568fa31ade20040bf829f0ebe1d9c44888a505ca0f0c1258c6704260e448988314824f28ac0638a3306da03840fe8245019227dc00e80a10c3e036c5168a310c9e10d43c28a1914c628bc0938f0308ae3cd2070c0c7146603244fb8a2b003a036c51689cd01c228d421a8a2f0e5a1f941c88d7c81c3031c51980c913ee28ac00e81bd0146187c06d8a2d0ffa1944400817f0ebe1d9c51782f70dee1284655903506290276515836d018e28cc06d8a2d1462027436f8a09019227dc21a8e5f0ca1007630f801d025628d432b84fd01c228ac0bfc0db145a0db40638a33146228a4489880510020b0c0648fa3255a35bc4fb829f051e238c1868d6913c6247483a89cd136a053c3b740e18256195c292801d01b628b424084fd014a031c51a861f06da28cc1748a311452244c80a8207252a361c5048a2f04261b0c37888e118d2201440089cd02ee066c30482c301c21ada095c0c71466032406d8a2d003a22243c883d906c900761b680c71466036c5168a311452244c32887651232194c05485210a3a03244fb843507a228bc00e8a2b013a049c7d1872d048a064408289611412135438582b8803b148406d8a2d003a455a093c0db145a0f440548dd3047a4102063c0db145a031c1ed8a19098a049c0528db4824f1f240938a2f1056036c51680c707b6286426287730e86397c7e882650a3a3a644c689f7079e0e9c197412781b628b406383db1432131451a879502561a4c1d381a70cae1204292851d252a36843908127150a0f2c47c817f0fda10420d3c0db145a04ac06383db1432131451a84d70d2504ae06d8a2d018e0f6c50c84c5146a04ac1b68a3109ee1d7c16089e305f60d3c6d989f7074e069c6888259014606c412d831484b3036c516879514520db45188657220a041436b92951412436c12c8d3311c113de1ed8a1901b628b406384c5146a04ac40044d7874e35f212dc47f0d8232ac12d9256898b424444443db818e036c51685750ca2208448680db145a031c2ba8651104230a406d8a2d0aea194405489e306da28c41a782fb0666084c1ed86530a42410224bc3b321d5031e24b8327018e286406d8a2d08ca28d4156812b145213143e082fd167e02e42848b3b0c7d131606d8a2d055a125c0638a1908ca28d409584c5074e0f2c47c83871a22084462c836d1462036c516849702560ab42328a35018e2864262891d139a0f2c1d38387050623e4489872b0e922a1451581530b0a3fdc00b8ef90f7a13f41bb80b90a120c32262c0db145a28a43498801167e08cc3af83b30d82321c033449793c604ac1b68a3101b628b42328a35018e28645148d69122623d40018e5c82f70d4c34d866c818f036c5168465146a04ac0bd89e31b66031c4fb417b86da28c406d8a2d055a11943ef8a29122613144e68e9913ee41d424b87950f922b3451585850f820c042548de902f5125e06d8a2d06da11942628e9913ee41d447c8d09079640c41d3803d0822344410887ed013e4484390412b81b628b430f84651bb204ac06d8a2d06da28c41a7835706b2278c4e689b50466043c8a1910f0b2d04ae06d8a2d0c3e11946ec8a35092e278c2628e99025627da262c0db058228b224bc0db145a187c5148465146a18bc31882fb092e27dc03083b9048e38348058245061a0be4435888303bb077401c449781b628b430f8465018e3762232c82119390b0611988d7087243aa095c0db145a28a46ed861f06da28c406389e3123a0b0483a89cd136a0d5c3e4809f159a28ac076812b0b0a30bc32f8530818f0e9c06d8a2d06da28c417d834f034e031c240847f0629031e1a7859701da2fc410986c11a1e031a18acd1107120e1c0ae82831319069e1d98313172e235a06dc36d146228a448981a71466125c2d880db07660f441e58313146a278c27e82fb069e0ccc1108223167a18c426b906d07523e5472e40db862a28bc0d38a3301b6065c51a8b91146a28bc72e861f0ec228a41b68a310d9a16c4489825f1972282422b858f0b2e171407689b5159a0d64095865f0cc612a47fd879c862b036c0d38a33092e20ac1d3836d14621d0c3e48d110ff628ac1c48387030a1b1c10883150e421d7c46f8b651afa2c1206dc0db06da28c40d38a33092e131427b8dd91432244c1d983cb0626278c27e82fb069e3dac232856481b7069c5198497098a0e9c06d8389070e344446f82111fa1036e1b68a311452069c5198497098a13dc6ec882b11ea28642d883a70e8634443fd8389070e17bc06d815d23ce2b0c2be44f790560e9c1e884f720fd13165178497034e28cc2628501146a37644024501874e20841e882a509ef204c48c81b7101d13161b68a31143228a423386cd11ea) (ReplayFast.packedGroup 6 0x361469a85c501da04d42e4419d8ce249042e485c50026014c2458903069216c44658e9709e6067433785290a0614dc28d80e506321774035868d0f2e22dc21d846916c9146e2b685730aa610c40bf84b31c96168a0cec5b124820d240e0819d028a03542b685550aa605fc2d18e8b0a2f087c65c44f38b6219a40e0814501aa15b42a98b9117f112b641582f7210a1d643ad8b0b01090f6e08289e885b3056c00e42cf9eba18ac2d286e50a7237444708595203a308c0cc869b19520de200cc013248214a460580190146152c2a684f100a60b3c0db86ec859f49042d2857505b245bc2794019981614a47059241069215d437982cf0a2e12b41ed85c10a9e13c4648817f0a36168c5e3862b00322382256c2cf0a2e14a460586f3002649042d2805305b30d24648817f0b4618ac68c866d0bde070416c851a859f14a460586f3002649041a485750a96153400b865300fa13c402982eb059e44442568141178e13ce648851a859f004c00b82eb2482153402984f318160d24383826b05ae0b3c39246f38b4a15d4076834f17fe308a376cc9100391ba62ac85a51f9e02e42848fdd1da21d52368c6d10d9a0f621abc357020d1b8e1a38359138626ec4de9233136d0d1e19a8359136506ce0d9834680cf08cc03346db869a0c12364c38b052616bc1978af1067504ee0e8813a8d8b131440246bb8c2a1aea166ce290b22109c16646c38c3e027a35dc61300fd1abe0b083888d0f1a1c349c3fb0add1a1641588da8d070c542c746758c86190400b465f94f627543748a108caf26dc09a89b28a3b28947b5833c8043207411e87230e5200843a7851d09a5194602e817e843f11a445988b70672087c16340bb903e02ec023464f8bf6154c87a464d98fa0042323c3590b8603244e0461b8b621544315902b1676142405c83f50619023e11c808e85cf1e7c26f87a4842b133c2b141a38f7a085205fc621017d018e03181a283c30784173411385f6044a307c3cb0c1d06f62c181bc8a331e3c28c461980f2186a2e8c5d10c31059e2e881668c2f174430b44d38ba2134a2f5c5d10ca100762f5801c8bcf179c00e4645a44a0072074c0e90039034e069801c8997132c00e46158c2a00722f0c5e1003905560aa801c82b7056c00e416182c20072309c6130039190e323801c899f133c00e46418c860072268c4d100391326264801c8c531e5415c42158f7e085205fc5f1017d13860148682834713840d1451195ce1442137c26f063d0d8e1a783628c1f0d844be40458dfa0112306c7bb19bd002e1eb800a8c170dd491e40898dea0222299c361184d0df6299833c833f1ba40cf435b86b60df22f6c07d0eb917a63868a968a3331cc28c40d98e0e036212ac6fd04a9161e016858687a70f4c66e410b8872042a2f2c6fd1271062e719818a8baf1c1c77145d38dde25d2142cdc90679084614282108b9f2c741b945cd954a0d922e5c7050695117e021845e8847108c1c545c99c360cd22e3c645024d170e57281268b83264419d45b7a4160b922d1d1cf00dd168690781268b3b371c0374107820e0f622cacb9906e5160630f80ed1bc1159663488e10c16182479380b920ee0dea05dc0bb1111158e2f2801c8a3717a400e450f8bda0072285c3df068112162cb85151766121227ec34b00de0c0465c82e488c7118c52b44f793de4a8c3f141b1821206c2009c0130df51146009845089af004c47344c580261c02243c013090d055e0098156813f004c04f447f80263702032c01300c9034600980d088bf004c22f430780260c1a158c01305610a4e0098292889f004c4674435802647da216c01323a90f6e00985ca87b3004c4eb438b802628f21b9c013124d0db600985cc86d3004c1b94365802627b21a5c01314a90cfe009882e867b004c52d433b8026284a19ac01314450cbe0098a60862b004c2e74305802626fa180c013149d0ba6009871085cb004c52342c380261c6215cc01314c90ab616f8e98854f19c4477405f80be1ae2043c33b10cd010e043804303e5099667f89f884b722244068d44810f1d0c40f8775157e021c3c542598e5612f40b1424b897a175210ac6730cea15da105ccd916d22f92021c7750c521dd43a08721097a187c3e48043003a2a3c7634207956e160c14180171112133428d81090b2d07ce00987ca837b0cd439141b181ce2d9a0d3c47f0859068631285f118950646153841281331314232402587ae026440a8025067e0b5c444402590222b5c44440138f8a004c012417f808600720a7c34b05f62fc47bf80cb042a1b8a095c81d22920e2a093c5c9140101be0378a5c81c307f47fb8585063a05e430040db889e0c040d040c799e62ae411a40b7a24a07ca01fcb45060600fc004833c81531ef4800409d88ea005a03bc301065100760638a8f013a036c516801d018e28cc17482ad019227dc0508077145e1dcc5148d6f146a244c14b87e30fce3a2c395829d07221c84391828f050a0c34108912d06c6278a04ec0db145a00740638a33019227dc0508077145e1dcc51484d50c124ab43f18a2b0e561bac5d14077818e28cc5148f2d01b628b404e8dd9145228d431880c714660db45188f27204635bc06489f712260a3c18690ef13c6247483a89cd136a1b9c702814f0cba01da04ec0c7055a28a451a809d151e0a5a04ec0c71466))))) (q (q (q (ReplayFast.packedGroup 6 0x237c05740ff8c4a17d40ed40af8b6e0d9400085c124820d24006801305ee27940248bfd13de35ec2dd83591ade4ab44818fa3051e21cc2018ef501fe02bc59e40ff8b6e0d9400085c124820d24006801305ee27940248bfd13de03244ee85bb06b235bc95689031f460a3c43984031dea08d444380af0cda201405c852907861ed40d286f713d233dc2e4838704fa0a0c03f8675016313242b140af92060d9430f86310ac603fc15a89e8809316dc1b280010b8249041a4800d00260bdc4f285bb120617bc00c81c1039e3bd4334866f0c6214a40248ba513de3e8c3f18d6f0e5603fc46f8b9d13d101261b2924103a217bc00982f707660fe4024875b1e4a46fa024c9ef100631dc3f140198b6e0d9400085c10692003400982f713ca16ec1ac8903081610541d9882b13de2cfc5a28297100603249568fa30fc635bc2e4837b0ebe277439580ff0566160c1e789e9220a1bdc35c400d8b6e004c00c800d13d61bdc4f280b1074e277400085c1009219444f8404986ca00042e089e912062d346b38d5905ea210c22d400d80320e4400085c106ca16dc36f8359002609143ca82e90d4227942dd8539001a0e9c66c89dd009215d404c85a32046359c7a982f505f2210c571804d0936126420e846c809327741b280010b8227941ac85c917fe23846e8804913e205fc2ac9159026a052c22b85db097a0a82024d0231ace3d4c1bc401986ca16dc00c80491c1627a400085c106ca240c12f89e4809316dc00085c106ca1b7c920801306920bdc0d784ad075a14a488889e5009216ec05741af93ca02c64f7839101921f9c3f289dd0bde17d43959035099200740b0838311be1c9200cc0190b6e279405881af00260bdc1c8800103aa3004585872b0fca27ba0eac01305ee12820d7c0010b820d942dd80490dbe2c1c70540b186ca0e440588e0b0fe20032058c401105627bc06489dd094240d2057c43f093500661c885b706ca004c1a48875015e0b7417b82f11c1600341d38cd900320754116826903da00042e083650dbe240c84a832301ca0374743830f0c0100662db839106ca382c00683a7075e00042e086df050e279429c89330f49003668189ee80030d9492080130692014c05881af13d21bf4000801907fe02ba000c3652482004c0d789e903d62ffc2e48a63001a382c4f280010b460d643e48bbb100219a46ab87690ece41dc1bc41af81620d940068e0b13ca00042d18761040a16dc68981af0b9204c425389dd074e27ba0d7d2410026014c1a485c502860f6c0c687a8828704340e781af0286190c0df42058d4227942458365120619f43388345074e33640cec7610d9a1aac3e18b910aaa15442ab850d0c62087a058c365001a382c92089e50002168c0098053016207040e781d1040a07ac2e289e90d9a1d841ed85b70ce2067421886ab08ae12e4259419d86ca4904009820503d627a44f2800d1c1602c40e781d10002168c3b083db0b6e19c43668575120616c40ce868d1f1e181c18c81f70d26180225cd2410b8a14a42d88b750b1d0f6e36692410b8a004c02983490e0e03647c680df08ae005c1758b8b04d508161b2924117fe02c40e7800d1c1600042d1801317220f6a058c365001a382c00085a3003227a43b080b1040a0d94920801300a60d242e284199866366200fcbdd003d026e2e28d99021a014c3fa8937002e0bc406f847500fe13bc25c401986ca490400981eb14c6006422b809a803300041b29241002607ac531800d13ca168c2e486fd00a60d242d4801909c23aa2102c365001a49044f280010b46004c02983490b62081420c86fd03d617242d4809b00323aa422b84e1896a03b42188f5b1a691066000836524822794009800d1c16168c2db8053069227a41a28bf30ec232e430a8457016209b62e28145178e007443d8c0b096508161b292410026003470580010b46014c1a487070fea09b410289e9126e1b343b082dd0f4a14a420c85c90b8a366425c810d013910661b289e50002168c25381aa840b0d949208013001a2794029834903d608142e480190ba6039c09d84f31a62005c88682f3899e1c82136c3652482004c0068e0b0002168c02983490e5609b416e841913d2081417944198d9a3f8a179c3652482279400985b1001a014c0f585c917fe16a400c85d3183a04ea136c349082a1d2419f400d86ca4904009800d069209b43a9872b09ed09b62eb82190e1a0d7402982f704da079445c87b5105615142a389ef1776095403f8e9d03a2102c1d28fac801b004c1b2924104320d24386835d00a60bdc13681e522223d644798857001908661ae870d05ee0b5c49b877d04a90036006835d00a60bdc386826d03ca0bcc2a282551d3a27bc1c381898192277204bc70d05ee02942a2876b126d00361ae805305ee1c3413681e50f2a196c5d28415023a3a740e7841880030d94920801300a60d2400082f70e1a0d7441387b3175e09b45458d55012e079485e81890ea6215a000c36513ca16c41b2924113ca05fc29b89ef0bea146c0e88e0b0026122c4818c6f0b6e175c03f84d50aa617d463782191e3e15ac0358001115e0324221856d001a138229bc3652482146c0e08e0b13ca1f242db85cd02fe0d942d885f10cd204fc30f819d08ca27a228dc36513ca05fc27980d5006d140e63785b689e727941b280130692) (q (ReplayFast.packedGroup 6 0x73c1f441af80be004c0368049181601f41a481af0ff60e9c03e807b00a6205c3938e93019e2f743a88268835f004c036804900be302c3fd83a702bb014c1a486fd02ab205c393828b04d1017e057838b02ba168c057834b035e017c19d81a102aa004c057833b03421854309807f05e22c2c024806d06920bcc0da8127061e09dc00b81cf0fde1052187c0011e261d7c53f41b584fa482418985e123f5055605781af02ba168c02f804900da00040098349064a0bcc0aa854d0ff61f2458584c9003a158c27d81b723710556192812707721fc4179815505d61e243249227248a102c26481d100fd055600b81cf02aa2c7c2f34155836e05540da8563195a0c3a192c3a7028b0f0c4888787062605120d7c15d0b46017c3ef80af06760d2c024834906020e2c0d78127074e0c947da8c8b066a4adc1ed85f10cea158c2f384cf0f2606f21edc5af0a721d8482582dd189619bc30f86250382158c20584cf06250c9629c87610d9e004c12285ef189602b440142a58c0e180c1d082a3113106be05783011c9e00020d5ce4f024d05760bf80af00be0e2c2f8833b0b5e154c3ef8c171f69017e19280af067a0d2c02f85b70e5a06aa02fc32507b602bc024806d0026017c1a7815c82c7058c0bf415d82fe0cf419d834b02ba0cd41c585f5203505b61418a9882bb0574444816d201105761e8817f054a206c86c8c8d0a9a073c08686bd02a601fc92190b502ba11240b1c61709f5017e19283db07a2012400981af0de21e140b18d231112017a1edc0af0763081419e43a3a1de20042468802869f0bc41d18d62864b168c057834b000201b41c5834f076218c43178325015e0cf41c58605015e0cf41c5834b06e61f8c39987351ade0a3a1e2c91107861e1c1898017039e04340b081be878724442c18721099e13442648313002e40d415543b186960cec1c58539067a0dcc6b7866b0c120ec4793828e87630d2c1d6838a875f1da436543ada1de35a43658800869f0e2c19e8d6f07160d2c090834f0c6218bc8778378869f0e2c1a58121069b43bc6b488010ece0de2179c78705e50d1607f866f0cda17bc30f856284ab0c3c390409784aa028c04b432386f2449218cc721177a0c3e264807e8617058446f81bc856b086408e41d7901233c41864177900230543324049815e0e2c009806d009200340bb4193877e0f041bd400d85ee1d6c415800c80db000492086da8093012403680af067616bc1c54049809201b415880af0b6e1cac0c987bd089e1a220c9c0af009201b4158833b0b6e1cac22789711d0d063629a87a6830715642f8859b184615b4076830a80db02bc024806d02fe000417d85b703062084243855316d20c020c1c0af00920e2c1a585b7118a0cf2036c18d0026000402485b7015e168c0c18349150a01b40eb86150325075e1c5848b05f60dcc39585530c4a17c45b4830103d60cd41978e97049e10943e1419383a2014c07381930b8a075c1368fb7055f16342f34193824e0e2c5ca8334831b004c02480af03060d2c31481eb031a064a150c1d10c2a039a0c9c013009218a40f5833500020bec2db83490f8619fc542806d03a20cbc609856f0bde035469a916f032506362a8833483070e2c0bbcd770679039e0ad877f0326039c268801c809300041a78048828b1abc00b401f8b8a014c0eb81e3028a005c00f818d0fe901263a08001069a0c1402481d11f7101263a48177067e0cf42d180010092004c1a4818305d6005c157818b081e0a841dc91a3024d0a861c588050c3e18941508fb8855f1cac1899017024d060e1c58415082638cc15783b3062620141d8861f0c4a060c2f342a182aa179a102c0c9024d078e08681d78b8a36620bbc7c9067a05fc3958176835f1e443c740498e5601243e48001069e06ae19e817f02ef33fc1c54049815e1d04024872b06923ee43a4833d067e1f8c2f785f5099e0b6400e91e31b0102be1a78000809300041a7838a801b0ebc0424001815e27ac02480010356004c00680af13d61c0c17b81770ebe048a0bbc177002602bc4f5834903ae32840d741d790060d9492081cf000217044f285bb02ee27bc1ac81d7002e0acc0648d6f03c618c440041d78356279405789eb1a261ddc17941af85ee102c1c889ef25461f9a0d5c0af13d61d0400640af801a00042e0836506b202bc4f281af0b4606ac0eac36516de14e42dd8903003235bc79388030c621da4251837a835f0d9400085c113ca14e42dd8359120605fc0bb89ef0bea075c6b78f2719fe19bc31387330d3505de3e4800c815f00343e480010b820d9437283591206004c12289ef13ca14e40648d6f1e4e00640d480ad13e20f140bf889f19fe1ccc147401986ca16ec48181d70aca2fe2006c3650032382c05785a3001a00042e085b706b2240c0098245069227940bb814b8766052a0bbc3650002170400c8e0b13ca14e42dd80af0b4616dc36f8359002609145b788050c6210fc24d8803009a1da43b8414b8a7216ec36f80ad18d223840e081770336102c16e87a70f4a1cc4397876902f502b6318862f0ffe1e9492e8f31015a0782057c0010b8216dc0bf805d13c9006600c8049808627c200cc36524820d24006801305ee01245fe89ef015e4a8c00c40af86ca0d649208349001a004c17b89e5000217042dd804917fa27bc07f81cf03a2) (ReplayFast.packedGroup 6 0xc1e1ee901107120e341ef827d002e01fc267861505b10bfe13f85e70c2a01fa178c5b113c90bae33886c7169a1e643e1840706190b3630f86310bce053435a407783fe2d0403b42cb871a185430991d2812b180c04a42af90d6020e2a9856d01063e0a143ce0d007e03b4090809e84ff184c058427b900209de12f8b610ce218c43178803033a0cac15f82fd0c7d09b61a68668805b325c0ae802b8c2a0eac0ad85e71c6219d2001c5511ad2000a014c02d005200ac863426b8b2a243a031c0dd00c5080e1018dba84d30fec11a4267a3ce17bc6f387fa84ab154c2fe905482d31cac3ad868b0d1205a424f422d80c227f2114cc411385081e37e87f2840703741bb41d185ce07420f1c5b50aa211646118dbb17d610a20e8c53b0f4906e600b81610bcd06be2a984411e7d063e21f90b70936493429a861081fb18f407e415d950a09520aac3770f85050e3ec89fc80ef0bfc03b4133a0821e1411682c30d71047e264830b0039039e1bc869b1ad64972067c9af0b4e27d2057cfcf1002189450d409791be36fc78984cd04ee005a03ec6210c4a289a03dcb192102286a036c2e9019e099a024c2fd063e0e543008d671ea6408c17a40458dde11e47ec403b9c860c12003c4c90e4d0006009806d0092001c17b8045000201f470740018026001c17b804900da01f40578045098a00ec0bf85a3173e00ec0bf80af000e02ac19e8045098a0e2c2d1833506e6012403681210002004c03d87030b6e4ab46798fa303262cfa01dc0af000e00ec055833c80770114009800705ee0004057804900da048402185a3007601f604b870d06ba24dc114871a80770cd431a838b1c1e17d46b4803a808b001c02180af002601b40248007008a01f418080ab067a168c1b980010716039c03d87030b6e2d349568d6f08aa35a41868fa3051d0426268872080f70bdc03d87b481cf02ac1c5833d0ebe237c3bb80c9039e0434093831301ce06fc0b08625060d039e30f830680f702ac19e82f71a96039c03d8543040a0bdc1898dbf11be1eac07c40e79a9630043d5872080fb0bdc37b8ba70942382465a405f90560fc48f183eb0ff6217416540458026001c024806d012e0864244835c803f1c342eb807f03a2007a003c0af009201b400983490696017c0298007067a01f4037838b008a07ac46282e50e0e036464687230e42081c067826904d60bac09e40d9839e078a03ec0af000e0cf403e8605071501f60578007067a0d2c281807d000e017c057804900da004c06c81eb0989036638385d7067a0d2c3fe805306920c043b08c83024e200c1d9838b067e131431285c501ce074406c807f01be132494440e7881e0e940dc407d815e0d2c02f806d002601140f5807c8137154c3a2857080fb2e441804045815e0e2c19a8007067a0cbc2a8860504fe15b2003c06d0026017c02980af00020bec024834900fa2c2c04d85b7008a1fec41085a3023e042419a832f000e04cc1ed847f01ce01fc656827d0a3e0c4a099c38b064a098a084c1eb060200cc2e28053021207443d48d9904da2f1c15741098b8a07ac029807f03720bc413a827b02661c9c0a084d10211047e1c580530c3e189426285630bce17140a184cf178e0b3400b87a9256e4402022c07d002601b4024805f0692047c02285a2823f2c2c0bf88210ba2021403c81d1031e0bac4b4840f1b0a34d400b83d10b8a047c143851e808b026c2db807d015e004c036804900be014c00082fb0692055430a807f05e201140f585c504ea17b4101815d0c3e0b320aec01300fa185403f834900da017c02982f1013601140f582750b8a050c02487fd015e11fc0ae851f002d0116009807d0c2a01fc17887fd01362c2c036804900be014c0578349098a09ec022847f04ea060e28f81b482bb185403f80a50369011602986fd10ea0bcc2578017008a2b1a0aac38b0aa617445b481d1031e0c046c28d3503d6166407690650669026e05787df1f5d01f63e4806d015e017c009809b03d60cd402484c50dfa057403e838b00a60d248888409030601f419284c902a9026e0d7815d1042168c057838b0136187c31280b0813702bc18081af02ba20842d1806d0026017c029800105f601241a4809b0e0e16dc01983e9061e111427484ab07b630d46cc847f216a34c21f4c82109922a1a1edc821015e004c1a483f9081209d4818847e861f01ec02981b907f2102413a90311b66049a13ac0cf04e904ce099859308ae13f20dcc5c500a6106204dc7c90372057441080af00fa01ec009806d00be014c1a4911107ee1004204809b066a0cbc2a8857d08fe115c1c48d1122b603a20dcc0af0602057403e807b002601b402f805300020bec1a487c90b6e44445b484010812156404d8334835f1fbc0aec0af002601b402f838b00a600041a4815d0bde13d40d786fd03d621d44388335065e005c60781cf01aa34d40dc8209081e11941d385a304c72e5409341af82ba184c2a980af06021f7c00082fb16d23ed20aec0490ff60e9c03e807b002601b402f8053069206bc274815d102e1c9c74980cf17ba09a413184ab07fe36120aec01300da01240ae41af835e02bc009806d00be014c18786fd03d612d419a84c5065e30fa187c049035e13ec0578301097a0e2c26485530be2175431284c5032e01ba0d7c06d0092017c6058541035e))) (q (q (ReplayFast.packedGroup 6 0x484841806d120627945f98625163202e40a5863f13be06940f5813513c101b603c837500da03862d880e080f30e9c03c40fd8cea06e2070c625026101b6877891700060bec2bd806d14c6286c80e830d01c206d41928afb01fa3fc2070c91705aa0ddc4d4406d8af60bec48b86d90aea01b46db85b503d628e43388cb90f86415c0608421043d01b636c87990af643bc48b83a70fbe01b4400861f01c2060c0da92b7037103862bd82fb21de1b6431c81af04aa154c101406d922e091436c81210ece391c1d782f503d622ec203884314161c5c02690b7249a077c2fc818e8007000c0368ebd000601b407041318be235a415783ac81c3373466c8e9913f227ec48389dd138e26bc6428f7f01ae408c87782f501c20c32096c5530be240e2001c06d1c0601b414981311b9a474400189e7135a27140718585025712a43df802b82fa3fda001c00300da04c4315802b230e272c44d89b28057000c0368293026218946e691d106ea1f7c0158c65137227440168e11189e290c14c80cd02a100ae001806d09ae04c43128dcd005626ac0fe802d1592100a015d0ef1136000c0368293026218c43128dcd23a20bec175802d13a5000e0368e03052601b46e684d723a204c4095802b025a26cc00189b8825b3f544e5889b143904ae6e689e7135a271407181fd0b66161447e80d7218e1efc58a8586805701b409683a7025600aa0aeca430ec2114a0a8c2a51c6d04ae1b490c3100220145c8875f076604ac2b389d3148607f441989ba82572ddc1648dc3025500ae0988315005617bc6258a0d1362226c4e44131946e27944db889b139d04b61ba816e81c30ddc070407b9c9e091c706830307720772036c2930002173c036848b048a057466c807b01f604b460c828d1ea604c46b390230ec20be44418ae302a2461c2288bff0ffe2bb43cc822682a309f44d689e10b523ec46ff8fdc825b0a4c00085cf02ba3364036807b01f604b430f86310c5e04a410782771ea609c41548e7d028e21bc2f381510bde3a5a13bc0010b9e29144f58a4d04e70d8c17542718002173c66c80fb041e0ae431786311ea6024c44582710fb609dc53f89e884e31ffc3b082710702290c1c9879904e5083e4fd89ff13fa1d8413b412998f2377c08281291b7a1344287412d82ba083c036407b99b2122c0968625041e01ec60c412d8526154c096420fa47a20043af8d4c82bb0dd41d3816f00f3060c0da92b7037219d46be891900f2325c0ae41b9842a06e20e3c161002d05be1498553025a17c431282970656020c400886b075d04b60008a3713ca26dc55d82fb2006313a067c9f913f601744f9406d8526015c15882450002173c067806d19b205bc60c820f025a17bc14681311ea603ec81182970f2e0bd468c866f143a26cc0e38600851b499c146412d80ae033c036816f025a008c098860b0ffe404a107c20f05b21d847278c92825b05bc60c8057019e01b42e780010562091435082d9004604b44f389ad13c205f461842d999b20004107827d230e499c8708f53048e40dc17c88e5207d09f66d9828c82df015c067806d19b20a4c2e78001056205bc2f786150c2601fc144827d004603ec14b8e8b04ea27ac4f38f530f3239f41d4427d819e05bc2f7805700da0c5413e861f050d03ee51b8a3b13ca03ec4fc42878b1e16440f381290a1d09f63058ad1135d05be067805700da0a4c2e7800102de008c2058d6704ea279c4d689df01c636ec73e83ee84eb15d46d98a7f0772187c143420f93ce26b486e89de82df173c18a820f0c3e1db4305816f13f627fc12f89f2841f158c2f381e7240901b61d38183036a1fec192806d07e60fdc18982750a3d01b617483a71a2235e4818820f0bbe10140364079874e01e40ad82d905fe133c1ed41b583061fb4542893106b60b64267801680570e9c016802b150a4adc33a858f03ce158a0c1c6150c262a1403f827d030500b601686150c261fdc03f82f3036900b619287ed06b61a8c016440b852628dc51d89b714161c5c55d857302fa2bfa067c0cf137a26dc0d089b0819f154c7218717079102be46b831280f702bc03d87610ffe1db406789e713c2156423786e8819f36cc067440993d61eec91d4403937626e47fa89ac86430c842b743ab887e36ec190c1df01ba139212bc7df01ba23c418f82990741080e3e1830d05ea0be41bb81df04ae23c207ec671101227a487780fd0406075a0d1cb3d21d5055619386350a12420405c83b30c7e43ac030401b8c6e09540d782fb0f861e6433981a303fe1cc418e832111e21a3c1c9856906520eac43688bd0c66006a07dcf53206e0ee46d98a7f1c1a199c1d780fb0af2055207ec2fb01fa1b6480390ef0f3219cc17c8ae306523a3c07d841686b70e9c1e787fb0712054c54242d581f63db2096cdb3134a187c7b1856281e3012c1ad812d039603c416a440189d2134a1ffc0831d2e1b721fcc67907e30ce406543eb85f60fa605f900687bf189c34b86688197218c186810101950b463a282d10f8502562f881c30ad618848ac901b1bfe025423543dd817e28da1edcd7d0ca50eae74b85530ad610ec7d086dd01050e362f8832b8c4a154c14b84c7012a15ac2ea80b91f12106c2d6430f9cbe36da09ec3bd0d3a04f203bc6710d8e03043cc82eb05f201dc1d443078e860c2c1838613023d) (ReplayFast.packedGroup 6 0xbec0008a41125e45ac02e8553006e17c450b80dd07be070c054801b144d02a6090892f0aea07ac065855f14a502760018a4b13e2270c04e889b13b5027604e80031482270c2df8a5914961b644f882fb000224bc03c8a0517ce162c0718c4f072623f405480c10256019434480d1087611045138af707c615da095c0e302fa3fea068c1290dfa11e432186d68183292c497864b142e0fbc1e4409d8006270c7218a4080071f2400140779c0a19bc0fd837905f603940ba831e80c701844fc404986b23dd2014d025136d000e014800300920d840688a451476248c19387df00c6135c4ea92711d320d5c0fe83a720ea183c53183671442070405c880515722d2c31f81810a121ef434540638052000c024836101a2291451d806306ce288403b8361148a248c48e820713fe2844402880903c60dfa031c245148a0c9c1609075021e0ae452689ff05be129433886750b22165c2e284571ace2d3450881cd03ee2f32024c029137a28ec001804924e2390c01540498052000c1af80d1148a0124510806300ef293433891a10f85018e001835f005226f452282071f762842024c029147626f41ac8a451246000c1608a4d018227fc5f38d591ace01da01fc3cb206100a6001802906c200fc51b804913f63a644ce80630572290c3b08b910c3e461c08788030b2202b42e28e8880c728dc0908715040e28741678a0c809300fc51b80290092000a01fc029000600fc0318e9902560cbc6db8069821e01a406c82df013904ae09586d902420c9c5848f531ace408c09a814b0c56466436982fd04be06720a5cb91143e0b3c0fa413581f6187c09a40fb821e38a42cb85c508ae03ea09ac80507663d22095c2450db20d840908715040e298c7a98d6720460bd4421804d02562c1c1fe412b8466201440083b30ebe019c36080ed08ae308c6238a0680c7000c014803f00920d844838063025627f41078b908257408c2e38121064e1a84095926713ea201405c82cf047607d2095c10f02561d7c3c386a31a2610e43219109228504ae75b82c31a560982031c90700c606d44fe40698b8a29aa031c1210e2a081c4fa82cf13e501261938375079623e483a802b2062298c68986250bd60a0c108875f0ed21d9c3b088050c7e065483b81a5002e23843368135140e14a450f84770a4d00fe0148003007e27e474c80490b320cbc1608e47100d01261b080491472391c3388b61100637ec10983b322862bea024c6d9122e048438a820715f6282c38b8dfb1b7642dc9268063064100fe83a802b14c6286c31a855917222cec0aa8a388053000c1938293005228dc4dc80e3006e00fc01589fa807f0d64071891b133a3d4c6b38be705fa408c18682f505f240b4627887d108621941c9820104820fd430d80090ae6040c21e8d3680570f2c47c8d7920620a0c108806880531b64001803f06ae3a64014802b009201ee1d383cb11f235e48188283042204b4034c16102b6005c542807f0e42149413f404986ae32144e389af189e038c095402b8db20d5c01489b7139e038c0fe858515921efc0158c40807f000c36c835f00d20304024848b00f62c2401f85c306b20bf44dd8671033900fe001835f00d20a4c36c9023018201ec584803f0c62083c7a982fd05d626ec17e8e7d01c640b41c9839a807f0a4c36c902300f620145c8803f06fe26ec17e80e30f32101c71b856f06861f0a024c6d906be01a403d8b0901f6115c18a807b009218ac3188d0d24ce46644d9852f1ea60d64175404980f62e440248359137503ee65c85e2809301ec4028b91007e26ec50780e300922bfa060c3a7025a01e203dc35f040e0b0448e81a30c56499c1fe89b301c62bfc4878359009101a612286d9064e245c4db83590f32102c1038a391c8e19c4581916d1722030415f81a9044900fe8118327092e27f45b08b91057e18c431f400380d2000c000840913d627fc1818a3b1b6618c413a82768007000c4f3806913f60ee451b80011606290c01f8db30c6209d201fd1871b65000e001812100d2000466c86d9005200fc03d89dd1cfa3d4c6b390230f320ea41c981ff19a901ee001812100d2000466c86d9005200fc3ef807b1d3232144e385c718ce2b244788de920da03863e183ab0cf501ee03480010006048466c86d9005200fc07082450db200a481190ef206e0bd418682f9112e21ac441807b0b8e052a070c6251b66038201fc9e513f203ec81b83b914fe15d401f40fb8eda286c31a80fa80d301a452289eb0006000417d815d00f2054426b89d502de07f439c8a4c82bb28ec098c5b1071901b629c80ac80d301a44f3813113a20d4426b8a3712360dd4001812118ca01b40a8816f148605742d88761124a346c10e87bd0cee01041df83c1042e41b41f882f5112e095a098c06913ce01e4036c131146d01a6000806d0db20dd400180690052060c0c7815102de27a40dac76104f5063e3128b1901720bc42f881fa8307000c036806906ea1b64014902321de35a417a830d0b62225c0a5416f950a0c920a8c3a70541052e17d8799080e41b43e1825706ed04c61ba80e080d31b641ba81210fbe279448b89cf05f607f403487670a0a1e74397818080d343bc36c87df05f615ec0fe858505ea319c0bc889707420a54300806904a61e9c54e84930a2101b6000807900060dac12283a706ea)) (q (ReplayFast.packedGroup 6 0x9400d800d0016010c513400b80360094005804710560034021845f0e86290452985f100fa36b44a282b5142d011e005802502fe09244f8800102fe006c520892f00de117c03c824d140a044c11183b5168d002e012801b05ee00341af800b144e009400d807b0ab20172005c82b008e0f5c6a9800a80bb0bdc41580ab0086017452088df0be20f5407c822880f7006c1af82f71056017446f83d51a52103413f8b0a80cb18d42f89081052e02e404181fb10d6075a02fc62b09623daa012c05f004a006c03d806513d2003400d807b143e167c3ca8a39233236cc4fe838d00f1019600d807b00be00943ca800d14c603ec012800d00be000403c8cd90046021457d85a900ca243c50e8db30c6209ca042c0790036008c02f8cd9004a003403d874305ee20ac042870d16d60ad458587fb0bde082c1dc8654810b298c3e18671230e314a032cafb172a16a202fc01b06be0bdc415805d11be0f545ef841280bb1d0c17b882b0f6e04746a58fd0804b02ac00dc7c90006017400d802500dd006e00680030696006c1808761098a200202ec00d00060b9400d8365060219c417d90070669006e006801b06be081c70782b100062474093838b05ca0cd41b9834b089e154417e80a880370194001806f06ca0034262838b066a154400d8033800617c46d98127074e40e200dc07904c500363e480b30132006c00280e1001a00cc5208a4b00ba285a019c01b013202cc00680e101561e54019400d81c20dac006800505ee20ac03c80c10cea09fc5858bfd010a10545d286bb039e017c04b88df021e12148df40339b6e03ec83a838d146e28e427f803281f70e3451b8a39054e2792059c01b0166038617b870d10562dac5858743023a421446f8bb117522eca059c0990036001441580b300de292c50b864b1386294c5ed83c9201a0d6407186710aae17bc07040b3862a026400d80b3018219d42c8858f050e045c0f388df1fa103063a18779248a352c62140b38132006c05585530526030405984a514162aec6dd40e182d2046c3fd4099803601ee41587730e861e6a00dc01b005b1f2404c8003071600b4001806f00f610b2016c00301320f64172806f06960d9401680d5a22a0c02016c00300de0264216838b069600b431281a10aa617c401d833b0b8a11e406a86a3021a164a06ac567103a092c39440998f92000c037809907160b0418082e501aa00ac093834b01c2043c156867501f503860018099071601bc160830105ca0354015812705fa0ae41a5857506e603842458b690aae15545a68d670a2d0386001838b00de0264160830105ca03541a5876106760c544c2872b07a619d42c781e7034e1ec206ac003178a0d2a04cc00306ca02643e48003069601bc18082fb05ca00cc03c81aa813300043e4800306ca0bec037838b06960dcc172809903d60cec22782b1034216bc03c81270f3202a473e87bd07f6180434440a98f8637a483683208133000c172838b06e60c1414980e31c86034403c833b089e0ac40938799218e228c2b78e7d03fe180c134401b90420272001c7c9013202a4001801b192a20841eb88130a4a1d7c0bf87fd127a2fd41048af70a660354059ca37016626e206ac4d701822d4c88e40c1947226ec059c5f1188102a600180b3003702a40018821013a140400d8cd901822912054c003013200862329091104205fc3c28ab500424a5400b409980060264012c82106be009204cc0a9148a27ac17d809901832934338800310421ff404e8ad28153026400dc2b90006006c5848001104205fc3fe809d14c62bdc2808cd9015228741ee87c28153390c2f881af04de02a44f080e113d102a62f881c31d2e390c83683df015204fc50f855f019502a61bc869b0fd20e4c4fe409d966a300c444865880370004001817f1472154c0cb801a8133000c032c4650132424441087850ef6140455a86fd002e1484099888e8037298c51b89e5122e286c36c801a80071f240018a410152027403291f3005623e483a85f1028e2e045134065800629645258a4122d602740548361024224bc060802b018a035450b8069040e289c57b8a5300ca1cac07085ef1a720f4c00b84cf1b5e0852070c6d908ce232c3388de91aae3a5c2b58941087618b42ad40d5925e097c09a8a531aae0b0451340c186c20484497805d04aa17c450b8069040e289c03e8a5311962502054c0031482270c72183590b7e027452c8a4b125e00ac50291f3018a2f9c1af812b0182081c032409d8006296452586d913e20bec000892f0fbe0274090916b0152276c74c81fd0b0a23dc18e88f11592039407040a98006292c04e916b0152048452c86d913e20bec0008a41125e0dac03c8a051cfa04d450b80530282289c57b83e309b637a452986fd10ea052c0ae872b0e621804179869b02aa005c67780d5039e0bd469a80ed1f2505761f283e70f3d052e12282dd1a8e444414485488283014c5028e7d06d60bec52c8a4b148224bc2e281eb14a601947ca87e90e5e1804147815501aa36140a0814b038203b42f78c070cd212343374155963623f4343414b80a60dac09081410f5203b462e8c070bce0edc30f817a826b1b641f787c31bd20eaa054c121000629644f882fb0002290449787df0152276c74c81fd0b0a0c740bc916b00ba06bc478867a8153000c52c86d913e2) (ReplayFast.packedGroup 6 0x1d7c78e80411dca200435884b7080e123c1e482cc80b30024005867d0f2a01d405d86050fce0e4414e85b1165219f46b78058817716c430287e700ea0a74745829716523a644e38b790daa35bc02d84e3224a15ac2b987bd01c60c6c5f68378803f0bd42838b2280130024037800b003e031417b838b02561c0c3a0802b06ca0bec0b780bb098a1b14400817787661d7c03e416f8c4a047e302817681771d040528391206a0c7408f81ed09ea1a7a052c02100921dfc32086750e360c4c3bc8d4880571d0417b838b02561814381803f098a05da00fc2f707161c0c2cc832f0b5e0a4c19d836b06ba2bbc029802b03ca090c052801f08961eba004c00b0cfa002407c8a41125e05848b58ec3140a3c7c0b7807b8fce0a741c880598f2a016c26f84e30cca15ac30f8553009100260058795001201ec197826b00b228e407d8a1b15f6074c05d89e500e31d0403840bb8a123c7c22a8ff1164208da038c3cb004201f41c7875f0e3e02ec400405980f6002417b800b0e060734197826b0f2a1d041c68059022603940ae8071025a2cfc05c832d0afd016630287e702ee0e4402c41cd801201ec197800b03730f2c3ca8741071a01f4010875f2516200426480ba80f7002403d80fb1472002c38187950e8206e401f89e508aa15ec00681038aea008433383b300fa1de433a80fd0206012203ec021191e1c8c390831902120a0c26783a500f900fe1e58163007e230c261903483730dd417b85b91b6e0a4c01689370432402203dc2f700161c0c03d41b582c600fc4619035099611ec224842e80f716c43ca8741071a008403d861f0092179c081c50f09d640d203dc80102ee1d7c2f7807b0e4501ce1af83cb02c64a2c261873c80b3187c024403f879641d401f40498042005628784cf00b1002600a800900720cbc17e80c9022603940ae892d00e6200201cc0cf094e27d200ac7a101f50026005874105ee1c0c33e879500460bf406481130b620e345a68d671ab2024c15482f9110221bc433884700720d7c00481230eee237c21c8014801309142458051001100e6096814b1c1a29fc661803880130bf42ba8245064e17a408e902d0092313c1c98103001208020d9c6250bea2c6405c81fa835f1d0409141ab879641d489683871a1200f420840ab8156065e3f18cff032b17bc07e418f84621e241e6828305b5058e46983d32149000e0018162830b000c28e41838006191a0c0c00308c505f6001828482af000c0ab417980062db20acc00302b105d60018a9082df000c3524169800647c20b0c00319010576001919a82ab000c93e4151800649b20a5c0032419050600191a880e3000c0384135800624aa099c003067d04b600189ee8257000c19e411d8006270208dc00314ad044e0018a5081f7000c51f40f98006297a078c003142903960018a2481c3000c30e40d580062762067c0031405031600183b081832adc18b40838c4a020a05dc61f0a1d013e2dd804e816719d428740af85f62c6c0bc831c81571e241e685aa8153000c702892b20ea27bc17d903718ce2c6c1868179051e0604170409d93ea24744f040998e6617fc3f14097819227fa042c003144a27bc4e0837d0d6633d2041ccff0bea1cac0bb407d8556005a03dc28301f901e62a982d080cb412c25b405d81223cc40e84047869200041038356807f0c448964033871613147e28334805b26dc83a89f880570a4c2f4832e8043056c6bd830a8037142411b400d8b9e074a005c00303e5001659c843301e1000e3e48003001600341b282e5000a05fc2a980211fea0c02002c00305ca0e2c00583d9001a0d9403780ab005a0d2c19a84c5085a3334182800502a205bc06a40058aa200ca001c7c90006002c002817f004a1d0c1d3830b05961a12002c0030086006c002855314c6000c415800d000201f40158a4b144e24bc4f882fb0be21d0c8f3826f205601746ff843f20523be41ba820c8057006c00285530006011c1d387430d0a17bc81c401b800a298c001882b001a00040058a37122e273c50d89e50dc207f417d82bd0f3219cc7d580430e8618dc1c88a4100ba1fec31a83750bde0ffa002c00300560c3c015801b0006001401f85f10aa6397c325856a807f00ac00d8003000a002c3128e99163220041d9875f0e86397c7e88723019e0844596402b803616c40068001000600140058fdb0f2a1f7c584802b149627c44ed8a5305f609540d78c611f2a14b2015c00300361e541c6401b80060014006800b003628e43a180650ee624441d38583037a08f405783888037154c5a1800d8f92006c006800b0e8600ac1d383cb11f200fc3428d1104220a0c0c28fd10ff2237c11f913280cb01945258a4113b6167450280c522d617c42a98fa10d02093c12a8e971cb2161a032c795172601842e3838c8057003400d80bb0016009200dc01b001a20ac00580430e8600ac02e83a7079623e401f86851a2208440c28fd10ff2237c80781b280bb154c531800b00ba292c513892f148214f44ed859d140a031431081fd0be2099c815843f01ca037415e86810bba109202ec00b1726011e531800b1d3201944fa402b801a010c0058307004b3a64011401b81560036001800d192a20841eb88130a4a05fc3fe838b17ea02742998af71f660c12006c003001610b4015806f074e04b41c5400b8f92)))) (q (q (ReplayFast.packedGroup 6 0x173c53e8cff15fa1f9c0e18733006f01ac15188c110de154c01b85310ad637d420e84be8087005c0bf801b0b62003201fc01702fe006c0908009008600fc4fc82bb147500fe2ba8cd902fe000400485f50b62173c05980c914fa2bf491589dd13fa0f7c0e187330e8a01ac14788c1061a032c25f8f930ac2030c2ec4017803609140048157002e04d40bc80fb0226046c00f812d0d9a2c0c17d83c1077e2004317830d015a346c32e86611d2e067433b8338802f048400d803f001204cc0ab800106d6091400b89171c8e28e451d842313ca2c0c17d83bf0766357c793805309aa1aa41734053851e15241d187a4802f048400d800902ae16c42e78d6f002e129c03a860500b2278439982971e4e43bc1bd40178b62173c12281210012005c62480591ade3c9c811805313d243bc6b48379016e242a029c76116062e44735806d0326277a00bc5b11ade173c00581210e0e014c2e280d90c0a1f9c14b839d00b209741bd869b056619bc00b8529155d016630287e7073a3a2c14b80751ade173c005867d001229344f584550646016a01fc00902ae00fc0a581131606046a01fc7a119b200240ab8001007e062406485cf13fa27fc36687611606357c7358f27032500fe06485c680370dac00d817f07ae2fa401f80431552430469c88bf191a005c26687210e5619340054043808603ec08980cf01ca0bf42ac87c30ce202fa021c009008602ec3d0870700a603243d689f480870324692403f87ae3d2200fc1130012046c36680fb02ae05d40ac80ad0301006e0048157064e091401f801f20ea006c62480570ebe010c7234057a02620048cc81a90f760ff40368a1b070a1184184401b8012007c83a8a6320260dd4193848b1e3e09ac00d84a70c0a010c51081fb0ebe3c9c12e82bf051e22cc50f8e8b0d9a12da00dc00914c609ac78f8e47143628ec2118afb1e4e017400d404380ea181439587e7037a05c201fc00b0012055c0bc81130022046c58188010766187c0ae88c3021e069c2cb401f848a002400f8c49019227fc4fc89fd13e62c0c0368b90803f01a401c4009807e002400f80012256041c1aa83050016007c3758009000244ac3b983bd00f62bd43a0894d05161a7c4a8808907d900fe00f8009000244ac1ab401f8086007a015c3cb01d5007e005803f003e0e2c180806f02560024000802b1d32049c3028058805701bc095832f0056081200fc03f14c600241ac800b003e26cc4db89c30c5600241ac811d06ae1c0c17b8741023d007e0058741003e002400083570e060bdc3118122803f0024000803f0016298c3ca805701f2020c00f40578e820d5c38182f715de014c1ae85d714c6034c07d811300ae0dd403085f100b1015e115879505160e3402b40d394c61e5401c808380c201f613581d280c30f2c3a0862300f9015e003881700fe134445f813a8073032401c89f8807f0024000805700160184182835507b200fc02b838b0016018408b800900020c141aa83d9071604ac0af8ec30b850186005805700120004030838b025641d40844061869201bc83a8083024e034c0304117825604262fa84348107043c83a82ad024d015e02b8009027a0d5c17b800b0e060d644e189b7023a0a4c041405780120d24000800b027a0d5c17b81510e06042402b831505da19d42c78591022e471a084c00900020d5c17b870302860424098415184560ada084c1170e82237c0a881090e4615141404131826219d42cb415f879606d20a8c74111be1ed20a1c47108ea10e4461413d8012000483a810f0262002c1a4879506ae17a46db80d3027a03ec48b81d2827b36dc3ca813d071a03e209ecdb70012000419380c903662812069c15f05ee1c0c08786750b2e385c21c852308f614543da875701a606c2098c00105be0d5a004c0430011040e0a89025135d03a62388d7e817703240a189f88167405c13240a78aa60cd407290e31365029661883048093045c28540259cb20352010c44b088e40d4945853f02b609e4074401f83b203e2004c0210012002c0128021003e0e2c037812b0016002437582f70e821b240b7401f8042002c004801f004b3a6403d8126803f007c005402180120094024891701f6002c3ca802103a5012601280fb0016002406489f9003e01ea012c795004a03e409880250016002400f8e9900f6033a012c00b00120124012807b8dd61dcc1de874107861c844a68a9f0d3e29bc200402580920092038c5f50c4a200405c82971d160dba024c00908be002c01082f70dd6020c00fc2f70dd61dcc3a08cb5003e0f0c09e869f093a2f8a010c32f1b6e2bc4149401f8dd61dcc0d740098016002474c801f00de049c3a0838b0256181418080590092008419a86c502ee3022024c5530c4a30ea010c02100920e9481a831909921de405940498092029202cc32700e2154c053404980920bbc33a401f8012002c33e801f01f22904497816123e645ac78f807b0fc5007e0048e9900161e5402c8a3901f6245c4fc89cf0daa3c7c3a0801f03a601c44f28f4308aa15ec3a3821702060bd411a81651435007e51c89cf0daa03ec19785b90b6a00b44f28f4308aa15ec3a38217003d0166004800b00b2050408980d50daa16c45a681350f2a1d040dc838d025a008417d821d23ea15ec8058bf107660bd418682c7055201f444688b710ce) (q (ReplayFast.packedGroup 6 0x6c92085750046245c7238a391476108c4f2880116060bec0d483bf1abe3c9c029873301320b8a011c00902ae091400d802306ea173c6b7802f1e4e408c01a89e921de35a403c40358d9a1d84581804f1cd60efc029402f8012004c00d85b11ade173c0058a4d13d611545a682fb1ad20c34013828f0c121f8c26f80f50029009e1ce87e505361cea00ac4d50c1240d43f1872b09be0d3c332807f0c3e056c00a40238012055c12285cf031203244fe89ff0d9a1d8422a8d6f1e4e39ac029401b8026006c0bf83d7004e008c014c5fb0051008e1ab817f001217d4011918101922bf46b78cff0fce47441c8802f0e6608d443480a717024194703813e805f05fc2fa809714422d6c0a38b80804705fc2fa87e30fce1cac1c880231a220f84807802e804f006c0bf80130012009c1ac89bd136e23ec2fa803523020d1c3108cf319fe1cd44cc8656806b004c02e8182804f091400d817f002600fc02c8917147226dc04c80c91e4e29f44fc828f11a621cc076805d2302286c2ac80351946072c013405d86be2aa41eb81631112436202cc01b02fe004c2fa805901921f9c1c8810311a602d45ad405980360f5c0bf85f50fce0e440118163127a096c86c402382fe17d43f38397004500fe00d817f001228ec4918074803700240ab8327002600fc1ab8e990036018c8c08f272026474402c8e471472108c4e789b71436200431d84950c7a061c31f8d5f00b90166009832700b2015e3b08c0900ad018e01f801b1d32004c004813302ae0c9c03289171c8e018c51c8423139e26dc4008b030c3e06a479381ab072240d43f385ef0162420c53e863f00bb3cc415f819f00b901962ba803f0036004c74c80090266055c1938057045a01867f081aa80af0d5c368876116062004318862f00c23c9c6b78e6b23a2019431f401b8012055c51d801b009300240ab9271026606ac1c88398807f00240ab8013007e1b8c1ac89bd085626ec4db88fb0ec201241b885c2809326dc6898016807f09140048157064e004c01f804923020324793901323a201cc7238a390846286c40080570c7618f4245863f057e017435687bf1abd01ce0099181001247448098f2701920c9c6b78059009f408c3668761172239ac604863100da0a3c31f88b3057e12da024c00902ae00fc005835f0266004c0278a3916060ecc06488c313f2005c03980491b02059a027c03f00160c9c009804f137616fc06481b3002e27f2027c00b048a1b343b08b031a2620041d980c9002e01b446189f300831344074403f80160c9c009800914761c1406481b313fe005c00dc4a71441005e1e5816311861904265847b01d21a0a009c017002604d408980d506ae006c09682fb043a47d419b81a5007e05fc0208a6301ca156457084830f850106009801b025a0bec004801706ae044c01f817f0e8a002c06a811b0022087419b91f5034a1b4407d8135024215d40208375000607bc1c88d1b063e02f4043814c808315d40bf81a5025a0bec005867d0012046c09a8121019e38542d880410bee02bc1ca81c303e20c7c05e83f080830ed409a8353008217cc295847280830ed409a8513051e05ec87084e6807f0d5c06a80090226046c17d821d066e03b4368815702f22004358861f160a057200dc01301f60d8400d817f07ae386401f80e48037005c004801302ae05e40a0880120ea0572009c0170242002400d8013009e1ff40bf8089122e28e451d842313ca273c7a180990e8e0bec8fa80c91abe1d1414f806b066e229445b81a503de0f1c02086b10122351c088846909221e92001c16d07a23444444881b21b232340e7810d084e0aac0df8dd703ce15345be800302a6186403f4089802e006c090804f02fe17d4044809b8fce0e5c1cf87e30e6a02642d885cf0117070c01b40898242013c041c009124605fc03ac5b103a5013e00980091d32055c02789171c8e28e451d842313ca273c7a1880116060bec3a3804103520efc6af86b1042e113404c84f8809f004c027807b0ec2302403a407b93d2274c17d90ef1abe1d1c6b4902300f33cb448540758da21d8458188010c6218bc6b78f271cd601842e7837b00cb01ac79882bf116e0192030c62f0c621d842dd866110b602b417c863f043a2b8c25b404f80260024526892313d6275436a82fb043a47d43a38d5f07820efc10b82f906f20c342838847051e094402780b68037005c00d807500c21e8203ac3d706c241d460d81491a7208fc6468dd280c3006c1eb817f06c2022c06489f5007f16f41a0401b802e0d5c0048157002e3a6419381210036245c7238a391476108c01689cf10022c0c50d863d0c7618fc702821b02223c9c24a86b10922061c6af805c803700240ab801b20ea298c00b81211ade010c793803f00b3129c50f4043801205543dd81da807f408c3688761172230247358631121e272c1bd806b1c0a086c45b8539096d006e0048157002e49c45bc8761160630241d98e1923f9005e090800900360004005867d002e05fc01f813501f6044c08d812d05f61d142d885530be23a5c3e181c307be0fac1fc403f802e05fc00d80010016002401f8917147228ec4f2809905f6357c7938291008617ec74b807880870bec6af817f0132245c793806b115e0a4433e85b50bf6026c06e8078807f00fc1ba801702fe006c2fa80430b62) (ReplayFast.packedGroup 6 0x38c2848004803b001c0048157002a002c06480270042006402a80290039008600c80070012055c00a800b14c603240138055064e47440d9801d0cbe00847939023005e00e402880b910b614e41fe4039811a18c411784371fad00be4d889b30c561592010c9bd142227543dd8a210096201405c845d1e0e18fa00ec6ef00720db40108e2d0976037c60584f10ac600740db8652803300540048157024200645bf801f16fe298c0218023807e129c4f04019802a298c00480c9000e002c0ab8361003227e450d8b5f1fda042c07682391eda22fc23e84cb085e1a6417940198012001c0ab8133002a002c531801900460484064802d005e01064838040805f00240ab801514c600b409080ff06c2001c005813307962d7c7f6810b250208e40c888bf038211f42658345085e14e434a805f140d008e1b086ef00720f2c5af810b2502023c45f8191088e04e409b88711c590066090801500120324003800b02ae091400c802716fe008c51d89e51416286c79382fb21de15ec372901d1abe024c1868891051e0784399818c80470054004800702ae002c064802716fe048400c8245005e00fc4ef86e50045010653192670aca27ca017c01514c600240ab802d8242010a013c327123a31cc04e8ed313f1006600a8009000e055c2f28b7f0032007e51d89e51436004487781d6803300545318009000e17945bf81570192010c25386050022408c04e82971d2e032a00ac01506ae006400a800902ae007c541865f23a2009c017802d13ca282c4db89cf1ac2004483c83ba805b00b401fd0ef0af60142016d0231e4e26b44e2802d13bd00be00c8015004e0da400f8a8323a20024003800b0cfa04cc0ab86a114763af44f589d51ade0bec805857b0e8e13b41d980ab0e56016c48880b703820642013c019004e00a400a8e9913f20024099800703560e443f387e50bde1cac48880fc804f006400f8a83004e0c9c8e88009002a197c003800b1d3204cc0ab81b3005e06ac1c890350fce1d2c4888194805f408c79389af138e27cc016c5391c0a01443188436804f0054024401f8032001c0058015001204cc0ab86ef02d611e43af86bf1006200416b83b30c3e006c1b480450322027c0d68118803711e43778c0d022a165a00cc0151d3200240ab8121000e002c004801f16fe2bc432f80271e4e0064877857b1ac201444fc89cf007e00441d783a31002427c30f801a803327944e289df0a7200640ea8e0503520142013c009147627ac02089d51ade0bec3a38d6920160dec30480b71d160de200fc1210012001c83a802d24e2271c48386e71d6e27cc2d085390aca38143188050802b001c00a82c1000100560048157003e001c005800f16fe009c00a82fb21de15ec027805114161b9401740519e4e35bc028402fa1de09140174051a0460c34796828e809f2ba40b582130ebe0cdc40080ed0d85005679380c9000e003c4f289dd135a35bc81185bf0366013c4ef86e50a72216c21b8631061a0054147404f801e0342013c0070016003c5bf80c90de219f400486a11476172c4f589ff1ade01c417d80270b12065c00a805a803f002400f815680831a4451d401f800e07ac005800f0de203245bf801f1e4e01043728a0b13be27cc8118d6f1ad20d8c186828f0b121ccc0cb404196fe07ac0908245004615ec1b1802f9ac200ba01fd08301321ada017cf27002209741d78052804727944ef8539003202b40ea401f800e002c06481eb0de200243508a3b142227fc2dd80710b12065c33a801b8e560f12009d25d03c21e92008cf2704ba3c7c14740078012004c00d813501f6044c08e811b06b2001c09682fb0022035410e8bf101e603bc00f803501f1007e5c88b4d019a1362008c01b000e04b4009817d023a03ec12280350012044c08d83590d9a03ec0ab817902b2007c5c883c1077e2d34056862b05f2198c4238ae300a200bc25b40078036004c08e80fb006a008c004801b0226046c00580fb02ae04cc0bc81411722344c30f815d035640d400884c9000e0e0c28740238036004c08e80fb004600d6721817e8047091400d800b0012046c08980fb02ae05e40ac801f1722344c1d980f102ba0104461401b8026002400d9241004600d448b8a391476108c4f289cf1e8626dc17d80c90e8e47d46af833701e603bc0f78ac51a3619dc19482910e661f8c26e909e806b004c00d8023007e05fc2fa809b006900fe01a92410012055c74c807b00ae1b443b08b911606173c17d86310c5e0efc6af830d1e4e39ac1474035a4820024526892313d627544de870505f61d1c01a815703a605fa01ac21d066e03bc07991f50daa085c1df84d905ea141c0668f0f018d008e009801b2482002c33e8009048a008c0bf8035122e28e451d842313ca26dc04c82fb0e8a357c793829f05220a3c440803f0402035c194403f8442346c19b80f3098100d600d85b10b9e00d4011817f0bea02643f187e70e6a0e7c1cb808a806b020c011402f866204ba011c00902ae0914009801b2482008c8c085cf005e391c51c8a3b084627944db8a1b1a360bec07b90ef1efe0cdc5b986a701b500be92091810192173c6b7802f1e4e408c01a89e9137646648778d69038a1824485402f801246042e78a4d13d626f43dd8a21169a0bec07b8d6918422b640408336804700240ab82450026))) (q (q (ReplayFast.packedGroup 5 0x70c33783df01cd004e003800d001600140968009023603ec09a81570026298c072815d1ad2408c877880105f21d7c571801501e2238422c8dd1069a048407b8d9b010a1574378814f01a9005607286a1091606147478ff0802700240ab8005001a04b417d80070002002c08d80fb0d4215d400a817d023a408c8778d6905f20bd4571888d003203c40ba86e51e66214c06a80130ebe452c1098bf10666049403688e08033002408e81570002002c09682fb0dde05ac23c804f0ebe3f6435f80d50282384440181e91a8100562ba800902ae001c0068001000a04b408d80fb0d42048400a80f10b7605d4372902321de35a417c884715c6214c02680fb1ad2408c87782f910ca0c34090857504ea006474b80770202301a00cc0cf204604d41fa860303f202a200acaf10015003600280fb001a047401a8009000a03ec006800702fa0c9c08d815720460054072815d167e02e40d18e990c7e05a428440158012001408d80fb001a04740ab9023000e0d64005817d0d4215d400780d50dce005407881750096216c79988b7058e18c47838804802b05ac733801a801b001c0048005023603ec09a8121001a03c42dd801502fe0f5c4ac80e50c4241944708e1f1ba203b40cc869b2182033c0338024802b001407d80090236003407886e502ea048400381572046216c00a80e502ba374459f88e103360de200ac71520ea0502006c0070012001408d80fb0d42002c33e8eb70dde298c072816900be03e404a817e800b001c002817f001a007c005867d002a2a0c2e78021003200740144021800a00340bf8029001a001c00280c902fe17d43f3839102060f447cd878501810056005817f00120a4c0649151002a183200fc01f14c60034002817f00fa032400ac0150051007e0028959000d00660048a7d14c628ec50887bb15fa33fc70f805a801b001c00f8019000a05fc6db85cf019229f40068f27013208d482785530bf621a46fa82590fc500360bf8db70019007e003800512b2298c0bf80c900fa00744fc8a1b21821604050401d82fe032400a4019800a05fc3fe800709160064005867d15e2298c57b85cf019201f453e8f27002a279450d825d1fe217ec2b5806b083e31d200cc00502fe001c00586ef1d6e298c064807d002a27e4162810b014622aa00aca7d0bea2bf467f87e703861ccc5948036800b0014000800706ae24740c187a1000e00140008357123a0d640048047002a298c0ab802d01920102002c01514c600240ab801923a2001400f8a6323a200240ab80231831001600a8a63001200648e880c9000e002c0ab8027004226dc4e78a1b003a282c57d8b331e3e) (ReplayFast.packedGroup 4 0xe2c0958605001204cc037834b001e0034064812700261f9c1c8801506760c540d08c5509020c4c1c3838905a6071a00ac38b060a041472186430251004e000812b001201bc0648127069607ac19d81a106d6063c07e8675078a32840c5400d8de20e2c004834b0ebe05ac659878f0a3232ac19d9105034236f43218645013e179c28781b109920382003c12b123a0812002c00107160024037834b06021d84006800900020014216806f06960c043b08133071604ac003860500260c9c1b487e710060e441d9840f081a34240dd4013871604ac302813306ca30dc0d5400780120004002842d06960c04037838b06e604ac83a8006800b0004037800906960c043b0838b000a00366048334800b0004005838b0256181400683051906049c00283651c86005a002c00102560e2c30280090fce0e7478f806f06960c041b9825d051e0012006c001071604ac302806f00120d2c1b981211e3e003419d8539189616bc3f186310e661cd434d866e801b0004095837300120d2c037838b060201a4003c365002200166b490ef169a0c32000c00501f60034096800b05f619f4009817f00020fa407240018026001407d8001006a0472000c01302fe0014006812d05f6001c000800b0012046c07d813502422bc407885bb02ea1b942f8817304aa)) (q (ReplayFast.packedGroup 3 0xe2c1b9908720da33fc399873500d622bc6ff8442800700140bf8001071600ec000812b0012001c002817f0716002c0e480310005001e00080c4800b00140058009026600041c5806f06960dcc0958007085a003419a84c51812003c1b280110759003e1e5800102561814004875f154200f40528361218234e4015874b0dfd00360048001000e10b41c5812b000a002c037834b001a3df41c8838b02561814007833b03421f8c3958144801f05ac02286a3079e3442006c0090002001c216813307160184095400780020e2c0958605000a0024037834b001a1314197800706ca00cc78f826c801b001400586f10002) (ReplayFast.packedGroup 1 0xa000c3c2817f000204ac00380a10c3e193a001c00b0cfa0004002817f00120d2c095838b0bea000c19a901b065e131419a85530256)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2298459 : (runProg 6 (evenMask 217) (s2298459,get4 s2298459 0) p2298459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h42 h58 h59 h61 h64 h96 h112 h117 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u32 := (R u96 Z1587 96)
  have u106 := (R u42 Z2117 42)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2298459 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z868,Z4087,Z868,Z868⟩,(R u96 Z1628 96),Z2339⟩,⟨⟨(R u7 Z285 7),Z3495,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u117 Z1043 117),Z1789,Z2547⟩,⟨⟨Z496,Z3906,Z496,Z496⟩,(R u57 (R u26 Z1226 26) 57),(R u7 Z1965 7),Z2685⟩,⟨⟨(R u70 Z664 70),Z3988,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2193 u59 59) u171 171),Z2840⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u96 Z3294 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,Z4128,Z913,Z913⟩,(R u1 Z1655 1),Z2383⟩,⟨⟨(R u71 Z311 71),Z3609,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1089 70),Z1828,Z2594⟩,⟨⟨Z527,Z3928,Z527,Z527⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u71 Z2002 71),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4010,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1505 u32 32),(R u42 Z2227 42),(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3328,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z949,(R Z4146 u112 112),Z949,Z949⟩,(R u42 Z1710 42),Z2408⟩,⟨⟨(R u1 Z376 1),Z3670,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1129 7),(R (R Z1876 u5 5) u53 53),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z577,Z3946,Z577,Z577⟩,(R (R Z1371 u89 89) u123 123),Z2038,(R u117 Z2780 117)⟩,⟨⟨Z739,Z4030,Z739,Z739⟩,Z1553,Z2243,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3422,(R u6 Z259 6),(R u6 Z259 6)⟩,Z992,Z1754,Z2440⟩,⟨⟨(R u42 Z434 42),Z3823,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1176,(R u6 Z1923 6),Z2662⟩,⟨⟨Z622,Z3968,Z622,Z622⟩,(R u96 Z1407 96),(R u57 Z2083 57),Z2811⟩,⟨⟨(R u1 Z811 1),Z4067,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1573,Z2311,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3245,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z4104,Z884,Z884⟩,(R u96 Z1633 96),Z2343⟩,⟨⟨(R u7 Z293 7),Z3519,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1057,Z1798,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z504,Z3912,Z504,Z504⟩,(R u57 Z1234 57),(R u7 Z1973 7),Z2690⟩,⟨⟨(R u70 Z673 70),Z3996,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1477 u89 89) u125 125),Z2201,(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u96 Z3303 96),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,(R Z4132 u112 112),Z925,Z925⟩,(R u65 Z1670 65),Z2387⟩,⟨⟨Z315,Z3632,Z315,Z315⟩,(R u70 Z1099 70),Z1835,Z2613⟩,⟨⟨Z538,Z3934,Z538,Z538⟩,Z1328,Z2011,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z706 7),Z4014,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1516,Z2231,Z2890⟩⟩,⟨⟨⟨Z141,Z3372,Z141,Z141⟩,⟨(R Z972 u148 148),Z4151,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1725,Z2422⟩,⟨⟨(R u1 Z386 1),Z3696,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1142 71),(R u117 Z1886 117),Z2650⟩,⟨⟨Z586,Z3952,Z586,Z586⟩,Z1375,(R Z2059 u112 112),(R u117 Z2784 117)⟩,⟨⟨(R Z760 u32 32),Z4036,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1559 u32 32),Z2269,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3441,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1001,Z1768,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3866,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u96 Z1191 96),(R u70 Z1938 70),Z2667⟩,⟨⟨Z633,Z3974,Z633,Z633⟩,Z1411,(R u42 Z2135 42),Z2815⟩,⟨⟨(R u65 Z830 65),Z4071,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1579,(R Z2326 u125 125),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3258 u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z897 u90 90),Z4109,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u96 Z1637 96),Z2353⟩,⟨⟨(R u7 Z297 7),Z3550,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1067 6),Z1806,(R u122 Z2578 122)⟩,⟨⟨Z512,Z3920,Z512,Z512⟩,(R u26 Z1274 26),(R u7 Z1978 7),Z2694⟩,⟨⟨(R u70 Z679 70),(R Z4000 u112 112),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,(R (R Z2219 u105 105) u123 123),Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3317,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z4137,Z931,Z931⟩,Z1693,Z2392⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3642,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1105,Z1846,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z553 u140 140),Z3938,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1339,Z2019,Z2766⟩,⟨⟨(R u71 Z721 71),Z4020,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1532 u90 90),(R u42 Z2235 42),Z2906⟩⟩,⟨⟨⟨Z164,Z3378,Z164,Z164⟩,⟨(R Z976 u148 148),Z4156,(R Z976 u148 148),(R Z976 u148 148)⟩,(R Z1743 u106 106),(R Z2429 u112 112)⟩,⟨⟨(R u65 Z405 65),Z3756,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),(R u117 Z1895 117),Z2654⟩,⟨⟨(R Z602 u5 5),Z3960,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1384,(R u57 (R u42 Z2067 42) 57),(R u117 Z2788 117)⟩,⟨⟨(R u96 Z777 96),Z4041,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1564 96),Z2276,(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3469,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1009,Z1774,(R u57 Z2490 57)⟩,⟨⟨Z478,Z3897,Z478,Z478⟩,(R u96 Z1200 96),(R u70 Z1946 70),Z2677⟩,⟨⟨(R u6 Z642 6),Z3978,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1421,(R (R (R u42 Z2142 42) u58 58) u170 170),(R Z2832 u53 53)⟩,⟨⟨(R u26 Z847 26),Z4076,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u96 Z1616 96),(R u42 Z2330 42),(R u122 Z3197 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3262 u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z903,Z4123,Z903,Z903⟩,(R u1 Z1644 1),(R (R Z2377 u106 106) u112 112)⟩,⟨⟨(R u71 Z303 71),Z3602,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1074 6),(R Z1824 u164 164),(R u122 Z2584 122)⟩,⟨⟨Z521,(R Z3924 u112 112),Z521,Z521⟩,(R u26 Z1283 26),(R u71 Z1994 71),Z2699⟩,⟨⟨(R u7 Z691 7),Z4004,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,Z2223,Z2863⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3321,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z939,(R Z4141 u112 112),Z939,Z939⟩,Z1699,Z2396⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3661,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1120 7),Z1850,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z560,Z3942,Z560,Z560⟩,(R (R Z1347 u59 59) u155 155),Z2028,Z2771⟩,⟨⟨(R u71 Z729 71),Z4025,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1547,(R u42 Z2239 42),Z2910⟩⟩,⟨⟨⟨Z190,Z3385,Z190,Z190⟩,⟨Z984,Z4164,Z984,Z984⟩,Z1748,(R Z2433 u112 112)⟩,⟨⟨(R u42 Z425 42),Z3773,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u71 Z1156 71),(R u6 Z1912 6),Z2658⟩,⟨⟨Z613,(R Z3964 u112 112),Z613,Z613⟩,(R u26 Z1391 26),(R u57 Z2076 57),Z2793⟩,⟨⟨(R u1 Z798 1),Z4046,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1569 96),(R (R Z2301 u61 61) u173 173),(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3473,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1035,Z1780,(R u57 Z2503 57)⟩,⟨⟨Z487,Z3902,Z487,Z487⟩,Z1212,(R u70 Z1951 70),Z2681⟩,⟨⟨(R u6 Z650 6),Z3982,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1431,Z2183,(R u117 Z2836 117)⟩,⟨⟨(R u26 Z856 26),(R Z4082 u112 112),(R u26 Z856 26),(R u26 Z856 26)⟩,(R u96 Z1623 96),(R u42 Z2334 42),(R u122 Z3203 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z872,Z4088,Z872,Z872⟩,(R u96 Z1629 96),(R u42 Z2340 42)⟩,⟨⟨(R u7 Z286 7),Z3501,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u117 Z1045 117),Z1794,Z2548⟩,⟨⟨Z500,Z3909,Z500,Z500⟩,(R u57 Z1229 57),(R u7 Z1967 7),Z2686⟩,⟨⟨(R u70 Z667 70),Z3991,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1462,(R (R Z2194 u59 59) u171 171),Z2841⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3295,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z916,Z4129,Z916,Z916⟩,(R u1 Z1656 1),Z2384⟩,⟨⟨(R u71 Z312 71),Z3610,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1091 70),Z1830,Z2606⟩,⟨⟨Z528,Z3931,Z528,Z528⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u71 Z2003 71),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4011,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1509 96),Z2228,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3351,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,Z4147,Z950,Z950⟩,Z1716,Z2419⟩,⟨⟨(R u1 Z379 1),Z3689,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1130 7),Z1879,Z2647⟩,⟨⟨Z578,Z3949,Z578,Z578⟩,(R (R Z1372 u89 89) u123 123),Z2040,(R u117 Z2781 117)⟩,⟨⟨Z743,Z4031,Z743,Z743⟩,(R Z1555 u32 32),Z2257,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3424,(R u6 Z260 6),(R u6 Z260 6)⟩,Z998,Z1758,Z2444⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3824,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R Z1184 u32 32),(R u6 Z1924 6),Z2663⟩,⟨⟨Z625,Z3971,Z625,Z625⟩,(R u96 Z1408 96),(R u42 Z2122 42),Z2812⟩,⟨⟨(R Z814 u145 145),Z4068,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1575,Z2317,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3246,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z892 u90 90),(R Z4105 u112 112),(R Z892 u90 90),(R Z892 u90 90)⟩,(R u96 Z1634 96),Z2345⟩,⟨⟨(R u7 Z294 7),Z3524,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u6 Z1060 6),Z1799,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z506,Z3915,Z506,Z506⟩,(R u57 Z1235 57),(R u7 Z1974 7),Z2691⟩,⟨⟨(R u70 Z674 70),Z3997,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1478 u125 125),Z2203,(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u96 Z3305 96),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,Z4133,Z926,Z926⟩,(R u65 Z1673 65),Z2388⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3633,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1100 70),Z1839,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z550 u140 140),Z3935,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1333,Z2013,Z2753⟩,⟨⟨(R u71 Z714 71),Z4015,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1517,Z2232,Z2893⟩⟩,⟨⟨⟨Z161,Z3373,Z161,Z161⟩,⟨(R Z973 u148 148),Z4152,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1731,Z2424⟩,⟨⟨(R Z391 u137 137),Z3743,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1144 71),Z1889,Z2651⟩,⟨⟨Z590,Z3955,Z590,Z590⟩,(R u26 Z1377 26),(R Z2061 u112 112),(R u117 Z2785 117)⟩,⟨⟨(R Z763 u32 32),Z4038,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1561 96),(R (R Z2270 u106 106) u112 112),(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3443,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1002,Z1769,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3868,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R u96 Z1194 96),(R u70 Z1940 70),Z2674⟩,⟨⟨(R u6 Z635 6),Z3975,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1418 96),(R (R (R u42 Z2138 42) u58 58) u170 170),Z2823⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4073,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1586,(R (R Z2327 u105 105) u125 125),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3259 u123 123) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z4110,Z898,Z898⟩,(R u96 Z1638 96),Z2363⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3583,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1069 6),Z1812,Z2579⟩,⟨⟨Z513,Z3921,Z513,Z513⟩,(R u26 Z1275 26),(R u71 Z1988 71),Z2695⟩,⟨⟨Z682,Z4001,Z682,Z682⟩,(R u26 Z1486 26),(R (R Z2220 u105 105) u123 123),Z2857⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3318,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z933,Z4138,Z933,Z933⟩,(R u42 Z1695 42),Z2393⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3644,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1110,Z1847,Z2627⟩,⟨⟨Z554,Z3939,Z554,Z554⟩,(R (R Z1344 u59 59) u155 155),Z2022,Z2767⟩,⟨⟨(R u71 Z723 71),Z4022,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,(R u42 Z2236 42),Z2907⟩⟩,⟨⟨⟨Z187,Z3380,Z187,Z187⟩,⟨(R Z977 u148 148),Z4157,(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1744 u106 106),(R Z2430 u112 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3757,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1152 71),(R Z1900 u69 69),Z2655⟩,⟨⟨Z609,Z3961,Z609,Z609⟩,Z1385,(R u57 (R u42 Z2070 42) 57),Z2790⟩,⟨⟨(R Z787 u112 112),Z4042,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1565 96),Z2283,(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3470,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R Z1027 u5 5) u53 53),Z1775,(R u57 Z2496 57)⟩,⟨⟨Z480,Z3898,Z480,Z480⟩,Z1202,(R u70 Z1947 70),Z2678⟩,⟨⟨(R u6 Z644 6),Z3979,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1425 u90 90),(R (R (R u42 Z2143 42) u58 58) u170 170),(R u117 Z2833 117)⟩,⟨⟨Z849,Z4078,Z849,Z849⟩,(R u96 Z1620 96),Z2331,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3263 u123 123) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,(R Z4124 u112 112),Z905,Z905⟩,(R u1 Z1647 1),(R (R Z2378 u106 106) u112 112)⟩,⟨⟨(R u71 Z308 71),Z3603,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1076 6),(R Z1825 u164 164),(R u122 Z2585 122)⟩,⟨⟨Z522,Z3925,Z522,Z522⟩,(R u26 Z1286 26),(R u71 Z1997 71),(R u117 Z2729 117)⟩,⟨⟨(R u7 Z694 7),Z4007,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1491,(R u42 Z2224 42),Z2871⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3323,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,(R Z4143 u112 112),Z942,Z942⟩,(R u42 Z1701 42),Z2399⟩,⟨⟨Z368,Z3663,Z368,Z368⟩,(R u7 Z1124 7),Z1851,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z574,Z3943,Z574,Z574⟩,(R (R Z1348 u59 59) u155 155),Z2033,(R Z2776 u53 53)⟩,⟨⟨(R u71 Z730 71),Z4026,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1549,Z2240,Z2911⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3386,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z986,Z4165,Z986,Z986⟩,Z1749,Z2436⟩,⟨⟨(R u42 Z428 42),Z3810,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1158,(R u6 Z1918 6),Z2659⟩,⟨⟨Z616,Z3965,Z616,Z616⟩,Z1395,(R u57 Z2078 57),Z2794⟩,⟨⟨(R u1 Z802 1),Z4047,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1570 96),(R (R Z2302 u61 61) u173 173),Z3095⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3488,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u117 Z1037 117),Z1783,(R Z2511 u53 53)⟩,⟨⟨Z490,Z3903,Z490,Z490⟩,(R u57 (R u26 Z1220 26) 57),Z1952,Z2682⟩,⟨⟨(R u6 Z651 6),Z3985,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1450 u61 61) u157 157),Z2188,Z2837⟩,⟨⟨Z858,Z4083,Z858,Z858⟩,(R u96 Z1624 96),(R u42 Z2335 42),(R Z3208 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z875,Z4089,Z875,Z875⟩,(R u96 Z1631 96),(R u42 Z2341 42)⟩,⟨⟨(R u7 Z287 7),Z3505,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u117 Z1048 117),Z1795,Z2551⟩,⟨⟨Z501,Z3910,Z501,Z501⟩,(R u57 Z1231 57),(R u7 Z1968 7),Z2687⟩,⟨⟨(R u70 Z668 70),Z3992,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,(R (R Z2195 u59 59) u171 171),(R u117 Z2843 117)⟩⟩,⟨⟨⟨Z35,(R u96 Z3297 96),Z35,Z35⟩,⟨Z919,Z4130,Z919,Z919⟩,(R u1 Z1659 1),Z2385⟩,⟨⟨(R u71 Z313 71),Z3611,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1093 70),Z1833,Z2607⟩,⟨⟨Z532,Z3932,Z532,Z532⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u71 Z2004 71),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 Z703 7),Z4012,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1510 96),Z2229,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3352,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z4149,Z951,Z951⟩,Z1720,Z2420⟩,⟨⟨(R u1 Z382 1),Z3690,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1132 u151 151),(R u117 Z1881 117),Z2648⟩,⟨⟨Z579,Z3950,Z579,Z579⟩,(R Z1373 u123 123),Z2043,(R u117 Z2782 117)⟩,⟨⟨Z746,Z4033,Z746,Z746⟩,(R Z1557 u32 32),Z2258,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3425,(R u6 Z261 6),(R u6 Z261 6)⟩,Z999,Z1760,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3825,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R Z1187 u32 32),(R u6 Z1925 6),Z2664⟩,⟨⟨(R Z627 u69 69),Z3972,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,(R u42 Z2124 42),Z2813⟩,⟨⟨(R u65 Z821 65),(R Z4069 u112 112),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3247,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z895 u90 90),Z4106,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u96 Z1635 96),(R u42 Z2346 42)⟩,⟨⟨(R u7 Z295 7),Z3545,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1063 6),Z1800,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z507,Z3916,Z507,Z507⟩,(R u26 Z1271 26),(R u7 Z1976 7),Z2692⟩,⟨⟨(R u70 Z676 70),Z3998,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1479 u89 89) u125 125),Z2214,(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u96 Z3308 96),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z4134,Z928,Z928⟩,(R u65 Z1679 65),Z2389⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3635,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1102 70),Z1842,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z551 u140 140),Z3936,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1334,Z2016,Z2764⟩,⟨⟨(R u71 Z717 71),Z4017,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1522 96),Z2233,Z2896⟩⟩,⟨⟨⟨Z162,Z3375,Z162,Z162⟩,⟨(R Z974 u148 148),Z4154,(R Z974 u148 148),(R Z974 u148 148)⟩,(R Z1741 u106 106),Z2425⟩,⟨⟨(R u65 Z396 65),Z3750,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),(R u117 Z1890 117),Z2652⟩,⟨⟨Z599,Z3956,Z599,Z599⟩,(R u26 Z1378 26),(R Z2062 u112 112),(R u117 Z2786 117)⟩,⟨⟨(R u96 Z768 96),Z4039,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1562 96),(R (R Z2272 u106 106) u112 112),Z3052⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3445,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1003,Z1772,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z474,Z3895,Z474,Z474⟩,Z1196,(R u70 Z1941 70),Z2675⟩,⟨⟨(R u6 Z638 6),Z3976,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1419 96),(R (R (R u42 Z2140 42) u58 58) u170 170),Z2824⟩,⟨⟨Z845,Z4074,Z845,Z845⟩,(R u96 Z1614 96),(R (R Z2328 u105 105) u125 125),(R u122 Z3195 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3260 u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z900,Z4111,Z900,Z900⟩,(R u96 Z1639 96),Z2365⟩,⟨⟨(R u71 Z301 71),Z3585,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1071 6),(R Z1820 u164 164),(R u122 Z2581 122)⟩,⟨⟨Z516,Z3922,Z516,Z516⟩,(R u26 Z1277 26),(R u71 Z1991 71),Z2697⟩,⟨⟨Z686,Z4002,Z686,Z686⟩,(R u26 Z1487 26),(R Z2221 u123 123),Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3319,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,Z4139,Z935,Z935⟩,Z1696,Z2394⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3645,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1116 7),Z1848,Z2630⟩,⟨⟨Z557,Z3940,Z557,Z557⟩,(R (R Z1345 u59 59) u155 155),Z2023,Z2768⟩,⟨⟨(R u71 Z726 71),Z4023,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1545,(R u42 Z2237 42),Z2908⟩⟩,⟨⟨⟨Z188,Z3382,Z188,Z188⟩,⟨Z979,Z4162,Z979,Z979⟩,(R Z1745 u106 106),(R Z2431 u112 112)⟩,⟨⟨Z421,Z3767,Z421,Z421⟩,(R u71 Z1153 71),Z1905,Z2656⟩,⟨⟨Z610,Z3962,Z610,Z610⟩,(R u26 Z1389 26),(R u57 (R u42 Z2072 42) 57),Z2791⟩,⟨⟨Z792,Z4044,Z792,Z792⟩,(R u96 Z1566 96),(R (R Z2297 u61 61) u173 173),(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3471,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1028 u5 5) u53 53),Z1777,(R u57 Z2497 57)⟩,⟨⟨Z481,Z3900,Z481,Z481⟩,(R u96 Z1204 96),(R u70 Z1949 70),Z2679⟩,⟨⟨(R u6 Z647 6),Z3980,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,Z2170,(R u117 Z2834 117)⟩,⟨⟨Z852,Z4080,Z852,Z852⟩,(R u96 Z1621 96),Z2332,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3291,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,Z4125,Z907,Z907⟩,(R u1 Z1649 1),(R (R Z2381 u106 106) u112 112)⟩,⟨⟨(R u71 Z309 71),Z3606,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1077 6),Z1826,(R u122 Z2587 122)⟩,⟨⟨Z525,Z3926,Z525,Z525⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u71 Z1999 71),(R u117 Z2736 117)⟩,⟨⟨(R u7 Z695 7),Z4008,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u26 Z1499 26),(R u42 Z2225 42),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3325,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,(R Z4144 u112 112),Z945,Z945⟩,(R u42 Z1704 42),Z2401⟩,⟨⟨(R u1 Z370 1),Z3665,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1126 7),Z1852,(R Z2643 u113 113)⟩,⟨⟨Z575,Z3944,Z575,Z575⟩,Z1365,Z2034,(R Z2777 u53 53)⟩,⟨⟨(R u71 Z732 71),Z4028,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1550,Z2241,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3388,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z987,Z4166,Z987,Z987⟩,Z1751,Z2437⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3816,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,Z1163,(R u6 Z1920 6),Z2660⟩,⟨⟨Z618,Z3966,Z618,Z618⟩,(R Z1400 u32 32),(R u57 Z2080 57),Z2805⟩,⟨⟨(R u1 Z804 1),Z4063,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1571,Z2304,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3489,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u117 Z1039 117),Z1784,Z2541⟩,⟨⟨Z493,Z3904,Z493,Z493⟩,(R u57 (R u26 Z1223 26) 57),Z1958,Z2683⟩,⟨⟨(R u6 Z653 6),Z3986,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2191 u59 59) u171 171),Z2838⟩,⟨⟨(R u26 Z860 26),Z4084,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u96 Z1626 96),(R u42 Z2336 42),Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z878,Z4103,Z878,Z878⟩,(R u96 Z1632 96),(R u42 Z2342 42)⟩,⟨⟨(R u7 Z292 7),Z3517,(R u7 Z292 7),(R u7 Z292 7)⟩,(R Z1051 u69 69),Z1797,Z2560⟩,⟨⟨Z503,Z3911,Z503,Z503⟩,(R u57 Z1232 57),(R u7 Z1971 7),Z2689⟩,⟨⟨(R u70 Z670 70),Z3995,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2196 u59 59) u171 171),(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u96 Z3299 96),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z921,Z4131,Z921,Z921⟩,(R Z1661 u161 161),Z2386⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3613,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1097 70),Z1834,Z2610⟩,⟨⟨Z537,Z3933,Z537,Z537⟩,Z1322,Z2005,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z704 7),Z4013,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1511 96),Z2230,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3353,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z957,Z4150,Z957,Z957⟩,Z1722,Z2421⟩,⟨⟨(R u1 Z383 1),Z3694,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1139 71),(R u117 Z1884 117),Z2649⟩,⟨⟨Z580,Z3951,Z580,Z580⟩,(R (R Z1374 u89 89) u123 123),Z2049,(R u117 Z2783 117)⟩,⟨⟨Z752,Z4034,Z752,Z752⟩,(R Z1558 u32 32),Z2259,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3427,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1000,Z1763,(R Z2457 u176 176)⟩,⟨⟨Z448,Z3854,Z448,Z448⟩,(R Z1189 u32 32),(R u70 Z1935 70),Z2665⟩,⟨⟨(R Z628 u69 69),Z3973,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1410,(R u42 Z2126 42),Z2814⟩,⟨⟨(R u65 Z824 65),Z4070,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1578,(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3257,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z896 u90 90),Z4107,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u96 Z1636 96),(R u42 Z2348 42)⟩,⟨⟨(R u7 Z296 7),Z3546,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1065 6),Z1803,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z510,Z3919,Z510,Z510⟩,(R u26 Z1272 26),(R u7 Z1977 7),Z2693⟩,⟨⟨(R u70 Z677 70),(R Z3999 u112 112),(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3311 u112 112),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,Z4136,Z929,Z929⟩,(R (R Z1687 u105 105) u113 113),Z2390⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3641,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1103 70),Z1845,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z552 u140 140),Z3937,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1336,Z2017,Z2765⟩,⟨⟨(R u71 Z720 71),Z4018,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1523 96),(R u42 Z2234 42),Z2903⟩⟩,⟨⟨⟨Z163,Z3376,Z163,Z163⟩,⟨(R Z975 u148 148),Z4155,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1742,Z2427⟩,⟨⟨(R u65 Z399 65),Z3754,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),(R u117 Z1892 117),Z2653⟩,⟨⟨(R Z601 u5 5),Z3959,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1379 26),(R Z2063 u112 112),(R u117 Z2787 117)⟩,⟨⟨(R u96 Z771 96),(R Z4040 u112 112),(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1563 96),(R (R Z2275 u106 106) u112 112),(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3446,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1004,Z1773,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z477,Z3896,Z477,Z477⟩,(R u96 Z1198 96),(R u70 Z1944 70),Z2676⟩,⟨⟨(R u6 Z641 6),Z3977,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1420 96),(R (R (R u42 Z2141 42) u58 58) u170 170),(R Z2829 u53 53)⟩,⟨⟨Z846,Z4075,Z846,Z846⟩,(R u96 Z1615 96),Z2329,(R u122 Z3196 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3261 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z4112,Z902,Z902⟩,Z1640,(R (R Z2376 u106 106) u112 112)⟩,⟨⟨(R u71 Z302 71),Z3598,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1073 6),(R Z1823 u164 164),(R u122 Z2582 122)⟩,⟨⟨Z519,(R Z3923 u112 112),Z519,Z519⟩,(R u26 Z1281 26),(R u71 Z1993 71),Z2698⟩,⟨⟨(R u7 Z688 7),Z4003,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u26 Z1488 26),(R (R Z2222 u105 105) u123 123),Z2862⟩⟩,⟨⟨⟨Z88,Z3320,Z88,Z88⟩,⟨Z937,(R Z4140 u112 112),Z937,Z937⟩,(R u42 Z1698 42),Z2395⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3651,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1118 7),Z1849,Z2639⟩,⟨⟨Z558,Z3941,Z558,Z558⟩,(R (R Z1346 u59 59) u155 155),Z2025,Z2770⟩,⟨⟨(R u71 Z727 71),(R Z4024 u112 112),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1546,(R u42 Z2238 42),Z2909⟩⟩,⟨⟨⟨Z189,Z3384,Z189,Z189⟩,⟨Z983,Z4163,Z983,Z983⟩,Z1746,(R Z2432 u112 112)⟩,⟨⟨(R u26 Z424 26),Z3769,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u71 Z1155 71),(R u6 Z1909 6),Z2657⟩,⟨⟨Z612,(R Z3963 u112 112),Z612,Z612⟩,(R u26 Z1390 26),(R u57 (R u42 Z2074 42) 57),Z2792⟩,⟨⟨(R u1 Z795 1),Z4045,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1567 96),(R (R Z2299 u61 61) u173 173),(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3472,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u117 Z1034 117),Z1778,(R u57 Z2502 57)⟩,⟨⟨Z484,Z3901,Z484,Z484⟩,(R u96 Z1207 96),(R u70 Z1950 70),Z2680⟩,⟨⟨(R u6 Z648 6),Z3981,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1430,Z2181,(R u117 Z2835 117)⟩,⟨⟨(R u26 Z854 26),Z4081,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u96 Z1622 96),Z2333,(R u122 Z3201 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3292,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z4126,Z911,Z911⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨(R u71 Z310 71),Z3608,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1086 70),Z1827,(R Z2590 u113 113)⟩,⟨⟨Z526,Z3927,Z526,Z526⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u71 Z2000 71),(R u117 Z2742 117)⟩,⟨⟨(R u7 Z697 7),Z4009,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u26 Z1500 26),(R u42 Z2226 42),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3327,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,(R Z4145 u112 112),Z947,Z947⟩,(R u42 Z1707 42),Z2404⟩,⟨⟨(R u1 Z373 1),Z3666,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1127 7),(R (R Z1875 u5 5) u53 53),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z576,Z3945,Z576,Z576⟩,(R (R Z1370 u89 89) u123 123),Z2035,(R Z2778 u53 53)⟩,⟨⟨Z735,Z4029,Z735,Z735⟩,Z1552,Z2242,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3390,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z990,Z4167,Z990,Z990⟩,Z1752,Z2439⟩,⟨⟨(R u26 Z433 26),Z3817,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1170,(R u6 Z1921 6),Z2661⟩,⟨⟨Z619,Z3967,Z619,Z619⟩,(R u96 Z1406 96),(R u57 Z2081 57),Z2806⟩,⟨⟨(R u1 Z808 1),Z4065,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1572,Z2306,Z3158⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3491,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1041,Z1786,Z2544⟩,⟨⟨Z495,Z3905,Z495,Z495⟩,(R u57 (R u26 Z1225 26) 57),(R u7 Z1962 7),Z2684⟩,⟨⟨(R u70 Z661 70),Z3987,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1453 u61 61) u157 157),(R Z2192 u171 171),Z2839⟩,⟨⟨(R u26 Z863 26),Z4086,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u96 Z1627 96),Z2337,Z3231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2298459 ok2298459)
