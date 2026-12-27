import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1071985919098699946) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 3482023) (lf 1351717) (lf 1351717)) (lf 102816351084699) (lf 121510330785941)) (node (node (lf 9961593105864873607174) (lf 136904768684216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335525) (lf 16912523388) (lf 101716168335525) (lf 101716168335525)) (lf 12685090977) (lf 136903761928345)) (node (node (lf 47830433718291) (lf 3162383) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 15704662122) (lf 16040452263) (lf 16040452263)) (lf 127007083520195) (lf 122610245099727)) (node (node (lf 981871590655615122) (lf 3277117) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015777091763) (lf 119859250413626) (lf 105015777091763) (lf 105015777091763)) (lf 14832771277) (lf 13208364209916567371814))) (node (node (node (lf 73733) (lf 69826438291535) (lf 73733) (lf 73733)) (node (lf 125906229469349) (lf 3219847) (lf 125906229469349) (lf 125906229469349)) (lf 12685107373) (lf 103366625961301253300994070)) (node (node (lf 1187977) (lf 2072796) (lf 1187977) (lf 1187977)) (node (lf 58827026554915) (lf 12483354682) (lf 58827026554915) (lf 58827026554915)) (lf 14161584323) (lf 121510733439179)) (node (node (lf 118209782145171) (lf 3522841) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187619) (lf 125354526933016) (lf 3557187619) (lf 3557187619)) (lf 99135754527523827993837576) (lf 53332555735073)) (node (node (lf 14832607389) (lf 3539273) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136281) (lf 138551887888456) (lf 66524279136281) (lf 66524279136281)) (lf 14966972619) (lf 1908841))) (node (node (node (lf 1630343) (lf 140203773452495) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 1187845) (lf 56628540203047) (lf 56628540203047)) (lf 1564735) (lf 999917878962077846)) (node (node (lf 12013723795) (lf 140203706269886) (lf 12013723795) (lf 12013723795)) (node (lf 1053944579064422562) (lf 15704580202) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926090784102505085681668) (lf 68725718605901)) (node (node (lf 119307280507029) (lf 3260711) (lf 119307280507029) (lf 119307280507029)) (node (lf 6863008549520194945170) (lf 128654135607336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8560262142083443769480) (lf 15369789635)) (node (node (lf 12819095707) (lf 3408215) (lf 12819095707) (lf 12819095707)) (node (lf 12416622761) (lf 136353804124246) (lf 12416622761) (lf 12416622761)) (lf 1728595) (lf 15638257865))) (node (node (node (lf 9887797121271134814212) (lf 811059) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486285992611741450374) (lf 14228168788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17114325151) (lf 66526426865737)) (node (node (lf 86321931657363) (lf 3350935) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 12483436602) (lf 3288719399) (lf 3288719399)) (lf 8412670172895966150788) (lf 1135028616763703452)) (node (node (lf 1269787) (lf 3424565) (lf 1269787) (lf 1269787)) (node (lf 846777897163571364) (lf 139650057355316) (lf 846777897163571364) (lf 846777897163571364)) (lf 129207314768067) (lf 128108474425541)) (node (node (lf 2617548835) (lf 3424613) (lf 2617548835) (lf 2617548835)) (node (lf 67624193450011) (lf 126459138850916) (lf 67624193450011) (lf 67624193450011)) (lf 14430134419) (lf 1925227)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389484621) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 3473779) (lf 29140078370853) (lf 29140078370853)) (lf 846779546229620890) (lf 121510330671253)) (node (node (lf 1302663) (lf 8389615675) (lf 1302663) (lf 1302663)) (node (lf 128105521160359) (lf 1187847) (lf 128105521160359) (lf 128105521160359)) (lf 104466222612640) (lf 1117012018962432152)) (node (node (lf 47832446984211) (lf 3326223) (lf 47832446984211) (lf 47832446984211)) (node (lf 1369121227842879504) (lf 16912621692) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 118211393151171) (lf 140202699612319)) (node (node (lf 1946378261) (lf 3195205) (lf 1946378261) (lf 1946378261)) (node (lf 105015642742935) (lf 128655343566906) (lf 105015642742935) (lf 105015642742935)) (lf 5436465227) (lf 131407277777123))) (node (node (node (lf 1122437) (lf 16040943823) (lf 1122437) (lf 1122437)) (node (lf 8412526037914533249156) (lf 3408255) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 103916399665309) (lf 12617996332616565440534)) (node (node (lf 1204243) (lf 16980345020) (lf 1204243) (lf 1204243)) (node (lf 10994736874783114616866) (lf 14228185172) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235342531) (lf 999920078253867210)) (node (node (lf 7896026202252887867526) (lf 3277083) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691405331) (lf 138548666662936) (lf 3691405331) (lf 3691405331)) (lf 119310502125765) (lf 1859683)) (node (node (lf 2214846487) (lf 3260747) (lf 2214846487) (lf 2214846487)) (node (lf 66524279021593) (lf 14227865684) (lf 66524279021593) (lf 66524279021593)) (lf 16040845519) (lf 66527500755017))) (node (node (node (lf 79791760605864921497911300) (lf 16040927409) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 10201636888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705583) (lf 48934106603593)) (node (node (lf 7748434236364146507923) (lf 8389599329) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 401453) (lf 16912539772) (lf 401453) (lf 401453)) (lf 117111478853827) (lf 53332555767837)) (node (node (lf 119309428007063) (lf 3506473) (lf 119309428007063) (lf 119309428007063)) (node (lf 29140480991253) (lf 100067638165556) (lf 29140480991253) (lf 29140480991253)) (lf 58829979639883) (lf 15504007331)) (node (node (lf 14966841503) (lf 3539287) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280873) (lf 125358956118106) (lf 136901614280873) (lf 136901614280873)) (lf 5704933395) (lf 128108608430249))) (node (node (node (lf 1286277) (lf 1859763) (lf 1286277) (lf 1286277)) (node (lf 31338833174565) (lf 14630821978) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866543) (lf 53332287234073)) (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243499) (lf 14228267092) (lf 4228243499) (lf 4228243499)) (lf 56629748359235) (lf 53332690034775)) (node (node (lf 50031738707987) (lf 3359031) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 117659958689846) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053962173398212802) (lf 127558718603428)) (node (node (lf 3422871587) (lf 3359079) (lf 3422871587) (lf 3422871587)) (node (lf 94905178124558541550665754) (lf 139653278580836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1744981) (lf 7181459531)))) (node (node (node (node (lf 1204359) (lf 1639368545190641708) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 3375481) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 33539064504349) (lf 990909030104334484)) (node (node (lf 1695903) (lf 8255266907) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 10201653272) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1597507) (lf 104576584825608357357961290)) (node (node (lf 84023517546408279781031942) (lf 3162391) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1450159) (lf 98966247473176) (lf 1450159) (lf 1450159)) (lf 7896134315035445444742) (lf 1004422578034032798)) (node (node (lf 10537361557) (lf 3211591) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552431766) (lf 116561655005256) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731143) (lf 128108608413863))) (node (node (node (lf 1105927) (lf 16040911023) (lf 1105927) (lf 1105927)) (node (lf 25841275035683) (lf 3539327) (lf 25841275035683) (lf 25841275035683)) (lf 12685058221) (lf 122610110881943)) (node (node (lf 5570207763) (lf 8523735103) (lf 5570207763) (lf 5570207763)) (node (lf 129204227498147) (lf 14630838362) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 999919527894007962)) (node (node (lf 31338296188951) (lf 3277089) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550840499) (lf 102265856147496) (lf 12550840499) (lf 12550840499)) (lf 128107668906183) (lf 6778806307)) (node (node (lf 4228112407) (lf 3342673) (lf 4228112407) (lf 4228112407)) (node (lf 101717107974297) (lf 136353669906516) (lf 101717107974297) (lf 101717107974297)) (lf 53331750395977) (lf 66527500738601))) (node (node (node (lf 7379454313395251101828) (lf 130857454665904) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 12080685108) (lf 100617059377319) (lf 100617059377319)) (lf 12819325111) (lf 66526963769431)) (node (node (lf 46732801122323) (lf 3195139) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 10201735192) (lf 11879686315) (lf 11879686315)) (lf 125908377182403) (lf 139103053766869)) (node (node (lf 101715094446217) (lf 3260715) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363464596172608782356) (lf 117659824472116) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410416455883) (lf 1876069)) (node (node (lf 53328528777241) (lf 3490139) (lf 53328528777241) (lf 53328528777241)) (node (lf 16711622809) (lf 138553095848026) (lf 16711622809) (lf 16711622809)) (lf 6107586627) (lf 136904835899593))) (node (node (node (lf 1679517) (lf 8121032793) (lf 1679517) (lf 1679517)) (node (lf 31338833158153) (lf 15301910628) (lf 31338833158153) (lf 31338833158153)) (lf 9371806279240076607646) (lf 136903762043093)) (node (node (lf 117110136316053) (lf 3211529) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 14630920282) (lf 11879702699) (lf 11879702699)) (lf 56630687883331) (lf 69825498701911)) (node (node (lf 120407194837147) (lf 3506487) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307680279) (lf 126456051843126) (lf 34638307680279) (lf 34638307680279)) (lf 5436448837) (lf 127558718357668)) (node (node (lf 12013838499) (lf 3506535) (lf 12013838499) (lf 12013838499)) (node (lf 105016045559979) (lf 139653412798566) (lf 105016045559979) (lf 105016045559979)) (lf 51132995510293) (lf 131407411962059)))) (node (node (node (node (lf 1597587) (lf 61030076833871) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 3473785) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810925) (lf 52232641470487)) (node (node (lf 139273) (lf 1024123) (lf 139273) (lf 139273)) (node (lf 8560118009301034107016) (lf 12080701492) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644342851) (lf 104576584825607806998102042)) (node (node (lf 100615985504407) (lf 3375385) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450153) (lf 116558433779736) (lf 1450153) (lf 1450153)) (lf 8486466157489704943750) (lf 6510338141)) (node (node (lf 12684894365) (lf 3375433) (lf 12684894365) (lf 12684894365)) (node (lf 31339772813337) (lf 125357748158536) (lf 31339772813337) (lf 31339772813337)) (lf 14027448519) (lf 1071984270166999206))) (node (node (node (lf 581639) (lf 131407411994831) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 1105925) (lf 56628003282983) (lf 56628003282983)) (lf 16980091037) (lf 122609976533143)) (node (node (lf 10134659219) (lf 17114710238) (lf 10134659219) (lf 10134659219)) (node (lf 129205167055019) (lf 15301927012) (lf 129205167055019) (lf 129205167055019)) (lf 46734412161093) (lf 53332555816989)) (node (node (lf 84628054252200188107210760) (lf 3178789) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12282388643) (lf 119858042454056) (lf 12282388643) (lf 12282388643)) (lf 8560262142083443769540) (lf 7181459523)) (node (node (lf 10805829783) (lf 3473749) (lf 10805829783) (lf 10805829783)) (node (lf 16711622839) (lf 14362083414) (lf 16711622839) (lf 16711622839)) (lf 14027448525) (lf 136904835916005))) (node (node (node (lf 237573) (lf 1007715) (lf 237573) (lf 237573)) (node (lf 127005338427555) (lf 12483338298) (lf 127005338427555) (lf 127005338427555)) (lf 12819292335) (lf 66526426882073)) (node (node (lf 46732801187861) (lf 3260675) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 12080783412) (lf 12685025453) (lf 12685025453)) (lf 125908377247941) (lf 139103053717709)) (node (node (lf 7969822190145161576596) (lf 3260721) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973740197) (lf 126455917625396) (lf 101716973740197) (lf 101716973740197)) (lf 129207314784459) (lf 7047258149)) (node (node (lf 10805829785) (lf 3490145) (lf 10805829785) (lf 10805829785)) (node (lf 34638710399003) (lf 15704342624) (lf 34638710399003) (lf 34638710399003)) (lf 14295916739) (lf 16712016041))) (node (node (node (lf 385041) (lf 16712007896) (lf 385041) (lf 385041)) (node (lf 89464347826474012186542088) (lf 15704563818) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12819308721) (lf 136903762043033)) (node (node (lf 7822230220957683957892) (lf 3244301) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 15302008932) (lf 11745452199) (lf 11745452199)) (lf 98531217821732469624815622) (lf 69825364451415)) (node (node (lf 120407194820755) (lf 3391803) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579666835947542) (lf 139650191573046) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027432139) (lf 61029942616103)) (node (node (lf 15235080355) (lf 3441003) (lf 15235080355) (lf 15235080355)) (node (lf 103916399583387) (lf 138555109113976) (lf 103916399583387) (lf 103916399583387)) (lf 12544200348022960848916) (lf 130857656139978))))) (node (node (node (node (node (lf 286725) (lf 8389484645) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 3359091) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844221098) (lf 121510599237829)) (node (node (lf 1302673) (lf 8523849851) (lf 1302673) (lf 1302673)) (node (lf 128104447402149) (lf 17046683653) (lf 128104447402149) (lf 128104447402149)) (lf 12685025441) (lf 1117012018962530504)) (node (node (lf 30238650343447) (lf 3211535) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 16643981329) (lf 16040583343) (lf 16040583343)) (lf 118211393167559) (lf 140202699612375)) (node (node (lf 981886983818403986) (lf 3350935) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101717107957927) (lf 12483035194) (lf 101717107957927) (lf 101717107957927)) (lf 14832738501) (lf 13208337187768711561254))) (node (node (node (lf 172037) (lf 69826438291503) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 3416479) (lf 125906229502117) (lf 125906229502117)) (lf 12685107357) (lf 12617996333166656897046)) (node (node (lf 1319057) (lf 2072764) (lf 1319057) (lf 1319057)) (node (lf 58827831894059) (lf 13422362631) (lf 58827831894059) (lf 58827831894059)) (lf 15235326147) (lf 121510733373595)) (node (node (lf 118209782210711) (lf 3162395) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187603) (lf 126454038577176) (lf 3557187603) (lf 3557187603)) (lf 99135754527527676485877768) (lf 6510321697)) (node (node (lf 8117414157133615939732) (lf 3162443) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339638497305) (lf 139651399532616) (lf 31339638497305) (lf 31339638497305)) (lf 16040714443) (lf 66527500755045))) (node (node (node (lf 1122313) (lf 140203773452463) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 1089553) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148527) (lf 999917328870719638)) (node (node (lf 14161207443) (lf 8523849849) (lf 14161207443) (lf 14161207443)) (node (lf 368683) (lf 16643981319) (lf 368683) (lf 368683)) (lf 97926681079912863791333380) (lf 68725718605853)) (node (node (lf 88520954929289) (lf 3375401) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 136350717116456) (lf 1482805) (lf 1482805)) (lf 8560262142083443753096) (lf 15369789603)) (node (node (lf 14966579355) (lf 3424599) (lf 14966579355) (lf 14966579355)) (node (lf 12416622745) (lf 138552827412566) (lf 12416622745) (lf 12416622745)) (lf 5839167571) (lf 15638257833))) (node (node (node (lf 1286289) (lf 679987) (lf 1286289) (lf 1286289)) (node (lf 8486322024707362447494) (lf 14362001413) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 105015911309487) (lf 48933972287513)) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 13422362641) (lf 4228259887) (lf 4228259887)) (lf 8412670172896167501956) (lf 1135028616763637916)) (node (node (lf 32437673631771) (lf 3473717) (lf 32437673631771) (lf 32437673631771)) (node (lf 846777897163571348) (lf 102266795671606) (lf 846777897163571348) (lf 846777897163571348)) (lf 981897982156300482) (lf 128108474425509)) (node (node (lf 2885984291) (lf 3457381) (lf 2885984291) (lf 2885984291)) (node (lf 32439015923739) (lf 128658162139236) (lf 32439015923739) (lf 32439015923739)) (lf 14698569923) (lf 8255299691)))) (node (node (node (node (lf 1204357) (lf 8389484589) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 3506547) (lf 55528357437477) (lf 55528357437477)) (lf 855786745484361882) (lf 990910679573217476)) (node (node (lf 1433735) (lf 8523833451) (lf 1433735) (lf 1433735)) (node (lf 101716705222821) (lf 1105937) (lf 101716705222821) (lf 101716705222821)) (lf 104466222547104) (lf 1117012018828214424)) (node (node (lf 47832447049751) (lf 3178773) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702701) (lf 17046683665) (lf 11879702701) (lf 11879702701)) (lf 127007486173379) (lf 140202699579599)) (node (node (lf 2214830101) (lf 3227973) (lf 2214830101) (lf 2214830101)) (node (lf 855785096552530086) (lf 136351925076026) (lf 855785096552530086) (lf 855785096552530086)) (lf 5436465223) (lf 128108608643271))) (node (node (node (lf 1220741) (lf 16040943791) (lf 1220741) (lf 1220741)) (node (lf 8412526040113556504708) (lf 3441023) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021045) (lf 119311441748167)) (node (node (lf 1543675923) (lf 16980345020) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 14362001415) (lf 102816082665643) (lf 102816082665643)) (lf 14161633475) (lf 999920078253867162)) (node (node (lf 7896026205551489900678) (lf 3440927) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959840803) (lf 139648178307096) (lf 3959840803) (lf 3959840803)) (lf 128106595147973) (lf 6913040483)) (node (node (lf 2080595991) (lf 3342667) (lf 2080595991) (lf 2080595991)) (node (lf 11511308765289750265880) (lf 125358553464916) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 8781650092566125297862) (lf 66527500754985))) (node (node (node (lf 110512261243017) (lf 15638077617) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 11274616837) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705567) (lf 66526426882133)) (node (node (lf 1220629) (lf 211114689265784) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 17046683655) (lf 4094009381) (lf 4094009381)) (lf 125907571876035) (lf 68725718556749)) (node (node (lf 88520954912905) (lf 3522857) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339638464533) (lf 102266661453876) (lf 31339638464533) (lf 31339638464533)) (lf 58829979607107) (lf 15772442819)) (node (node (lf 8191210140627843104918) (lf 3359067) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614280857) (lf 126458467762266) (lf 136901614280857) (lf 136901614280857)) (lf 6107619411) (lf 16712016101))) (node (node (node (lf 1417349) (lf 1728691) (lf 1417349) (lf 1417349)) (node (lf 22542605918217) (lf 786437) (lf 22542605918217) (lf 22542605918217)) (lf 140200551866527) (lf 66526963769369)) (node (node (lf 117110136283283) (lf 3547567) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 14362001425) (lf 4228243495) (lf 4228243495)) (lf 47834058006599) (lf 53332690034767)) (node (node (lf 10404224882845128286226) (lf 3408183) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 119858981978166) (lf 1499191) (lf 1499191)) (lf 1679437) (lf 1044961022799544484)) (node (node (lf 87650737709102135901454371) (lf 3408231) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 94905178115550791936065562) (lf 128658296356966) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 48933972369477) (lf 7181459499)))) (node (node (node (node (lf 1335431) (lf 1639378441197944876) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 3408249) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860085) (lf 990910679573102740)) (node (node (lf 1695919) (lf 8255266875) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 11274616839) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4765294659) (lf 104576584825608357357961242)) (node (node (lf 87421443301523) (lf 3211543) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879686313) (lf 100065759117336) (lf 11879686313) (lf 11879686313)) (lf 8486430125394151096454) (lf 1144036915530088606)) (node (node (lf 12684861595) (lf 3227975) (lf 12684861595) (lf 12684861595)) (node (lf 855784546461073558) (lf 117661166649416) (lf 855784546461073558) (lf 855784546461073558)) (lf 7449862223) (lf 131407143526599))) (node (node (node (lf 73735) (lf 17114718415) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 3211649) (lf 30239321546787) (lf 30239321546787)) (lf 12685058205) (lf 119311441649815)) (node (node (lf 1812127763) (lf 8523604031) (lf 1812127763) (lf 1812127763)) (node (lf 129205167038635) (lf 786439) (lf 129205167038635) (lf 129205167038635)) (lf 46734143692867) (lf 1810525)) (node (node (lf 48930482233367) (lf 3391779) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170915) (lf 109962437656616) (lf 12148170915) (lf 12148170915)) (lf 119311039013061) (lf 7181492323)) (node (node (lf 6375596055) (lf 3375445) (lf 6375596055) (lf 6375596055)) (node (lf 136901614297269) (lf 138552693194836) (lf 136901614297269) (lf 136901614297269)) (lf 12396576851988690042896) (lf 57731139051561))) (node (node (node (lf 237585) (lf 15973613744) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 12214255621) (lf 127005338443943) (lf 127005338443943)) (lf 12819325103) (lf 53332287348761)) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 11274616849) (lf 11611234469) (lf 11611234469)) (lf 117111747322053) (lf 121510733455517)) (node (node (lf 119309428007061) (lf 3309867) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363446580124630417428) (lf 119858847760436) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206509478091) (lf 6778806341)) (node (node (lf 10625473221738958618640) (lf 3318163) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 136901614182553) (lf 139652607492186) (lf 136901614182553) (lf 136901614182553)) (lf 6107586579) (lf 136904835899561))) (node (node (node (lf 1679533) (lf 8120901689) (lf 1679533) (lf 1679533)) (node (lf 89462576903014139050622984) (lf 15435874309) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12819341497) (lf 119311441764505)) (node (node (lf 117110136348821) (lf 3227913) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 786449) (lf 11879702695) (lf 11879702695)) (lf 56630687948871) (lf 53332690001951)) (node (node (lf 102814874558611) (lf 3522871) (lf 102814874558611) (lf 102814874558611)) (node (lf 30239992635415) (lf 128655075131446) (lf 30239992635415) (lf 30239992635415)) (lf 663629) (lf 1892455)) (node (node (lf 15235063971) (lf 3539303) (lf 15235063971) (lf 15235063971)) (node (lf 105016045559963) (lf 136355146301546) (lf 105016045559963) (lf 105016045559963)) (lf 12544200349672429731908) (lf 131407411962027)))) (node (node (node (node (lf 1597603) (lf 61030076833839) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 3506553) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810909) (lf 47834326425623)) (node (node (lf 270353) (lf 1024093) (lf 270353) (lf 270353)) (node (lf 1400875) (lf 12214255623) (lf 1400875) (lf 1400875)) (lf 6644392003) (lf 122610379350227)) (node (node (lf 118208171548823) (lf 3408153) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466419) (lf 117657945423896) (lf 1466419) (lf 1466419)) (lf 1646665) (lf 6510338129)) (node (node (lf 14832378013) (lf 3408201) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136309) (lf 126457259802696) (lf 66524279136309) (lf 66524279136309)) (lf 14966989007) (lf 1044962122311188646))) (node (node (node (lf 1122439) (lf 131407411994799) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 1089543) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971885) (lf 999917878962176198)) (node (node (lf 10403094675) (lf 17114710206) (lf 10403094675) (lf 10403094675)) (node (lf 129205167022243) (lf 15435874311) (lf 129205167022243) (lf 129205167022243)) (lf 55530505183301) (lf 51133398294605)) (node (node (lf 84628054252200188107194376) (lf 3162407) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12282388627) (lf 11275075624) (lf 12282388627) (lf 12282388627)) (lf 7969930299079227113608) (lf 7181459491)) (node (node (lf 12819112095) (lf 3490133) (lf 12819112095) (lf 12819112095)) (node (lf 101717107875993) (lf 125358687682646) (lf 101717107875993) (lf 101717107875993)) (lf 14027448521) (lf 128108608659657))) (node (node (node (lf 368645) (lf 1007699) (lf 368645) (lf 368645)) (node (lf 127005875298467) (lf 13422362629) (lf 127005875298467) (lf 127005875298467)) (lf 12819292319) (lf 53332287332425)) (node (node (lf 83417800140907063963435012) (lf 3285391) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 12214255633) (lf 12684992677) (lf 12684992677)) (lf 7822338331541218279556) (lf 139103053717661)) (node (node (lf 7969822186296669536392) (lf 3309873) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103915996995733) (lf 128654940913716) (lf 103915996995733) (lf 103915996995733)) (lf 120410416439491) (lf 57731139018789)) (node (node (lf 10805813401) (lf 3514795) (lf 10805813401) (lf 10805813401)) (node (lf 33539064487963) (lf 16643981408) (lf 33539064487963) (lf 33539064487963)) (lf 14295916691) (lf 15638012073))) (node (node (node (lf 647185) (lf 16712007864) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582280) (lf 16643981317) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12819308705) (lf 136903762026697)) (node (node (lf 7822230220957885309060) (lf 3260685) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226795) (lf 15435874321) (lf 12819226795) (lf 12819226795)) (lf 98531217821735768159698950) (lf 52232909938719)) (node (node (lf 120409073901723) (lf 3440955) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437233557518980268054) (lf 109963645616186) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 13758980293) (lf 57731273252903)) (node (node (lf 12013887651) (lf 3244397) (lf 12013887651) (lf 12013887651)) (node (lf 105015911276715) (lf 139654620758136) (lf 105015911276715) (lf 105015911276715)) (lf 12544200349672429617172) (lf 130857656139946))))) (node (node (node (node (node (lf 548869) (lf 7181475917) (lf 548869) (lf 548869)) (node (lf 55528088969251) (lf 3391859) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844221082) (lf 121510599237781)) (node (node (lf 1433745) (lf 8389615723) (lf 1433745) (lf 1433745)) (node (lf 101716705222823) (lf 17046741118) (lf 101716705222823) (lf 101716705222823)) (lf 855787295642878112) (lf 977398781112287384)) (node (node (lf 47830836387863) (lf 3244303) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 16644186232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486189767) (lf 122610245099679)) (node (node (lf 1286173) (lf 3547567) (lf 1286173) (lf 1286173)) (node (lf 101717107859607) (lf 125356808634426) (lf 101717107859607) (lf 101717107859607)) (lf 990906280989769924) (lf 13208364209916567142438))) (node (node (node (lf 303109) (lf 16040943847) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 3359103) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16980091067) (lf 12617969311018801217558)) (node (node (lf 1450129) (lf 16980345020) (lf 1450129) (lf 1450129)) (node (lf 58827831861283) (lf 13422878792) (lf 58827831861283) (lf 58827831861283)) (lf 13624729795) (lf 122610245066907)) (node (node (lf 6715326495144419672198) (lf 3195163) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959873587) (lf 128653061865496) (lf 3959873587) (lf 3959873587)) (lf 99135754527527676485861384) (lf 6510223393)) (node (node (lf 1302559) (lf 3195211) (lf 1302559) (lf 1302559)) (node (lf 66524279119913) (lf 117661971955796) (lf 66524279119913) (lf 66524279119913)) (lf 14966972615) (lf 57731273498697))) (node (node (node (lf 40134926082057) (lf 9372022478413690945710) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 1187973) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 34638576148511) (lf 1777753)) (node (node (lf 12013756563) (lf 8523849825) (lf 12013756563) (lf 12013756563)) (node (lf 3288703013) (lf 16644104312) (lf 3288703013) (lf 3288703013)) (lf 97926681115943859833552900) (lf 53332555767885)) (node (node (lf 119307817394327) (lf 3408169) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339638579237) (lf 138549740404776) (lf 31339638579237) (lf 31339638579237)) (lf 1663051) (lf 15772475619)) (node (node (lf 12819095703) (lf 3473751) (lf 12819095703) (lf 12819095703)) (node (lf 16711622837) (lf 139652339056726) (lf 16711622837) (lf 16711622837)) (lf 6107603027) (lf 136904835915977))) (node (node (node (lf 1417361) (lf 1666398938913718322) (lf 1417361) (lf 1417361)) (node (lf 8486322024707295297670) (lf 14362386518) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309471) (lf 66526426865689)) (node (node (lf 117108257235091) (lf 3449251) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 13422960712) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 1135028616360984732)) (node (node (lf 50031738724379) (lf 3506485) (lf 50031738724379) (lf 50031738724379)) (node (lf 828761849185206420) (lf 109963377180726) (lf 828761849185206420) (lf 828761849185206420)) (lf 1053955576194228418) (lf 128108474179749)) (node (node (lf 6644080675) (lf 3506533) (lf 6644080675) (lf 6644080675)) (node (lf 67623924883483) (lf 136354743648356) (lf 67623924883483) (lf 67623924883483)) (lf 14698569875) (lf 7449960523)))) (node (node (node (node (lf 1335429) (lf 8389435469) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 3539315) (lf 55528894308389) (lf 55528894308389)) (lf 1548349) (lf 990910679573217428)) (node (node (lf 1695879) (lf 8523833435) (lf 1695879) (lf 1695879)) (node (lf 128104984289445) (lf 1187975) (lf 128104984289445) (lf 128104984289445)) (lf 104465954111648) (lf 1794139)) (node (node (lf 84022336846697872777953286) (lf 3227925) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702697) (lf 17046839422) (lf 11879702697) (lf 11879702697)) (lf 127008023044291) (lf 140202699579551)) (node (node (lf 4093878293) (lf 3342661) (lf 4093878293) (lf 4093878293)) (node (lf 855785096552530070) (lf 138550948364346) (lf 855785096552530070) (lf 855785096552530070)) (lf 5302214727) (lf 131407277777095))) (node (node (node (lf 1351813) (lf 17114718439) (lf 1351813) (lf 1351813)) (node (lf 8412526040113757855876) (lf 3473791) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021037) (lf 119311441748119)) (node (node (lf 1812111379) (lf 2089087) (lf 1812111379) (lf 1812111379)) (node (lf 129204361732267) (lf 14362402902) (lf 129204361732267) (lf 129204361732267)) (lf 15235375299) (lf 999920078253801626)) (node (node (lf 7896026205551422750854) (lf 3178785) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959840787) (lf 98967321215016) (lf 3959840787) (lf 3959840787)) (lf 119311039013063) (lf 7181475939)) (node (node (lf 4228112411) (lf 3359055) (lf 4228112411) (lf 4228112411)) (node (lf 12416639157) (lf 126458065109076) (lf 12416639157) (lf 12416639157)) (lf 1712209) (lf 57731273269289))) (node (node (node (lf 6198790635083801870468) (lf 15973810384) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707747) (lf 11275378728) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672815) (lf 48934106603545)) (node (node (lf 29138736029715) (lf 3162371) (lf 29138736029715) (lf 29138736029715)) (node (lf 368677) (lf 17046757502) (lf 368677) (lf 368677)) (lf 117111747289283) (lf 68725718556701)) (node (node (lf 101715631349909) (lf 3162411) (lf 101715631349909) (lf 101715631349909)) (node (lf 93089501971846011145191444) (lf 109963242962996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 12175256455500821782594) (lf 15772442787)) (node (node (lf 1318945) (lf 3391835) (lf 1318945) (lf 1318945)) (node (lf 12416524441) (lf 128657491050586) (lf 12416524441) (lf 12416524441)) (lf 5839151171) (lf 15638241481))) (node (node (node (lf 1679493) (lf 15168323762) (lf 1679493) (lf 1679493)) (node (lf 57727649128487) (lf 1089632) (lf 57727649128487) (lf 57727649128487)) (lf 140200551833775) (lf 66526426767385)) (node (node (lf 99516339658901) (lf 3383707) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 14362484822) (lf 7449468967) (lf 7449468967)) (lf 56630151028807) (lf 69825498701915)) (node (node (lf 10404368998033204142098) (lf 3424567) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638441930775) (lf 12214599734) (lf 34638441930775) (lf 34638441930775)) (lf 5167996997) (lf 1044961022799544484)) (node (node (lf 11208532131) (lf 3424615) (lf 11208532131) (lf 11208532131)) (node (lf 94905178124557991190806554) (lf 136354877866086) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 46734814781461) (lf 7181262891)))) (node (node (node (node (lf 1597575) (lf 1957999) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 3424633) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860077) (lf 1761367)) (node (node (lf 927837191354318982) (lf 8255135803) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118005452542083208) (lf 11275395112) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033730115) (lf 104576584825608357357895706)) (node (node (lf 100615582834835) (lf 3227927) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686313) (lf 102264782405656) (lf 11879686313) (lf 11879686313)) (lf 8486466154191170060422) (lf 1144036915530023070)) (node (node (lf 14832345243) (lf 3260743) (lf 14832345243) (lf 14832345243)) (node (lf 1515577) (lf 119860189937736) (lf 1515577) (lf 1515577)) (lf 100949364644900102929465414) (lf 131407143297191))) (node (node (node (lf 188423) (lf 17114718383) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 3277185) (lf 56627600613411) (lf 56627600613411)) (lf 16980091061) (lf 122609976631447)) (node (node (lf 3422740499) (lf 14093884496544365527102) (lf 3422740499) (lf 3422740499)) (node (lf 102816082649251) (lf 1106016) (lf 102816082649251) (lf 102816082649251)) (lf 55530236715075) (lf 53332555817045)) (node (node (lf 48932092846103) (lf 3457315) (lf 48932092846103) (lf 48932092846103)) (node (lf 12148170899) (lf 116559507521576) (lf 12148170899) (lf 12148170899)) (lf 128107132035269) (lf 6913024067)) (node (node (lf 86441664369572614550798358) (lf 3391829) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416639145) (lf 139652204838996) (lf 12416639145) (lf 12416639145)) (lf 12396644407632502292496) (lf 66527500509225))) (node (node (node (lf 368657) (lf 130857454665904) (lf 368657) (lf 368657)) (node (lf 127005875314855) (lf 12214902838) (lf 127005875314855) (lf 127005875314855)) (lf 12819325087) (lf 66526426882121)) (node (node (lf 46731190542357) (lf 3227907) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 11275477032) (lf 12684992683) (lf 12684992683)) (lf 125907840344261) (lf 139103053766861)) (node (node (lf 6789122479188201341064) (lf 3178801) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464594523139899412) (lf 12080382004) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410282221763) (lf 6778806309)) (node (node (lf 10625756950164884652048) (lf 3408225) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9150418326558640242840) (lf 15301640288) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14430150867) (lf 128108474212521))) (node (node (node (lf 918828892453732484) (lf 1693419987324829752) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678582308) (lf 15436128358) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12819341489) (lf 136903762043081)) (node (node (lf 6641530511650192507012) (lf 3178765) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 1187936) (lf 12819243183) (lf 12819243183)) (lf 98530627489893313900199942) (lf 69825498701903)) (node (node (lf 120409073885339) (lf 3211577) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 136351656640566) (lf 34638307581975) (lf 34638307581975)) (lf 630853) (lf 57731273482311)) (node (node (lf 11476983971) (lf 3359083) (lf 11476983971) (lf 11476983971)) (node (lf 103916399648939) (lf 138554169589866) (lf 103916399648939) (lf 103916399648939)) (lf 12544200349672429731860) (lf 131407411765419)))) (node (node (node (node (lf 873787397950718084) (lf 69826438324303) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 3539321) (lf 99517413531813) (lf 99517413531813)) (lf 11658900734477227884572) (lf 52232641372183)) (node (node (lf 401425) (lf 1024061) (lf 401425) (lf 401425)) (node (lf 58826892337187) (lf 12214919222) (lf 58826892337187) (lf 58826892337187)) (lf 13356277955) (lf 122610379350219)) (node (node (lf 118209782161559) (lf 3473689) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421747) (lf 119856968712216) (lf 3691421747) (lf 3691421747)) (lf 99135754527527676485877828) (lf 6510338081)) (node (node (lf 12684861589) (lf 3457353) (lf 12684861589) (lf 12684861589)) (node (lf 31339772715033) (lf 128656283091016) (lf 31339772715033) (lf 31339772715033)) (lf 16040730831) (lf 1071984270166769830))) (node (node (node (lf 1237127) (lf 140203773485263) (lf 1237127) (lf 1237127)) (node (lf 30239724199971) (lf 1106053) (lf 30239724199971) (lf 30239724199971)) (lf 139100905971869) (lf 999917878962176150)) (node (node (lf 14161191059) (lf 17114579134) (lf 14161191059) (lf 14161191059)) (node (lf 837765199746654370) (lf 15436144742) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042054213) (lf 68725718605909)) (node (node (lf 88520954929301) (lf 3211559) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824099) (lf 125355600674856) (lf 12550824099) (lf 12550824099)) (lf 8560226109437932765320) (lf 15504023779)) (node (node (lf 14966595743) (lf 3539285) (lf 14966595743) (lf 14966595743)) (node (lf 136901614297257) (lf 126458199326806) (lf 136901614297257) (lf 136901614297257)) (lf 14027432137) (lf 128108608659625))) (node (node (node (lf 630789) (lf 1007667) (lf 630789) (lf 630789)) (node (lf 127005875364007) (lf 13422862408) (lf 127005875364007) (lf 127005875364007)) (lf 17114325175) (lf 66526963769429)) (node (node (lf 83418980732527781374738436) (lf 3293443) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 846773498580123812) (lf 12215001142) (lf 846773498580123812) (lf 846773498580123812)) (lf 8412634141899923931268) (lf 1135028616763703500)) (node (node (lf 7969822190145161576584) (lf 3375413) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447573) (lf 136351522422836) (lf 103916265447573) (lf 103916265447573)) (lf 129206509461699) (lf 6778560549)) (node (node (lf 725166411895472272) (lf 3375461) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 33539064422427) (lf 16912449632) (lf 33539064422427) (lf 33539064422427)) (lf 14698602707) (lf 136904835670185))) (node (node (node (lf 647199) (lf 16711876792) (lf 647199) (lf 647199)) (node (lf 89464347826477860678565896) (lf 16644087928) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12819243169) (lf 119311307448473)) (node (node (lf 1237015) (lf 3293453) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 15436226662) (lf 16040452267) (lf 16040452267)) (lf 113812943986883) (lf 69825364418639)) (node (node (lf 120409073868947) (lf 3522875) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579666835849238) (lf 116560715481146) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832738507) (lf 56631493189671)) (node (node (lf 15235113123) (lf 3342701) (lf 15235113123) (lf 15235113123)) (node (lf 105015911276699) (lf 139654889193596) (lf 105015911276699) (lf 105015911276699)) (lf 121510599237843) (lf 130857655943338))))) (node (node (node (node (node (lf 286739) (lf 7181475885) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 3424627) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844155546) (lf 119311307415701)) (node (node (lf 1695889) (lf 8389615707) (lf 1695889) (lf 1695889)) (node (lf 128104984289447) (lf 139271) (lf 128104984289447) (lf 128104984289447)) (lf 104466222612656) (lf 1117012018962530456)) (node (node (lf 47832447000599) (lf 3260687) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 16912449553) (lf 1450033) (lf 1450033)) (lf 127008023060679) (lf 140202699612367)) (node (node (lf 2214830107) (lf 3178821) (lf 2214830107) (lf 2214830107)) (node (lf 100617327796375) (lf 126456320278586) (lf 100617327796375) (lf 100617327796375)) (lf 1695823) (lf 13208364209366475784230))) (node (node (node (lf 565253) (lf 17114718443) (lf 565253) (lf 565253)) (node (lf 8412490009117514285188) (lf 3383707) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399665325) (lf 12617996333166656798742)) (node (node (lf 1712273) (lf 16980345020) (lf 1712273) (lf 1712273)) (node (lf 10994520702001000833058) (lf 14227767303) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161600707) (lf 122610245001371)) (node (node (lf 7895918115861830975622) (lf 3244315) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691405347) (lf 136349643374616) (lf 3691405347) (lf 3691405347)) (lf 114912455614661) (lf 106389051217826615441096736)) (node (node (lf 2214846491) (lf 3244363) (lf 2214846491) (lf 2214846491)) (node (lf 66524279119897) (lf 119860995244116) (lf 66524279119897) (lf 66524279119897)) (lf 16040714439) (lf 57731273498665))) (node (node (node (lf 79791760533807327459983364) (lf 16040927441) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120682653817520134) (lf 10200743941) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 69823216705591) (lf 53332287348821)) (node (node (lf 14161240211) (lf 8523817057) (lf 14161240211) (lf 14161240211)) (node (lf 4094042157) (lf 16912449543) (lf 4094042157) (lf 4094042157)) (lf 112713432342723) (lf 68725987057749)) (node (node (lf 119307280507017) (lf 3457321) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339638579221) (lf 139649252048936) (lf 31339638579221) (lf 31339638579221)) (lf 58829979623499) (lf 15504007363)) (node (node (lf 14966579351) (lf 3490135) (lf 14966579351) (lf 14966579351)) (node (lf 101716973658265) (lf 14630518874) (lf 101716973658265) (lf 101716973658265)) (lf 5704933443) (lf 136904835915945))) (node (node (node (lf 1679505) (lf 1859795) (lf 1679505) (lf 1679505)) (node (lf 1384489) (lf 14630469637) (lf 1384489) (lf 1384489)) (lf 140200551866551) (lf 66526963769417)) (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154468903) (lf 14227767313) (lf 3154468903) (lf 3154468903)) (lf 47833655337027) (lf 1826911)) (node (node (lf 50031738740763) (lf 3522869) (lf 50031738740763) (lf 50031738740763)) (node (lf 846776247694688404) (lf 116560447045686) (lf 846776247694688404) (lf 846776247694688404)) (lf 1053962173398221003) (lf 127558718603460)) (node (node (lf 2886000675) (lf 3539301) (lf 2886000675) (lf 2886000675)) (node (lf 94905178124558541550665770) (lf 138553766936676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8043744303020015894674) (lf 7449960491)))) (node (node (node (node (lf 1597573) (lf 8389435437) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 3252619) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504365) (lf 972894631594852500)) (node (node (lf 1433759) (lf 8523833403) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 10200743943) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 103366442483872) (lf 51133398278171)) (node (node (lf 84023517438318590189256710) (lf 3277077) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702697) (lf 92369177608216) (lf 11879702697) (lf 11879702697)) (lf 127008023109831) (lf 1144036915530088654)) (node (node (lf 10805813403) (lf 3162439) (lf 10805813403) (lf 10805813403)) (node (lf 828762948696850582) (lf 139650460008506) (lf 828762948696850582) (lf 828762948696850582)) (lf 7449731147) (lf 131407277777063))) (node (node (node (lf 1613957) (lf 16040911055) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 3506559) (lf 1368103) (lf 1368103)) (lf 139100906021021) (lf 122610110881991)) (node (node (lf 3422724115) (lf 8523735135) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 14630469639) (lf 102815948431523) (lf 102815948431523)) (lf 8338874188302428700867) (lf 990912328639266970)) (node (node (lf 1253401) (lf 3211553) (lf 1253401) (lf 1253401)) (node (lf 12282405043) (lf 100066832859176) (lf 12282405043) (lf 12282405043)) (lf 114912455614601) (lf 6778806339)) (node (node (lf 6375596059) (lf 3178833) (lf 6375596059) (lf 6375596059)) (node (lf 101717107974313) (lf 128657088397396) (lf 101717107974313) (lf 101717107974313)) (lf 53331750412361) (lf 66527500738633))) (node (node (node (lf 7379382255801213173892) (lf 15973810352) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127004935774371) (lf 12080021509) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672799) (lf 53332287348809)) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (node (lf 499757) (lf 10200743953) (lf 499757) (lf 499757)) (lf 125907840311491) (lf 121510733455565)) (node (node (lf 119307817394325) (lf 3195179) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464596172608782372) (lf 116560312827956) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12175328513094859710530) (lf 8634112179769926238370)) (node (node (lf 53328528793625) (lf 3440987) (lf 53328528793625) (lf 53328528793625)) (node (lf 16711622825) (lf 136354072559706) (lf 16711622825) (lf 16711622825)) (lf 5839151123) (lf 15638241449))) (node (node (node (lf 1417373) (lf 2039929) (lf 1417373) (lf 1417373)) (node (lf 31338833174537) (lf 15301640197) (lf 31338833174537) (lf 31338833174537)) (lf 140200551833759) (lf 119311441764553)) (node (node (lf 117108525703317) (lf 3178761) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 14630469649) (lf 7449600047) (lf 7449600047)) (lf 56630687899719) (lf 53332690001999)) (node (node (lf 102815008792731) (lf 3473719) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339772698647) (lf 125356540198966) (lf 31339772698647) (lf 31339772698647)) (lf 630859) (lf 125909249589412)) (node (node (lf 11476967587) (lf 3457383) (lf 11476967587) (lf 11476967587)) (node (lf 105016045559987) (lf 138553901154406) (lf 105016045559987) (lf 105016045559987)) (lf 48933972254741) (lf 109412288176132714901618730)))) (node (node (node (node (lf 1335443) (lf 69826438324327) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 3449251) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860061) (lf 48934106488855)) (node (node (lf 1187857) (lf 2072701) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123400) (lf 12080021511) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570601027) (lf 104576584816600607743361050)) (node (node (lf 118207768879251) (lf 3277079) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450157) (lf 109961363914776) (lf 1450157) (lf 1450157)) (lf 8486466157489772093574) (lf 1144036915261587614)) (node (node (lf 10805813397) (lf 3342663) (lf 10805813397) (lf 10805813397)) (node (lf 31339772813353) (lf 13422559304) (lf 31339772813353) (lf 31339772813353)) (lf 14027448523) (lf 1071984270166999238))) (node (node (node (lf 319495) (lf 140203773485287) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 57349) (lf 30239724216359) (lf 30239724216359)) (lf 16980091053) (lf 118211661586583)) (node (node (lf 3422773267) (lf 140203773386943) (lf 3422773267) (lf 3422773267)) (node (lf 129204361715875) (lf 15301640199) (lf 129204361715875) (lf 129204361715875)) (lf 55531042021443) (lf 68725987057755)) (node (node (lf 84628054252196339615170568) (lf 3522851) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12550856883) (lf 117659019165736) (lf 12550856883) (lf 12550856883)) (lf 128107668906181) (lf 6913024035)) (node (node (lf 10805829787) (lf 3424597) (lf 10805829787) (lf 10805829787)) (node (lf 12416639129) (lf 119861129461846) (lf 12416639129) (lf 12416639129)) (lf 114912858317001) (lf 15638257893))) (node (node (node (lf 630801) (lf 15570960560) (lf 630801) (lf 630801)) (node (lf 100617059360931) (lf 12482723845) (lf 100617059360931) (lf 100617059360931)) (lf 17114325179) (lf 48934106505241)) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 12080021521) (lf 11879686309) (lf 11879686309)) (lf 125908377215173) (lf 139103053766813)) (node (node (lf 7969714099905612644488) (lf 3211569) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608667668) (lf 125356405981236) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206375243971) (lf 7047258181)) (node (node (lf 10805829789) (lf 3440993) (lf 10805829789) (lf 10805829789)) (node (lf 1531963) (lf 15435874400) (lf 1531963) (lf 1531963)) (lf 14698586323) (lf 16712016073))) (node (node (node (lf 253969) (lf 136904835801273) (lf 253969) (lf 253969)) (node (lf 89464347790445215167578120) (lf 15704342533) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 12819341473) (lf 119311441666201)) (node (node (lf 7822122132367603810436) (lf 3195149) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 15301640209) (lf 16040468655) (lf 16040468655)) (lf 98531217785703672605851654) (lf 52232909938767)) (node (node (lf 102815008776339) (lf 3359035) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835947558) (lf 138550679928886) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 761933) (lf 57731273482279)) (node (node (lf 12013854883) (lf 3391851) (lf 12013854883) (lf 12013854883)) (node (lf 103916399648923) (lf 139653681234026) (lf 103916399648923) (lf 103916399648923)) (lf 12544182333624451366932) (lf 129207851638955)))) (node (node (node (node (lf 1089541) (lf 69826438324271) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 3187075) (lf 125905692598437) (lf 125905692598437)) (lf 12685107381) (lf 12617996333166656897094)) (node (node (lf 663569) (lf 8389369917) (lf 663569) (lf 663569)) (node (lf 58827831877675) (lf 12482723847) (lf 58827831877675) (lf 58827831877675)) (lf 13624713411) (lf 122610379350171)) (node (node (lf 100615985488019) (lf 3490073) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959857203) (lf 10201333784) (lf 3959857203) (lf 3959857203)) (lf 99135164195684672269221896) (lf 6510321745)) (node (node (lf 14832345237) (lf 3490121) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136297) (lf 136352864600136) (lf 66524279136297) (lf 66524279136297)) (lf 13893198023) (lf 1071983720075411622))) (node (node (node (lf 1368199) (lf 140203773485231) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 139269) (lf 56628540137507) (lf 56628540137507)) (lf 9298010295745849426076) (lf 972895731106496662)) (node (node (lf 10403111059) (lf 140203706269886) (lf 10403111059) (lf 10403111059)) (node (lf 1053937981860438178) (lf 15704342535) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042086981) (lf 51133398294557)) (node (node (lf 84122774184073) (lf 3227943) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824083) (lf 126455112319016) (lf 12550824083) (lf 12550824083)) (lf 8560262138234951729288) (lf 15772459235)) (node (node (lf 10671579287) (lf 3359063) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297241) (lf 128657222615126) (lf 136901614297241) (lf 136901614297241)) (lf 941365585509941392) (lf 16712016103))) (node (node (node (lf 368669) (lf 811091) (lf 368669) (lf 368669)) (node (lf 6715398561535624495238) (lf 14227767301) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 17114325167) (lf 53332287332377)) (node (node (lf 83418980840616371454885892) (lf 3326211) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 12482723857) (lf 1433647) (lf 1433647)) (lf 8412670170696942895236) (lf 995415378645057692)) (node (node (lf 7969822190145161560200) (lf 3391797) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 138550545711156) (lf 103915996881045) (lf 103915996881045)) (lf 129207314800843) (lf 13134550210374361710628)) (node (node (lf 1335331) (lf 3391845) (lf 1335331) (lf 1335331)) (node (lf 34638576050203) (lf 17046683744) (lf 34638576050203) (lf 34638576050203)) (lf 14430134467) (lf 9150634525732254580904))) (node (node (node (lf 647215) (lf 136904768684216) (lf 647215) (lf 647215)) (node (lf 97318121824421) (lf 16912449541) (lf 97318121824421) (lf 97318121824421)) (lf 12685090993) (lf 136903762026649)) (node (node (lf 30238247673875) (lf 3326221) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 15704342545) (lf 12819226791) (lf 12819226791)) (lf 118210990497987) (lf 69825364418591)) (node (node (lf 837756402579759250) (lf 3178813) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579116744491030) (lf 117660227125306) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14027432133) (lf 13208364209916567371846)) (node (node (lf 8338730055520019054755) (lf 3285391) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911211163) (lf 121510330785989) (lf 129207784521898))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28644cf84f914b632d66518521010213ec4acc905141e264a27cc95119a909b60d582e7054e0f941ee83e3045e04cc09880fd00b6016451f8003000228dc1368cb502da13e4529895914c6172c6688cd911da26fc5018cdb0102240c469894f0552337e399886499bb296c277852099b7172c37b84f30c3d3366012802312ba284466bc34d149e32c466ac87514f5334e1d68cb699a30b9c659c003146e0924659893a999f1cf46064ccd8c3e13943cd872910c925661738001146e18540888cb3122113e602c81ab00020b9c15383e5196a05b413683df045e04cc09880fd147e28dc083823b12b229ec27c8ccb810232cc4804cc98b8a17da4c7c5d50cde18fa27cc2e700b6000c27c82a91966253227cc107047609b4183822f026604c465388cf131e13e4663ca5b1983328c65ec99d0b2b239c50c887489f315245318a73000a28dc28d850709f232f46608595198b23b45088874935b29bc39e87bb0f3516564d68a250b2a22d454185ad0f82330e41688549983205465fc7c10f3932f63758a6a99770094011834d10ea31e44af495994c629cc15383e507ba0f8c02d8a3f146e254452d895919730204652890092b3016c51f80250046000c651899b11c6257c1a68a4f12b20aa44a68ca5919e25541844ca3804e008465149598a92016451f802700420f14652895911b624c40ea85af0dd614944cc88ed13961c8c43e86910ce2171452f4cb7886a123a65ac2e7124632ce4678ca699630cbc1d9838e995f1efc43c4cad891e10d453f4cab94fe32a621a88a2994f2554652c05b147e0c22651c5210b1614924a8c5070f8a19d43cd88670c7d0a9e02d8059000600040b582a7125227fc4a84ca1863e104c1a74c9f863a0e5c11d83530f0632764ae8c9b944e27a264cc58300e9325e25e875e992b15f43ff4c9389b2181c1b38433086201d2648c8910b8a21924d1c5d50ce218f24c3c9a3143e261a646c5a71919323e12787c70f353236181809499171d2400e4c898ac20aec00e4c878e5a1fba642c2b5081531be5138942988f1ab41f988a4988331bc6208bd9110a311a641c46b08d20252640c5f309ca12c42574c7f8e8621b263ec833117131ee4ef8c799446284a63bc10b0212308a63acb1f01ae2d52639c96f18e328044f74c6f98822f644428bdd11222f1c36a8af514da1b5c03a8c6d885a228a626c5a31171311606585f4988703044364c4198862f746208c4505662bd45368c4d085e01d4635c57d114131366268c43988a310415c82bb05662bd455a8a6d1106221c5ef8bc70ac2157c2ac8c43003a025403a8c6b02fa0cfc23581a1080931ae6228c4105720aec57a8ab514da220c4438bdf178e158462f801d18d305f43554c6791ce278a632c20d1675318e083837898af08ec1bb4c4f8c4617d4625cc57137d31165368ab518820aec6228c43178e221c6258bdc988b310415c82b315ea2ad45368c45189e2f7c441888d17ba2f1c0bd817d02ea025461a80750ff21b542d486a8989f311457a8ab514da312c5ee8887178e05ec0be8c3f186a1fe2625cc4b114531166258c450d62313a630c6450c76300a622cc4b18820ae415d82b3189e2bd455a8a6d0d5e317c5ef888317ba311436b80749897310415c82bb15ea2ad453683f918962f7c2128bdd110e2f1c62186b118bf1c24383809498bb238c4af835098b71d144364c598be6315e47689b298ab1dbc3b387d30449314e3d08878986300241078c30989731041fc82bb05662bd455a8a6d110622345ee8bc7085e01d4622c6d50d5e310e2f285e30039310657a8a6d1886312c4338869081231146208bdf110622345ee8bc7085e10b43578c518daa01d2620cc451886312c434840b15ea2ad42358c40988b310c62588690812102c57a8ab514da31145ef846b08d202542a9855f18a1312e55a8af518962f7c6298c3f0ff5314e6258bdf18862ad4536846b080e102c19e833f003a1ffc57a8a6d0ac2155c628cbc7110e2f74217842d00e9312e6218ab514da22345e387ff0ac231142048c49867a0cfc00e4c4591062f742178c4498872bd455a8a6d1896064c624817b02fa30d43fd8c3f17be31146214c499892312e625817d189f2f1c4438c4d91462f72625ca6d156a312c19e83fd003a30dc5e38c4d111a070c45e8bde989729b455a8c350806312c3fd4c4d978e06044438195114a2f72625c1c115ea2ad418180950b46310a624cbc7110e2f746218af514da064c21680750afa2f1c4438c4791422f72622caf514da220c4468bdd178e10b42ac807498872bd455a8a6d0ffe1ff43a5874d003a05f40bb8bc7111a30fc5ef4c418ffa30fe41f883d012930f64818c3b80c223de46988f6987323340044c378e9615843ff4c358e961d3400e4c33801230c603088cd143e23d2617ca11185b289c4b44c2b8abe1c1c3544c298662107c2024c2790d2304a612c4bd172d308e11f82411843002404088d11442240a60fc903010130765018a271421306e251849f0ff130662ef85e10039305e127879a982b047431f4c1384aa1e6a608c2010edd303e268876e981b135c3b34c0b81e2183a604cc091772199c5c94c098ca219545cb4c07977619445ea4c03980630145d286511751301632e864b1771300e5d88bc10c8e2f6a600c17f001601d25ffc02b017606440bf808300e9) (q (ReplayFast.packedGroup 6 0x6ac07e837306ea0a9c53d8d198fb2339268bc5f71a2b23a44dd4d1393be1d7a688c75f1a1f17dc686c9e3140226e2685c3531a1326ec683c9db12c933961e7887a998f288c4da4ca3879221fa63dcc6712c50a9e525822f004e009401182a710b2216c43a8c7b142629bc471895f136a0d4c2fb8a4f14be1f3c110812f148228e400f83c1052a013c4a7c4d70ee10a9e09782a68efb0f04110829087bb289c51242a794c6292c1178059147e00940118001146e0f7452b816b124a234c481877d054e29cc43a82411976284c50c808114de238c473895f133a0d4c6518a4f14b60f0420f894e8efb08bc51f8a37198e1f0c040824114e50f765318a4b045e290451c80250046007c1ee877d054e29cc43a8a11142623b4471897712be0f9c1a9840d149e0f0465d8a6f0442253c027829499771cac63d494f9472007c110836110d20cd4199876d09960072153c02700420a9c52d88751432239c4ce852109ca1e6c394873d18f629ba3beca4b004e00843e18a7310ea2864473899d0fb6296c290877d18f61f3c53743dd94c6292c117805b147e000c51b82e707ba32ec52783c119ca0204481890511a6235c4a7893f055209143998c7b14de08843e783190521341664d8a1098f7009c012875f18f621d2672ccc519c93406381864299cb292c65d8a4f07820b9c1178059147e331c6808ce5119e24b40ea8ca91a07232453f4d01949608bc5208a39003e29cc153804f19ff0c6414b4cc7998e29cc013802510ea284c50c88e311ce277c4ce8ca314b61f545378cfd8e561d7a672c05b00b2000c0008923129a05b467282a8998f0a9c6634cf7933a280450c4ce590321ccc4f48a030efe13942768a5b131e324452f424981fa09243d08ce5020e294c67b8cfb99c229ea67cc8a314fd33de52987a1045e290451c87ab0f621ed45398a6f14b61cf43cd87990a021414418809519e633d622d839299e728e400f8cf186760ce400e4ce584921e841178a6304da29ec2ca8a5319c30ee443d4cd98f5a33b452d4595845e09b453d87a1026203f4012802306e60dd411d8a7312a2296c3d98a6f0e7a1e6440a8825105a29dc541888b19ca2894476895d069b13e443d426d8f563384539424984da08bc0998131035603f401280210492041c529834d14f6165413e894511c6257c66c8a57066e0ee41c74cd99962332e66b8a4e99670c7c1a9459594a608bc02c8a3f000228dc1708cb30b2a020448188d3124a32d60b5889502d932ce1178a53196a0b846588a4f00b228fc0008a370b2a020448188d3124a05ac18f89ad19b2329e1f38ca591da25da2cac5870b29265619b8995072516565208a3907720e4422d845901290d360998131004a00841a68594932b290451c846508c602521a6c2e10492041c0998131035628fc51b8ccb069a331417081ab00b6016451f8001137e336c0b68ca512450d361708cb2849309b41178133026206ac07e8059004a00840008a37069a294c08889111226245c46788d311b624944a0899502d605b444a824914f632c45278cd712be238c4a28ca704f9335e18f8cd1804a008c1a94cc1877221f2653c22f1962293c18f89ad19b223b46538cb588820ee41c849ad860e07344d64ca7860e07344bb83e7135b10341dc848e9327296c283898e8493009401082490472329c2cac27d09f716544a3424994c608bc0138025004200140018a3714e60924153807f05c2296c27d827d07bf14841f18948869b298c136822f026604c40d580fd147e009c0108005146e0dcc1ba823b046e29cc66883df14f6254452d834d10b2216c4c988e3133632d24c9c027004a008c4af89b513be0d4c2fb875f149e297c53786710f720f1443f434d860e073402c8a3f004e00940118021000a000451b834d0102240c48288d311ae24944c9816b09f614844cc899b11da238c4bb895f135a0f9a1a6c307039a00940118ca31332266c47688e312ee257c66083e7069a295c527841f078a123a660c307039a009401189ad881a123c27cc3c506a6293a1f2c7b910f10f7e07e81ab026204cc1178237047633445398a63054e296c1ef8a3f146e332a1f1c8e9133d0f7e099813119810a9e0138025004613e42838a13131e238c52f89b513be17dc42f875f135909b61178133026206ac07e802500460b9c15383e307ba0f9413683df0476294c66b87a10eee1eb43d5877b14b629ec6588a4f069a257447689bf140633b45318cf10c322192678c61f0b86297c677c67b10f133b633a887899af294c0d582a707ba0f8c099813101fa335a675c45d150533a6279861f0b261dfa1efc26d03560b9c15383e507ba0f8c1ef822f026604c407e8059147e00940118003000228dc5398ce914a6092449e893f1282234c46b88db124a241448b816d0102044437b85cb19ae1e846758a7b1962293c1a6895d11da26fc5018ccc99d71e843d88a6f0e7a1e643cd8815105a1394541861f116a270c50b8a2a99af0094011802104fa25144a388e311ce257c50c8cd699d329cc1178133026203f40128023020e298c66887a119c229ec4a88a5b0f6629bc39e8799102a20b45418ce5144a23b44ae834d149e339e1e2887a99cb22d4671c71d14d533863d087b10f6a29bc52d873d19ab141c3cd4cd194c629cc51f8027004a00840028a3704fa251c4a488e711d2) (ReplayFast.packedGroup 6 0x15f42cf8c3f0ac909261e081cd1999091e531824714f6000c0998131035603f402c8001146e34e452981111222244c48a88cf11a6235c4968955124a24140b5816d00b6016451f80250046008467d8a4b1a8229cc0ea824915061bb460c8a4f063e0d4c4ae895f11da238c5128945116a09cc1728308983309245418a41147228fc0128021003e28dc6588d2d04ba096c22d8c19012a161c28780810c7e19c452f8cc9136626d447688e3144a251445a82e504e509261dc845d071a0e44435825d04913506525812f00b628fc012802300421dcc6a08a8314d61bb46a38a4f063e0d4c4ae895f11da238c5128945116a09cc41183089a8f0ee451c801f065e32c469682ff04c2005c0f6836106ca10cc07b8d458ce221f26a1c3b310f935060e68a39077211741c68391091a0ce4179826099f70ef467d8a7304aa1f1c1c78cf30a1a309a67dc059147e00940118a371a822a0c0ea86ed1a86293c18f835312ba23b451288b5104233ea6a1ca41147228fc00f8a37196234b4128824d08b6306404a85870102208c45a8a2511da26cc6648a5f134619c42d2863e9993009c0118cc89a830ef40e6845d07221234143887a9a7f1e8452f8d3b8ce221e269ccd35149e34645258d3914e634ec1bb886110c60f1469f87a110f534fe01380250046008413c894511c626d44ef85f70ebe297c53786710f7221fa69dc025004225a447689431a7534f601280211a7709e43d08ce69a73336401380250046008413c8943128a23b4471896913d226d41bb886110c61e0c2fb84e514be19c469bc5d50c7d33663d08cd89a6b0094011831d06a60ddc699cc2d12b9347e1e4887a99c71f6443d49a988ae30a2123ca63000604cc09881ab01fa000451b824714a6044448888cf125a338c5398d1f1352292a696c32f075a0e324d4c9a911da289451c801f13ea1e8413687b10f6a096c5378a5b18321cf428387970c86205441686e7116a2a0a68fc25500b228fc0ea83b5118e33ae675839099c7338c68dccad1495338e0e68059147e07541da88c715061174666c319091932b63d589f4848f091c5258059147e00044d488ed12d20ddc192816b1246233c49689f50f421eac3d887b514e629bc52d873d0a0e07543cb882d1923231c54149f5804a008427dc4fb04f126a65208a39004e00940118021128626cc13c87a10f561ec43da8a7314de296c39e8507131e1e5c52f8831105e17dc2e280950b82299c3828642848f0734123831d064a293c52b83c1083e0a9a49fc42b1145091e1bb896911da2574123493b8e7a236e1108768854f0c642474249948228e4124870b0e1a0252124ca411472190c2878795012a118445f4247839a0c64535807f804a008c1a98a4f11920f046564003826604c40d580fd04920a9c083893f11b601fc42e885b0f42294c525822f00b200940118003000228dc68d8a4f06a6257447689bf19c6187c272877b048e29cc49e879b11a61d144928a77112605aa46dca53149608bc2208777876a0e4203fc0fd04920a9c0838a53149601fc18d822f1a3d01fe07e81ab026204cc12482a7020e01fc49f4243881a123a03fc7a114a6292c11781ab01fa016451f80250046000c0008a371a36293c1a9895d11da26fc4fa8a03144a01fc1238a73127624f446788d3125a24940b685cb199a1ba40ea407f8356290451c805d00b200140018001146e1ddc3bc88650b961864533816d116a24944948a8311a6236c49e89a9048601fc16f82e70a9a317c3f788b9104e29da49fca53149608bc0b08a41147200940118c9114f60ef4658838f0722293c18d886b066e33cc2208a571a5a0d5c4af88e3133634cc539893f111e224c44a8a8314ee299c2368c5f0ac21ac2699ccf3004e00843e38c2709ca1404698c52114b534b6206841319f124fe02c8a3f004a008c0018001146e0d5c4ae88ed12ee26fc1f382e7048624f449f88d311ae2494482816d19b60202648ca53149608bc648831b1a3f0ed41c74cfb904602024b3c8eb12cd324668f8d1b149d25063e78768854f0924525822f026604c40d580fd00b2000c0008a37054e1e846488a530222244c48b8d1b11a6236c5278925128205ac123831f1a4a33ea648c2a714c609245258133026203f41b98375192234b453d4cff879e33fa696c7a119c93246525822f192234b45398d310e8a29dc445889311222a0c52b8a6708ae1c0c45e4d318f421e64412882d14ee222c5414d2f905a22e2696c85b0f42290451c8027004a008c3d187a914de296c18c877d14d6293c1a9896511d226ec2fb88c714be2a0c2ea866f131e18f42d2884f1a571c34694c835012932463d08a4b045e290451c8d2514e6349c53787af14b6141c3cd898f0f3a1ca4433874514be20544178831105a190c53b809515061b9c38288b514ce28ac64888e5140d349e3d08027004a008c010873d0f3613942838a5b06321df4527835312be238c4cd851f0b5a215a692c7a1045e290401380250046007c3d18a6f063229ac3be8a4f06a6259447489bb11921c8c53f85fb14be228445188570db61604691c43700e90a9e1248a4b045e04cc09881ab01fa01640008a37054e294c088891311a624940b58d1b149e0c7c68f8a7b1a431f646704d1f804a008c43a8a131a3b288c4af83529a370cbc1d7838e854f092452581330262))) (q (ReplayFast.packedGroup 6 0x252694c0270046008409d891b11c6257c4da8cd7149e350c3388a6b14be1ad42fd492394f601fc1b8c645198101fe531800302c2008c0108a5300fe11041b6837506e2248c53d81330276246c471895f1a5234745414d298882111c52b802500460d4c6148a4e9a3b290451c88bd11761c343858d28924700940118021124604ec48d891d11c6239c4af8947069a1e846a94923804a008c3228cf9149e359c68e894480b7016c02c800102d6248c467897f92fe10726b3c6451ace353643c8d27804a00843d087dd1a9933e61e2887c8a3f0094011898f10f221f427285070f421f743e883c514e6292c5378a4f0e56327a136ca2312bd01fe001812f01fa008c0108cf9045e0dbc1b98d7b0276246448d891d123e23b447188e711d228944af89b5133a286c28f8a831a4e29ec53588c914fe2904012802310ea0d4c1368a4f14960f0421a8319090e229403f846103360772693cd03069b0094011834c8a3f147c69c8a7a8ef31ea443a471f90ea09b43d487af149629cc6938a6e8a3f08bc01380230042358452d84f90ce229ac52f85fb0e3e1c6468185250a3e22d43bc84e5102a1e7453944f9804a008c27c887c9ac319d46b04d7b826635a453d4d719a0621e26b5cd710c8a175431f8a6b0a0e35aa67cc00302c235ec67c8395073a0e845258ce314f535fe4cd8d7d9446277a67cc0270046008409d8919123623b44718969136a0ddc431831d064a17dc5278a5714be107c6be8a7b19f226a45414cf9918633e26bec6711aed35ee32281351aee35e60998a7a9aef0094010887d10f20f141e787a1149e292c18e827906ee35d661689429ae7276c48f4d7194be197c5354d6f8fae21e26b6c8170f0d35a63228d689ac3358443c4d6b8cd2296a6b4c8791ac2359e52d8d658cd229aa6b0c22f12a235826b1ca1f1245340e3df87d91a0629ca6b0ca730fba340e11d8a4a99471f7465141338cd629aa098ca211249000e0b080fd0262000c099810714a6340c62fcc5f08ba11446afca831ab7223c52b4c5f948228e46ad8a7f110e22244418a6714ae2a0c19b840b117a0e4c17c8c5e9ab7290451c8d5914ae223c4498895150629dc53388bb117a20fc62f4d59866e356265ac059000232d2681ca53039a29ac681845d08a22a0c52b88c714f6356c4628a7e9abb009c01280211a9621ec43e8a5f0f4219ec13c8a5b149614842778cad14e5356e1dc8025004621ec1418a4f063e0d4c3d080250042257c47189451aa709e46a8c7d914950a0e1dc887b003e10d41978cb106c2123c0f6828305ae1f2c1134d0394a6009401180211a0629ec1dc8ce5071a0e44527831b06a6257c4718945091a21ec18382871aa1340e5358a531a0605846a98a4f1aae0c6c18f8a571ab310942024d57948228e4012802306a625744768a03118e2a0c45d88bd104e20b441a8c5f14ee29cc53387330b9621926aac8c31505354e21a83ad091135461398a4a9a9f0cdc1c64d4d84f2292a6a5c027004633ca6a4c521149613bc12a8a729a7f08843ea87689a7b286463887809a63136403a4cf38b8617da672c32f07660e32644c96304f230664738946889b25745138a02849320b44274133839a06ac0b080fd148228e402c8a3f003e000451b8a630266306422083e114ae05ac49288d31206244c08882491506220c446888b089a29fc5338a77010210942ee8587080a101c19f82b91912025438286b0983304cc5318003026207340b080fd148228e460c8c911506223c446888b14ae299c53b845508a6177404a8cd98e02157c3584c91948228e422b845f08c2295c04a88930e1629dc61f88b898330924541888f1106295c53f8c29084a293c2028d35066e294a124cc1914ce22544438a5714fe091e21288a28267091c2208a63026604c40d580fd00b2009c01280230042000451b82491922294c08883b91a5a244c1c68a4f11a60c6c4358cf306a624944af896502da238c474899b1376332452f867110fe18fc3d084e509fe34c2648c441000604cc09881ab02c203f402d8059147e0094011802100020dc46488a7319ca2a0c223844d14ae05ac6148923149e233c1a9895512be238c4a28cad19b2292a672c1cd004a008c0108c1914ce32b45258ce5149e0d4c4af896511c623a44a289bb04f2332469f4ce59a7a0f1443e89450ce2238c52f89b5199132b63e38ce4992311040b0805b00b228fc0128023004200046568a83088e113452b816b1246233c4aa8c91149630a4527835312be238c4a28cd9861209ca656c1cd004a008c0108c1914ce32445258cad149e0d4c4af88e3128a336413c4cad804a00841e2887d19b219c413c8a5f1296332447589bc992307341e78ccc8493091c2208a63000604cc09881ab00b228fc0008a3714f609245398cad02222444467892d03aa1c8c6484cad94f632b452589f50f421ec43da8a6f14b61cf42838797105a35065418d39918e29aa656ca7b088207343918a83088e230c52b8a7f084a0c642454723905a22ea124ca7b0882000c0998131039a32b4525824914a60ed46664249826204cc0018a7b195a292c1b88a7b088207345208027004a008c00f8249149e0d4c4b288e913760c6453587231192122c2fd8a7f087210dc52f807519f71b6445042498882092260cca411472177438186ab0d62190c0e588c1094a) (q (ReplayFast.packedGroup 6 0x32aa4a3c3c1199924764648a6a854f0f041534909932629ca470c331083e0d821a6c3c106321212141c08111c22422001c05b01fa0d340838a5300060a0c5278947072a24724a3ca530506293c42e802500460d4c4af896511c623a44a2899b13760ee46a48d5d14ae08bc4478cea850733941d98d4908ba357a001c34d00b6000c1ca8283149e24761d18a4b004e009443d8d85195a1e843e9899b14e629bc471872b1a250a0e07e834d020e294c0018395025e29ac672845d1506116c1978a41118a29fc21a828306c6065c0ee44f988260fa21ecc9e9144e2662001c0210046016c07e834d020e294c00183b91a92295c1ec813b09f2293c1dc8d4914ae0c7c43d87a1004a008c010835312ba257c4b288ed11c623a44bb8945133626ec6ae8d8b045e292c1c8827d088226b41f444f9869a041c52980fd00b613e41dc887b0f42008409780251a5a32c41978459045e338c5258279129223a44cf8cdc87b30094011891b123a238c473895f128e267469583d889f3330452943df90d21fea1a6c05b01fa298c1ef8ccb14d6217442d8027004a008c27c867114be17dc4da89bb11c623a44b28353149e0f14659834d1922294c5418d491ab513e642e84f912c6259447388e9196a26ec6298a5e87bf298c07e83df19970e5443d8ccb149e0e8c6a84ccb872a21ec09787d90f7e292c6a3839d14a5147e1ca887c87bf298c02d800301fa0f7c3388a6b14be147c2208cb398a626d44dd88e311d225941a68a53077235246728ccb14ad314e01380230bf61acc36388a114fd0d36629887b069a0f146594c53928a009401087a11a06354a28fca6b0ce2297c33a8a5b004e008c010851f18a61c942fd89b51376238c474899b12ca14943d0887b069a0ee41e28a5319670c745274c53804a008c35986c714fe22942068435084a293c52b8357063e25841f488e512f5147e0138023004204ec48d88e3136a17ec35986c714fe2294206843519650f7e531805b01fa009c0128023004233e46608a4f14a60c74693837507be297c1a9895f12ca238c474891b128a266c4dd813b1a9a17ec52d8a6b0e42314c29243df9982294c01380250042175428f863f10fa21e452d84e5079e1e8452583df04f1349e6608a531ae235da65ac8790f42175431f84e5004e00844a3899d0a42296c6608d271ac2294a099c49d0a25016e099805a929710ac454492582fa102a475c43511490f863d0885680b7016c6bc413591d6252a02dca63026a191467c8a4f1982294c18e805b06ea359c4a288e312be13e202dc64501fa04d46bd8d76800b27743af400381fa05840028003020e317c5294003800a298c0018a7b14d6231c5418c911a39000e02d81ab000a32d449288d3122628dc000811114c6000c1f0885b10b2009c0128023072a0e741cc8a4b149e33e443d86710cea1e843e98a5f14b629bc67ecd0f192d0f8642e885b004e008c010813b1236238c4af89b50bee297c33884f880b735e400280fd035632d449288d314c6244c51b8001022204d402d8a4f07c22174012802306a6257c47189451aca296c1ba8d2707b50f866b48d3487b7191443c405b81fa00145318d6b14e6359452d81350c8a06ac65a892511a6244c51b80010222058402d844107c230a452b405b9946292c42e823b06ee25a447689431a99001600181ab01fa00140838a5302660f6c02d8a7a934b01d426c876e850f009c0128cfc80b728940b08023004204ec48d88e312be26945278cd7050e295c206805b1a5235522c4c45d1a590f6e002810714a6000c09980fd07b60e542c48a8308ba3624672839111da293c4f483a310f63644525458981fa000c002810714a604cc1ed83951b1223b44f48d870b12293a6c9c72b0efd361e07e832f1962339422c887b1b22361c51c877304c207b41b0843514fe23145354d918f4208bc12a87dd0fa629cc52d8a6f1b1f13bc6c6c72b0f0536261ca812f1332362452783a31496362e6c2887a9b1326641978cb119ca350c22c887b0f42361466eccdd1b0f1efc5394cdd9472009c010801f0ee6098400b81ed06c20d9421980f70cf633726c2c7a1004e008465687dd19ba29ca6c1cd4b14bd353e4018a6e87b70084011813b123a239c4a3899d1a56293c143891b11c6257c01283b91a92295c1ed83529a9311446a74d4184aa1e62695c027004a008465883b3045e21ec3d08d2704f2352452d4d29866e119c2024cb3850e293a099c10714a6191432c8cc114f501fe6be8944800b000c0d580fd00b2000451b807f06d6044448988d3124a05ac0028133196628961d38a249967008c010813b1236238c4af8cd7144b293c4d2cd2d08ba3502491c70b122b210445c48d78a0e1e5a099c13300090f666598a4e800b01640d58001146e01fc1b581111226234c492816b000603f453d800508820f646728a4f12460a1c1ca85898746338c5254287804a008c010813b06ae09b448d405d917634ac45e400594f601640d58001146e01fc1b581111226234c492816d02d6245446b8905134a298c00180fd004e009401189231a520e5443e867114d6297c35a85c50bf626cc4da89bb11da238c47489cb144a27544b2800515061174672838d0722293c18d83a306aa21ec525840d050e121a002c05d147e001451b86ed0d221c9c2c480810a9e207c45a4d8185fe) (ReplayFast.packedGroup 6 0x10d41b3832f0182190a2b3caed15aa2c1456c86450f6236e450888ed13d22c046f985670c0a200c4558b088acf2c041b38dbf0f622c0439685670c0622a22b3c5d5010e019c3088ded0da2159a6f9c4351b7d37c656a8a1111da27a46f68def886a0d9a6f6ca8d148a21a41998335065e007456e84af09ca143457e8de984761e0a6f2cb011b7e078456a820d15b2081410589b5040219145808a891482025c6f28ad10cee19cc5728ae915ea12f44028de9019617ec2fb86c91bd7171c2e48c329bd310d41b44de790ea30bc1bc4de583c22b541068ad90402379421a83690c0a22a26f2c12f041a2b64100843500c629141b08369066a03da6eac5fb0be620146ea4ddd83c22b541068ad9040a082c50289b504022c04322875d1bb2377457686790ce22b445748803100a2c2445086b30bf617cc6eac5c71ba937763228b011bb637745744de38f7e21ea6f0c1391bbf25a451389189bbb2c04396880316122284368860515e20d942e58dce9bb71cb42e18dcf0bee032c1b24dd990ee36c26ebc89310c937565448a41012e033c06a8c329ba710ac5708dd191260c944324dcf86360cc4432889315c1373636888a09b9719d43388ae5097a2ba20f0c1e115fa1f0c6d84dc79442234261ecc3d0101037e48580de8fdf041c1bd454d8fde15bc2a64dbf90062c220f0c773136a0804580872d0c8a029c05280a1010e02146e38803100e20143ae885310ae2c2440a88450fb21f6c58288a311420784147822f0f0227a44768a1110ea084449cc43515b1084605280a3073636820f0c40d160a2b944da8dc704ce28144af872d0c8a0e541448875142223b44f487810efe078427784e915da36fc368867315e22b44448821110ca24e456c83af08562b741928ae092730c6c18e831f15ba2b8423383930c6222f2108ca891482025c43185d30012233446788f5127201841088dc981a60d426dfcae509de2bb427286b30c8a2ba46df85f30b82190c0a4868a9b8f080432280a501421e843d187a50eb60a645828ae5079219ec33a868115b22ba45768ad119e7035c6794dc5918e2c326e1ca891482025c07f8103184537064f7831d020e239c4b7837a9b7f12f42778aed0e062bc457a85c50d6a17ca6dec82d10a536ee47a80609b730e5443a4db7814e02941f04db5908a214a6d9c20d192d36c605380a510ad36be39680a7014a215c41687a10efe2bf2661c0a7014a330a6d6c6450cea1a045768ad11b57170c6d4c0d70be9369e3e483a915a930e64678c389b4b1104206848a9b4713bc30f4da19b362b726cfca1b1a2a17d26cecadd161a366e22e848c99b3035c1a846a18bba3362255c86d0956360c35088a09b330a7c15286930d2205940b4854b0a8e30ca6cbc49f0af613821c2c1ed070a0d926cac5d70d5533ee4518cfb1a4536461a98355072a090a060c0c10249362e12a82969a4710e46914d898afe1d9a6c3c83104b21e626c2c3b50715360e63585629af722e445e8461191932ae2878caa9af3160c26d4d77803614343cb879b1062097a6b8cb970cea2ee26b5c58309c135a66b48833105a025454a8aad157a19d43d68aa49ad32b54576867515ca1eb44168afc9acf00f402086431559359605388569ac32e8c3d98be89abf1e84016802f14ba1eb43d98a7514e2357639e876c9ab72284451843718a1355e1d18045027535565e286711769354e6a98b9b0f662cfa6a9c7a50f4e2cca6a8c5dd0d621aa432180bf0dae05fa6a7c1b9038a122a628c6d718a135362d1859710a9351e41985bb10a934e622e88bc9a6f10d41b14d358a0a1e5a695c8670c1d349e3398d3698f331e443a4d258f821e6268ec3190f86215a681c875187e340a68dc319090d344e265876c9a07192c6a54ceb842a33763a1876899af20bc42a4ccb842632d61258294996709341c7499d94022672655c82f0f2d324639e876698bf096c1c74c539a9e29da61fccc71425298e4748a1a94af0b6c03a4a4b879621ea51bccc70bf5289647689bf0c3d27d61ca887a932b265453d49c3881a228a4d6c8ed13d21e0a4cac001148e265453183d110f621f44d689b911ce278c02d49ad8c8a19fc6c1499f904e22e24cac001148e19e443e800107a2291a4c9ca17138525de625861e9283289c4df491d8796244633c887c850f326c4ee405b8f421efc3e58003850e29ca000c0fd000629ec000810714a6289402d4287850e29ba02dc001020e294c0018a7b01fa290451c805b1a722a0c62f845d117a22ec0e185a9187e025453b83011126265452b4909845e1e1238fc2211281016e000810714a6000c53d805b01fa34e45418a6b08ba34b45278d57063622ec1c68393105a0ed41178d1b14e5165621d88a2822313bc3bf40598e7e21b2000ca63123a165452980011506117468e400181fa016c0018a7b14c624742ca8a53074e016451f80230042000451b871f11c6246c09d81a9118e044238fc027004a008c4af89b519ae0d4c52b831b10c6352422885f7076a0e4c52f8a4b045e24244fa4595800629ec1d3805b004a008c010831d06a625744af88ed11c625a448d8a13027621d402d800314f61e845208a391a722a0c68e844108be11841bb8095045e165438f8a4b14b634942818a7310821e72088c11103aa244450f892c92131eac3da8908923b000c53d8a4f123a)))) (q (q (ReplayFast.packedGroup 6 0x2bb42e186e70d66029c05180a11b4e2b646278b050c96188c70b89bf0196035c4768ad1136628440af85f3072a12c443a87a10a862b943da83cd15a9313e57486b30dce369c56c80fd15da170c70c8ad10c9a035c6274e19814602840318a451c3204541df80f902bd386605180a101062a3409680b907a2057a6d3c0a30142020c5468e191b4e2c146a1812b0796057a6d3c0fd15da170c05380a30142020c546864b0c4626fc47689b3142217cc2588da70256057c1ca83c71c39369e2588aed0c96386c19a8019022a2b4470f8da715ca12f457c836504422b541d48e129b4f029c0508087151a150c29d87a10a32369c43a4e1f814e02841ca83af1c3b21d456a87a10f6a150c5724e1b814602840418a8d024e04b41d8815e9c3303f45768083151a032c05c812d1a862c143258e178b86313a70ac9411421384e3da88749c231a6c03380630dbd383e08386229c1b15045724a63938e298c43a4e0b9366041c47689bf0c4537666ec835089572284043808500ca382c15e81fb03fa12ac3fc4e0b810e019c3fe87fb0d3a12b42b14e09814e0294703c82710a5376e25e85f29b7f36c46d7cb011b7e037c580872d1c0e22843eb8ae5192e2ba46d785fd1bb6172c5784e0793ba23b43eb8d6515c938162e185f29c0307cc43649df93be1f5c6d84dd9928225724efcdb715ca37642e58af10b822c0432280df13be2ba46edc67f15a22b94226864516021cb405380a510ae214c3ec87bf102a2b5457e804509de1dfc4f488ed1332148425888030c221b445844dd99602191406f89df15d236be6d780a7014a36d604380851b621efc6da4daf95ea37643228b01014e029443d87bf15fa13bc4018853161220544508daf0da227bc57888e70dd2271430f4d6593d235926c8c3bd071d277e39689de889b037c580872d0c8a032c6ed8ad11c0a2ba422686790d022bb457289df8b8612f42fb89b911ce278c6db8c96889b2bd45828b0101be376c5688e0515d2032c4018b0902a61cb4322844d15da19dc57287af097a325c4ef89e311c6239c50989b90bf61acc70088eb15b111365828b0101be376c5688e0515d2032c4018b0902a61cb405280a30b86231c586848f091a115c21a845d15c22b6456e831f1ba211346c84e0590062c2430288a09c0710344544e0190ea231c1088b0c9bff170c2fa4d6596021cb405380a51aca214c3df88151bfb044457e4dfb8f4630764328c1d10e937e612d879a9bef34342fd4df58aca1ac26edcddb1602200c4518b089bb72c044018b09086a376c582840d0196037c3228ad9074e0d5c4af8df391c6284c6f8cdb710e9376e0978751014e02940318a451bb6215c45087bf0c0a03ec07b835b002e006405e8de58e9e21b26eec5650d5d24e640b877e81bf037c5828939079e0f1456a820d15b124e6580820101be2c1449c8ad5041a2b6405280a31be6123a6e7c10715a136e60838d9d864a0de249cc0a501421f6414c418b87660cbc1b040df8c8a037c471896b13d6284c0c5456789de1e0a0c5c2011602062c2b38ad50e5a029405180a112720e541e083b510ea2b6456e87a10f460c741498afd045e330c1bb8b0d0882111c245842515c124e605280a301420a3c14c822f0f4221d4247843515b20e6c1088add161a095457e891f902e1e022b3c0a5014608343d88ad9086a21d41ca848e83c30eb4247418b84022c043968b0903162b546db80a7014a028443a8395051e0a6411787c310a62bf440a87808317029405187b110ea0e541cf88c31b39037e58081e115aa083456c8df303c22b5449c820d15b2037c1e18ad081bf377458286450ace078456a87b112720e5443a8a1b11d2247c50888ed12d236e42f4820d15b20814502820116021cb45448a411be20d9c18d832f1b9e2b742e685cf020e0dec0048de504d6233409c88cf0316037a25ac4b509ce14826f8c1e115aa083456c89390ace377458286450f620e5443a8a1111da25a450d88e9123e032c6f28107075a2b726f6c5cd187137961ca8645014a028c09b826b075a2b741be8441091524e66dc8ddd160a159c30a81e115aa1ec41068ad9040219146f28ad1075221d45088a1b11da23a44b4891f12720d841b4831b065e032c56e810706f609ac09b493983c22b545808dbf041a24e26f2c0a30142020c54680f106ca055419a832f0259376e6df8b009baf12346eac8b710a536e66ee856703c22b541068ad9040a082c50289b51602201457a8ae90b86185410086450d0e36e46e9c75d0be536e639685c31b9e19145448a41012e1b1c3648b0900c223d446788cd1b72376c1b084b708560024570832d1bad36e60a983b106ce374c56e456783c22b541068ad915da37941e18b011b7e08040f08ad5041a082c1028ddd15da37942b38ae915a22c1456c89b516021914043806700c629146dc80cb06ba03dc00c80a9017a02ec2b28af5100a2a2452080971baa12dc00488cd119e23d403086c90bea171457886b10e0637126eacdd50d6622a26dccb011bba078456a8201041a082c1028aed1bca159c5748ad115b226d43228ded1b7212c46ea86b311d537b61068ad9040221ac6f74db99bba078456a8201041a2bb46f2856715b223ac32281e115aa083456c8ddd160a1ec46f28db916020804396808701062a3403380630dbe37c434e8565094a) (q (ReplayFast.packedGroup 6 0x19cc6e1c0f102bd2856055808701061b4438a49e98e661dfa481c44106ed23d623988a291c731bc47148ed888222ea469c0cb11a523964e1834e91c725a44f483770f02110440a88ba91a712c430748d1814e029442948cf9c4a21b2466c0a7014a214c3818af100c6019c3718e091602224457a80ab0dce1acc5448a41014e02940518097102a22dc416848d09162bf41ca840d084a10d4399885715c22b643d0831f1c522c146e18ad511ce1f34572866710ea28445098a1511da238c47289e91406257c4eb87810efe21941a78351047208ec11a84e909da174c1048add00120edc46688d115a2233c46980d311ea240c03080810b62073c3934dc3863e1e841ca8a891482025c3ed83b5079a2b9456e8ad10cd221d450888ed12d227a450187810efe219427484ed0ba6370c611844506f1239e57c87a115fa029c0508ad50fbe0834337834f12ba258c47688e713d2278c3bf8e170ebd38a63d083950fb21f2c1dc8ad515f22b74106823b069e32743c040ab80ce018c0558e290e061b7a714c35b01562ba405380a5161a2bd46da8db10f42231c4298b05104a1f5c3ec87cb15fa228c5728ad515f2103421284350e562b8456c831f189e0e541d1887d0cf22b42713c20d0ebd38763f9840a9c331efc42b4db5961a029c05288c71b6a2c12708c0a7014a21426f9caf91b5f1f2c42b495992b202026d6c67510fd367e06b83529b3708ec3c04cd3945625b650b896c990328ac4f6ca1713d9313e106834f18f6325a512c865140623b44ae89dd06a617bc3af48e9888222d23f1c66501ae367c43a47898e8a1fe22d9c0a501460e5465b444d814a028c669435b80ce018c37240ab810e020c38b806700c61b9404180870e221a745748aed15ea191c4748e110dce1acc5468a45089a21a43c48b050d061a1c2d980ab065e0cd400e812d0fc60d6c627887486b7029405180a1072a05541ad848e81572c1443486470dce1acc5468a4515b202ac56e833b003a1f8c6f88395042102ae56c812f160a21a432386e70d662a34522839b1be21f8c62480aa8fc7170c5088a1311da238c4df89b51902187a055cae1160a2b641cd836b0c8e170c37386b31be228440558e0911da2c04501873b1ba116ce4748687025e2ba4582868315da2bd432386e70d66077c199833915b22b741cd8df101572b7456c851b0c8e170c5448a41012e28445098a1511da238c47289bf136a275c311861f0be637fc055810b0926036400488cd119e24b44d781d30e4e15c42c585b28f132ba45768af50c8e170c35980a30142020c5468063148a28943f1801706660ce407c8ad915ba04b40aa8ad10f121a123f1c87b10d22bb432386b3151a29143e58af91b5e366c41b8afd1c3e2b9429886810a6e12bc56887e30039366e434808500ca22ec40083fb057928964348ae915da2bd43238085151a21dc6cd868114960efc1e98ae51b5a37cc12f8a250ed22be2512c5c31c3e12f457e85f30f3626cc2728a249be72b944348aed15d2021c546801b03ee14443b4879b15f2387c57e4dad80ca29140f882249b372ba45768af50c8e2b443428d9b078a2b626cdc5c31c3236b23f1c5c3066a0cec56c8add0f13382c6d644ab938e276c4b8444d9c2221b43948083010e1c4434f8ae915da2bd432388e90b861b9c05280a3151a29143c48afd089a1d043a1873f003a2c042558b050d0e1f8c246848f08ba115c21a8add15c22b646e882111be628123f1c15302920322255caed15d2170c0418a8d00c6291425583d1078a0ee409580fb019112ae05280a3091a123c43d844108ba115c21a87d315ba2b8456c8ad504760e5c18f8dd106ee2814511896a889b2bf45748aed15ea191c47486e70d6602940518af91c3e2b9470e844d160a36bc43b84aa889b1acc3738ae915da2bd43238afd15f2387c5728e1d0f4223a42e1886f0d0e382422644ab891a22dc22b84aa889b2be457e872901460284580844d1c4a366c0aa8395079a0edc1e18df115aa2b7456c8a1104760c7447689e914061e043f188649b3702940518083151a05246cd812c9c4b005c00c874e8f1321b43948ae915da2bd432385c318b61cf46458b0115f2113406480fd19861e2445d845d08ae2b7457086231ba2388e4e08a23140936be3d08dae9c4308ec56a4e1f8b8613bc25e861f189617ca70ec0a70142387425484a30a79387605380a1010e2a340338a450a32138429e49df8f421e9c43d8ad51c120f4c1e489df15a2035c56c4c8b951a29143a38c8a9c370cbc706c73d10d9313e3d080a7014a028c21a848b116e2152474cae915da23a4582864b189e170c37386b3010e020c38b8e0d15a236846f88a11142623b447189bf136a383c6ff8add01ae162456c4da1814a028c1ca83a11b41383632585c3014e028c050815d02ae0f341ca80cb15aa37fc4d989b511da238c4df8a130c3e21d427287a10f6a3832474c87d189e2bb457486e70d66028c0508063148a0e541e28ad91c362b440ab83bf07a6032c07c8add15aa006418e887915d22bb405380a1010e2a340338a451c3a2be4270820d06a6259447489bb1bfe192457287c50a3214ea70ec5c30fa21ee45728afd0c9213bc4bbc9771bfd386e1e28ad90b86193406b8dff1c3326cc47689bf1c1e0ee456e4e178962139429d4da793860d42627c0fd15d2) (ReplayFast.packedGroup 6 0x397c6db8b050f16190c6248afd10d21ca407e8e610cea2b9433c8ad10c8a1b445748a45151a1acc61a873f024202e457c8add1b961e9472a8969192e08044668ad9063a035c1cc83791b7217ea466cdb7160a398405380a5119a0d924b4c9dd13c6289c5008969137217ec2f980d710c62b641bc83951a6d322e2ee864318922bf443487290cea2b9433c8ad10c8a2ba40418063148a2a3404380671cb6159409280f71aa2397457c842b9b961e9406f875f13c628044dc85fb01ae2b641d9842b06c53126043806719161d1472d478b95da36dc5828e610cea2a340438c4909521e2a624c09715da17740558a45151a21b473286b11ca20ff42008c491ca630dc6da8af49ccb2bb46db8b051cc219d45468087094a1e2e3c585129cc302ac04b8aed1b6e39845824e63841a327a730c5dd0c7618f40418a8d010e21f443c8caf0fae144c1dc83d10032049272fcaed1b6e2c1404b85dd0156020c546808700ce2c2472f863d15ea231458688b91c7221f441383d11cb6049272fcdb7160a2bb403180670ce21b92713c72b0f4e389a708c733102e366a6dbcaed13de090c5864973930a25ca3c9c73f0ecd1e2e04b85dd015602140328a45151a021c033850d0f1621b46248e510d62159441287fb03f60af23c5c78b0f2638424f7c0970bba02ac72f86d11b6e34bc57a8ae911722bf432e8a1513dd32de256856493df22e440a88bd08ba2b742d98875143228445008a2713de25a43bf8cb709ca03f43214e5f9c662c2272eca45151a00746788c7e9cb7006405f8df49cb323245844e578fee102a72ac869012e02140328a45151a110472a8b0d088e2b842128405080605f40fe8c35057d39562208e53815622f2728c08300c6393e062817e99e329145468cf09c9b17743218121066e0ce46a885610039392e197886c9c530cdc4364dd7897a17ea6cec3cd090932de45e85b30882115c6ce409780c6019c36f8cb7160a2bd40558097198b34bc6e24cc389de23d630f877f11cf31c44e24211814e028454680870a82150c2648518812f36c465b8b0515fa330c57c872b0f46392c57a809715e202ac54680870d6623d44638b0d117a382445c8b01102a2244451840d086a117422b8ad915ba084418e8cc515da17544738e430fb6144c00c801b09520d044364cc58b961ba43288cc51bad23d665b8b0515ea231c5868e4b015623d445e4e218f421f647104cb7812e32bc7268e4b196e2b646618af9012e029c0528afd0e56228c42b840d084a2b8418f8e2910f9393605380a51c5d392e03180670dc5330e031806719861b8a724c7b90f31391e065839502bd330e66188d09c4338843c04cc39986209c5868daf1c8b090c5824e198f9a30326d7c0a7014a36ba661c0a7014a38645808815012e02ac05380a5010a018c043806715fa2114399885715ea1b7c3d087cb0f9a1f3c5828ae515aa199c6548ad9074a21d450c8a0113de330c3bf8aed09ca390e2ea863a9a0f1cf411087bd0ed926ee4dd8d0706a138663db885698f331e44da4e17942621d26fec4ab06f132de05280a3078a32da6f3c0170036179a6dccc2d13650dd61ba878495130de463b83768b670e5410885b315b12416482808087c30f8405280a30fc621d456c8a11086a289c24589691511330e40a882d142a37f2544c44108ba115c56e8db915c129062778624945f1cf4226c7b70ecd0f861d083a715ba113456c414988ba22fa04bc64515e202ac031806715ea1b7c04b86730cfa2bb457285cb0dd205241f08b0c812f2bd404b80ab014e02945208b050cf619c45728aed0b961ba45448b0d111a386432280a7014a2bf4277861f138e276c5178853161a029c05280a3102a22d4220885710ee1232544c67115da19ec572864507c322e440a80a7014a20b450a8afd09de187c4e28a0113de0f843bf4a4195a217f432280ab04862c346d08db710ea28645088a01144e27bc4b48d39117222f456e8815105a2854220845715fa2b843bf832509ca0de4321810715d9090e4638af4812f025c5868243029319fc0a44243812e2c3444686ed01fa191405380a50146020c546824315da04ac2e58623138e276c51788c7160a0ee424684411c5e22d2121cb0d0ce205264638b04812f191405586b31c862b8404b866f0ce22b945828243029203f469c8add117a0c942208de68487385c69c8adc82931e843d48cc315f9025e69c8aed0dd2172c44a80fd0c8a2a2405280a3012e020c5468a4115ba04ac19281490c4627045118979139a38245808d991c8a090c1f34e45814a028c220848c9c8702ac720c457117927664ed89d89c7f00640be8df49c7b14ec5724dcf872a0f446e783789c771ee439e87689c730294051845d0772123271bc0a50146123a703c467117536766ce8ae091c7381c58040ab81562c244718e35960a38ce4648af49baf272c501869310ca058418e832515b226a45704a15905a209c57e87331601238e50a80a7014a028c6eb80a7014a238c466c87710ad02ae46680ab010e020c368871091c721e43d08395142a0ee41e78cf907a21efc3eb87cb15ba2b5456c8ad115fa2b9457c831d04760114395820d11c609e2637c86504f231bc50148cd919a28565868a15161238c64628af49c5f20544294e2d8e5637a2715c3310809385e05180a1072a0e6c1d08ad915a2))) (q (q (ReplayFast.packedGroup 6 0xac07b40f9805603e2026c03b0099013e01d804e83bb028c0ee4c8d80823232092c03d0249049e01e8126825700f40954129807a04a2131c03f04c5097e01f825e825b00f409644db805e136a07dc02b01f508b6016822c84cb00fc1324261807e0982270c02f09c1137601784dc89c700bc271422b805a08aa113c02d044d08a60168228844b00b41124e73814639ca74cc02b1d31278e2bd89e29b2f00bc6cb4ee18426087415f4edf8cb2383a76ec04b02b9337e2af86a8940b288c5028cde9db7157c3fc4ed983b6123a76bc5a91dab166c42a4ed3909e167442b4ed1902a213a767c39918c53b367648bb49d972ecc4648ba89d9323145d44ec7879e39c2762c1bd11793b0e025815e92c3285c4b04ec1843e1da24fbca2313ed3afe0c784889d7b070c2024ebb8b962e9275cc2b30805240648080809d032ea468c8bb111923a0275bc6e7117939a62778e689d6b160c3b749e989de27a2759c6e7117d0bbe17782ed06ed3ac6069841b06a13abe2cf87f891fb01844e988fc9d5b1be4755c5cb0c3d3aa635b8ba69d4f06f42464ea5863a041c1cc837b0956189a751cbb51d43231c5d44e9f8e562eaa6e3c3190fb6213a4abcdc7001123de03088f712ad0f7e1ef84029317283c4c54a2185c60b841bb49899442262274ec7dd10f53a6e3ee8e8a9d3302ec0c880f89d2f012c0aa4e9583ee07d42014e9390d21cfc3a182bf08053a4629487669d1f041c58c4e8d840208bc1484e7b8e8239ea745c68110fd3a2616984029d0f200c5d74e85847e1cdc3c0476b842a1daa741c5bd10ad3a061238bb29cff0aec2014e7d84020d3a73dc4cb0ecd39e611088e09cef1c0c4604e758bba21b2739c1b7031e0772734ce690efd39c63e9887a9cdf0c644274dad8fba36b2736c7dd10fd39ae2e58ba69cd3217c3124e678b7a2142732c4d50ecd187630e837a919f031c4674e6384aa0e2a730c325088e0fa272fc25b072537e63a48df89cbb041c32b86249cab0bf415f46db8db61b6403a4e538c8e3812726c36506c2067407b4daf88b604641c64c83805e1db202ec05d190632a454c4cf18fb2347a02ece2319e2017472682f5106a33c47118d511b5e214a728ca0510c939366788e2308c20252723c6b3114135fe6bf85209b0300fc6c04e3d906a11a445d4e238e1631f2710c30f106a2152641cd511906228a6fbc02b005e183a6edc65b1acf17146ed4d518cea35ba641cd51106a20cc4138cf10c2a228464187030bba1b5445e8d67012a07040e286b10c8612942b24c83886e22843598d191aa220d44198827105a0d0c6788c830e1a02540098a3d157a2a9455a8ab1152a2b041128d2319f61eb439985831552196c2e28d69157237ce1068dd1897a26d26b4c7cb0ee1320e6788833106a320c416840d0c2a22f469c847308c221f443d80951ad219c43e58abd154a2a7454a8aa915721cac1cb8c4e9b7f11bc45e4c8386360c7c18e8c829aa333c445c88bb0e161c346a84db7863e0c745b14db58baa19c43064daf8b7e35962c088a09aa3117c21b843908ea025451e8075114234362c0885299e3185406088a0990733c4641803d007e277c54e4c83812a320c6454cf195422d8c04a8cc588de322e38688bc98b32b1404a4c55838a190a624c72b0e5a2faa61acdd11c46383a03fc07f04f1240650f890093c7127c2b249e1979e19ec5ca495f90ca388c30f43e1805600bc30840df86b62c140558af501be331457e40df8182025c368861506b6300c57a8b0501561acc06f83e0922f0204086890713fe245a06fcb05118e2c3457c8b050f4616cc43a8a131446257c70480df1146103421a842515b22b844dfc31f069d26d62f98d0d0ebd0f8657c87a315d2170c05280a30142020c0318a4500ce231c58683e115a226d44df89e109c2365c00c85e30d6205fc22b8425091526fe4f180fd0c4926d64e089bf1446289c4da8a110bea391c43a49e38e56028c050815702ba032c1db83c3079a2b7456c8e6315a9277e233839292d3239c30f435b812e0d6c3688ae912d22bf40608daf15f230d470489e313be36fa61ac09706b61b445748daf15f2030457a864712d22bf43598b0d1b621bc43eb8e1f15c9278e04b835b0da22ba46d78af90182170c57a86470d6621e43d087d715ca12f462c8d6486b703044b48afd01562c241ad8af5118a2c3445c8a151c72267c40a8add186a21e44f18c731c4130d633d8ae5014e02946f987a51b7d08463eb821093c738e445e887d19f22b742208ad9063a373a4f0c0a7014213942778e3c936f36bc57c49698f7e36c2466c2bb0ffd1e2e50b89b6885720dc45c4387942e2782060c0970156020c5468aed0bba36dc5828e610cf21e2c321842b10da03041c388cd15fa1efc3cd48cd812e397c3688ae915da36dc5828e610cf22b442ee842b10da2a34055878b0c86020c060832f15b2035c5228e4d16021acc399896915f2037c4664969951a291404180ab012e2bb472f8db7160a1774215886d0f16190c7308679018233c419b8d51093e0ce4197806518a9233633a8ae50c8a372c3d28df70ebd10ae57680ab1b6e2c1404b85dd0f16190c730867515ca19e456886451cbe1b44574808300c62914546808700ce1acc394886918922bf44668e5b1916049407b8741095a2be42158d50919b02ac04b8aed0bba) (ReplayFast.packedGroup 6 0xe947bfc31f1efd17b61a9885f0bda1d7a685c0d71a1636a27ccc5c70b9230e27cbc7b3192d056608e81589b53197c6d449fd8ba62352409c81300c227f247fc2a511fd3e5657d8abb18793e4e10688d39afa09b43af88d306a53e46065860e9f1f047431e4f8d8e723e2e2e889cc9f1308e411a8c209f0f19cc3054f8589621d9a7c1cd890b7d3e0608e838c9eff103c104834e9b07360c7bec6db1141360e39f88a305b60b543b787fb0ffe13442d18d829ef7228c6358f749ef325ec4e78d9907cd1fa64e587e90d213dde39f88a111461d9c2c18f7583421b7a7b9c25f03da1da27b8cf71175219245cb4f718c8e193c5c84f6f84021da27b6c7cb0ed13dae1e888809ed30e5c62b4f67888e0de27b2c5ad102a21327b1c73d0f721e5a7b0c7bb0ecd3d7e2cc85be9ebb112c2248c3c9eb721a41c64f599c0626fa7abc67f1eab0efc43e4f5382d230ca7a8c67f1e893d3e3e288789e9b2f545dd86e917912bc657880150022004c4ed4f4b898600244c64f49934e153a7a3c31f13993d161e8887c835306a4059818702d53d0e1df887a9e83223c44a8bd2932f0ce413044f78e621cbc39580390be637fc25e80d109ee00244cb4f3f8d8a12fc2f94f3d96a61ba45a84f3b97522e9c3748ba49e731e2c4e74f378b96188a79acf35073e0e945a44f35965a0e6c5974f33911e22345c04f319e623ccc5e386f917713cce37686f1176d3cc65ef8bc50dd22f4a797c32506ed0ab615687fc9e5b183c24e863e9e572f6c35b8bce9e531c2c38680149e4f166c2d285409e4b3c2c254863e9e47280c4018a0e9e4303cc21983629e3f041c3134f1d96e6200c5b74f1b97d21ec45a34f19837a077278bc2fd060207fa12cc2590f3d3c5615d87fa9e2716843fc4f118f821e5a787c889110a2e22786c5a50b4212ba785c041007a18fa784c6571c1d3c1e2d085689e0b221c4428bcc923f1ccc48f4f03838605fa780cbf710062fa2641c02d190538b65f48b4717e238b45bc4eff811e1c5a77ec02d00560d9277dc74d0e270ccc436470f8e2602443874ef9811a022438b4ef79112220c5c74ef58bb21d2c4364ef3838e049a778c85b10ba188c777c4ab06f52b365668eef0cce19b458f4eef972e19ac58b4acd97b62c9c3348b9e95832b345604eed838e04b2775c7470f2d3ba6199886d03e60d82773c36306d20ccc113405181420142772c3250e5a08cc10282a506f607ae0f5896e9ca3002c0068340959b2b345dc8659163d387e371860a9aef183c0cf860a9ab304841c64cbb910e22245c04acd8ca219ac58d4ac99446194400e4ac593b61adc5114aa5802e0cd45524ac197b62f043298b26957b2d545a8865116b92ae6038817e956b00b401583689563010401f879e955b27343c1861b8c360dea548c1ef15212aa61068ca0954b03ac550c36506c60b6c1134a9d8ac212ba54cc67b152b1f4443f4a9185a60892546c7471aed2a2e3248e1e95031e8c65d401d94ca0072534ca61151528e652a8a38944f2a045134a2394da288a50fca7d143d285e5428a16941f29e45074a0d94ba2832505ca51141528265248a08940f29d45034a0394e2280a500ca4d140127fe52c89fe93b729a44ed4a3d88a2356204aca450129274e52289d293a3290c4e8403b805200ea018ca3b0061260e00f898280a300a4028404d80520132027c029009d011e04c80468093026402440478066011a024c0330091025651e8094802b005404a401380260252008c01101290076556801c95172aa400e4a39953a0072513cac90039288e55a801c943f2b1400e4a17959a0072507cac100392836552801c94172a6400e4a0995220072503cabd0039280e55c801c94032a5400e49ff954200724edcab10039274e546801c93a32a2c00e408b81160072044c08900390106020801c807f00fc00e403b80760072018c0310039260e51c801c811b023400e403d807a0072030c98300c100264c1800891bb274c46e408193fe020246fc9ff11bd23664ff88d891ab283c46a490d941e2432479ca0f11e5253650f894c9267285c49949cd9446394247fca2311fd272e51189cc92f3288c4bc492b944e24aa4c2ca27139523ee4c288fa92fb26144be4921930a24824e3c9db13a124de4ed89c683d728040f54865941a219249aca0b10c924ce50388649257280c4324907941221920f5c93503d523fe49981ea91f724dc0f541b5925606d2040c9070101018647f806091f323e403048df91f60182004c8df0011237646e800891b3236400448d591aa00226ccc8931b31324e0178c92989f1ecc6274d77802a35da63bc03518ed308e01b8c22919f03144674e5b8bca396a3f1c3a70fc538fe2f28e3e9af701046bd42118cf608421c2c339070935b63998d6c9d370f4c74d4e5f8672397a6d7c3b71b5d361e3a48d869a07192c681410f806a043a184c09d0611074e04d81d283ab026c0ea40dd80460372086c0350219091601b824489eb00e427a44f7807213da261c0270985130601384c0898b009c2624c8f8e92323a023c021008d16d604f85b48093008402440db8046036a771c3c511c139e61e08e78826701040994d79805e35e26b5c02f1ad5146602085188a23010428845158082145228bc0410a2d144e020851289bf00bc26f4051807601422dfc0a70b7d03d601580f481ef)) (q (ReplayFast.packedGroup 6 0x3c006800b0dce1bc43748a8513b622e445e8303148a11ac1fe90f90129291645c88bd060621ac522806b00d201b487b846f012a300487cc5a30d6143de86d88a2a1cb115c22e8e5121b643921f0ca6d04d601a4036889707c21b8a6eecea514a90f861f08ddca1eb1e0c0828f8887c30f84383870921e70254878c83521df117c45d43e190d6003c03688b9133e22f441a88330aca02540e086b084d729b4532886b001e003400583e114c22284513826b21de405c53850ef801a002c007832f14161b1c32385c319c21e843ec8a01041a1f5c52e84bd136a1cac876c7bf14e943ae007800d00161efc3ec87d7140e28047f98a5ca1d312fc25b8c32a1cf21a41f7c00f00da00b4824426b94ca21ac1f08a610016003400788a1144e29b41f78a51078a09ac43d4ddd918a2a12135c31b0b861b1c1988a5911121f5c52e87a10c8e21a4017800f001a002c016876f19e21efc5388a01140e12f4277872b151626d438d826a87df29b443583e114c2002c006800f1142289c8738a550d8e29941a1834107ee0fbc4628a85117a377437383d121c628226eeca5510d60f845308a6d14ca00ac014800f00da002c45e88bb0dce3bb42d490e3149205540ec80950e2220fc6ee50e794aa1b1c532802b0052003c006800b21ca282c1a088c5150a115c45e88bb0dce3bb42d490e314920f440aa848703b20bdc04a50e5878a2ad2871c6470b86383c6258da8a1c31ccc47a50df8b421aba86dc00d0016436a86ec6df1141436e21a84250681436643586711bed435e728843515694356007800d0016041c1bc8971126e383c7d785cb14d237344ed50d384761cd41bd810911a943460788362a19f1894866c8e70f050f661ec8522a197129c2cc8518a19313c42798c20887b10ec21e80749933228c450843b087a326252bc8a311421da40d08a56a18f27344f587829efb10b47be50c592e62192861c5c50d6a36a282fc5c30c9a417a860c5c30c9a035c4dd85f6a17f127428c4c5d98ba25aa85ec40505aa102a85dc861069d42e61d983b1158142de2338402a16b310444a8b82a16722246208b82a1632bd40098011144530c61038c309f3f1d147cf50af8e620c844e650ad87660e2a684c4130d7a0d4468485f4a1570f0c47050a9837e0492853c7470e92283a175c37905d60dea852c5cd09ce1892851c255077a0a52850c0cd06460d42698c60d0c1e0684698509f809614fa84ec7650b09426e0098015007942664128798a12f08046505095862e0892849c63f0b4a04ca848c66d0cae2f02847c7cb0ecd423616b8768889b1364226508b813e02642928ae291a3021c042884511a1422618b848aa10f171434950858aea1d7a841c31710a542063258faea0ff008c010899519a240245234159876e056283ec5f720f7345449a50798e6a273283bc52b093a137282dc9ed1326195c82d507599c22dda839cd090bed41c66338906a0df00cc01b8ab720db083413c506b9f9a083457b50698e7e00b4017876ea0cf00e401a8624a0cb23bc0234ffb863e10447fd4f618e7a3d82815c73d2055418e35d85f2a0c31754803505f81ae17da82ec64f20b713bc82cc77f10be187a172c2e505da09ea82bc27b04f20b14184505584763cba829c737046a1e02828c49f209f15ec26e4ccf8f76333a826c8f311f10b8e171827aa09715ec35750498ed21dbc3e884da99b30e8c66c504789ae183a822c5c30c3d410e1d18dc91efe30ea820c67b200d074e0e986a8a07f1dbc81aca910ffd1ae635c9034a07b2fcc3968be4a0770ce481cc74d10d940de19c8c7ea06b05943494931808a14820e9c1c30d5d02060e98081126140ce2a287f8a063064405d80f4a05f0644308502d985e3cba815c7bb11ad40a627285229b930c7c2088dc8a04f112c2248c1ea04b16bc27585229ecf0c947b350238af216fa810cad9002200540098a0aa03f19445e24ea98d8e3aa22c7c5d50c1d126e2c7849b184102ce0d580b302d9407639587a70ebd406e0098a00a033004c50f50178f96338280ac81717d9404e0658db4a02319c433f8b1a8003008c0108001026d403e5538f51151d403608e815aa0172074154500992ca35cc09b500789ae182a802c9bf1efe400e1018c32a003173c05986229fff16644264ffd9ac636ea653cca712b93fee06c83549ff3177433c8f8e9fef172406885f49feb31c44834ff38e56313a7f8c5910c3d3fbe4068c329fdb1cb45ad4e038d66380a7f5c4bd0a413fa63e088d69fcf1bc47d74fe597ae3f8e40b8bd89fc31f344274fdf8b8e17244ab472192ca35cc68a8963133a319c06b865f008a12f47e58d570e4214923b6c4b10ed93f760fa82bc9fb7011c13c4fc18d023f027ecc5c317893f5e4dd8dfe84d727344cd89eb0a4609ac3c14fd58cf23d527e9c11d1fa319dc283863e9f9f096c2878fa69f9b026404e827c9f9712f43d985f310be325a7e4c2e505da09d27e3c49913993f1633a8f4e9f871cb45df4fc18fa221e27dfc67914913ef6532891114913eee5908bbb12230f444884fb983560de27dbc35b11413ed63408f4e9f671f2c43d4fb18b8e1ce44994faf8b86188a7d6c5c312653eae18f841101b20d427d4c1bd09153e9e00a8011007d3e9602285249f471cf43db87689f4316844f14f9f904a1e5a7cec7b90ecd30462588c109f37) (ReplayFast.packedGroup 6 0x320c53887b121d943de0e481c3080d43ce034806d18fa1c1c36f4d5f801e0034005826b143e2ad632e8a6c87070e0c542800f001a002c1358a1f1abe2ad2876ca451499357e21a88c3144d0e0e1c18d5f21d71c2c38690f287070e0c6afc8bd117220d4419846101290e0e5328383065e295455a802b0052002c3738eed1abe38bc524815508ee436645d9073906a20cc04a4e2f801e0034005826b143e0c6c435802f0056041c1d0837912e224dc76f90810b9629a44ed86110da2289c6ecc8c914d9357e3738a65001e0034005826b143e0c6c01580290e1206f456489db02aa172c5048e0f020e0e846fe4383865e29541988a59001e0034005826b143e00ac0148441088e2a1445d88bd105a20d441988270dce281c04a8a790e1a1c240de81c70e66299456489db02aa172c61a8a0884d709ac1c18a5106620cbc52c8a551abe11042238a85117622f441a88330e1a02526afcdd9070629441978a550662296413590d914c2003c006800b10f621f46a88cf10f421f2c3df86450cf229745008a71140e28241ce8d5e9bb30e0c1e28a509abf011425e8c018e5608ec797896f18322674638827b0a4a1e0444fc3070b5a38ba390c20d0e420d4a1c1c26b113e21e4007800b001a19e4504887b21b229844348c8314e2191433a839501ae0e0c5138a5d097a43ac60083cf1499300652e831b041a357c7df489f801e09ac86c886900da00b4600826b0c2a3ef46ec889e9f7f12f464b835310be41ca713c00f001a002c3df87d9140e389c50049f59f7e21f244fc89f14ba09ac86c8a61097a002c006800f0706289c18d89f521ce282406b86631142228c359840d137617ea875c31b13ca279c68a896706a2380c2fd50e78cf240261e9887c93eb227c52e826b21b229843d0800b001a003c1c18a270636280410689f513ce259c47249f5841a12f418d8c9710be228445186b3081a0d3c4b28d150be6196c536489f801600340078383144e09ac33a887d11460ee486d4383801e0034005838321ee09ac86c8a6121ce29c480483830c2a0c6c8758fbd01ae198c44f89f4a1d709ac86c8a6121ce29c48048383063643aa873c26b21b2439a86bc8bb0e1a1c2c22f809493eb12f42fd89bd12ce0d4c10689f4a013402428f500d805600a48065009870609ac007800d001619e45048dd9874627d63ec8a4c870727d41358ced10d2320c538826b21b2298452e84bd1bb2258c4b28c671a2a40241c18a4d21da21fc32290d6a1db09ac86c8a61001e003400583d31412198c86bc5fb0d8e29b21c1c869190629c413590d914c2297425e800f001a002c133820d1abe40743af880314ea217c50785f7104a19143fd879910fe0be41c1825ea01309ac86c900914c1376613590d914c23764804c0d71492377633c8f6a9bb321a46418a71063600a40168353041a29341e78a4586320a62484d00906a50fbe3e590eb14e10f862e1864d01ae3764707426b9bba21f46ee8a6514da002c006800f07c2289c13586b312122984522886910f60fbc3eb8a7121da2972484c6451bba24245428a6514da002c006800f07c2289c522826b0d661b4433d89db14ba22342e58de3140e13bc6d189c1138a272c63886910a8a21ec434800f001a002c3d087cb14e21cac47a8939102a1fe45074ddd94ca24245428a6d0016003400783e1144e2914135831b10d621a487c86d11bee19ec33f89db0c8a21dc52e8a09111a172c64183c514e2282c87d89c1139227344b9872b0e5a29d450790d709ca144441c8799045e0e0c6ee50d790ee0e5418d88690f36435c11787ef14a943ee322800f001a002c7078da30c3e28e453a84e521ad43e65368a610b860e5452286b3063621a4007800d00160f4450490f910ee320c53890fb078a282c1a08d0b077a083450050fb801e00340058331066e282c8718a54a1f329b45308a4510d2003c006800b10f20fbc53890ed21ef1f5c50650ed951643b2600d04914e124265328a6d0016003400783e1144e291413586b312120cc419b8a0b14aa43dc6008a6121c60f445244c01a1ee0e545328909066e2954135800b001a003c1f08a27180229b4522831b10d621a43688df70cf619fc4ed864510ee297450485cb1906041c7078a71139225cc1bd8379045e110445d88150b5214443cd8a0709de1cac3d288f4a1ef2994484833714aa09ac005800d001e0f845138c010662282c5368a45063621ec43e87a10c8a378c50390f70da219ec33f89db14ba28242e584ef1b460e640838ea5139208ec4b98a4d06f239c42208a7111761cac40a88f4a1ef01a403686df0e0e1c2434f809508d222ec21282fd080d439641b88ba921309ac005800d001e0f845138c0110d601a403690e5117616a44848843012a1c240e386df1bee19ec28890f721ae21ec3c78390a1af21a41c188770f352426005800d001e0f8451390e511762054532826b180229b4522831b10d601a40368a0721f21c240e389db0dbe172c6fb867b0c8a19fc52e8a091b4627244b9890914aa394486b8107072a0f241bd823b140124263228a5d1b46271463884ef21f621ec1c887a1121143ee52e84ef0c8a21a4007800d00160ef443b8a011906357c538872b11e943e6007800b001a0f845138c0121ca22ec2d4883501294396005800d001e0f848728a269803439445e4a4590d6))))) (q (q (q (ReplayFast.packedGroup 6 0x293437885c3195a3a6c5038a5d09de257c763872b14e1017e005800d001e11ec5138a5500d6276c6e68a612212282c52c832500be035c52483d1114610341f7887a8deb1cac4af42e794b2111c19286f121a900a6015802900160f44488815f03cf056c0ec812c80bf29b4645800d0016003c8848a0b064a2a1402f8a491f7a170c0f3896b198e09b42fa8e0306a1079e2e18a8514da1bc41e88c8b001a002c00791091416223c2238325005200b41bc837701fa08bc88988a3081a120c1a8828f12ba28041ee8941125608ec45a861f0e5229d440a84e507de1e5a02fc00d0016003c8848a0b064a369c006800b001e276c4478447064a09ac4ae83dd185a32941bc83770206041c07f801d0bba21b4394892b1386171c4478a431476007c1f483e703ce0b9c7ef88d911ba307c49489530dea02cc45a805f201529464618a1e8bfb09b4554447b80d60e0e54288c514d901ae52a826b00d600ac007800d001600b41c18e8508f6289c2fe844108ae117c23082bd012a29945288ac586ca11cc1b34a658016003c006870713b61c2c53285cb158a16842d28a5911121b9c67184131dda1ff45074eed864a290c51d801f1ef225b449983770e521ccc117879f14e937f64b9837a8bfb0e0c45d447b870622ec742800b0706435c7768a5508f6441453e800d001e442450583991492444c8818a4d195a0e54014802d08be099423e828e88f729541c18e8521ae29940058eed0dce003c006910914160c748868a1f21fa170445d844108be118404a87070bce2b2423d8a09020e37f4707447b805600a488a88a50bfa056c23d8156a22b00ac014847708e60552886c00d0016003c8848a0b063a435c53286e700d201b445d844108be118404a870714da43545248f5122261b7c23b88a4a1ab194c86a50fd94aa3a141c188ed001a002c007910914160c74373826b10da22ec394845708be118452c80950e1616943838a6513b62b2444a85cb10ca27344af897314260ddc43a822f0f421dec3ce8a749d0b0e0c45c4d098b8a3422671c39507360e5c53e8ce31499322e323865f1f791f7608586228707295483990fd07062944007800d00161f7450f8a6d001e003400591091192289a1c1c00f001a002c83984610706322c00e4383801e00340058a5520e643f43ee8a1f011e00a401683830f4220b450382650f56293418c82929bb3357453a4383801a003c00587dd143e1184034806d1d0a0e0c7f786de87070034007800b1bb20e0a82ec7090d513fbe38488bc9d0b003c006800b0fba287c1cd8615159221d4508894114da0694047802b00523a142eb89db0dd23b7c3118dd9149203f451381d902ae17f44504e85801e00340058a1f07361854564887514260c7440a826b00d637dc7428a75106e21b453c82bf0e5244344e64e85801e00340058a1f0736185456488751422250450c8c7114da290c00f8e851fde292433e8a5d20ba13bc37786250efe1e1439a8c769fdf286c6b98a11128230b4006800f0016287c30a8ac914da0e6c18e8a431476007c09781071c1e1a24175837b0c4a1bbc28d823b2192240406688ef009204da3eec461001e003400588bd0dce1c340e381bd14da29948898a090ca6383c4e289c918e225cc08388150052003c006800b005a43fc505831d07320dec1179115149a32b476383cf052a281c53887a10fba3fbc3bf84ef14b9445611d882d14e9444e015802907a20552684c0d71a1143fe135802b005a43fa87ed07321fa444623088bca1fb003c006800b0e121c3487e510f92562842886c26b001e003400588851126289c4ff845722171094201510984d600ac0168deea20f199c536510584d60e541cd9100a20709ac1ca839722033bf452850ff878a0d9287ec9db0b96299287dc41f080543e63258dfea1e719dc31e4fef801e0034005872d0e56283c41b8a749ca317143f14e2f9086025255ac25108b20e421c1c8a1144d0e0615c87fa84d70e0c1ca800f001a002c1358a1f063621a4017802d156a43ec5428381105a20d44198827140e025453c873308c222f4386870914ca276c2e588910ede37ec5384381801e003400588b911761b9c0e484410702394422f8a5507860254504870b1c5e299255ac00f001a002c1358a1f10d600bc01586450c1e2ad45304d5f904a3fa2641ccc7139a1d4c2f94383801a003c005838321f22a121c1c3831ca200ac435800b001e00346af8a691bee19141358a1f0706282c18d8029117622f441688351066209c503809514f21ccc0de870d0e12071c53289db02aa172c4488a0912560e9c5088c8310e9394622b845d1ca1357e87d8a850bd23fbc6af50db88ba1c8a7f7c06900da228c45090db21e6117469c88bb106a1b7c38480949abf43f4434802f005a1dbc53890fb150a357c006800b001e0e0c505826b143e01ac0348a271fde0e941cd8a4d14720c6419b845d087e121a7f7cc83001e0034005826b143e0c6c5218a3b0052007c0168875142628641368c71069e0d441068207041e034406c8a4d063229143ed87c3051e2974503822f0e561e0c2748feea1fb43ec542800d0016003c1c18a0b081a228c513841313fe115c71e88bb117a122441981bd012943ee007800d001643e613590ed943e231c5364a45805200b45224c83801e0034005826b143e21a4014802d0f42) (q (ReplayFast.packedGroup 6 0x2ac60058d828117002c0454a8580163be2044c00b011100f6005803c811b002c046403f801600fa53ec00b1e150106005804094e3002c5584a6d80163c9236dc00b0db529860058e4c94bb002c67d4a458016348a521c00b1ab528ee0058c5080eb002c03a49f58342065420349538af6158a2f3c00b13a633ea1f7c8b70c850e0e16982bc84d7065c245420b833607720f2c7450f3d01b625f84b71861007e395801f00523e2460f8275059230ea014c2391f921e0200fc20b040a30ca007c00b007e00f418d831d063e28e44ef89fe801b11743bb400b801a002c007801f150a43b40368029012b1f5c670401f8052436c01481e50c2a09ac007800d001629b400f8a1f012a0edc1da8d3908ba3bcc45d8393106a098200fc383005201b40f28615003e09ac007800d00161f5c413907310f21d3c237867b10da22f438485e687074354014406d8016003c0068383147629a41f789db14ba01b400f8a71005244245058953072a0ee41db83b5143e282450087af10ea08340228a19142230644a08279045e29b40f2806d005209ac4638a79150a03f422e839292a7002c007800d147629a44a98a4314c1254e006800b001e29840f28615005209ac0068a4510f6254c4fa838d0f7e443251dca5d003e29c4007800d001628ec50f87af03ca12f42e1838300da00a453e839510ea284c66385f722120edc8058a0a94fb003c006800b1476298650f809514d9292643a8c3f0bed025646380949477007c53884bd03ca170c0368029001e003400590ff141628ec5248f430f4229b471387bf13ba2794503894107c613bc6d1871b0a39025604a8a8494770034005800f21fe282c00f8a7103ca170c03680d7147628041d18d0e9477348401448a581ae343a1c1c00b001a003c513838314da00a422e800b001a003c513826b119229f41dc8a45071628ec1c641e58052003c006800b003a29b40f28a271192231453e8a850772117467190d883cb002c007800d003a29b401481e5143e231c54290eb1a710796006800b001e4424505801d00da00a40f283b914c235446708fbd148a297445283a31401338e014826b08b6048c1c6406d8052003c006800b0c8a01b45248ce3003a0edc8064ce3801e00340058ce3143e18545644ce380da29243228f55005101b60368ce314c129663ec887880db19140368645001e00340058ac914b229f2881c74510760e02880c1bf024d343e3d984bd1a1e295287ec4ef0b961ba430f50dd8a26190a77ec0451df9435e09183928837106c0698356947722ec45e81c714750256014826b08ba34e404a81c707190256014826b08ba34e41c588bb06020252834c5cb20d127d6006800b024e023c3df826092a700a4135800b07160e3c22d8126914b29b400f8a71001a002c0078953141612f45228a01041a27d486b89e513ce34544b385f30d661b1c51390dd1149435e00f8a71097a389a52ac20d14aa218464b49f5803e29c43d9800d0016003c4a98a0b10c6170c39089f50039428e1178294a0d31be43114efd89d214826fbc83d117129e62e586e90c452966660802894873d5c0144a3b801a37dc88140958b5202524a9c26b1df9139e3e390a28163170c4e6405f8b861892017c6a90b521fe2016c707118100ae1db811d1a91007e017802d1302003c006800b220a287c00f8a2709ce00a44618a8508ba440200fc00f001a002c8828a1f005209ac5218a3b005e007c016906914f2139c500876f0ee23e8c4a990d70e521f3450388a314ba1034883802b21fa109402f8a0b14b221d418f889314262864508826d12f2273463883dd06a202c43c0877f045e13a4276838b1f12110422e83e9150a06bc45a405f88e6440402f510d85fe0982882c02f005a35a2881c30104c14406014826b001a22ec45e9073106a071c1308392a1fb2054014873f14f2205c86a8a84a1bb103421289bf14b100ae014826b005600b41d68364a1af09ac1ca83a52201435622e88baa017035c5045003865217244e64fbf8b1616d2776c88514093a163268e0e9c5f1f2c43c4e0b8b8a1af42fa458f8ce6163a701c2b9081537de4208e2e9bbf0ae44004dd98412400a275c6fd09d6187a6ebc4411179369e37388b890ff1f1c43f49bb8dd23b7a24dc0d70c9a26ec6d5447b8cc6375a014c00f001a002c014847b093536962e2864d1b561be4705472181ae1c82671c65f14d9322e09b8ddf06f529d611d830789de3a920e6c1cd060e3692532c7d71101295610687b31f7d29163ec8a44949b097c3cc49818e7a1dba4a9c02f005a1e843d58dd891bb02b40b5475b889e040c1bc44e7805e00b43e787708937091c513441d926a21944e68d1512ce284c2fb83530eb621d21f7c02f00561b44035c5d70c2101a620e88df130100a6035802900d10b9e2738c2080bf017c5364069950a002c006800f21d9017e4638a848053002c006800f08f6289c52c806b150a29548848a0b14da017c014839905ce00740348a6903cb19c4036c5d51bed01a61cc86ed111e111c1928a431476007c35a85c51b52342c4d983dd185a261449588b506f21a440f282ef020603fc24d402980160034007847b144e017c346806900da2924014867f21b9017e52a806b150a002c006800f08f6289c536910914162964447832513b637345308c8b00be0e641cb8a491f7a) (ReplayFast.packedGroup 6 0xe8c03643e1863a0f8252ac33b1ab11b86031819100e91b7636e80710dc11c863d98a5480db1ecc3904025804a01b27c6c03921913e2601b8f8881471ea40514d09863e34221f0c39907c1020604d80809e5b17647964e6194e63e5235cc8950d71396632790249ca722447c64e358b523c4a49cc733127129b64338a6c84b31d2412c4e33911e3982466c74d1199079641b81e4956b0ed455a4df1866e42da6e2c2f91fb936f62cf8dbc870707bc1c14db1817e42a26c0c745214d34d60318013002200545034c319a6a2c22586c0bf22012c260318011002a004c5384b0580c6360257ec01318612be65d98bfd1c122f0a57ac2250edd2bb649089bc95d310944534ae58d8e342a031c0631b61019e26b861080c7019c57c80630f9a2b9256ec7d119cd2b56192837a94970eb422e838a942b111c79749b78d8e394a471c7d119d916ce1d9887a8183005c10d8a60812f0cf4436406380c6019c4db406395ea2c1471a8b091b8a2bd43338063096216cc4508af50d66030404b8df115d2284c6638e528157292c34240638156019c57c80630ecd02ae0558b0500ce1f2c57c40ab80ce2be43db80aa84870cdc233838a815739645768afd09de2bd432787a100ce2be43e780ab15ba090c58688e3119232a458448e395aa0e7c11d806715f2018c43a8a1918e21dbc3c18a1515221ccc47140ab84862c347198b09114202ac69c5121865e04741d8838ea23f005c07a4e5980ce2be43e586150182228457a8e591609285640a8a150f01240e4b98903117532260228c891b3d44761978a6111a2005c86c511b8f96339a88ccde710d9445e06b839906a144560fb825e8c37186c70751139bfa27ca884c65114f1441e0f78226a20b19f430640df81960da2033c0df00cd34062ee8d00a1ff09341c54e31878e19f40788ec280cf2c2471880671619431e413905b88ae22ea06fc75101bd3fc600b8ff0a027005c0fb8ff183da2982722c31d06f534964168d249c6338c47224d7586f635d413c4ecf863a3b3a7f3cf5119f203d27dbc01901e93d3e66089110249396e33d8f4e9c6338c47db8b089c731cac3c04e37865e42b2704c6471fcd37560f68226932728ac4c98fae9b9f0a6414b8dcb83da08aa6dec4a50a253686378865318c612ac78f4cb7a0b628aa634c5cb0df2368a365c6cb097217ca4cbc38d132e0e42609c7b910f52ffe0fa840a9603178c4364ae1820a1bfc31145938b263fc256cc5e518d12b4610d836693df158435449d38f7a304a471c7fb160123461b280b914c10a261c982890719025e368809686b705f4204415782a603ea053c23511a9029643483b50719028e32a8cc28143170c661408789461382041c17d0d5d019e05380a51006238a032c4a309b9018e0318b0900ca3edc582406580ca2b6439e873f11a1019643780631612219c05380a501460284032808700ce38241ad8afd15b21d043a1856513a6228442b89ef018202ac04b87cd1c7e1b4472d86b118122b943418bff02ae020c5684ad980c62c2406fc0df11410d6e05380a51b79018e05380a51c622c346de80631c6908461928ff4810b27344b58c628107368439487a909de21d450c8a1118e225043bf8815117222ec373845d1e3e2b72031ce31161a2bf439480a5014638e456e90ff00c62b641e28cf919e2123c246887b15aa107c22087a10f961f5c5708af915ca2224192808315a219fc33c8ae915da170c27790c681070c94322839d008a0ddc600896f1b9631c42b38aec80c72bf444b80a501460194031834301062bb40428e37091a115c21f40859aa22b944888ad1112e38e456e90ff06860c741cc808506b61ca405280a3079e2b543d68211091622ec20688150f0227ac1368cd906a2404c5744211814e02946ea40859c722b7439480a50146019403188b9117a2054220845706ee10fc4b7848f18e20f3c3c087ad15a9020e57e8e3915ba43fc1ad8867010a020c04380670c2a373c2e185cb15d22bc41088f5115ca2b4427786571d4a1b9c4cf8cb70d5143fe05280a1045e08ec56a83cf0fb20a5a6e7ce3915ba0c7439480a50146373c24688bd11760f444138ad116023bb487f86e71382383a87fc65315e9373e71c8add063a0d0c44b80a501460194031844108ae2b8421f8889091e27344b58dce9887030c62150f58bae21b2877c4e51f3d43b6078860ca17f150485f8542a1d7114486f81911851437e1d683628c37218c30d4fdb942230b442e837b0212041c1bb81b110b228646388c190f0213bc17790c9120208144778fdaa09f306c82750d9871e44341c650cb803203da84dc33106c2109e213842900e941ce19e833f1471416664d894120aa187c313882110be17342e790f4a0ab326c4a090589b5719346d5500d8cae330a783c4ad1e0d3f3e2ea8fcea0171d0c3b74fcf8ce2182a4fec5d113f93f262e2866118393ef67d3848903ae01d27d3c317090d3df638691109eab210c8774f4395ba004c008801514713c963a0874314713c2e18c88569df31d5485d4e4d8bae437c6ca4e2781863bca6c1cad1002600540088a088deb0c7437a4d5b8a86432c29f4d31977a41545bf4d238a6e35e264cc365017a2982005c00b193133ee0058f7c887b002c21e4ce38016426a52bc00b14ad31460058d30987f002c7e74c3180163e9a4d2c00b1349))) (q (q (ReplayFast.packedGroup 6 0x14741f18934a49701c4039843ea4933724404900493df178c4f752478886111460f524584420f041b44779874e1de2921c23910361e028ffc01323fd3f6e22c848c92b30c643e182968b2308ec50c8c711c7216445088c2d10ba3f6c1bd837705de13d40d889588c3727044b5861aa483175c72689e30d5d48fe70285f30b8a2eda91ec4c70a7a15e425751c980ea47148e451478426451a91dc2b10ffd34163bf8d0510e948e62c191c4a46f04cc31d52358b961ba4328861ea4670cb4495523190d20d92917c73d0f2e1e7c3de825ea45b1d1441b88d6a45708843de8768a45308741b4522781e2163a912c73d0f7a1e627a9c1651ea5488e17f825ea443200c5bb521b8e1a486a90fcf1d16ed487666385f2a4371c2c57e51b7a36e2efa90cc1c3066e102c2d782d5057d485e19c8088a42b04741db8390a42720d445d521189a21d043b351538cde454a8ecc60f1aee03d2743ce871755475e186828ea1af005428491d68edb1db42fb43ef8f9209542838cd51bf2309c3ce886721ae47641f7520f82320e42900c50d0081476609191d8a1af435c1c9915d23b2479c905803ca1af11bc86b51fda3fa4802906cd590f35274e39e89d299eb048c67a483b8a1e116c22c883aa41714343cf520988a21012903c12123cd481652288a2a40715143485201839216a418191ff8022005450b51fd8b5207241818012a3f7116c582832f075a1164671838e9077004c8f74839907620e467151f9905e20c467151f78e1a048c237808f1cbe1e548eb86430bc202228fac80317c147ce41688bea3e315848bb51ef8a1a143c0088040a3db00540088013003947ae19783af238d30fe12e8c3f0c8547a621981dc9f7f14847df8524a3cf1d243a3803ca3cb298407b806f044d478e4018b9ca3c32ca44018b24a3bf166428851dd84360d928edc25d08da0e2a8ecc8411086338a84ec36506c62a8484e91c4a3af3ca42ef8642a3ab119c46051d3a1c6367c1f086c70d921b141078068a3a31e8c1cd8874a39f170c4af51cd8ffa1fe40fe82bca397118445d40a3902e1ccc05151c981da0d8a8e3c255071d4716219843100e9470e2eb8d950d5205d42ac80749c8719c47214eb9885a3ae28e0c89311222e028dfc67b1add46f645188a10db210f28ddc4d92373086c3b751b790062eea8dac5d5236729748d8cbc311922ee215bc2b7002546be435821708760d9a8d6c843117546ae211842100e946a6454842f085a01d28d3c5471879469645088a3085a1b6a8d1c45107154686277895ea33f467c3a5874d1401467e3fc87ff05fa20a480d510581ca44128ced19d167a1eac5f0519d8f461ec459f519b97ce1ec45a24fbd97b61ad45e7406380c63ef284dc0632135002e031800a99f7018c67d443d80c610f252bc06314ad31460318c50987f018c61f49a580c62692558c0631561004e03180128023018c008401580c60052794c0631e511b6e03186da94bb018c52e4d7b80c635ea522c063148928ee0318a3a9927018c649404d80c60132027c063009d32360318c8c80eb018c03a5199841e0b3c1a751978f8220bc282879ca32b018c57e8011002a004c020879ca327018c36986cf00e94646078819903364344435860c94831954520518f85b608aa80cc063002a406262cc0630e0e1c2462c518d80c64634386870b00214636031870d0e16004c7948a1ea31722ec6ac8392a313326c616916510c20dea8c3cb6d04762f5a213c063084d406e0318015203546160318e650879429e031838f0f36429c3cc51318b4617743588d010d523af60ca913092ff02e409245af83923af203fc07f20390b1e27685af0a4500a61cb823b0f4e1cac106875f13ba279c64d8c2d026a259c71c878306ee0dec0148275069e0d4c2c881b1058e0634480897e9dd721a43cd8eeb23070c0412f51818676005c65883b301722a828bfc64f1b4545f636786aea2f745e45fe888717a545e6441888d17a145de3ff87f905fa0af28bac129039545ce0318013002200544ff516d8ff245b43fe5171904e45be3fc87fd117645b63a6916b85f60af28b4c0630daa10f44514a4380c6290a8b3c0631cca295a8b2c23b0f5a1e0a8b1c8e70c4d45862cf84a50ac5457e00d855d057d33563e48cd4a2bb04841c9515b842a3c5a8acc33f067a282a8abc019024d44c60df9130a2ab1edc3cc51538a0618ea7cac7db1f2925361d08b4891bb320c5094697929a36ea0d7c6970d2206bc46e51518e5a30728a7c46108be40828a6c1c50191452e2cb90229b0b09446c251498cea36f28a3c24f052945164e68a291169450e1dc838aa28312f432485c31b4644ec4e0513f8ac2144289ec4bd0c92170c39584ef0f4a44ec4e089eb1b4622bc3bf513b998e226c2f9513990062d6a89bcb4b064a2d222b2c57d0ac944d65c2820d166144ce03786e4a26302fc0bf512f80c622f485388b899c7018c0088ce29d533aa45d486bd178d44b66cb86b10d5206542c186e4a25709441c55129877a102c0fa82609513170c323895f10ca13cc27889731511449e17d87faa24b071c6ac512388da44026fbc70b1bed440641f88ba98bb317463150c980c6004c00a8011144d42de28c90a98a7e15042bf84e0a14f07146465025896214fa7eec04b05313e5602582969ab30c0457ec06315f913de2e184f680db) (ReplayFast.packedGroup 6 0x4afe1978364a26b44d45a54cd397ea2ddc5af8bc317de2ca440b8ecf19a622d2953cb7907362d8265bd2a71fca4acc65b92d308e132de9538f0f1fca4acc051844109621e8496d86e725be14dc30392bf0e2e16a42cd927325021f643df867f10a60c5c23a8ee7070e2fd45fe8bc317de2ca45d08817196e22d21c3d287253227744f38c9b12ce0e1c970cbe9171e2cac5a383a315514afe22c8701257d4b7e6609280a5bb1c0400a801114f94b6e2eb92810fae414435452d98e5a2e2296bd1f517d54b5624e8510a5a70bd41818093259d4b465fa881717dd4b3e9658852a54f3f94051924103824a9c38388b725964afc966c2f510a54b2e29a857f0b7d4a9e7f29241038249642eb86a90af6127c9534fe591423f92964c22905b94b0e2e188f4a55f196c5dc4fe581463f9495792c925860f5c6cb8c6509621f5c3ec87bf09be138c2f1801500e61aa438082270dce1144771802924fe4506462914117514b269619278a58f230c80c4a51944e294450b52c59e46289a961cd9718ca4b0c95f4fe581464abc4508fe4a4ef0cbc69b4fe59b2e31947f292c524ee1f5c93c52c59b2e1abc35685e30bba17945424fe59b2e4b0c55c8fe4a5871c1c35492c18bc617940464fe59fca4afe00a8011257b3c8c86452bb9006280a55cc01500222ae427052b9a5723b245d952b9a2822e345d08bc317de2d7c18f92b789de473a8a0c8c5172e2f5c5ea914117714ad695a888f11162e2295acb8f11262fda92cc0bb24b13c3e7878b8d11262fd2957c30305ea0574429527789be138c00c8ab882bb14d42bf84e281474abc051815d256649da957c0a302ba4acc00992af09ae136400982f5060616fc42952b3839207046ca52b190062faa957d2af0e9a449a957c08f02ba175c00d8017248205fc92c8071254f4a2426e415d8146006c0ae92a70e861d94957801302f6072435689e30ab24972957c33d05fe07fe15a81fea55b11a42358012a54f05740518d97254e072493b52ab90ce22a41f986aea54f1ab40bd927788a6004a932d26524ed0576051815d0f9a4a9a954cef7111e2e32893c303224d4a9e051815d0a6a365c63292a6a4ef49dc5fe52a780264a9617a830310a5057600d84df09b61d0c3b280710af60574632c1c903821ab20aec01700262c140bf82fb0d5e21ac0ff40a38146057463285370122175c00b8e4d24b21832951cb8d25432e14948c803171149660c8817e98cb49640ae8c6509b24a4494fc7cb25014a762d18852a50b30245cf8bc10c9e2f6a632c0910146057400d801709ba01c40bf8e4c870f23141c38c652509159e5e28bf10ace2e8a943cf01250e4a6e4628bd4a5332d544628b60a4b349640ae52898a6e183227cc31f09f138063cf81f710d9057600d8e012512154492e40f982b605740cb80f8a52f1ccc3c05295975e1ccc5d65187a30e2cea949c5dd0c754a2670087cb25114a4652288a8a51f4714946c3ad06c14a2e5bf85c316f94a2663f8e010146024400d80171fca05fc038925d8f9a136a700c0a30126024400d801709c2365c26f80710a6e05fc7f284711982380280ad25d1755380600d8e009fcb1c1c3564e019b2e495c63fca432501028e19e80a30bae31fc05185d7067a006c25890150fae13742bd92571c024a221c3cfe524d20e1c4f6875f25094a262eb86a90e021efc37388cd0fb21f5c72683f311520f5c22087a108a23b8c014926524fe4a247f2ca2b116a23147f25289870e27b49429287a4d24a0a942cbe317762f845cc84ef12714a0e3af880324f72d6c1068b40a02b028c72683f31152115c80a85a1119a49e693e927ea4ef220c4458bf4a4e711e4429525b8786434280ac0a31c9a0fcc0ba83ff0bae1aa42a88075067a0c5c70082dc9ceb2fcc5f2880317f1311e80a8bf284c72f8c40b8be08147006c05187d70f96137a051c01b188e1d0c3e687b709b615ec4668e7504c61b9c38088a1067a21b42e0927b24e649d45fc8ba11786028c5fa4263988e006c3e684db0af61edc3e787650e860cf404986ad07fe098a73ac7cd0e0e20cc73a925a988f0cf400d84b109c2365c26f807100e623343e087db24f2219c92b8c470d4a49dc11681ef083e102293bc33d07ae024c00b9283115242ac2289276a5070cf41f8826383fe11441314c478036365c92b8c47250349ec93ed27524f949fe7808bfca4af1c1c4199256a4f3233435786a907e61c1c93c527d97f2231c5ee527b97be2fec4648bfca4f30cf41eb80171152114493b8e01215549de0148f0124eb230c4628bdaa4e72f5c4638beca1570d9c85580f680532f9c5638b0717de2d145bb8b5f063a00a2938cbfd17861bc45ee525fa4be2eea937c74910d949b63c28b9d09de2efa870c81721c149ae13181fea4d331245f1873317c1499e5ef8bb50c8e2f12931d26317894996441888517ed498e5ef89b7176939d63a1833d1ce949865e086f117b5407e5ef901f17f5497e3788bd4a4bb1b1c5ea51a9a352497458c865317514976323864d163d46a65dc8ba50cbe2c6a623cc470aa246a292dc7650e860cf400d84db0af615fc35685ab07fe14543c881fea4b31c1c2eb8c4d0d51495e35485d709c2137c2bf852b0b5549562bf84daa4a746d48034c2398460dda928c0750ab21fe2927c1c5037e102a926c1bf017e04b228ec4ef0b86)) (q (ReplayFast.packedGroup 6 0x4b7c55c849f093a4ba49698603259e1b4c00d801925ca4be2974c46925d24bfc45c859d00294c2697780a30b064c1e3eb84e2a60b4bbc051858326054b3e2eb8e43259e18fa949c33125254c0e3e587d709b94bbe04380a30fe24bba97cc5e30d620ffc1f982dd10964be2980c6b1032a1b9296fc4a3093e178c3ff912718360ffc35881c925bd4bfe234870700294bf65b7839b16ad4bbe9778086a5f70acc3ff52f985ba4a9442485ab00294ba6234846b002a1c1c41985aaa59f1c046714ab983922ae27e1cfc317754a4e19e82289a472f0c5af8b771d9e2ca2636c703252514ae198852a98cb071467147f198da28ea043c0870f961fc2183cb8316c62cc45c78b4b16f62e1c5bf8b1504761bc43278306916f180c69147f198fe1fc404387610146319434e88b70ff1319605187f118ca4ba48c987f1010e1d8441387f90ff6157c16892ce98cb178c63252f7a03242c446490c8a5eb0b544514c658032158463247f1810e1f2c3f852c7968e2d8466c8b2a8fe3290c94092c70fe20724383801525964a92963c0870f964b1c05192cd25d14b1e05192e923261fc438392cb258d4bce5d985c31785412e199833514f91fc605187f10032178c82552f1833e06841b352b381224aca94fc3af257d1fc63f880a325d21b4494f80868fe3028c97486d3010e175c3b08ab910da393c3f852eb96fe041c58a52e9810e028c947c7cd1af132de197928e989b31e470247f18d6231344f140c587624afa043c0a30fe203140e4869d196e021c60d92df8b520052043c7f10146031434e8cb70392021c8c986d10b06137429a87d725024b1e45b9082810f160c6b580871c6a0052062c0a3018a4b7c96386d125e94b7e6cb8d6b0032178c63252c7933e1fc2062c58309c6414426e85d70da61ac400c80c4915347141b147f191521f5c45492c70146160c3f886032326137400d82c10fb20c5c43e8cf908e64b22454c8a901461fc4966c6d125014b1e05187f12326024c18192cb21054ace04984709153028c3f886d111521c1c9658707116e072496692aba1923c8e00a801300223c8a882c7290f3e49a2454c7f10bae028c45480192097127c63248a98fe2175c05191930b06137429a88a9220a412a8fecbdd0ca22f0a882c8332105412e55c89e30022319621786b0957302440e089e30d6122a629a92a48fe3290c05185831b2e05746b584e30fae4a0400c842f0bc61ac40e488b70e0e4b3400a442f832a03160e0817e8147031455c80a30ec21fc4454842d085e0fc403a857b0ffd1fc6051929f08ae2ae2295c42706cd028e55c8c650bae028c454842d085e0fcc8258074814744146328ab90fe214ac06280a30f424bd495992e90dce175c220905125e21abc40a85a923fa0ffc00a90c911061ffc50692810e521d1469a88b5145627b408892df23d9441663292b315721fc429592e9018a028c45b870718364bc482888a125e6413e97590c88a571fc463292b30bae2ae406280a301260c0c2348463209e4bc482885370a564414306897f131e1c5a3f8cc652566175c55c80c5014627bc56c8d950d52022c04683f320a222a486487f1142e1f5c96347f1818a2ae48e182b30bae1aa466f87f11171337e41387fa98cb2ae406280a31b2e31940418cdf209e4bc445b85a9002a4bdc95587ff07e222a297bc4df25eb1f5c94052f18ff21ff443383ff0d5d413e1818c1b0115337e35486ad10ce0ffc3ff4ab991422ae494f904f2566031455c8761224e028c2688cdf1c6a22dc3fd92cb057a0b444294cdfa24e365466f817f00de064c8b588a90ff6289c4138a1711861f2c50f504f818a2ae43b0912701464bc40e48e35002a413a96ec5dd25b94bc60628ab90ec2028c4f7904f8f9a413a66fc5e519be0042944c1c101121794355504f9fca4bc426d4ab991424bd405180c515724acc2eb92f725f200640088e4d0b524964944904ea5f34bd405180c515724acc97c85d725f614dc26492dd15094bee82886af02fe01c4037806522ed4be697a80a3018a2ae495985d71856432405180c515724acc97a85d71856005400892f7116e413c97592f38fae287a975c01525d5413e82792f309b94bde2eb86a90d56414492c9288a5eb028c0628ab92566175c0498303196e306c827808b0a6e14ac3069259017236544c7845f0e2d2ae66cb8c65196e2ae496086a91c6a16a404392f380e645b255ccd971572005435784e110ce4bc60399176996f0c0c156916c818b228465b87cb018a4bbe22b9280a5db2b6496d86a8a5d300442d080838bca020a062c8a101894af6321863b0cf236c2939c36924b21aba062ccb70f9603127f2c57b093e136a062d281196e028c97485d709b2490495e925908ba32dc3b2876101463f944368707116e03149658341238a49cc1b452e988be3c3c95e876125da4ba2698cb691a622cda976c5e30bca4b0451387cb20324bae46490b0a5d34af42588fe510da1c1c45b87030636005400890c9161242c48f68a0f140e29a432386c70b861ccc973d07b1c0900060008a46a57b02444f18c649fcb21b435586a9018a4b6a65bc0a31fca175c9598cb7248205f41f9817511524b6c354845308ae4af4972c717150a16a42cd84cd210601d295ec70125794b8e40b88b4a57b005495e52df8ce229f296dc9e3093e023265bc8a1196d) (ReplayFast.packedGroup 6 0x7fe2eb81ff255e1f2c0ffc8a10bae07fc6cb85e50146021c3528a51010e028c0ff86a524f11b8697f8b448d4b175c270807300e217944358867117a1b849a186a5190a4aaa1c3cd0314bd07fe45085e52686228494085d70f9a136c2bf876510d6219c0518087267222f438381fe86bb0aec205428f8146021c1988387051e160c3049193084e3a24295428f870e175c0518331051e0d7472785370c0e21dc26e836510da01cc0f987d9044d393e14787bf070e175c30680eb21da028c147835d0662021c3eb905109ba4c148be8e4f20ba39dc542505d8e02144c8558db10c7d39de14780a3070e175c94981f31dc5393e37385d703a6183407590ed066239dc383886d21561ca47278a0d1446281c504801d0e9e28e433484ef1e3e271463891650fb2467a727c8cd20b90d7619882ab8ec221b2147c0a312960e1c2eb8331051e14dc30382ab20a2020c1ae8c5b258a175c72748cf8662107c92d435d86621f7c1ae821326850d7699187de85571d9426c852a851f028c4a583870bae021c30680f301d60a3c1ae82ab20a2074c3e1931325261d2404588cea5270cc44364e4f866249ba155c33109a6109c03a84031c560abc15982ab02f6233e513808d1e450d76079833109b2109c03a84031c560b44949428f870e175c30680eb0146252c9a180a3070e175c043894b21da183407980eb06ba233c2bd84d3009e1f7c0e9828f24ae4a02467c331084e01d420182af05664b121aec3310ec21d9426c89a5084e100c1579342851f0cc41098013056a092c187840306ba0a3a1c3c0a30662021c1c385831ad6109c3b28e2b25e205f446743879c9e137c3eb83869e2f1b1c5d743878146252c1c3928083ff004c0ff8f1705e6214a1c3ce4f010e028c1c3894b01064d0c19892572672004c15a90faa687287c995ca271192288a528c8cd14a142ae67283b32686095a0ffc1ff0025393e0518087070e020c3b287cd09b601c4467c331083e42aa370c82724a10e1e198857b1b2e109c3b284031c5614ac0be86e105660abc96d40a381461efc051932b0bae393c9aa87d72606414403880730b064d8433886a90d5e074c7818717002e233c049882926bd0c1e9ac8307118a0e1c2238b6c9dff024c77f4da1864a36829b0c5d7262a18329afc2bd0ff94d7612e838aa6b74c9486c5359a542334a9abc5d7262a49044f1809124b136861ce8da0a6ab021c051932b1c9e175c3eb9303117a4144038917d11761c24383883525a54d4e19783b3257e21b40f98aa0a657028c72792af8fae137a947c5c30c8e26d2727c7cb014534167b88b93255e2e92615d32b17850f5643586af03a6393a051ca4301450b066638e048147028c3db9281185622dc2c180a30eca021c3d0928f09ae1b4c8c98e77250a1f3c9ab8815106a209c16091c507aa316445e43d59a0a23245f78bc3168a2e845fa83d516bd34165cb8bb917ae2f6459d8b5507ab1ccc68242c1862e122c24382dd26a64d5416081d907a94d5e84188bf0b364b2a160c835104e20cc00982c0a6ab0edc78c8d38a6a70f0c9a8cf19117939de6368e770b4e144a9a7c11919c530ae4508c2aa69b041c7b35347971e2fdc5f88b4716f23f64192823b0e664d1c4834d05874a13bc682534b95fa338c1c853498b4a144a05fc0bf00794d1e6388566a68b2e345c186c716f94d0e0e39342a4c349845fd5343837e1ab27eccfd9176930ae6159280805f157c0175341807a00fc3bb43af865e0ebc1b042d985b210fa99fc1931c9d30ae4508c2aa67b1aac357870713c54cee5eb8111172d0ba65de8e0f16450aa61f583e905d20aa298cc889263130ae61593398e12021c45e5337904e22fa97bccd1149d30ae97b85d7266e30ac96580a30ec2209c15b87fb10a60c5c18882bc9d7f064c75f5337a5ee49042eb80a30ec2021c99ac86d1176393c4248193031e122a999c4ef22c94c9e5b28da316e14bde04393270bca22f438388bb106a4bda998c4ef0e664cbe192895ea65b2eb45d28ba922fe2e42135c19d04d54cae5dc86c717494ca6243848b079a39ca016c9e325f200b2993c0a30f9a3f9426d86a90d5e01c42bf870725d24b4a538c32516e90966584825914e14c9605c803ca6470f041b253218ff20bf43ff531f87360e9c5894cf397862ecc5af8cf31651485e19d9216a63b230435492f98b46278a051d2f901454c6e41392808147028c940531988260faa98bc63f017229f215bc74d056e1fea91dc74d24754c56354930d0d5d4c4e82887df104a1e22051c0a3104e021c45d531197862fbc6d18ba0a26f36dc89b4257871a0e2c01e825719c54c3e2238b66a61b070c92c40a3a5f2028a985cba117de2f0c95081111903320445a530997b62c9c32f8bb0954b2a94950cb8d088e2dda552cf1d088e4a820f3c15f154a079a051c0a325014c1682884dd0b061aa2051c0870146175c45e8d6b1142484c95552ff841a2d7a051c0a325f322843688d6a8147028c29a8087117a4bbe95592e9906a4b961888852a5571c1c38492aaa5a700440bf5293a38a496c739848aa0bb1d3c90980128147021c391905109ba137c3ef80710afe160c8be925720ba05fc0088835061e214a043d2ef0f96021c977930501464c248c9860900361f6421092d3252608a496fc3c506c54b4e05193092326021c97793050bc6)))) (q (q (ReplayFast.packedGroup 6 0xf9a869c9050b6b1cdc86942e384720b8a2b8c5210a4615c42da52ff96620e7c5b152ef874604da904c33724114b3e8c98d94a59b1c1c63e52cb974213bc5e152c5802a0ff42ad86b0a58716e442947f18fe222821adc33f06b54ae68c98610a56f05f456c90bd080a1ac48c981a10afa1b92955c76f02ff2a440bf8224a4f70f0c8e4501980224062520c5c3148149e60098015002247b432a8a0ca0e70cdc839438190560e0292ecdbd0c85437600a8ce321b9495e2af88290ff10f5622983d49987192466151638c1618440788688a26742f48c94e2b902e23d26cbc07322650c1692b865d06091b5e59d8bd91c222db207ac0f50c851386715840905f60afa147c80b187905fe16d840681eb1d043a1803c81470f14550408781ea1efc0518087117a31fa0aec5e3002a05ec35840f58146021c45e828f22c6365c07a858309c2178c05192790d62006436b927b02fe023c0488a3b02ba4bd461b415d82ba497293dc0f50fe249e6147916301ea160c27085e3014644b28b1ca4322c542268448074a2c70a3c07a85830f9a3f9405184db0bc64c027f3cb3504762d9a147c0a3010e22f414780a301ea160c3e5930300321f5c82891930da6175c04386b11fce458c0bf8091011e4b2c92ec8452105137e295833105a6137a8b1c3172356122c24383d11ce53f9e14787cb0fae41442eb80a30d6203d42c180652606464c0438c1b186e4c84414884905aa00540db848a9e9f1cac0884f2d919239de8f18bd4851f021c14780a311791a76399878285bb010401e864084d70c5c8d582dc814703d42c1826b01461f2c98340a384d603d42c186030c121efc0518705260600647a78f2c814703d41358583010e028c7f39302814703d48c9826b0d3a160c04380a31dfe0c5c3eb80651c9e4b2c38b9083037a21142458d6b85aa1ffa528d1ab080d1a6e34d8be2916f27a427791628d3749ec4da40a381ea1a7c04384d12326028c6b590bd067e2a12135ca4304d64a043848e76851f4b3407a426b81ea021c051826b0fe2160c147925d09c10a3e34f88b70d36464c6b590bd067e0a3c5284d6b867a0abc2054a5181164aac681428f85560cf49a1426b81ea021c05188b7051e1a7434d86b309621e84528826b10d20cfc19b915920e61ffc50f8a7d07360acc00e919314d2300c626426b8d3e1a6c20582ab0566464c6b540f581ea178c24f826b0d5149ce6828b8d17422fbc5e18bdd16ee2ecc27786f1064a473a8f1c80317b145067818b5ea13b1c0438280149e2f19c49674f0397422ecc5a28be717ba01b45944e7fa3c62e62271cb6d0d8e2d9a183cf1717b10bc6198841f078a0a1e20182f1090d09ae45082871cfe1efc3ec87d70f9603d424f84a3005e12742f1801b0032021c2588fe704d60574271830724fd0f56188848a860f01c4039822707aa3c3c93486e70f420c1c1e28a61213a33e433c8141228234b493c430780e23c3c93487a124963c0c66083069e071b9c322887709123c6433c92b8860f1b9c43e83d1060e1c1495b426b8946127424f85e30036006426687d90f9649cc135933d0e124cd2135cf030f9609ac93f4f0387723c0c3575273a38a0f147d38063044e49ca135c7bf0fb21f5c3e586e709621e84135867f0ce20c1a135c7bf0fb21f5c3e586e709621e84306887d07a209ac18883070e0a4b3a183cf0f060d3f9e3838709117620d400a4f039d7e3c0a143c8a11cfe1efc3ec87cb01ea128c24f85e309621e841eb81d3005e3f9c714886d06620a1a95bcf4f0c7d3f9e3838e3d002909ae1358fe6a55f19243268b16a50f2e645d58bbb256e2f8273fc0f5093e178c73f86a8a4f32fd45f78817261549ae0cb8f18a4af2e443338ba88fdf2d9c3f78b18a33f122c18880149cff228473f513989de192496150ab969e083459a4e7f81ea127c2f181d3250239de383801525964ba22bdc1071c89137e2138402860b19845cb41ff8b86368a017c5e303a600bc990801481eb07fc18280f50d5215ec98140f581460c1445081ff21563e8404181d301ea1c1c73b8e3d002503d605181ff060a12c414788a121563e840418e77067a49bc357817503a60f5c04387a10f961f5c3ec930309be01cc2bf822d233e100c07a80930b5239fc42981f908fe0e2c143d27f005244e41439286a33f0f5c15a81fd002638a43808029250e277464d913917e22e8c5e284ef1c5944e64628bd9230e247c5eb4e77941e39dc51350ab810e42ac41388baa157021c0518a51060a1f2c3eb9051010641765138a17118a288a744cb73177e0f845924e7f9c5249aa07acf5101ea36d438b4e778f964aea72bd13916ad340e53e8a8499f710043ff46a78ffe10044364305810e028c0ff83050d4e33ec35783f90ffa228498d4cfb8af646aa353c53511561a9c56c8a1f144e230c99b8a168d4f14d4353808326851a9e35384070fea22ec9404a51919a1a9c1ae47df90d21a9c72b4535867a39fa1aec33d06b90c16450928119f6340c0ff80a3010e4cf40bd85350fb6414492b8013106a0ad4125830f060914d66818a510fbe14d473b88a125dd39de0ff80872639340e3b08d0319f5393e2cd85a910a5340e05181ff012d33ee0ff80a325da3e840418a1f11424caa053c0a711f1321619f886c94a3028c04387b70f82137c391928119f622aa352c749012d) (q (ReplayFast.packedGroup 6 0x110481384bb19ca410c5af493997fa19c44d18e4310fa03f42728395127227cc4b98f6707722dda474cc070f9647d47918c070f9649a478787d90fae1e849f38b8d17fa2fd45d98ba117ba4b4432d88e924e2247e0508bc291d32ecc5d08bdd0cb62f9c25e8b4517fa23a45bb8c0112222ca2474cbdd168a2f9c5d08bb317fa0ee44888b2911d22d7c18f8f0291d3196c25e832f223a080464b89dd13ca0f7464d83e3123e3e94117871b11d242b29f3cc070f963c8c9f393f1a5362fa29f3d3e710064fb64628bd898030114223839d18014f9e60387cb1e463c02183cecd1cfe098e6829269060e2fa45dd826324be0282183cf0110062efc5ec8307268f1bc4545532b918a2ed2987c01902492a965c28f4716ad02c678780b1154a4d1a30cd30f16f9084631d8dbd1d7902c630a92691e1e4d1c9958211022218644f58b8d176602c45bb421196662e745c88b7b16ca170c1088e108c3304444f589f318e225cc51688b50c32170c89e89cd16de0c945c2461996fa2d9c7f3832506fe1864483532ba7ba4f9c99588170b8613bc5a093d716e54f9e5ce88171745098e1318be8a7bb2ebc40b8bb49e47301c45c8835117a4b343e58f22a3eb2fac8fa8bee9e47118479193c4980f301c4cf8c7ea7b722fc9ad9395278a31e60098011002a288c464901898cb192c63c90f8980f290c63f87a11e1e4f6c6328d3927ba4fb43e693df27c64fac8d893e7180e19449f7d1e317b94fb663f93db1a724f746328f0f0f4230249f193eb23624f9c9ef53eb96ee4fa64648b6ca7cf4f9c46493e917e94f9e59d93e717b14fa65a293e78e660e7c5568874a7bb1f3c9348c7f18ca4f6c9ef93dd17ea4f964648bd8a7c72e349f0c8c917054f7e5eb88c917dd4f763ed831926b64a143d093dd17862ddc5d088b9102a20cc08890c9278a31c450c8875072a0e8424681d916514f763e788c910062f529edcc7f117220d4419911120314f661cb8b5ca7af0c949eacff522c93af63548ebd0d614f4e08393d1873a0dea9e7c45f08c240627d6cfad1781086610c876ea79b2cfc5a08733166a2cdc5a08b2d0b864df29e5c221253d4f265ab872b16b144c62d39130a78f0c0c23091731a6a005400991ed00223d0c4448a6914060c942e1872b12554e8645e8303274122a61e088a881630c9405853c588be118486453c3862612129e0cb8d17662f0c5bb85c3064a24aa9d8cbb3178636ac5af5399a76222ea9adc83508be22fa969c5e526b545c639f9256856f1cfc413917127321fec15b908325d20af20c7c1b7031e4b4a9dfc57d0d614ef65be8fe71e5e2d9a9ddcbad1fce1fba9dcd021082645ca980c889260149666ca806b038249629dbc73f224e1fec9dac3830edd4ece0a7815309194ebe44993aea76311bc23692cd20314df6449937ca75f0c944e64aad942230b450c8c7114260e7c11d832515594eb640190c8a757205445f53a9874a2aa29d3cafb26da2b8a9d2c013002a280a897c467117931963818c65225d4e8e9d18b98a2671a7c8994e698f060dcc4954307860e2fd2632c5dd272e39a496688bd106a31929d1cbe1175607fc5dd539f970e2dfc5bd928b1b4537d696980151be944be2ee8703272e4b3445e8835273e4372636c645180631b42ee8703225e18f29d0c46f21914e7e38181c503821ac4734925ca73b0f34246539b8bae1aac92c8610a733267c38385bea2e301c40399170805f1d2c2b0802e8ae301bc2b853978e0622e28b8d17100e94e562308709117d2a762f18a9ca72711ac9568015002229a29c8c117007945c62ac9170a71710342128351063e2e3a50bc2b3271630dc50b46658cd619945d4538f90c6367a9c6cb550cd62c429c5c2b306b54e260be808c9e8f223c7a353858cfa182a91cc5510aaa14628b4d1691141475e5ee866b1651412e33b922723ae132482551d7a44e4e1491c925a8497092c8eb5387832e06641b1502390a6408c3fe53858cfa43b2973cbb5178a3f6497352339f3248cc61c5383867a10227d4c1c91f514e0618e888b0e5608341cb8e110bda27aa9bfc2fb08094df618f892aa6f727cc4b9837ca6f340c40355377886e22aa858c01521610ab641582aca6eb46ac229848a8bdb35f413685ed1399389600b80f6946f1de406b8a37142532167128c84a6df1104223936f16e94dce5bf831f16a14dc65c1831f16a94dbe52283b51a3543fe19c90fea6db027c04c8aeb09de148a9b5c33708a24d0e8d5934286930d242fb4deb8bf617cc06c8deaa6d3175c30540df8402037a8f8c01b0e9647c29b3c55911994ade53486c71445453619f92b7229a00429b2c74b0ac2495c1c0815ca6c705d435853618bba05f419f92b70d42102c38282b900213c563a68f14a6bf233429a855923554d6e19f92b690432084279877ea387464c8e153598022406a9a1c405080605d49a14a9d8e962a729aac239104638e29a1c2b300e9441e01c80370f052636169910689832634260533d9436384a99cc0fd071d4cd627f8040a6572e1c40b8b88a0f341e48024c0b8cfa302a98ec11500794c6e197876f06ca1d043a1935aa6271cd43bf4c0b8bae302a734c6430a6218f21bac65509de0dd473452b9969a0e6c5b249b1969e0e6c5b345718bae03cc95c4283850626c42b85307819a3e22982cb772542315a980c413063e) (ReplayFast.packedGroup 6 0x49c495492a119a61cfc10a876727fa12c45948cf31b723b3a669d2a117de2fd4669873327fa49ca95bc8bd259a4f127fad1371a6647c495b8c2b27ae15ca615d1370e7e1d9c3b484b1040208549fe940f18562c545be8b83268a4a2c5a58b630732342a615d1371fea30ac9fd8bb89feb4a64a068ec9118a2db47fa8b1ea81f296418c853310ad50365da8b6116f23fd459553fd8d023daa9ebd1f1226e4adc9eb93f9a7fe2e0a9ebd1f1226e4adc9eb8bb9118a2f129ebd1f1226e4adc77b8ecd0b864f5c9dc88c525322db45ec8b1f088e3bb49fac96b1d9d4f5e5ef8b6117ee1b1c399892b136636a459593b987a221ea95bc8bd26b621ec9668461072a0f449dc8015229e47b400980111b064adc24d8a68842b085481ac73f0ece1da47f29034a78f0b5c42b525d8e7e1d9c3b48fe50446086c8bb42158e7e1d9c3b48fe5043e08548bb50c18e7e3e121c1d32107061ffa28ec6490b861cac28e4ff5864a104c1cc90c0914b0e8c452451d9fea1472851c2012145406e64e8d9a9a6734cc8f888b9117a4b3441a887b10f20e547f98d39078a0f3c9e28461229e4f1c008801522e6004c4ae901b1552280a7f9c5dd0cea43740e081c524ba1ac27b2c2db00e934ce8f893d728060e541e783b907a24ec47b28bdd17aa2e0c5ef8b5516762db48c38aa9088e34cc7974f65a26e3d9443c86751fe53d969fa93f90d8e4ff228ec72b097a1e947a78f650a39502e1cc8a88832302ec0c880f6988b0c6c4318c4506c5301e5f48b4716562de439587a7180d50263959407897a4afa9a3cb7916ca2da49a38b6ea80b2f545d48bdf16aa2cec5ec8b6d27031e9c9c05403a3e221eaa00c58110ad3fce8a093f51fe64ffe4628b8e9fe723149fb929917d22d1c7f98ba2a7fb44dc9fa93f927f64a2c5a591351a162c529fccbfd17864a849fc53fba53223149fb8b79168e0e5c54e53f9a26e29fc5638b0717ce2ff45bb8b4524e22d7c39592a9072e2a229fbc41325314fd69958bb2a7e721ec1e8868510f14f9e94c8b5e9d333a640aa53d7a3e2339a9d8c57317dd4e963d68b3c9d7b2f745ea8b8321662e5c3958ebca6f749c4988533b9d9a2eca98dc3971a154c2e43e81550d094b9e09090d8a5c32d845d18b4700da2caa95fd07b0be547c652180a6a27b2d845d18b471fb237ca896c7d307661d8c72550ad872e0e8c589500b9fea04427fcc5150b5536f62ee86ab0d5236f495e4fa585fe09926d0d3b11651301e10680d7193d2a765da8bc509362caa389c7430e251d8e3b1931a945b0cbc047845b04c242b23bfc21b20150f661ec877e81830ccc06048e9a64a2a82469c4bd1745227e00893a48bfb080406592be8ae72fc412bc8c517ad029e0538bef11d22f5c4cf8211918a2fc2053c8e9180e267c3eb87d900a21f2c3d080a7168e2e8c5c78bfd17d21cac10885d723e22f7c5e284ef0c9e095c5b0831f041a15cc33f8f5716f238b41cb88d28ae72fa45a3820d09de2cac97080450746258c60c899d18e209f4291889f1e9d095e5e28b4712722de40f38e2d064a08ec59589f3073a041c6fe4211980e1f2c474899f014e2fa43eb8ba3176a12f43958bfd171e1f645a387a117be1b1c1088b61063e104c106806d189e4a3c5958397178a3fe45bc4211980e23a44cf80a7176a2ff45ef86c70fae2e8c32d87cb17d212f43958ef7171e1f6454e825716f20c9497340a791d2301c4cf87d90f961f5c3d092a90bfa2e3453f8ac7160e2e845f38b450e5608442eb91f117ba49c45e184ef0c9e28b45af86e1063e257c2e685cf014e2ca433f8f57227a2dda053c4ef008a0e8c82c894312ba266413c8f7f1b92148c2b980a6945b175c5a28b8d12723d445bb92a11b422ca2108cc070f9617f45f3872b1766301c3e58be70fae2e845c688e9133e4aa43ec87a1145a2d7c7d2831f0b863c0c5e1867904213e965af86e1063e3e92516cc070f9623a44cf92a90fb21f5c54e825724e5079e07883cb0cfe079a2fecc070f964a6c60387d711d228b48f8899f0fb21f2c3d088c516762e5c5c18bb909de44b494c930b230e2db46c683970bfa27aa985c8c5172e13bc5798ab314d61cac7ab8cc1163e19141d18aa912c625746389059115e4cea896cb3b0bae1e8449c8f51230e2db458f8d8d088e44b28f8c671042144f61cb916511a7234c4f548e7a2ca239c78f512d820e0e749bd5055926e24d2821c3c5238a037a813c3a3189d3e9649589dd192d3c8e25e8c0081bf12f467e831b125627744d98c9701be17da67ec4bd06c60d84065820119f93b9e0f6803e945b301c3e588e9133e1f643eb8a2d0e56231459d8b9717522e0c89e8bb9153a084494c93710cf2104c62783a3163d3af659d8bb917522db427785c327ad095e1e287d90f961f5c660832f12721a1443385e50bc636bc92b832f23f6095a108c5dd042218f249cc3b312712a762ee83c51df624e454e8dbd0d621aa46cb822723e245dc02080bb24612a762ee8efb225a190c95e8a9d1d7a1aac99285591b2e1b940d08ee6945b301c3e5929a92733bec197935310da43643a5932491d3301c3e591f511d23c8c60387cb24d23c3c3ec87d70f424f9c5c68bfd17ea29fc5638b0717422f9c5a28bdd25a224e49388bc3261613bc32781111eae415445b8c71165225744cc80fd145a011445a85211cb2))) (q (q (ReplayFast.packedGroup 6 0x334c4eb87170b52166c42640b1a696275c52183c519a607240e381bd19ca12242468433238a10c488d941f19a61b9c2e180b124e72f745fe8b7724e6191c4478e6d24a3504459440b18632334c77f86e727321e843eb88490162156492887fd0e9a0af29ccc8890b862204322939928223af436388c5268e2fa45d183250a394e66444940b118a4e62a05cb791cda2caa9f6c78b0be94e665b68e6d163d4d2e4eb9424a4af24e4433925693af0f144eb887aa0bf27ac8b249d799f2191466987090e0e1b9c521905f2696275c87887d7219247b47a194191112170c973c32523413f867f08cd2a2870c6c8a191369fc3290c5af92990e0e1c24878902099e733cc49c4e6d864a415470749d7856e338c57e8cb0856f11b4909421585ea0bec8114081842a2fb497380810e561ccc5f989d717ca1c2462c883f06223f8415b4081842a300c5ed8b8b17624b9c04089d797f6290c93e40819486316416f831f1782170c5f68ac30dce2fe444486c71f5a24d44af89d71a2a24dc279883527f236ac7d7939916ea4ba408585ad01021c9a366c3cf1cd9085697386cd14860854744d40b27610856a118a43042a30ae5c18b8f118a2e3210ac85f0e561ccca1186e71486509410a94111856507a10aca43068650a43e5821517ea4fb45fb4c2b94860d0c8d49429202e1f2c7448c2b17fa2ca45bb92a11c1e12ac7674e8997ea104c744542b879e0c6476b871703923a9aa14d3f117cd5096521933aa8471ccc39587070e125094a115427977e44048f654258e121c1c3738a4321e24d2c008801523da004c864940d1412280c20983e1202e3d0aa11d2952202505aa06c011002a004c507940d14051b3697386cd28272f5ca058bf1148623145f7540b8e0e1c248788d348d9b1b34973510188be4402366ca430d9a2e345c193ff26971c1c38490f122e51b361a18a430dce0c7c366934b28165044682941f063e508c5fe94131741508e2e1831f1112257c2778ba3118a2e5aa05d34b07a2290c37387070e1243c40088ce3002a42c48f68013219200ec32385c3111203e44af868109de50629a5ca4317663b3482fc7070e1243c4a0b46cd94861b9c9a5933b2816507c80b91a9063e1b9c2e1942315662bcc58f8bdf17ba2f5406b888f1e8e104c432892b1382259c4d98faf06aa417c6d581010d9a0092a11d1a9063e1b9ca118bfd111e473c27780951741508e2e1831f0d8e222449588c5136650866d58b2aa81746a4a05941f978a2ee4a0ec8c51785502ea058b1f17ba2db420983e0a8170c7ca0e8a7f160e2b1c5fe8b2925422ddc447940aa83b170c18f8889139a23144e0941b9656383c5bc534b8dce1c1c38490f123da360ca0b941b1e860ee422e934aa8370f842098a432191505e0088015282d5066008801500262832a0bc01314d150567238a8aa82713bc44791cea8231f5c9fe540d9f820adaa02c5cd09e2257a973ccd317da4b9c521872b17ca1ccc5f991712502209c9ed52e799a6300c5d88b8b23e22f0452192e6a7f3036436485f4a5cf2f6c18f85c317f24a0444486c726b624ac95f8d39136625742588b751b562c9c9738ca104021d749fc52e7872a0e5c5a183191da640649e781d909194b7606c85f48b231e9c2c843758f520dd251bc661146d317618e8c5c8ec7005c97347618ec21d8a90cc70525b946160e49218a2cf1f348b3515d8f9a46127a7c7a51e9d43ae19d915c885310a48754ab19b9a2ac2a01c8370e8a439449188b90e1a449c5844c2386f2042c0848c22803f1e9c00f51d38732474a7bcc8911ef149ce8ac9272955b1eac55642b7a2e20ada8a6c17d229944b670d912c99130e8c644407f8f4e01fa973c33b25cd1d8e39e87629973027465c428788a60a1a270c33109c131363258c4c9c031d247005219811e48628c4c23b23113bf63d68efc85e3114c17853558f4e4d52135c07304d5137e03984dea6af18249ab528983924a22452c6631149384e3308e12a4871ccc92147798cda1de2775c01b1dd53dde5588f76a097175482541ff8c9207fa07ac86701e94c6618f931889f3222427c51538baa454a9b4c7a310e9456e3a1915aa1fb193c87e517d8bae45f2875c32f21d508663a18218a67f1b449b45277875a49da8eec33323b9457e049915e889b1cf422652a987ee4cfa8acc8ad2551389e19891588c6b18d47134953893e254a7eec3cd1fb943e606c86c921f1069e0d3816ca7f7206c1209296a7f31dc45f251498c7a452432142e985d22dc29ebc14121b12a7654e8b6099a7290c66952e1a5c22fa2982d40517ad406e42b8ed30b7d3fce1a88e8fa6fa25726b8cd6302d934ce7478ba499a747c443c9403077234cc6698ff307a20f3c1e283950c2a47c433a8817a76244dc10a881717fa2ddc5a28bf517421eb49828c731c21205e9d8913725323b3440b841327f1205e94c864527ae231458f8d7117b22db459d8cd90e66205c3d6901aa7af2f7c5658b0b16562e8c5fb8b79168e4b1c06b873304761eb402289631912322c60c899d18e20824081827b058e490c65c4ff3a3e221e445c88bd259a20d47f952b799ba08847fac299052a0c341324ded9ab20a5a6dcc5cf1bd933ce39f8e4a99bb086c66e4cd3a3e2339c8f88ce119a5317606b839918b9334e7fa8bc317662f743238b7716be34cc8f892b717fa) (ReplayFast.packedGroup 6 0x1021c0c381014105d605085dd02ea36f292ec3991b3d32ce05085dd2636365c969815d024a190c02084ad19650576048808f02f602240ae82bf0afa2942350d36102fa115422986a121b905d637281750d6245242b0803c9b23231473b455b88a2156c19b83b901423e04a0685dd1c5207e413082f305f2102c739848c8ab702841dc8d490246114452a940d0bba364476890ff15fa4d042ad86b10d5205d452186e50b020c643ec885693bf04741df89df1f012a561878251052d0d662ee87cb0e7e497443687690cea0d6454a4ee197de2f9c3958ee0a6371d0c04b52c1a6fe10226efc74b0ac242744158dde895b12b42549038a4a30c74036521997662ca48a08b5f17ce2d145d091f590c62292014cbb317ce2e8425e8028a3a7048c67150398bba4af43584ee18f4a325a6d8c33d207136461de8ed11dc20ef47688d909af32c944018b209883177431d863d1882140c6d846a78d4e2e4432f8b168d4f196c3348b188703177439f93931fca0e0435386b10d5e42746bc512b971e2ed45ef8b61063e4b82821c3bd1ce136c66d885658d6215943554fefa13a1d3a6c8c7010e0a18c457e8d90894714fc25190a89dc31c04382801324313b4619b8463225533f606b8c8a996712743b34c418bba18ec31e84a51b621ac2116c2db0459285e08e8cb28d9b19d436649df960a0e3a131c03d007e0e3a050c86f01620284a118262884f1234243819903b9098e0508bb9178a290ca0e4211a0f636a2050c86f0162084405083311dc6107c131845719e22634201426394864ec4521933b148608441318bd517ba1cac8f1821117aa21bc0588c410b86028477184271a32113c1138d531a0a2e5c039904284c7170c05083c510de02c4198841f06c60bc477182111486191c50b8cfd08120644a0889df1da2098ca054cfd9dc2263250bc6470b860f14198841f1dc6290c213844f13be346411388c5142d277e5f382631741113e3eb8ce684c71cac3d28cfc8143290c108886f0162028422b8fef21e24b3445e934b225234d486486e713be227c85886c71516438ca0c9411273102861088a43089e47d42278a43042221bc05883d704c64cec9f780a118572314780426394864cec2278095148608446158bd517ba098c5cb4c2b90de02c419b845107720e3407e940d045e290c227821124d2338432385c30f421f5c86784ef28162e82227ca432762290c99d92510422290c43780b10b8630ac5aa8c4115662f545ef8bdd16da1cac18e89cd128a25ac4f58d191676461c10687a7072e4d54407827506ee20842278cb89857170c9288211148621bc05883d70c8e02843638d191da21cac61586f116c22d1c5bc820d0f4e0e5c18e913d1a1650445954c2b9a321b1c32385c315164a644628ba328224fc46154ed1918a2fa2050c64716be2f9c53f92710e56474ca088ba1097a1e9401480a106321f64768525190de02c419b845126864d9c1dc838d281a34846708cc1160209843eb808b022a1a128e9cb0716ee2ca48b8c31d0b863a144e0826d23a5084688d82108daf157c96086ae8423290c43780b10f96084422b8fef21e24d2c43d92cd117a44a41e886e713be43248588d830d8e438a108ca4310de02c48b88ec72676405c3e585c304222f5c5aa8bdf17b22f7459d918716da0c74776839712d627ac72286d7020e1eb458f93fd172d084680b864724a2084480b864724a2170c3e5931b2532231418e8bf7168e1ccc7768397047625ac4f58e45020e2cac9fe8ba30f5a159a9afc3d10d094c6e80b9424a4a3170c9328bef16be49c45fa8b77063a1ccc49a893726f63a149285171a02e1f2c521873f22e24e4c1c08769281e40d454894111cca132c8d5835b285a50a498d941726be29a2a14d0b126be288a98dc5c30e7e1da410094290d8e23145b08b4716560c7498d542da192289c9afc45526bd503e3e58319281e3e0c42b542996ee50964628b78a84738f4966912923d94fbe9f78bd4884f0cc43a682bb07021fec414801302f610249b3842692ef170c4bb541f84461da284dc331084e426c1b1822301da01d2839c76f010e1da24efcafd002a338c7a1907313bd504e85e82bea81b0cdc1c5531389e24c4a9f8c31d16f14ede5ce87ad16814e6671e92cd2252360a9c9c7cb0f254d2e71e92cd204244a6384846b11793fbe71e92cd22523fbca0b4d91866e3642973c039006a00dc86752738ac2057292bc561100144a623493929fc30cdc1c6912907252c063a58b0084c71e941314ebda38a123a744c72b25cd275e444888f17f902c60588c7f01620c1e18392cd18b24f3c9094307917a4b349e740b199a6290c74480811fc202c4521872919a61cac39983071d7a2f9c5fa83c513ad3af604080b11fc20c1c395911b27e130ae5bc8b471656506c11d839d020e3bba4ebd1710f961d9c38b925d09aa07248e28062860f1ccc3958cf919a61c1c38483c5060e21ea48fd3b711750c1e87887d7281a1a12058ccd328263f844eb8a431856275c5218cd30dce4d2c05887171d7a405c6708cc11a421e843eb864524ae0c1c5fe8ba125a2247a75ec9d71486507c5218cd313ae4d2c37385c324e602c466989d70e2e16a42cd8ebd0f96213275ed34b1112170c4eb8a4319a61b9c9cc87d90fae341475e86c7268e0c944af84ef281723145d153998162)) (q (ReplayFast.packedGroup 6 0x13bc382886d06360d043e58a0311ce1cac3a78a3891cf11741dc89968e9f13bc11d839d020e444c8b2434199c2339c51c8341141608ec72086e71d491c1687881570e0a1d3a0abc7bf02ad1d3e3948011002a004c69a874f09de446c80b8f2522ca282c11d839d1b811c16394865721e2004400a80130e8a209c4cf8d3521aa1b9c27788e714711c0638491108d43144466944db8ed21d9c112807309b516be12a83bd214e398a1acd1e51541057604b9129012e02843df8e3d259a055e4169194812f02840ae80970e8e1d243a2815702f60724618415781421efc67080a10f7e025c3a4886702ba3464673887b10f20f441ac85af0e0218c40ab45af8e2e3bfc342825f232d0d6639e87490e8e219c8f38a85007e2544350409782ba02843df83590e0a025c4358caf10f616bc1e8847f23563a0c342409782ba0d6405087bf0e0a50ac0e4817b011e38a404b882506ba293204bc0a106b2023c0ae870502f607243df942b1c52249404b8c31811e022419f87f0924b1efc00d825f0f361404657862fa6be21ea1acc0a102ba1efc6c087170c5e17741ac462f9b0e004a1acc0a10f7e05746c08cd30e2e18bc44083b907ca141c1ac850d04b2339c61889250d4138fe16882be9b2f3f6425649258fde24926c0c5a50b521e5a618c71723de334a3f8d41308150bde17b82f30f311fbe17c82fd0f311b9625e8b931b562c5a2a8d2af1c09142e3f78ba486b72ed4a108bc482bb02843f8815d10ce1d243a28d8102fa2b6428586b11b2e024c2a8835a8a1705f471f8ad882bb02843df815d0a16005c00d833d1b0e1b94048882f195632146188797049e096c0f681f523be01440968ee310aa11f423c84751102102474c86848f2b1e544284ddf976632ce5ee86471785142e05087bf1bbe1b944178cb30f2e1ac428593888dcb057405087bf08aa09621adc6e5057e06841ad4e3fa77e38fa6efc5e30bca3fba12cccd3160a32343cc415d81421efc3f892d304b217746ef8cab0d4a057212cc7f125a602843df8d8104b220bc7ff87969e0312f45c94d818e8e1d2439e8d812576289a12cc7f125a602843df815d067a361c009817b080a338443d83d1090245d20aec7f125a602843df82591fde178c7808d9702ba00541888831109d3fbe01f80410f353c0635486ab02f6334c25280409dd7399403a4ee98ab62c7a6f6c01500260e026efc7470e920e026decb57063a2dba256cbb517462d845a38b2b114a2fa212cd2d3095a440c00a80130082483412c4d538a023baa681c72d2279334e3cd8d590f2d32ce2d1859f0f2d32163cc85a70f35301e27786f495ff19244da4a6f8b863a12492c33f1249288e6a98b99274a2f82506c2f3109d0f865da8bc516f22d841f08b2a9403505c8ff80150022004c8f694191a6a4d6450785c309de1eb48704817809e0a622adc31d222d12b6256817b25a60d7404444ad811e024493940a1814200a43818e4119a5109e188884e86b30f3c52c83190fb219e4427804f1bd900a60508d5106b202840148a431a32244421384ad102e339c67c87a10c8a156c7668f01118a2e0c5eb8b6d163e2cec5cb8f2317a9205e5379218895b290c05089110052334c382870107720bc486490b1118a47fa213c0a11222346452180290c2a405c3e5911b10f621e41ca881686b302846a88a43014200a466987050e02177421383591a32244425683c51df6339c67c87a10c8a24e45068869066a28040454a0d9602283455049399272505a506c82b0622022c0738f1920460bec2464939a2e650647a191ff26b2360c69a8f23113d156e5d98bef17fa2e345a28b7717ce2e847918b28895b44dc0ba914110560c4442787a125323b345118b1f230e2cec5cb8bd5041a32221acc029014234641ac87cb2069109e050802919a61c1438085dd0772405c68c891112720bc48b99021063e05d2178c31108b2109a0bad4192162505c9ac8d83204201b444f4029814235440ba84ad0142177450680290662107c1e282f110da3ba47f740298ab6028468c824702ea244450683d7005229be9828a23a5323b344628b79063a4b82506c0a1048e12b448887050e02177498d87cb223621ec43c863102ae417484e874108a60c443b38f8310aa133c17e93751ce629420abc33f02fa004406492c1033a055a504c803140f29dc55f8aff187914265378ab715ee30f2256c2470142156c6de8d9702ea34641eb85dd1222281c64284ad067a21b40f981fd1dc600a45048455024a190c2728ecd260a14245f08b3f16e22d645cd9251164528261eb802908164af42728e8725ae14269829299118a301a256c9110bba0e04256886d0a12115422992c48a1317741c0815d041604948a486430d621424954919e940f02844888dbd0bba1f2c43d8cb308f21154229940121ba1b946a693628703010401e864282eb028412381750702288c33a85dd1b62340c84e874b1403158499043818cea177431d863d0a0613fc6d885dd05ba4c949b08453229905d61238d190ab602842ee838102ea377c5118a008d43340c33c86a0940336c44888a69140228345018a0714722824350823b073a12f40228ee3040201fa511c7050e024d8422980108d4329a45008a0d140628e45118a0924a2282a0bac0a10bba1a846d881748d4317743504175814205d42ac903926ca) (ReplayFast.packedGroup 6 0x31b61e6804b06320a5c7ee81ed18da282c6d7811504a2338c27e8c5894170994049808f141531b619a832f04ca023c0964c59807a04b4109824d05292c26238848c941f007438888be9417146400c812c9377044c0ec8e9691a70f14790477d81e60f2c33f919102bd1c263b38ed310ae14cc7c147078b8a2f4a381c5cb13751c0639f876f0446086c8bb859f8afa01d2183cbb511a62fa20f2c809101623e2058c0150022004c507401d803a02c418380a121ca20dc3a288b903ca2c22183c59f0162290c183899e8b3f4404058451d8b860e6c8e88a131422331c1368941233243e479f86ef0de630f2058c0b10bba1c0c45c88bd0606167c6f68457226102c600e80b10142282c7aa870102ad02c652180b11b7e0adc96690508163290c8a48709003a31b487883070e0e47c40588f0f27c64fac9ef83251b4231648a088c917ea1ccc9e08a110a3a445c3be914d1689147628e936917420e541cf83a1168a43845944c59a7d64f7c5d48bdd17b231645098803222e1df459d914d873e1eac43a4da1a7be4fac9f19149229a450446485c317ea2d7c399839b26fa26cc50888750f561ea45a28ba10632351c82793c522aa2ca46d08719186945560ec939ca29b2ea45ee8bd916aa31642e1873308260e6c9be8a1310ea25743d5869f1942156c59d8201163e0c647ee47079c820c1e3838306a29346c45e05141976223245d947099eaa282c6978307860e1c248274dbf8e1236fa89fc9370c4915960bd8564a2531cf43db8796a2230cc41b150f3896217ea332c6651632197458f4d01823643ca2cfc5dd038a07042cf8d009bdb00446f65103847609ea870c319213b3e547ee908983da09923bec3190efa3374132505d96d20e6c5a84f9d81c64f2a7b7c74915410b4e16982be9d3308841e383608ddf13cc3774c5997ae1ccc62c4df584aa489202fc039006a017c5554d4d8e7a48aa377c6ef208931665dc8b8316da170c9d74c41a3da004400a801322e6227c81085c3085e283a612cba9184a2f52605cb7d0cba2e0a526c73d22a91f763b4821f00e91bce37987dc943f1ca47b749e391261cb44af42ff8f721cf466942fb806a245a0f2c01d01421d1441f87090e0e1c0c17f82fb04b2079440087c5227d1aae0cc843e8d3f2f5c3d48b968ae329345cd87af17c114be29788508a6f39b4593442f8e5a4df20dbc7c91d31063e96a876681072f5c5d48b9703fe2ee2016cba91bfe2ee200ec02d104e020c00e88b881074404016c02d0bae020c217935b1c8206dc26484d30a6e471435486b10da6464c18b869f031d06de2178e411a724d6c041802d0bae15c4605905d188220b441981b70d9e44420dbd1f1181615c42eb939b0d521aac92c81b72111007638487071b9a007462c4083805a175c6a684d301064d6c72085370d521b4c8c983170d3e37d455c88bc8d3f00b48818d468a6f00b44f191032139020e6a685370106464c18b884f010e353229bc7090e0e373400e90e081073e840419357005a175c30685330a6e2132041c7090e0e00b426984c91b9a00748d5869f01063e74045904f143d35362eb8d4d0da61b3c217935b1c8241744199111a22237d288bcbd511922f9a82ece411b9a00749ad93db20ba440e50591f0a1c320d4828414d89160534243469f8d3e1c2438386cf1b9a007422b8a5111760bf4828d04f060d35360168d4d085f373400e87070e120c1c2178835209d10be38487071b9a007418388bb08be413a0c7d051031e10bc24550dd8416122a844d0dd238a422286ec5bd2472215c29e83190099427e16b8850a13b4be44f1906b8b76213282ec02d0bae4e549cd86d323261b3c18b8d471be941460bc8df48b3f167c3584c41805a19bc62050398cfa427a65fc82d197d40d656b906b15a5408e5f38d9317dd15ee5e18b2916be2ddc1d3857a8ed71f543b5494da63e2534588459f8b3e12942b24edd879a3b726a6c5d7270a35327a7cbf5171a4df45af442797ea1cb45f3402d805a209c21388b89e4b0e5c5ba4d8f97422f0c6c78be69a9b175c9bc86aa862b2ee47a78bd480d71cd4a02402d9e4a175c213802d272e22f41818314805b109c720806b1e4a109c8f8801d1a724d6c2eb86a9005a1aaa035c4271c823c948f891930d9e01aa18ad2cd08c2437216cc315043a0a62035c317203500b6926806b26ae278c0168d4d0c1a11e418c847d0d1201440aa406b8bae109c355801d22c601ac0e0939a80d737342eb86ab117e20cc0c7939b00d6182c0b8903102a60b62526c7a30f522e62213c01d0e0e1c246e684270d9e16fc9748c58884f37343848707003a31642138707106a0c4452644279b9a1c24383801d18b21c0c213808708ae00742eb831100d6182c9d98688884f20d42134fff97d62efc5ce933316813e7619e8013056a4ab42014cf799ee149216cc48905b212320bcc1790ac93c967928d2e9087210c45c4f259b9a1c1c384801d1eaa31668278c5896131c1c3848b089e2f0c544284d9d83b2367277fc25324493a66129879c9b831cf47ce4d87867249ba677c0e50c1d2a1682887fc949b213c2eb8853010e16fc30885792629282e3838914924b22f493584888e0b1f4467743418e9e13bc42f8e5c803b1c047a885d7259a46fc8788d1900264d646718015002250646c180411e2e007432b81571a6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19b40208ce315fa22a44a88a032832343c43181748cdb19b4a0c8fef0c8a00540098011159247b432790b08cdb19b47f78015002600446718041131e47b485886531ea2360a7f7c013002a00447f78a689feb17bc1a94fef8cda191443e90b10cbe0f446c14ac98baa29f2336d01900260054008804119c62b24a0c92790cc219b45348d271b052b2680c8013002a00440208ce321622b2432e898f14d13f66110889e9e4f183c2c18db49e1f422414c4ebd976a1b1c5fe4eb58c72071c66945af8f8e0cbc8f592070b5d3a5e39e8f631cd7460c3cd4e679fa23fa408d91f89c63274c28682550f7a1cf46428df521d63fbc19c8e5f22b6474a6b5c1a10e961dbc2c1849f1ad601d2710c01d16d62f346dfc82721a93686577801d161533be4438cee9b3b1bc43748cef96f200745b542819ec61434815873d0f7238ec0f6828109b5335e03786e2999717f45904cb597fa1bb45e84ca38fca1a4263fc3b31bc502e655080b906b131b60ae838098b32ea461283130be52c265dc85c3175125667ec801d027b256409e8ba494db2f245e88a0b90062f324ddcba1097a2f9a07bc0f7033e22aa4acc13d1cd522a6894882f05fd1e563df8ce68e2f2bb409d41338e2204cc048897e8c8319044bf41258ce218dc09287118ce2175484989a2824b19c42ea81250c8302440e381331c8504964bf81250c1a006436c84dc8c6f175430791d9017200644d193490c7d17f6083865314f114fe33f85db19dd14c687e8bd28a5b047407c4505928243f227ec22300e913a65f48bf70e7e228c4508eb51489128e27484ed184111f67de8bb087033aa45e88bdd0d6a2eca189c6a7172e198c58f430d87360c743d78fc885b31cec4e642538f8e21ea10ec4e52049084e3e385ae82ab17f42fb414d838e0e22089cbb11f7a04f42fa40e180960f34129831912b23f7457e81d901c20b6c24740e1809600fc18c83cd12b23f74127811300ea08ac0708ee709963d82070c3cd01c226ea089c0730b7a08ac26a87950a7900fe1e6804b02260c340a687c904a6451c1098075063225647ee821d15fa07640aa80e3007e1404773421d8b7a335a109c14d0f9208720a7c86910d612ba0a6cca9029a1a04089814f0a6214b418c92810b123884125414f829a0c4c0a7830d05b2084c04987db0632092c7ee835f03c10c4e18682d90426024c08983cd1d2e1f6c18c824b1a5a0cbc23b8362861b044c1e680ed03b63a5a16cc11300960f340ec8155011e1f6c18c8fdd04960d7c22d8d9c84970f3484e4213879a012c10980e30022332c18687db052e356473342138fb6012c1e68213007f0f3402582d900ea0f3402583190b7a3e5429e84c7007d053608983cd0096056c1c08edd01c60764125847d04260c4c0a684a3029a11f40898edd03b2012c1e6815b01e21f246a68253002a42a2251c7db217e14fc2bf82d900e905363ed81131dba012c1e6815b01c611f40ec82130082140400a8ab5061a3fd414b835f160a0532189c64109fe0b7210ec21d06263f7223ec11300960f340ad80e30fb60f3402583190b760a5c7ee854103da13f401f424b8096092c3ed8f268497044c76e81d900960f340ad80e30712084c99a804b079a044c76e81d904260e2423e84a28427084c12580128947012c1e6811302b6038c0788a6d007e335489087db256e42a223ec3890bbe18fa1c4c711003a1c5a1c0c3cd01da076c76141138fb6044a132c01d18fd094609e8f0f0be904f62e285c3176d044e08988a9079a012c09e8091023604640ec92b71c62094400d90b684a304f445483cd03b23b0c025811302323fd40e2835f091104f608988a9079a012c09e8ec31b42328c1288ce30a063c9c27e85a718b2005c19a81151a6e099414b847d117e4a02128c8a91b42044c1e6804b061a3f7414b821304a2282c08b84ff0c6e18e41c0413d822622a41e6804b01e2038c076813d09464c941c4853f09fa13fc6718a950259128e00d821319ba32d40098c590a0642a21c4d325098e471403a83130711044e45483cd00961f248a382530226338c2828da10a8214fc07880e3264a167426584a31a82235c09641138f920f3402591471152044c0e281d901123b0c28080ed0a8214fc2bf91c5278601d2454c3cd009631b43e49147115202446df91c5161243e2454c04b079a31b43e4825302820514671850520a2471475e836904fe1e6c43488a8a0a331b43e4804b16124142129c253061a0a5a87cc113011214042de853c9b7f050463687c9079a012c8a3814506d236fc6718113038a02248f384850a02438613f879aa0a314142db853c9613050463690510f920f340259147028a131c01e8335137604541b187c9083e0c6414b8253161131b66369051879a05143ed83191a8e3e544a38461160931b61e681410d0231b41b48ded886a4a02636c3cd0d02050433b905118da4a048e28d3724ee0cd409681c51b3a0a346f6505190d24142636c6812502084c870803d0cee05041e6804b086a34dc93b886b025a07146ce828d18da48f2870c1410d020f3419a90519a6e4a02787cea90d6a2f426f6c213028a0f3402591c506320e266df8297090a0e241324dbf8126023c1868297160a12126d0c3cd00963b0c2a0853f03b615fc665d1c5245201d2636c3cd009631b408b850309fe046c01e8ccb19c5) (q (ReplayFast.packedGroup 6 0x13a45fe4a398bd2225c5ef8ebd063e22245658a83178a25649339263136626f44a0898512ce4a0451c80a117e24afc5e98f310e6a1ccc66d87370d22421c80088d50ade3d2251cc31f08260d0c5138cad258d289e3df93b886b725645e2835b1896506a418c831105e0032502c6f917a1280e3a2882f1e2610aa500c745213127fe58d8b3717262e944528bba828f051c02749db87623e024e9c82d1fd127460f6825e91cb384463988e490b337d4718825513a632340e2838f0a1a485a3f4c6b710be21643f4498f806a00dc7228a9a93070f3466649698faa30324a8c5cb201524e62e286f9198519b637c8e2a8c031cfc149c8a10ece01062c18a56802b11bc00640138db618048d74011897a2c5a007c3b306c5003649c91ff003a2bc40098015002201040188d3515fa0a4c0069359012e40643368cbf105a506489487b5140621d45098cc704da0d64513800f204222848de86b31ace29a2034c353069e06341678068850701141414939812e24e480c4031812e406401891ff1273231c85848e5873e08ec50a482390c20c8419188d51f1224144118780852700349ac80972032338c00a801315fa0044149400f801e0834472489f91222812381c73f207d0dd61cf8a11185a08ec7978443088a0c944a08cdb21a62ab2171ca11185a08ec1cf8a1918e21eac3c0886106f60ddc0d887350f0a414c4a08c1906ea041c0848f8d187241941714031802a004c008803106b229745134359812e31e2149c395073e03d451c4031812e40640098015002229a4827801d15e217140069359012e40643d5866d002a004c00889d1130600c4654902121620e9400788750d6a284c663826d1fee4fe4451840d084a29144ff856b112a41e201dc72b1bf5003604b90192162003446391fe801b42c404b901900260054008803b15fa0074578800d0f420c6414b8293072a0f041e682012042360c007826306b229a2131c6b50b8a342a006cce315fa00347a18097203219b413188750736227a131c2631a6a179e18c87c30491098e131941919c62bf400687031b06098ca0c87db0bcd1c0e50889411426331c7a1801d15e242c404b901900260054008804119c61c0c8f6898f14d2430c44fd0211952413a2f3c77319c62bf400683190495098e5088941142609b4663801d15e242c43368013002a00440208ce321fa47b42f38d831a4e29a435a85c50be612f444f83190f9e098a2f3ca111282007457890b121fa47b428d8a13198e025c33680150026004409785e714d21a2c35a90c30b8a29f42fa85f3204221ac06584bd1fb24c8a2f3c09720320d6652e904e84c70054009801100762bf414b8293072a0f041da83cd040240847a18d83063a367a0bacdcd0141055e4b4878481eb11741c8409784c63d0c3368013002a004401d8afd0162025c00e815715e234d407a8ce720420c740ba91ed1a76017453490c90b8a1af44438d512832502444f84db12221ca46c18211216105d604b80f519ce408400e8af104c63d0c0098015002205d4a0c91bf282242c45348d8305bb1ad437490e282eb025c07a8ce72042098c7a181571a6a2bf400a8013002200ec058935906824ee46c140f595fa00540098011007602c49ac82631e86025c0ab8d350476007457887a10fae1f2ca0c8a0301ea47b42778d8d13e224dc87e90b081eb025c0ab8d35002a004c00887cb14061cac3eb94190f42098c7a1801d15e219b402e8951219229a444385c50d7a12f495f89b5001e0c9410090211dc627fa04bcafd002a004c008803b01624d641318f430cda025c81083c51bc603d43d087d70f965064501817523da24744a889391c4e0d620bacd350e561e8411d91ff0cda0054009801109de36344f8893718d2276c0508f511b061d3c4318e5c81eb2bf400a8013002200ec058809719ce4082058c7d919fd025e1a191ff0cda004c00a8011008205d42f3809715e2223416e80f523da1be4058889f11521f2c500873f09b502c68f69419002600540088a690b8a098c7a1831d0cda010425e90b10d6a4afc545872d1a6a02c407cc7bf1f3d03d616e94190026005400891ff0bce29a40ba809715e217149ac83430076338c07a8a03114a360c1e8867901f103d600980150022010407a42dd82ea47fc2f3809715e2004c00a801114d2098c7a1941121621c546c186b51b4a47b433a82dc868308ec1cb831d020e0d0453ac4ab1c89179e85891bf28323d446c18011002600544a891ed26b2098c7a1866d00821bc453a8d3511521efc7cf8a03016229749d6417584c63d0c8ff866d0026005400889ff088e05d44a88f5123da360c767810712e224dc83489db1486343a0bac013002a004453489ff04c63d0c9ac8397063a0d0c02085e711521efc7cf8a0310f608341e88d8302ea367c620895c8bcf004c00a801114d2098c7a191ff088e4d641cb831d068634d4050823b15e20ddc2e2896b1e8e1ca4395889f0f9621e43b490950e11098e671801500262bf40088cb120420ee480b8d4904c60e4450189ff063611746708d1923fe1e843eb87bf26b2223ca0c8d35041a1cac2f38a69192e02844ee8af10b8a24aa2f3cce315fa0ee41c8845d23fe004400a80130bce343e85888c521912b2637491a092a319c456440f58f96136c38a80f482eb4d648108d83002600540088a6901ae) (ReplayFast.packedGroup 6 0x154618e817508fe1efc16d805d14ba091c09e855112d62654413899f114622ec8e583890b4210dc8b64995a4d235a44e646e596662cdc6d18b3e8aa301740ba8a5d027a11fc3df87d9048e43c418e89030fae1e8416d886f0aa21104230800d0b0e20cc63e859b0b423414841916d24d235a44e686e513820e5c996912316711b96682813d063a263c698837706f2461c4ca810b0dca4ef45d646e5863a49a46b489cd10ca24ac603894513d6259c4d990351ffe3eac79f8a89100e398411b8b3e8aa301740ba8a5d027a11fc3df87d9048e1f5c16d88bd117616a41c48849104e06f445092691ad21234359892b072a0f444d989ff27761b942a8490382ea11fc3eb87bf0fb21e8416d8b571b7a2cf45b78b9917c208ec1cb8fbb17d2017452e8bbb027a2eac32484ef03fe055c4e4881512053eee16d847f0f7e2f843ec8b3d072e08ec7dd8377088e091c5c24fbb85b611fc3df8be117aa05d45e487d7173225ac4b88cc7126e43f47dd8a5d21862eaa0bac47f0f7e05d2895d0e116d543e64e085fc9e47288c5e98bc9172a2ce458e8b81174e2dac7918bcaa1d7448c8758b551fda43e45a6512396822cec599872d21f31ad4a0350eb94d208341318b96a1c32f245ca8b3916a62c745348ba6a1a72d4c2e28b4ea193319c64b50c58122023c42250bf85b6017489550b796620c7c59650a996621ecc5bd40c981920222603cb4b16fe2e145c38b8317022dec3748c06a14f2dc45b68b6916ca13bc6ce895e9fdb3fb45ab509d8f3a1e5c0fc825ea13300341c4935aa12b118424541fb832a27d420281fb057d424e5b8934716d9422618f8b7d114a2c5208fcb8f063e2d8201ec11f007937d65ef92e11769340e5a38be9176a2fdc6b08d029ad347045c4889517991c1e3838bb48a67111c97143e1968e2fa45da8bf107c21e9c3959411227911fe45088a3148a21ec23f940085b71f2c16d887b08fe228a020c04111410b6e3e5885710f2228445194010342406c03a853305b635a2506c3011419248e7aa89231bea118400642f1811e0bc2732c7cd1cc93cf607a8b3b119232a45a240f5872a2cb479a83a7161e2cec79e88c7023a2d1c07a8d3921e2486a7edcb4110062cf27bacf6d11750c461888fda9e7b2cec4638b471a72117415b90d5105a20cc0a689968023004458c4e6b9cd61e5a651c9cb194538468908f74998b37dc8918cc5001935ae5a88f3d0de200745b044ab820e0e7470784ab1ecd2a5654a8d6a86bf07dc70840f786be03da7bacde70e253d860e483889ddf1f4c68f4709820e17f41ce823b1ddd14a64508f7511450a363e5873d1f463d8465785330a521c24426879b051a0b5c8108224a0f31d0c112506586660cd4044470181da0ec41b1400b927e2284451800b03421c02073c0e7011141462939254a09f379c98d5049874604e409b81cf260d3db62d483889e2f13f41b04e638e7e3db26b5c73f114622840d0807505b635ac8244a95914231ac381c5830e0514be87e8ba8867f0cfc044430f8b4a071c0064295a27e24d208ac2550f86398c8e381c5214e47e48f387490f3a048408a830f23be013c78b822b05290c3e12a87c30f3a465c006830f0a5e2a5281fc3bb241d40961d3839917f634845bc4c85990a063c3cd50218036005c773878f0ed1402e414882b00193d065ef86150bd2290c5e986b50c8e1ba48058ba3114610945c7843516c20c7c5218f4117a61ba432386b50c2a17142f48ec720322fc487e89c1198e272c44f85f30d222fdc25885450e0540663dc862f07c9402e3e88fc119ce33841ad8b609fdf0cc42044fe9864a43147974fd9978e23145e94f8b90ce1fec2d187fe9ed7244458f8d19167635445cb8b551ed605745d48bc70b8a22927b5c911163e346459d8b55074608346a88b97008a2f5c3388cc10c6e461c258807e9e9317842ef80889e8722e445d8e3d03920032789c3131aa246a2787c3b51a913ad62c1860e9c07118c7014e9d8cfe0f2c078815a9d0b19fc7b54e318d6a2f4a715c3cf1d39309e61391c69acf359c5ac4e278e662f62708cde724dd312e5aa8bb9163e36ac6258e849bf7248c6fa846b08d200326fac923117a46b46c1c70d0019359e5a681ff16a103a6074808895b30c7492e49ef93de2b640444d558cf221dc33880c10f720cbc88e90d90eca18b48964d35a70e0772693c2bb27051cd639a8f8a8063118422f80308ed7176c2ec808910ce135c3b54d0f8c7e3ad431d4cff8ed21d9c11184d900e91996332930899c71cf43dd8ccd9b02334a64cc86b1931330e3768ba8997f2e5c3768ba298f32fa45ea86ed17910a3614690e098ab1154201468b88aa0032045d2010f3e022c58245e38bca178c044408d8c8618f4283868a8117072462a408981120234045800c98e70c1c931417182e21aba634d1ab08aa122a620c82515fb1f0c7374af184aa1f0c5004a7d976a2d1c5958b61095a0e8c9c74a6981ae198c1068397063a367c63d8720852f1f6433f8d21009e3c3c14b4029922200a2274c397189d00a65bc8bf10c2a2cac0148bb51aaa34ec8df8a5919f221f43e58ba3168e2d8431b839517d2011411d84b1041a01fa014cb79064a2fc45ef85e90cbe00a45e98f410b8a1ad42748b611aa2446c5d1940917d113a635a85c50cbe0c941cc821104c6342439587330402))) (q (ReplayFast.packedGroup 6 0x22f4419803085b738c45da42cf80162a52127d0c30b8a41ea0bac24f19a905161978335240239aa07bc549234d01763a290e50856072471a838880b7297412380f700ba3304322805b059e05d423f87d70f7e0b6c5d58b91174e2eb45a7872b16fa225418f81451faa2ea45648ba4828b05d402d8ba7048e2df444a80f705b62eac23f87d921562d3c3df8bad166a1f5c5c88ae714be017466082cf0f422c640a290bf0d0905161d18045063e1cac7a3892b128a27ac4ee895d04fa4d543af8f7f1b920c2425d88f681ef01741dc8cc102ea11fc3ec82db24ee46f421a818b0aa237546589181028203da092c31f1269046627790cd1b45017608c805d00b605d423f87d70fb20b6c4888f5117562e445d38b3516ce2e9439584ef22ca27c449b852e8233017402d847f0f7e3d445d6405d80ba11fc3df811900b646f45d6405d823246f408c893f00b60b3c0ba847f0fae1f6416d8bab17222e9c59a8b6716322df47f3872b073a2254192874f1fd22e9402e82e68233016c167817508fe1f5c3df87d90f420b6c08c8125234a2e445d38b35175a2d9c58c8b4f21563f9c39583a3008a0c7413c8d75128a34cc13689cd00ba223453e412580b611fc3df812514ba2eb2092d1370232016c167817508fe1f5c3ec87a10e5629745c88ba7166a2c645a78b7d21563f9c1d18045112a31ba08cc05b08fe1f5c3df87d905b62d5c59e8b9917c22eac5b78b21024a0d045dd405b9952298423f87bf023217a416781750fae1f6416d8631028a24447988d05048e228c4509137081a1acc1f090931e66016c5ac9409169905166548119028a091c89b414585b611fc3ec87bf0fae0b3c65483110c621cac72381448c6332a408c8a6102ea0b6c63c8902828b0b6c23f87d7059e32a453087d90bd212b408c8175225622347898935257e345461281450dda240a294cf390d210c465f088ff1735048e1c6838b1de6005c130411988fe0ee44508cc10bd205d43df87d902323f54178852918d6160418889970c62048c319800d041616ac424848c86230b6c23f87d7059e04647ea8a610fb217a41dc87bf0ec603dc2568175048e3ccc45086b319821914220845b1a0620548059269062231e44258935257e34540a28c24909742dc9b886ed172a42245a943119e66451445a9371145628a43c585f3154a05162f484bd00222e548618b4c823305d42f4855107723304530847f0fae3cc43878685132634340a08145023249dc188800d1a060ee4188847f0f7e330432285e9059e05d43eb87d905b6091c244848d148a212c63588a1239a16ac35992691ad2139428a801b04c2450c94392bf239e3c02686c993077217a40ba847f0f7e1f6445085291a06160497289969a0717a40ba88a3114214a423a8d0c9327330423f87d70bd21a140ba8a611e621efc32283b9059e1f6402882db102a21246548247114622843598f231ace20a49348d691a06264c4cb844108ee22d49858a2b01964fb24c9c64501fa05142468441228a22d44c993729e470c0c1808311028a0e426b3c00d0232116c4cb4a6188fe1efc3ec805d21e22984661cd3921aa239c419814c94c332a423f824702ea43c4661800d106622ec2f4855118fa16848b68d6914c201743eb8d050dce1efc1679137139a429c4e0805b1acd330e02e847f0f7e1f6412385e9059e05d43eb82db239611844248827117a34145308ca9114235a437381bd226e1acc481848d214e4afc1ca83d121c243ac0084a6182ea11fc3df82db0e5249a445088271ef61fe2316c62d10d923fe5ac8b3f114a2c8a167c17514ba04f448882cf0b8a23fc23f87d702ea2974530813d00ba1efc3ec82db2256186449f86631e450b3e23f817514ba0b6c4ff87d9059e32a485542cf94ba11fc3ec87bf02ea301c47f8fe716ce297c3eb8a610dca04f43d089110c320e740228279128a0b3c65490d291ff05d452e813d1faa186423f87d90dca1f5c53080450f7e301c16d89ff00ba1c1c431885b0f4221bc66083b90c8a1d8c17880f721a615441d1907f041a3cfc5738ba71752330c2e985d1059e25144cd8a291ed209e41638869066e0ce47c48b7d057a112c45a88150ff64f72167c17514ba2e9c5538ae708fe1f6437282db13fe08341d187bf180e1f5c530886310be1e8444b8d7d04da1d7c1a7835309760b3c069824716fa218c42f881311f227f411a88fe9ed30e8c022891b128a266c13c82c7045e4ce48244f3f90c617140368bc69987330c5d34c07979617145d64a61972a17145c849ff979217145d546e59672171459a46199632171458e455180e601bc36f937681ef49dc19780f714c113ae431885f0b962e5459c8b1d16d61d3c5e5449996d2172c5b54083978a172c5e9405b94ba391c16d847f0f7e1f5c0ba89030aa2091c24c805b0fb21e8404144999a0a0b9c24c8ba3178a50545f844999e66111c60342e78c322ed2041c31d01062cd47b48bac8107341418e8083198e320c91f8f33060d020e682831d133627049d380830dca017c1cb8c571a620ddc1bc8a7317362fc437984eb0c3e08dc119810905cd120e24181d92016214a02dc247120611fc4b58d7d00b625c449b896f133a09b466387bf0aa21f5c3ec87a105b622844518d05265a020c359840d274e4e7c3728ff700be4fe479f85f307c23d1c1cb84992009) (q (ReplayFast.packedGroup 6 0x42a45989135072a2d8c89b804525d635d41178a0125213bee1e28de300fd07161d9832f071632c40e291569def07140934ef39df60222773ccaf00fd3a765c1805b171a1adc723cb81003a4ffa6cec67f1f6d098e0f6822480ff098ca08807f202e098c6a88b631d3a2df458a8b8301422e0402d8b8d0d7a01fc1318d9d0fa22dfc8718ce71695098e5c3807f202e3a740508b8116fa016c5c686bd1b861f2c5bd85c51706196c7018b15223621ec5a591371c8e0e5413187330402398c5c44ebd84022b6274ec07f202e38c274bc671198138c65b18e31166201fc5c387cb237e21e469d8e9716f619fc5bf8b4b06822c5274bd11b00fd38c61e78e7100fd236e46d93cb19ba123e3a0808880ff34645c38b8516621e9c718801d1702123c395807f0c8a19fc338867b17062c545bf8b7b0b961ba462f900d0476205486a8b6280ff01fc6608b6280ff123c43e839516622e145c3823b237e2dec7a88cf9162a2d2c89a8045068201fc5bf84b10c6d123e2478e319c622e3a735d13515b1391e5a5913701ae24ac4d985f49c632e0c4628e30891f391c5c38b850e56016c6b786810cea370c5be87d719c2339c89b848e9c8f02845c08b7d00b62e3435e8b8516f612f42e28b871c8e2c5433185f3100626cc5c4894118861c34373939e9c8f016c5c686bd12222e0c5bf8e358dd22a2a718c05b1719380e1e88fb29b9b2dec87e8b7e9ad3081c42d90ae9a07340c6b44dc3971a0cfc00e8cba9b3b2e0c3748d5116fd361e18c845d0b12352c4a381b923d1352e22e83b5090d15de2bb85f29a1b03f453c4d03803a4ad266ac32301a20d4a42dc85b10be218c2f64c8f838e20e2646c18110d9317e39581188e2f1c5c2fa4a558046295228ec64b0a3930063d28c0084a317a412844f79a9613da48bc615122d044e60181128cdb1ccc3364533911614ca61fc05b26dd23a683288e88bbf177c62f48e58f562392377c6470ddd285e19c8a16986305dc61849db9e924c5a3c4c5e325d9079e2eb81e68e030cbc38045db866e380a19dc32f13b5060e41b8788830317640c140eb86720602044c0eb011105ce0b9808882ef05dc044412182420222072c0e50111038e071808882fb05f404440c7818e022205ec0bd0111060e2ed8088817702ec044418186760222061c0c3011102a60548088803300640c04129803204a200bc017030518d600b8180824f005c09345dd811616bc2ee83b910b21792237c32f0c6a276c08e912108de11b486b921b187e1c4c1308f9d011118d6435863508ba0e3231ac11d0c6a34e21bac89506e9042e37d810b210131e65e88bdd0dd22f0a637c33d00b10c4e35383131751317e794863a8e1b44046218df70e1a025a621d101117222f441e8461012d30f643b81231179275e6218128922f0ba499386231b46041c58b477d97fa2e345bb8bc3168a12ac59445b59d7a2f7a2c9c6c71b5114fe66e80e706c50cfe4eb8ef717190cf619e833e86e71ec48a842ef90d20e3c0fc90d885db0e7c50c8a1105c631c4616894123124594085885f10c216d42c982ef12090446430864909de17144e089eb03fe336c31281110f061bec05a837305da245a19ac4ef0b961ccc44f905e83cf03bc369860c825b03c41e5867f00a21df46e18e9d037214fc48e812d03ce0cd426c90d11eca0d9229fce9d079619fc6e181b90a7e489c0964c3381e20312564c31d0e560e5c3d38f92954b08ec1cb87a720d92a560b38c3c94ab1a4c3488189092a30ca4efc457091118e633f887c822f045c8f3450f8036143474b408b877e0474045886b18be3d22045c3bf0cf23e3c60a850f0c720724045886913bd18e652a8638811719e460a850f1f1e07244ef8c8d06720cec0454639a40218e472f42598392096253ecbd71fc62f7a530c7d91cdd297e58f839916d908ae11580732035139e3e383bd09cd264e5b68d9d16d105e62eb81790d624b6c8ec487f87a621fa2f2c7c7077a36b46c3804f09cf139c6c582d7045505e62f28019012205e2247cb1517062d2c9a2928b0421051619981448417123c24381bb041524fe1de887e89d32d545ea8b9709d22db22f0c5e1003a499495a89039b9a0572425c3d304a517862f0862a908722f448a88430c6711ac006462b9e0a18cc5fa45e1848e35a2296c4ad1e9221ac1df852d142e0142296c6790baa17841df852c8bbb0f3c7a48c8f0c5621fa256c05b06224f9c25687cb10f60e5443387690402405c2ee85d500b60e042e0884b16522f745d98b77063a342a425c5dd0baa0c4425690170bbe219c3e58769040221ec1ca884b0c561784773879b1a32240a23fcbdf176a11fc5e949039d9a3f6448188c508ff2cac23f8b7892072f5c58f8b9716762db48c387ad063a3222256cd1900b60c442ea85c1095a486494c88c51d9a2c7c5cb88ff967622945ea48f7918a2cea425cd190bba175402d83110b82330443c887d0f960e5425692192256212c46288f680231a9c6d485f300222c82425d219109612b247bc8790f9632bc7b58bd490974a644628ecd163e2e0c1898d0890930c5c16a8fa8907f2ca45d9883f1741084e4358867042520fe5af8b45114a2f9a3b1cb2917ba36a45d9463391222f42318c83d107e0032188c3110a5f1c3438590f1001911fe18e8262862322e445e846108be20cc00642e79172) (ReplayFast.packedGroup 6 0x17348db8e7f1a7619a46848e86910b007466445cda82246fc6bc8e870cbe3422282ce770d6e395c209831f06b239fca0891bf1af2126c7434359863e0bcc4018aa917d614144ae42f38b962f8c5f090fd113e2702008ce77112e00745368e570f7e0044416884d109e1e5c3cc82f309ca166411783590b9a46dc32986e91d4a338490f45cda436309a008c05b01461ca40088be716be1b8444289b70b9a19fc65745cd8022016c5af88850e8e1d2405487bf162a016c5e18bdd1652194c5f38bf5100e20145af8b4514fe2c1c56380a307ae49fc9388ce1243e1df4083934d0b9a3b944b588d504da372447c49b780b62d7c18f83d717664bcc5138b291b3e3d3c4ae4885863e016c3df8fc50c5a3774781462d8f7e34ea008c05b01463f6c4428e57236e0c7c2098e770e521efc6578d3b1aa219e47438e7f1af21b1c66c8c4f12ca18b468a8010910b185439e87bf00b633244168b7d23964262316ce77112e27fc00e88c524fd07a606b8716828321bc44b8e7507a2225c73a81412012225c6518e7482832f849348be31012202c4428af7156e225c32286790cfe1a0473b9015236e3a1c0508e7f1922170c2778a6d0c5a05044bb89c1138a02bc66389cb18e226dc3488a550fca07a43c34ca399461e847458a22994718e47438897014229b435e89ff17c249a45f1888510fa191433c86811e9a18b48db8e7f1382328c89c4cc99b2249fa648c6f11e9a007493f4c2788c247ca16cc32705b12b161dd8ac4822f305c31f863b0236045c6664c1790ce305c7a44aff8b0216fa562c11d184e471c28680ea8d97202c401850884a3471423a92c28147094405184319cea09a688b81119192478a051c26904a210c409783950bc250446f189111cfe49a451180a3243e04b474380a114da1af46f180a1027a34140a0832500fe107c06f8c45156e2bdc5dd8be1198e04420a0cd05027a4afc49a84bd126e18b2051c9111bc633047ab80a10146379c365814126a51b2e19782ef10d9028e19793d7014509a61288fdb072a395c1d28e751bc609442188fdb1cae0e9473a83950c723a1ca088e7f122249a451180a114da04f435e86cb1776192413446cb9006083425e8aff177d09a69348269136626e44a08c671b6618b67a693a284d3382c2f98ff719921b2c06c84bd09662f8c55b8af717763d3440588f911aa1cec5f08235023109462188395084e2f9c5a2825116be1b841d28e750bc250445d086390f662ecc4dd8c9713ca319c68a891117662f0c97986490bee0d1c4834251968a10c41ca8251243e0e7c73a9411025a378c5d08a23176624745e1864904d109c622c845b001909be8fd833a84a30944218839517ce18b49404251872a10c45f3862d1cea0cbc00e845d0b1229b46d7838b067603f45e18b1504de024c130838517ba47f406580f114f22ecc4e08cc704a109be6ac814d117d09a65f78ba1178613bc5f389bb04e2363c134826f1afe3b82138c9eb13e235f41f1901d04e21482316d4111bc62fbc5d08f5701422ecc48e8bc318f20e0454545b3923a2efc71a8bd88863391c90f85b31af23f6c1d18e57065e0ea473a839519c233046f187a10fae1914934862d1c6e339411780fd00c632446ea8ac505e2107c88e88030ce22fac5df8e6b1739018e039843100c60782562c5b31fb635e41d48e750746391c90f8ce10fae2e641ca8de317c2395c3168ce501fa38dc1179269198219143d0832f19223754178841f223a19c40918e49177523462e590ce8c5b116422d800d1bc63304197862c8b67391c90f8395168a2ca41d183a916be39d41978de31a8616cc8fd845b0c5b0784316818b158a32dc88e84750b721814303929d0b0918b619782271baa07cc658862d024d07861978431062e34d40f045b396522d141d18b5f072a16cc2188fa68b67391c90f8b4516520ea473a83a316be339407e8e37045e16cc3eb8ba11a8619143d083951bc62fbc197842719223754178841f11a219c45e18e6b8246392627780a7219e172c5364e479c8e2d141ce8b289c8f3f6c1ce8d789923391c7ed8d79073a0ea478e8c911ce9391e5a28b2907520e7473a921f192338dc6ea818a962b20b458a88ba970b0c941cf8372962b27445c6845d278a487c1928b1516fb20b4426859b1a5d2c564168a0d17422f9c5fa801d14da18ac3e187bf168a39d458a866717b92c561cf83730b962f0c38588b8941b1f0483549d1905a416a42cc82d0f6e3e8c5268a0d13a117968798766837f107c1988429075a11446a4838b017e101c17c81f505a6238205fc0bf037e18d205fc0bf037e006223dc5af0bc90a361de885880bb500c02e407f9dce0a34723847b0cea4a2c74e8681162a2e0c5be807f0f7e339c5a58da9137a259c6708d191cd62d8a146c47b00fe1efc673828c88f711ec513807e88f72c545bd864508f50a061408e4888f7391c5be807f0f7e339c5a580d700b62e3423d89b9137a319c4b38c91170a200c5c488251cde2cc41d18720992301fc3df8ce71696391c5be873d202e3af43b4447b9c8e2df474e807f0bf611ec2588c9117093af675e8b629c8f297403f8f010e7a1ee45c68f51162a3bec5a59017237e378c69d8b63190a0e545bf92eb045e2e0c7228971126e17f47234f019df62e347a88b1500fe2e143df91bf1a3221ec6708d3b16f6)))) (q (q (ReplayFast.packedGroup 6 0x1c6c44e813b02723c7c06680d3020a2de447c8dbb19c2235448087bf064208c41a78c9d0acd14c627284ef01f22fc223fccaf19822a745f841a99ea206a21f0c4d118dd06a601483e116f22f7c5d18bc50c9e2d1c5da895900b616d40d487cb20322fc405087ad047613bc798811905821ccc258879317ed06a602d8bfd178a2e8c0d48bde87c300a47ab8bc517462f7c02d901717fa06a663989b31282289c099cbf1014214c206fc0f1184d00a6488805b02662ed45a38ba3165601145ef866917fa16d46618b7900520d0c18e80d71bea1f2c06f807f07c2261c39e89651a2a179206fcbb51656035c5bc839d0b6a2f7c5858a8307ae05745e9870722f611fc8618717040208244d989bd03a21c7473189851242421c3488bf7026e06a42a38ffc8053330c0998bb517be2e8c5958669168e2d844bf870722f60f145d1911b1bc62fa46b08bf100521cac03f841f01bd330e0998cc3202e0c1a661c3b9026616d45da8bdf17462cac3348b47202e2fa46b08cc300db47d40364cc3976a2d846f1897f17e244743838cc292ff1e5405041339d2e17543388133199225fc3078637091e423a664c1330ce20f924bfc13309b21344338930310f104ce2ea8671199204cc721863f038e25fc7934133999204cc1c2c671195e0e12099c6710b0636d465781329993332426ec5d50ce2390c31f81c709b933262728b471ac22fa45bc85d50ce210c45b08caf17e238b456489ea9987080439589b4994703943064a9d96f22f1432b8a9d10be314e431874e953b2f145bc810709de08ec72e90cf139221844b98c5294730b543fe45a3838218d21f0c07f168e2de45f88029178a21e41f08e850cf62cac1a08ba287c3191403f8897068600a45e28413168e2de41cb811f17e216d40508bb5153a2f4c7988a390d020f842588ba327260cd45fb44658ff61ffc2d1856288c7100c2328463001904060828101184126264c484c28583411416089c0992322e412c88ba989f2ee45b68bc716aa313c58f4c7b8b4a22e2629cbc527a62de22b4c5d50ce236d42b4860e82ab35f466381550ebd314621a80de989f172c1cc831d010927be2e58f088fbf0cdc58085d71c5240ec4f7817d0bb61abc726800d25121f7a287c7b90a1d261e209855a88f7261c2a7428d851a11ea61ec7511e361e8c6208bf098571eac44f8e16984f309c1118c510c1e0d8c2689064984f309c1b24c0fa1ea0572007c32f001d10ee3a08c0e84331b6c21d8218891f1d0c24742198db6088c10c8367184f21a4607906484331b6c11186090ede08642474af580e62bd25f1cfd10cee046c671863a96fb22e445d846905e52c560ae807e89bb25fc98784dd0c1d28360ce8406936f109c59483990109249639584bd1a2e0492473d0ad16220e745a442ff9162024c04782fe91633dcc6424899979a2ebc5928b5b16820e8c68442ff831e0bfa423cb1d01ae2e9a30ec23b0c3a1e1a421c7bf07720bc4661469b8b520532041c32f178a2fc43d083b91c6e3394091822f04c207b407e8ee3219e47c404146338c6622f22e6c5cb0df6041431145b385e6454c680800c82b7038c98e815a8ad3160c032450587624342096cf571d0a1f6409644318ce233e2043cd511a7619c4043838599f218da179c70b1b05004644b8011086105062e586551839018e3d3831d041a0d3c4b1895d18e230b46cd88b118ad00462d981410022225c73b88c524fe00745368d191fb6028c17983b919c2117466082f10ce246dc031850500fe0cdc61e4063998219c468c88e708ba33841dc801d065e018c71b88d30246098403a88bf00360e1441988470ad21814303858485e716cc6bc8e770282225c462927f237e39fc334801d14da22640089269243e0bcc72b83c519f219c48db85cb0dd239b4718841f0662115c492836285e7225c90f8141118a49fc68c8fdb237e39fc00e8a6d0b6635e4008831d108a46dc1a092b105e516ce7a881419136004493488971d0e028453685c50b9a50440a08e7f100612f45f587a51cee196c89d89c10b6643f434d90e7236d17366bc88431cae17343eb88971cee231493f8cf9114b1a14422d0f11c463df404b48438b9a1f5c73f87d91fb601147438663112e028c00880a114da171444c889b18a626dc06b88a51a12382c38b8e7717c62bdc4d989bd0e3a074440589851242421c6dd81371ac606a22e6ce87112e00440508a6d0b8a227444c889b1cee231493f8ce71cae17346d4807f136626f482d8e3d08ae39044c289670b523adc349855b001a058490f81c71fc1004644b8845112e332444b8f2d1cea1efc4268e771086004403f48439086166c7a14011912e3cb473a87bf0022339c72b49ff82f630a24dbc80d10122f8a17ac2f500191e763e182550f3922164178a0c908b20b466445cd912e00442184359909e3b4c4224011912e00443df83591d0e02842e68a6c86b30d647a88d7886b3225c1ac888514d90d6609788971a32028c18f886f00221f5c73f866920fe3f6c02287bf24d21e841a18359236e19c431b8cc109621c4490f80fd136e2aa463d9282936f2f8c55b8af717c2202411d8d751c8a322c4b580d3019a394c6ec45cd80221efc93487d71cfe225c68c80a31fb6104c18f865b189e34240a08d788023225c68c80a31fb60d0c9dc8d79185600740088a6d0a0a) (q (ReplayFast.packedGroup 6 0x16843fe47078c8a2f4c5da87070d7a2f7c6d485f316561a0418345e5834e17923c9c1a704da19fc595800f204a328410087928eab069c2f28754902f136480d47559c5e069c437826d08260c7c80b85310eaa2dac7638b390f9621641cb887b17960d441e88845108e2c745db834113c120468728c4304b3360412c475584da1d543e5887b0ed20e5484b47559d8e104c44481a71c5e14c480b87510e3609b418f87290e7a1d043a1873f015220441548cd1194208044228755139a172c4ac901115562cdc9248bbe902319fc33c895913991e26049808f141d1d5639a8e5317c2398c5f542a98686239c5978399161d069e154826d082623140d38bd50eaa26fc3c48b3b0fb234847428a5e8f130e8c1cb8b1f1eae2db23aac201041a1e4c59d41a7918a29ac55982a912f209b420987cb202e1c147428d3b16da2e5c58f8bb91c66111c08383990cae4c047678ca11b9242840f18971040235cc49b879320d2429459d88d5008a249c0d381388d2f405c5b542a984da104c15480a11d921a5c4628bd5202e304c5b683d11dd11a5e15480a11d921efc46286970ea7346459d469784da331c6be8413063e2aa41068cd9072a2c7c44094110c8a2e5c44d8fca85531a5c4568fd9118a3b345598a6b0b8a0aa45ea873d0ea51a5e4568fd90d2e3b242e288c51e8e1ca43a9c5c50d7a2f54209826d198e1f2c3b38769096208042f989bf0c8a0e5444046978ea629cc5d68abb1796301c154c803101a203c38d897904da2224209831f1e8e42bc39787551ea60aa47fd86968ea722b4444831f0e5627347ec85c51d991c6e38d8ae70e3a2c0c04c809b04da0c7c3a98ca104021e4c569820d15ee1f2c80b87051a763a1456d8ae315d62b3c3c48107269a195c6f0479394b21f641e783190cfe19ec40b4789840201ec03c807700ae014c02a8da1237e34645718ad3041a2bdc3e58e631f4634ec5038e61066a2baa3a9cf511a322b3c1d18ad28e3b2324579471b9112104c18f871d0ea62c0c4618da10b8a27343c48af70e362bdc2e289cd150e01ec03c807700ae28fc0298055198e1f343db8ae31cc2198439a889f0e6e3fdc40888d513f51e261368c8310e63be238dc7531606222418f871d118636842e289cd0e52104c13687690ece080425889bf10e61c6a3a9c71d198e1d4c57785c515e6164c56783d128222b8c6ed8fb315ed1d4e3468da10e4b2314579471d8d8e2bca38dccc70be6230c2e28da08aeb00745574497892e3f1a2b7cf491fa506be47788f11ac630ec2b78575035e17e238bc32f224244347c046099bc239122f2c01d0a61094e1de8253014116d600e92808b63225c94045678f562d1a298cd19001d11fe0078b47074a2fea20dc86f04c90cfe3048603184d0b862f187891f421aba16dc8df11f224a446a8495035d05c62f181a1033a05c42b080c885af4d749a7838c84a30394307423180361d3423241e1a2f6057419f41278e7e1da40938766835313542a141279522135426584648053312c5d4400f801e00a40938add16c1049e02d8bfd0052003c5ef8b471ade405ca088d510c8a19ec5bc90ad16562f145da85b5063a035c8718fd71e62104c58a4029801e46fc5f4812717e21cac5a387a700522d84106800f17be2c2c5418acb176a02845e982db0e0e016c5fe941116560e8c572865f21860c8c19089b5137a12fc25b896711aa203c20d88f882670cf44364127801e3f140079411178a2d1c5f4802916c208340078bdf16560e8c329805b237e2ff45da895915ca164c08f831d136605745bc894117a60ee46868d488053003c01487c519cd020e1978d5320c900a600780290cea33e2014c00f28220f145f48bf10e562d1c3d3800f165600a45bc839d0476020c33d8a6481072f140838bdf0ca60f145f88bb512b2028416d90cf1e62186c7788cc7139a39b4622841f00fd00a61e2800f065e020c71b8ce5005202e67f880b881070f1422d812722ae020a093c32f078a0e3c86c8ff1005319ec67c400f968e2e8c01481a9165608c45b083c522362fa46b0879517e21cac54e800f1332326c2b3822f196238dc0e2845b0107049c474400f84622d845a38ba3005206a488d8d6116561e545f88a9d065e2f7c1e2813311a62fa43958bc509de011432785230a4216b4258805b08fe33845fe82f101060044138845b105209440f0800f00ea18140aac5530b0904ce5f48bf10e562e8c5e2864f176a2564183813302aa2702118c1a9165600a41a182311b2e25645da8bc517462f7c7a08bfd0b2626cc4a09019026508c6118805b17fa00443e58b4703522cac1a18ba300520b845f8873d089a32147d181ed044a0b5c80d42e18f5a405c54e4231846229745fe423184620d0c298899b04da0b82298c73f168e2e8c0d48b2b008a2f7c0148bc50c9e14c47319393152212c429087ad17e20c2641287fa85c308c439f8b4703522cac1d1834300522e8c731939304022a4426884d9194201fc3fd8465104a175c5f88e290f5a2a72118cb4703522cac1d18ba3008a2c2c5418be91ac2083452e8bfd046225244b2827d04f2106c170880d101e23f44ad830884632e8c0148bc5168e06a45958be91ac2083452e853117fa01145ef864f1ae60f8c49b8e59096a148c2908753101e2f7c5d185b117fa0e8c0228bc50c9e2c2c5418acb0e4a) (ReplayFast.packedGroup 6 0xd4c2e08f9115cd09de13b86cb80b62c1a13bc05500f6015c03c805300ee096c13b8a068a231efc04d809f15e623145858da1105a274435b8adf10f2158c32289d51b4e1c9a13bc07b00f201dc02b80531c761b2a09dc13b0f2a2c0a09dc25b02762c1c7d18010827709dc06585110132026c38d843506c20f0c567813b123635cc6638a1b0f3e2bdc39e916915de1fac57388750b8a1e843b647eb843222aa3cfc7b110e91c6e1ca843506c114463cf8af284ef1c746f78b0684b7096c288871b04ed1e7e32e86670cd619445738ae30fd62b3a3c6c10702711c6e5838ce70a471c7458142778a4609dc184cfa315ed09de13b830915ae096c3a2826714021fbc0fa825f0a222c1c12d8a01045e09cc4a2871b15be0cdc3a289d108a2482458588c31606303c1dc8d490eab3afc05f427786120b5412d8a011b8a0fc413b8723161509de2888725160d09ce106809d013209cc13b83a507461ecc5818acf28222b8a291c26715220c263a283088a23096c253c745104a1fe442685792409096e3aa879f094e0e5412d874504ce0ea41cf83a5159e2b6c56b843524ee0cbc1b08daf131a1444291878d0ff51e7e3cf87548fd7412c575479f8e3a2c1a3c7c64519f1129e25387558f7e2c0a361ca5d160d129e3618a191832129a361c7a110ea1f043858ae2894f096c3d08267013a026481a827b1f9a08bc10084a70d8621d450c899d0f421d1404c809f104a1f043cf902915c51b0e43786c306ca316c1e18acf0cca19648da46c38c8a21ac83286c315d619543258ae315ce1c4e264860e8d871d143aa44a7813a02643d0827b045e3f3412d8267206a015402b807700f201ec02985090e8a1b0c43590650e2619142538aeb0eab14343cf863b191e18fa389c0cb0f42026404d88751426286c6638d7302762b3c0788ae70eba17ec2fb86b30b8a00bc57746c381961e847e6809904b6099c81a805500ae01dc03c807b00a614243a2809b0d8621d45098a1b198e35cc09d8acf01e22b9c3ae85f70b8221b2361c6c315ce197457946c3894e1d148da886c894f19643258ae701e22b3a12dc7bb15c61ee458187a104b62b5c1d284a715c61c2c581425b8f722c0c3dd8ae30f42096c38584a684b71ee458183a904b62b3a253cb030e8a026404f8875143230644ce8fcd1822149212dc4a70f722c0c1ca839f15b60cbc6d785230f1e096c12e8511001a0d941b18223083e471415e85530ff9148e3a2879f10720e3a288c7450f1e096c12e80e3001a15743fc44a78f221e3427287bb15c61ee458187a10e8a1b0c56b8511094e139404c809f20ca0cbc2868adb15d60e7c32a85228a23144458146c389ca2c0c1d286c30e17199c57946c38132027c291ccbd0a4514463d08099013e086c38985110a46267450c8875072a0ea41cf91dd159e2b6c07890731c2114463308655236a2b9a253c86d1e92129c75785108d832f447568bc28d570cbc86f45b38e8a357a2d8cbdf0cba2ed2115c3cf06321f640588cf1053207b411545978b2e254a2c7c00f24e9158e052800f0b610fae1cd8b6c851f1cac5dd41e3958629ec61041a78e7e337a052c01d001e25e4136888908260c7c2b181a717b62f5414780a517b21cfc41387550ff60a6c1f384410d1e4cda052c26d08260c7c00781a717b6029459d83a506a2032c65082031efe225c2b18bd5051e29ac559801d0f261c6c4e589791112394c0f1880907d63d4c4e683e9263217042e285cb0ba611043f68ba92292376434a80d30dce3e8c58f935b117e19cc2c785b3106648da0f1ca6b15661c6c4bc831f0d821b0c47c8fa303c63bb45eb40a5834e158c5ea87cf06320294230845f1da642c2052c897001e158c0d38bd504da2f6c1478413063e0d0c052835102870c643e78e6f1da616fc41a90b11752455463a40a586321f3c1ca839b074e0a6424693eb163e050c0528768851f104c44b834307ae08044df83a507360e9c07a93eb163e0c6410f845d1a961aac4c141a7801e158c1a188c917ca069c1478bf30e7e209c3fd8a9109f31f3c737428f801e00743c988c9063e202440588470ac6003c5f2801d0f260c7c2c38833051e110445f870b0b4a2f0489487ea851f003c53d8ac30e3625e498084f90546059454a41a7801e00743c9856311922f9453d8ac30e3625e418f81a717e62024423858710e6110498084f9054605940b3828e90e720cc45f870b1f462f043f5c7eb17d9211e9e788bd0e462fb445d8835231a2f043f5c5cb1dd9069e007801d0ac623245f2873f034e209c99b87f90d1f16844a9876e8b7f1f3c18c87711da6215c26c84d70b7d0fae4bc8e530fd60faa0f1c68f13fa078c98c4563803a003c2b18793979e23245e345638ea2158c4648011104e22ec0d3c979104e003c9e78e23034d1d563fe829b11da0f9a2b1c897001e09b45ed93a916760c645358ab30ea21c6c4bc888908260c7c008880f101a209c86a8e6f10a64fac3ed87c322960e6c5eb87fd19421cd414d820707d73d4c1f5400f8ac6003a0d3c8471171003e38381a70f26003a383c1a70e0e158c007ca59001d158e2f2875512f200444cf8827117611040e4930105361fec3fe874b0b42025c2b1857925491c1e66381a70eaa179438380110e1a069c3aa8cc70bca1c1c0088979133e209c423c8bb0882072498083890536))) (q (q (ReplayFast.packedGroup 6 0x27e15d82b302ee05bc2ab80748103016c6548b5d02b206bc04f8081114506be45188250e8a1fe46358a4482b332a402d8be5028b22844518601148a1f3c2be8702813f016c5cf88a300b610945c58a4300f6225452e8bb10b8a32a45ae831f097a2fb43958bdb1f7a196c95f4081948a016c2de809b17ca02645f6808116861f6c785409b8e7e459a040c05b148a16f404f8bfb084a2e2c521807b112a29745d885c5063e026c10687a7010200164958004813f10dc5228425104e4ba463591cc8103083404d851b00b629745d88a45148601ec2e2842517160c7c2b5840d0fc2223c0408bc1125625741a78f25148a16f402d842517160c7c2068a5d176233641aa8b27019619dc24181588103014c02d8b8b111e1e9c1068773063e2ec453d88970c2a170c7d6808112563d1c4bd807b12ba27044f586f9013e3fec66c835526aa208440985ef01a20b0c7d783e703620bea04fc05304761be444685c50f4e0c741cb820d126a27344958d15126e271c4a2896b12ba29bc5528275142a0d3c1a98047059206342f881ae8137016c395872d17da2fcc04cc7c1094d01ee02d8bce80f328145e140779a0a0e045e18c79176626ec16040578f8e01563a288370f2e31ec64840498ca63a92010c05300424134024405380a62c0c04d8d1915a5014e04d8ad300f601e403b805700a601540a2809f0a1202643d087a315f60c24585882d1a5e1c8c18c91cb1dae2c1204cc05500ae01dc03c807b00a6027c284814501362b4c18c83091616368400e8af3119208945838ae70aa232a404c85c50d6a2b5c57187e30fb62b3c6e58fdc8a473d242838be2813f2bcc04d8ad30f9e2324583809f06325004902414581362b4c0a2852315e6027c18c94012035148e0a28ae301362b4c03d807900ee015c02980550f9e142404c8ae715e6089646486c28133198404c414595e60c246d0822501362b4c4648b07195229741e5814515ad14463b5900687970c641e545018faa08841b088691a2641921e5c3cd1f2909de0b98074828b0514567409f919222845834099844a026404f84bd0f5e33dc43a42738f5e21d212dc7cf11b50896579809b15a60c6413b8ad7074e0e6c5678adb118e2c2c09dcd3908ba43c445d915505e63db205cc3372345027619784352519026e05c8b030612089458380b91606026c1d28ca915ad026e1128b07161629745738da115e61ad405c8b030cba01dc03c805500f6014c02b813b1cc21eac04e80990136027c43a8a19143630644ec827b0e4e08ec3738d3915b5089605c852283d30cbc52541458132026c57385c50d6a197c0f440b98d9601dc03c805500f6014c02b813b1cc2026c05c8ad7028a089457187ad04b6422c9d384b112220e145678ae70142035c5778d5715da382a12dc07700f2015403d805300ae04ec73080b915ae05141128ae30f5a266c4d08563026a2b7c12d8adb0772405c228940d0a1208bc139425b80ee01e402a807b00a6015c09d8e61013a02641cb9102844b01dc03c805500f6014c02b813b1cc2026404d87d7282235446708acf215a2bac56d8107047618220a2c6451ade01dc03c805500f6014c02b813b1cc219146608adb04762b5c18e8397013a026457187ad04f6250c64d8c2d06f603f40a28aeb122212b431f887909ca1f2c6c68508828b2b6c03b807900aa01ec0298057027639841a08649159e3d4457340b98f1e113c88d807700f2015403d805300ae04ec73085090e561e9c05c8adb04762b8c0a2822504531c3400840b981721174112c725161502e603b807900aa01ec02980570276398480b85090e5633843eb8ae3198219143d0832f078a099c71b8ce5045e051419d843101710516575936d09de26b44cc413b828a2b5c09d805500f6015c03c805300ee096c503826707962c0c112850910062c1c38d81f1045108963db814507962c0c09d886904ce3e8c0f8822500e61c7452b8b068797051456b805b0a222c1a0a2c14504ee2c0c1e58de284ef1c74385422d8992182a0a2c795160609dc567825b02760cc4681822d0636015403d805700f2014c03b8a0704ce148c58391bd0b2a22845738665147621d45778a1b0b8a35cc1b981450f6e2bda0a2c32f15b621a404c809b010605145718aeb21221e3213bc13b04ce1e843da808315c508b609d822d16060e546f1422d874a0e7c56b832f15b504ee2808b0704ee04ec133876d045a228a3b6c5010e1732a4583450180aa015c03b807900f6014c13b850904b6282213bc2771606016c3ca8b070a222b5a13bc50104ee2b8c3da813b04023f3460c8a190e1621d2280c7b702761cf41d2839f07522b5c56d8acf044636bc93d88311b12213213bc2770a021cf4788882d16160c24581450180b63d8c579876d160d09de28087bb02761cf413382771606016c3ca8af3160e333c3b687990ece07b4828909f04491db641688c5161509de66785010e7a04ec73287bb04ce1c74583876720a209dc3b693c700e91db6037822503da34945858309918e2bca13bd15d114504ee02a807b00ae01e4029807704b6281c09d8b0710060c2209dc277160604ec56b871b874a015403d805700f2014c03b825b1f46142410687b11f9a25144a18c1914321e7c322824700aa01ec02b807900a601dc503872d1afa1d7c258826d15be340c18f937d0bda) (ReplayFast.packedGroup 6 0x2284563405f803a2abc553800f15861854325805f1382331c0368a9b044a0e841cd839f151e2a5c549803f15460f2470286b30d7a23ac56343c980162aec25884bd1a0e2ada112c615001e2b0c325805f139225cc0058abb006e00d41be84410e4501b600590db1575003e01a803900da2aac007894115660f2455385c30c8e0892007c9b300162aec0078aa30f8a2acc284801d19ce2abc54b8e5b154e430c7da8a8e8793002c55d800f1cb62a8a007c06d1556002c55d80350072016c5638ab30c9e120c565801d1bc62abc2e585ef0c4227041e289d1152e003c54f42258c4238242f78575159501b60058abb195a0f24547800b15763f145518225156e2a4c280867115662a9c0368795152d14060058abb1f8a2a8c1128ab70f660f245478cf9152e0e8c83789451afa140454d83b91a8a2a9c33180d70e411406112800b15763f145518ab70f660f2454783a320de250c6168037006a39121e4c00b15763f145518225156e00dc0198035011619e448e8a9b152e0c7443f8a93072e1ecc1068d74844b08941dc8a9b00162aec3dc8501152e0c741e488788a030f1411243c9844a0e540058abb0f7200dc01980350c8a19c433c8aa7151e322c06b8608844b002c6098aba801714040058aab044a0f2455b87a50f4e2a8c3668a928793002c5558501044a1e8469d8aa7006e00cc01a88e310f621e455183950c8a19e43d68a8f1526410c7778a9b152e0a2e18e8cfc844b002c5558501006e00e411287290e661cac55f8ab70c521e1440a87cb1cc6213c43d828b2236238c69d87670ed23f9454887fc844b14040058aab220e27ac4f98d7d026a18a41e486c31526089483783a31bba2a3a361c3c9220e18a455b89f312e627c41f1850100162aac3818dad0d862a8a381c395077a263a361c00b1556140401980390e050f268838629156e27c41f1800b155614040198039152e1b0c36683c915461c0e6a2887d154e19147f546c38a022a5c8838629156e27ac6be89f300162aac3b98a930d862a6c1d98d430d96351433a8201154e325c55146c380162aac280891d151e25cc09a8037006600d41ce837b04f20c9410087028c5327cc4b9813500162aac2808773006e00cc01a8629152e3bbc54986c304f208043658a9b06f60c94381cee300fd1b2e48e83b31a8a4472361c00b1556140448e8a8f1dde2a4c1ca839d10f621f46aa8a9a8c5327cc4b989f11ae614043148aa70d862a6c4c78395072e39c454946c38a02002c55588e3154600cc01a8fd520862a3c54980d70cc64bba314c9730a02002c5558d45072a0ee44c745f19a720adc17945019586002c5558595159614042978595117a2b2a280c00b155616545658e2300610d36413834c875f22e445d912705e50d366fb803111750bd620f83311c820a1c17942998776285a148c3a9073e0bd20a5c22107820c643e78cdd05320a442f89245075e14047d2804f02960d322f8c3c10f9e088418c829919ba47143b487710e8248c426a80e3009d167688987828b271d0472545518cde411a17aca8f06762a6a005c551155e172c01a803905ea17bc31489c1198e2acc2ce800b156e1e943d38aa31526016c67891bf1d362b1c54b8aa70b262a3a005c551155e172c01a803905ea17bc31489c912e627046638ab30b3a002c2f88a930f5a2a8ca0891bf151e2a9c861860999ce2a5a2f8c87b072a410c68f898f152d0bd656182f5158e16743d18ab70f562a4c3d48aa30be22b2c2a88aaf001618245538c0d129e1ca41108a970d8600e491a8ab28d87154455782f5158e221c2f88acb0b9600dc01c89c1138a27342b18c71063a2a7c3c38a9b102a381a304c6150c96017c35e89c1198e3814258877104422a5c6d58563151e2a7c737831908ae0f2c41991551ab10bd62ce87a3156e1eac54987a9154617c4565800b0c2a00dc01c88a122ce1ca43048aa70c96017c4e28c710f0e205445c884d1176213c8e5859b05e918264a7821f0db517c62ce8551155e172c01b803500721be431489c518e235b455f848315861ea43d18aa3156e230c04d8ac68b3b154455785cb006e00d401c859d158e17bc31489c1138a272c63887830f0a1ca43998815157e221c55987f90d6e480a2f7c6e9156516762ce8ac30aa22abc2e5800b006e00d401c85f1157e1ccc2f745f18b3a2b0c2a88aaf0b96002c01b80350072180455b872b0bdf0f6c867459d8aa22abc2e5800b0c2a1674553864b00be4b9c4e087330e56331c55f8ab70bde180456345ef8c961af48608e048b3b2acc4648a5d158d16564638ab28aa315445218ac68aa31544561801d11862b2a2a8c01d0a132b2c241cab300b62314563400b806e00d401c87a100162b0c2418ab71b1a27c449b87d715461424557801d15962acc32786f10c4d14260058ac30fae2a8c01c80370f42120c55b8d8d13e224dc87e8ab28907002c3e58ac2844b2adc39587a10fae1f645518a9320de0e8c1068c97201d002e241800b152e21bc1328aaf0b961e8401b80350072433c112872b074a2adc3e78a928017002c241c6511565002e4378265155e172c3d08037006a00e486787330e562afc55b800b158e0d564648ab28613219c164c7430e820942112c8751c2a419a0d7c7bb0e7a141c46b879b0a7235740f6859d1e92343a0b7ccbb112a2f420accd6b16a9)) (q (ReplayFast.packedGroup 6 0x18a6029800b20b1009600580530049007e029800b003d18860298f8c8c13002c7ef45ef80163e622cac05300163d72004c00b0011164600588d88af3002c4ab457580a6002c7bc453f8016235229dc00b187114e60058053183d14be00580531209148e029800b1201142602988de80c3014c03044ff80a623e227dc053187513560298dba898f014c7c444898016014c6cc448380a631da1c3c107116d0da64628b6c852f298452c83cf063220ac33d829686ab13bc324897683e707cc0f7835486c3200c5f38bb3084e26ec3af4355992a08c2185c8cd0afa08c2120c38f1dee0e2a112cbd117ce2e845948bb30b8a26ec33189b4835f070c7b6416f94e22e2a01cc07108c9005e120867720960d54112803f10de32a41c386dd002e471420f803909aa06bc94093df069a16f43e68e650a7216147838d7a827f05bc6e1403990de00e43e0837510ce274c940403990de4a0429093df222e4f8c11d834d189218ac01c85c121e23fa41798dd6807321bc94085bd0cee04fc01c863c827f4f8c192886f25024f7c1a68521047646742de80fd06f625ac4b78973132a31c450e848310ea13946308039a5d20bca00bc241078600e400b84ff06c1005e1e1803906d2005c18582410cee18fc09f848906c341941b04489898e14ec2bc814f06c100e61858073007e0f0c01c822706ca1d047324365a0ca0d92241c85f1bd21b9201cc1f3066621b400bc30b070e32a412083c310de21ac7a483610906005c0ec80392501005e0f7807109f600e4230811b18aa005c0e540399c4600e2241c52f09f50c2e12083c3061621ac7a48361042e49ea185c24109060f0c28482f308be12240ed80750616121a244c2f308be0f0c24445098cee18ec680850300710f2605f863e870f32a443785b486eb19dc7338507151a18fc3a49390848332a40164237846e090459f4083803a0f0c20f83311352115c0418ebf03b2006431a836581c60d8a148cba70dd22ea2016c483044a0d54016853e8107107c4ef402d998e0a4400e803f0786146c1c091b10a1214841ba91170f620e1c29193df0f82020c01680cb1ede0d9455081ed1a4900b64378c0307922324016452380a6002c29091170f622864638872b04760b8c3c1881509e21644556905b27c50dd6029800b007e14848d8886f0702300c1e187cd00664f7c3d583870aea2f441e483750a4515d6029800b23620e044378c030f2623241ba802d0a474f8c065841f222114264378c03007e148c284453f844a0d542418291007e21bc50985091806148e43a87cd00664f7c3d585218a022d12284c86f1806445c43a879f233614064648b3a8523007401f83c30cfa03c4467806d06ca0a4469b91c509a6183c30988670b8206042be91dd03da0e0c9f18d25064a46744ca8a1310ea09a613491fc890721bc24188a3250113ee4379280890721bc6f643ef8cfa0a421e4cbc318ca2eca1aacca927d50a46036925a8517220c6774225844a0e7c145829111462dda148c225073e4fa2145c225073e10d49f54225807e3cf2036d06510d603c4389405f8a8a1ff201cd35b0019003e832853e8017002c563800f06aa2b0a01bc44d0f6e291480d88ab062e1b6a005ca5d001500d6283902b0a4640843cd40338e7a020c732941f24f5002e0058acb001e1654561400b954e003c561800b157600dc019801d155e171401a8a9300da00e454d839f00be0894551405f9566017c555800b15760a2c55b873d13a50a2e553800f1586197401a8a9300722a6c1cf806d003a2abc2e2803700661e7c3d88a1309f6331c6e9403980722a5c01a8a9300be2aac553800f1586002c55d829105162a8c559865d07922adc3cf8037001e2b0c01a8a930066017c5558039152e0a44553800b15760a2c5518ab30cba0f2455b87b109f60804036801d155e17145098cc70bea032c3e0800b15760f2455b832f245a2afc4018def158d0f26283873d20561eec420879b23ee334a145c05f155600d45498039152e0a2c148c00f15861174148428b954e01b401a8a93003a2abc2e2800f1586002c55d80370066089670986610f6a284c27d8cc7040217cc25884bd13022ada01cc0351526003c561800b15760e9401c90db131d00e655980351526003c56183a5154e25cc50e8e13154625ac663805f1556007455785c500162aec32e86b521861e7c2f98a8f156e12c433b81ae806b017c5558aa7001e2b0c0058abb006e00cc01a8039152e2acc32e822515460fbc08b8a9b151e4c7c1454225844a017c555800b1576003c561882d0f5e2adc77f82f3117108965598225154e007455786b5001e2b0c32e8039152e017c55585c500162aec3f18a8f158a2a6c1cd8875185e263a112c00b0f862aea01cc00b157608942588d07156e017c55580390f9248b455f8ca910062b1a112c05f1556002c55d80390a0e1f241e48aa700da007455785c5044a17ca08bc7c90a0e19dc08b43c9801e002c55d8645022e1992112c01d155e017c555800b157600e43e4922d157e22441f78a9b0a0e305c55385c5136630b41128ab70e5a24ac192882d16fa2a7a112c00b1576141c0078ac3006e00d439e8be325262a3c54f83a115a900e6553806d003a2abc2e2800b1576003c561803300722a8c33083c90be626e44ce85210f421ebc49d8ab680db007455786b30d7a) (ReplayFast.packedGroup 6 0x300c036822d10de2b04601923b01ca19144378c0300da1832062c8a100db21bc56083cd10de2b04604804b1806191403680c500ea134c2c087db0a8503164378c0304ca29742ac406d81de066c7614013842e19444378ac11812004c01f8b3a802721bc6018ac101e21914604806d042e194413382f5217203140d780df1542175c2828613002607cc73b91fc8a0b085c328886f18063024560826705ea06bc2eb86452172037c2ec886701e203144c6806d0a0a134c21e91fd08ca39da17ac86f1582005c604421790de46cc60141af8c8a43b485c80df00da03c486880c51542183c0d0821709a601d20abc3c51352390417a81af20b501ee4c38b5300b62f444ab807b163a26845db8157179a3884863882700fe22ec052844127e9055e0ab8bc900b6256a4d0c05b17a2255c0ab8bc90e1a282a03dc91102ae2f24a088b951ea22e9c25e805b0702346459c898716a6083403d8bc7176e4a3c3958bcb0f7e4fca4c3c05b17a2255c0ab8bc90f2a2f2c67387d7172a261c58e8f51123a2e9c1c08bb7151600444c7c6e71885261e4ab8ce70fae2e543ca8bcb1a322ce40978987176e210c27587c716d5261e4ab87951796055c02d834d14d901ee3d0807b19ce2d4a03dc1571a32255c59c8bc90f662e543d087a71796504458e8de3072a46fc7e2813d10de01ec1c08ba7178e083468589d119c236da031c72b072e018a4c0c073062e0acc11892c88eab0ee46a484510eaa48224adc80317a123ce32d8df290d721ac298452f91e614ba19ccfcf067236d248fca5d17a121ae4c0886a8d2f015c00842ef8e861cf4177462f8a7623aa0abc6970c5e055c88d8b528c5f255c76387b919c221620abc98112b62e544ab8bc71d8e2ce45e5823b0f5a18bc621870d0dce2edc327834109de2c747a88ba7070204f416081570962205482d891e8c5f26043158bcb063a0dac4ad8b9512ae3b1c3178f510faa0c445db462f92b6255c3e58879108a18ba4c0c86f00f5256e4ab8ec710de1c147e088e30fa22c745db8ce719c22d4c5b582a900f60c745d38bc717a20e0424d90e308261b9c720807e92af21bc7ec807b17a10b3e55882ce929f053c19e4949866243ea49dc093011e0e22493c01d23960e242d2922f1bce380248bc915279e22f2215c42b21ca4f3c2d08182921b15f48b74905a52e49b201bc73d1c3200da480c39d18ad23f634988f993962702336c4ef0cd9190658e86e9163d11ee7908cfe82e312542b6847b02e10ce6320871084830ce412048f781d6048486c48f1811228b48ab48778b0641dc26e476b947245b2350cb950dd22e5a0a8c4d7153241043e88d5b0c261dac0a8456583021842009c013030115862ea8e4a85df1d0498e82ee8ab301cc66b40df81e2037c8ee818089ff024c04786a089fb2f246658b6e898b041c53a85fc88db2e4c3d68bbc82a305440264421a11a21421c1c90d09fd0b865d08bdd0cce1a345e18c79262248d441684e5225107f627e8cb6802b11b400a41d390ce46e40c0417b8e7e0e0c3b74179a0ca324a0b8c56d0989038e3a0874301c5019e3b5806682a705c400d817b003a11544ff81fd02a6365496786d10d9e108452882d103a607640bc82e1090d12165f98b5b07362dca170d2810cf621dc80d41d388aa05ec0a98d950d9e29442ac92ce82a707f422a89ff02e2006c0bd85d7037a15840e982e10aaa184430588f12356294403782d11f6e054c2424561837a11540bd91930d9e29442acc2d118d107f622a817102f6175c2b081d322fa464c1598a5082e305ec0b892cf067a115485e417183fa0cf42eb81c9038e44cc0b881d283fb0cf40bd80910bae15940e4840b186207f4436417182f6101485e855906ba05c403a47d38fa60992478c01b011e175c8c982bf03a643dc2aa91aa8fa705ec04785d726361f4c8c992cf03a60724478861111ee15542b08075057e067487b48f7a63631bc61848f18bae134463792408fa705ec2eb87d309a20cf46378ab921791f4e2eb931b02f6115485e886906621d9c3e992aa90470e3c1c6822f104523be2f1817d0d5d23ae405880909a9237e5ed8bc124c21ba400e8bce91b71ae407b48d99e6a2d0c9ec8b7491ab35c426a48d39422250450c8c711cd2189245bc8c51771222633f8883918a2c7a43fcac912d521ce462853090d723145e845918b2224a2423cb510b962d4a167cf770fa60b3a41cce9f17590a3e1478bbc904711043c7482196a22d343e38b1090270b1438147ef8a7613523e3c7ad0f8d1fb629184d48fd71f145a247d589d613bc3ea834127aa1ccc59247d589de2c3c5a081070cae1ccc14a47c789de08ec0838657073a397486789c910c237f23e2cbc317422ca41a08b5e8f1f320471c437d847613bc48b8b170c2e4f4216dc8f71689078e083839d06f9014e02981e28017002c02982da8203002c029810081ef014c00580f68f1b002c0298a5485db002c02982ec8f0f014c824478580a6002c6ec44a38016014c25142e38016014c171478380a6002c411476d8016014c874406980a601a2141c00b00a60a0a28ec00b00a614720f2c05303c91c9602991708e43014c61142fb80a60bea38ec00b1b711c6e0058f4a8e27014c409470b801648ca381c00b19711b96029800b1bd51b36029800b248d1b0e00580531ea5192e029800b1511))))) (q (q (q (ReplayFast.packedGroup 6 0x22cc16d80cd1cb650440ae8ecd163e01fc9b883a327ee126c62e8ce109c5033604280a7019a33844c940cd810a026429888c5172e225c16d8f31014e339c94c8155177229ac1b5831d072e03340ae8ecd1ee2406403f8bd5184a4fdc55484e912ca226c406880f0e62345437240cd912e021404c853105b6029c6739299072e0c741b58f31118a05545dc86ff0dfa29ac45985d71d0a21e458f8645008a041c767896b12de25c4136858f183235cc49b8eb100fe04e409b90a502a61a940ea80cd106224b429d85230466080c16f827904be1ecc526925e82ab2ee45eb80a11d0a46fc68c8ce1163e2e5c16d83411325029e04280990a6223145dc86ff0dfa22bc45988971e621b9c3d087bf0fae029c3ec87cb17ae02845cb82db062a3d4427789f113e62c7c1f189730cae0a0c11c81e3132600449b580732385026637380991a5e0b9c5de40998dce22f404286e71c8201fc22e8993064a310c00e807b0dd22f642e58897027e02645eb8733125626cc0aa86a1282246fc3eb82911d5246a46738c751bfd05566218bd9003a01ec19a875281331b9c22f8461122a0032042c8970dce237c8a49281000a232400e8bc7216602143208d2f0dce34e49f5801d178e172c9ad800527be063404c839b073e2d5479e802d02960c645cb8f4d035e13bc395800d106622fc22b93e3064a01b40a1c29513d60dbc6c640998dce4d6c0c693df1a724fac00e8bc70dee1bec2e58a6b10ea28646388155266e02640a18bd911a60ca419393fb0c410556220845702aa0c949f141af88c245520c6d3df0f5606342908031001a065618c9154831b4f7c3d0869f0f56351c18c852082ab284c5088735185a1c820a1c6e71a724fac9ad91f3117e02649ef881510662734006896b13d607644c18521073e1872042c5cb119242d444b808527d611740a48e4123e64cdc04c881527c64f7c5ec815516aa4dc4052937d074e104c6158a1312ba0d441a7852126d208040a18bd482ab04bc6c381e90a4208bc3d583a91a7a21d2042c12f14d60e840428325063a4f8c5aa89a908ae274420f8e73117e4f7c15388150a4203763d582e310e9021608383a126b60214394809908821184631800d12e225cc4198937143a189443a84e50f421dd43cb8bd6813347cc99b8e2727bd021608383a1010a273414a844112d6284c8f9837b10ea1dec9ef4013972e0c545eb400989761352002c86f00262af402583a5042e19446048ac11806191400284c90bb202a45ea820d01ba183c065800913ce259c4e183568013012c4378013157a085c32886451812300c56080a917aa08343d88005092229ac28d8c050132218484280088133302410b865110de004c55e804b000a19146018ac101522f542ec84c901ba183c065933f178e42d42e5860b041a0e941a9895d1256106c3958bd901322f5a004c86106420c8c3af80090981037606e886f0c8a30246018ac1015200148fe8f2d0e9617642649281003a209c3fc85571c3d03763228c0910de300c00285d9099235da002c86f00262af410b86511806001418e937116da297443781f3158102a626b83091c31001643782170ca23024601864504ca00145ec8a5d23fa200c5ea84d71a563862002c155009621bc0098abd042e19445608c031812191405486d90db61b441188bc70302172c85a82510962135c5ea87b1041a0374394800481bb4bd423240a982aa012c4378013157a085c3288ac1180a300c604864523fa06540c080a917aa135c1648e18815302a48598a6b025e06bc10683a506a60d3c0c6841901ba243c4068508832b42cc1d2874d1c322f5410681af069e2aa42068b831a4e14d446681950d46168a0d7c86f12ba090c9408bd7003a1cac0d7426582aa21bc0098abd00960e9410b86511582300c60480cb01ca09945ea87b1041a0d4c4ae8c2d08362f64121826916da0bd4118c6d90db61b441588230883721bc10b86511806200c39691fd0da22f1c2e590b5125505564378013157a085c3288ac102aa0c749b88b6d114207ce94083b708ba34e46a4869b11750556025886f00262af410b86511812300c56081f301ca09945ea820d10e2032c1d2835312ba30b40aa8bd9048609a45b688a105eb36fc940415590060552134c36b041a099c5eb91870e56327c30b837a84cb1d0c70c41f390de085c3288c031812191430984d717aa07cc395872d17ae2f64121c7c1094e017494041f3809621bc0098abd042e19446018c090c8a184c2698267158207cc18d831d26e22db41db8a5d235611449408d290e4600741218ebf017e3a5486c41f3809621bc0098abd042e19446018c090c8a184c26b8bd5096208343d8875f13ba29748fe9281216600740d7c92b0b962f1a0aac8a123f90316433860c80db172c85a89cc8097085c3288645181221bc6018b3b00da14440258269042e19440628b3a809706bc10b86510c8a30244378c03167601b4560804b03e6184c077807504ca05545eb87c90b7a150a0aac2f50b6e055217ac773003614643ed903884cb060430541f3835e085c3288645181221bc6018b3b1582134c03a80ef03b60f3476141af842e194459d80c523fa1914604886f180601b42888f2d18121f6c20d807310de2b04604804b180619140d791612072165c2a041af90de300c0d7923b030106be3228c0910de) (q (ReplayFast.packedGroup 6 0x4044ab85c502a2013c09c822b107d04e603b8c7f19e204045d0800917de01dc0a88be70f4a0ecc395819d2239022e0048bb300ae04044ab85c500ee054409c8b8d028e022c0df883e811700245d98151084e015c080895717ce2e840a38b450f66022c5f78bfd25a224e45e18077027200ac5c6408b828e00245d980570202255c2e2807702a2080c41f818b01162f0a0c5cba100122ecc324815117ce051c5a287b3084e015c08089570b8a2d7c1c08df2828f01dc09c8b8d066e05441de818b038a24fc10991c724de051c27341c5831601dc1de8139171a0cdc0a8842700ae04044ab8ba1001207845d98be717fa2fbc96887a512722f0c29681c50cf204747c786e7104507165d0815117ce2fbc3d2805717fa4b440c58b5f00ee0ef40048bb30202255c2e289bb1652013c33180d70bee26cc4dc87d91936319c71c90a31dc1062e03b8139171a04040df413982a2109c080807700122ecc5d08be700ae2ff409c8bc300f2062c63f8bef25a21e9489c418b974200245d981391786192402b810102a2109c4ab85c5137607845af831f07024afa09cc1c5168a0f5c0048bb300ae04044ab85c500ee2e840a88be717fa062c5af852d063e04e40458679182a2fbc968899509ca1e9410b413980ee05440048bb313762e84594828d0cc6035c09c418b80ee07145a2810102a2109c0048ba117ce16bc5f787a521ce062c0cec201070208920c5c32f077a4a7c0c5819d193238948658de4838b01dc5d0815117ce099c3d981c504021b840e68bc30d96080e63f8076839b2fd40048bb300ae04044ab85c500ee2e845fe86490cda31fc5f741c582a22f9c5d087b300ae04045fa800912ae0d844f28d1517662f741c08dda82030024050815100ee094c0809219077e378a080c077001231fc0504077801201dc0508a27039901de08081cd00ae19e4938800925e62f0c0a88be7174234645a287b316ee07845d9838100ee2a2c2728bef0f2a1efc5af86e11f3e0c740e241cd82a22f9c5d0800917662ddc68c8b45165229a45af897f17ba05445f38ba100122ecc5bb8d19168a2ca45348b5f020219144dd805717fa255c1c083c51bb626e4633879517de3b84600820111c22e320e2cbe717ea109c838836082033d145bb8b2914b2040209cc057001207845d9815117ce2fbc050872b12ae171483e4101974205445f38009176633e45a28a6916bd00268df8151174204e47a8810100120ce4338838510ee21e209cc10116ee05445f3800917de1cac7a88b29178634645a28c530f8d04065ee805717fa04e41b88100827317848ac9179020b0cdc3ef81530bae2c048c9900b20760acc0be87fd0bb6157c006410180122fbc02b8f51165205445f38bfd14fe34846608ce1237e0ee45a286710f422e8496582f1178649c402286291232266425a82c7020a271463893551b1a08bc11a824102021e1c5af8cb1038a23a2082c05717fa29fc5a28bc31ea22ca40048bef0c52250c0a88be70c3e1b0431385cf01fa04144cb84c70882080c3c780cd25a100260a88be71a322d1400487b31cb62e82004c00916ee034e3df8ce080131efc6738b5f02a22f9c106831d1ea22ca41ce87bf14fe32bc8df8d3b0c8a2e845e18045020e35d4484822f0466034c50085e117ea109c09c89e710ca1d7c403871d001104e65948bc3020e0c741a1839d06d6248409a896712e604e413e834f039a348a118c31d10fe315a0f8c4ff116105460f8815104622fbc3e590171a32339c5bb8b4510f60f443e242319d8e2d141288b770e7a1ee402b823112ae07c45e1815117ba339c80c8e8516be32144738b29045e1312128c7b919c108c61188bef0e7a09443e58e85165207c45e1815117422f74327805724e22ff480b8ce71bc62ddc5af8c85072a041c1178ef100923914272896d1ec622a451588150fa64a8445a423184a21f2c74281f102a2405c68c8ce70461094605081f102a240620f8c1510f963464128873d0f2a24442569017195e143c338876909b607c470642518f9637740a88ba11a322d145f787ad00ae1f2c5ee8b29202e339c5bb8d3b16be08ec5d981e101420e0418e8c8910d6171410082111cc61ccc5fa415191c605443ca8b5f04a24bcc5d9901716ee2f0c02b8bdd24e2377c68c941116521df463690e284a3333c0a8c7d119c23f045bb8bc300ae2ca45ee92711ade19ec0508bb302a2438c88d8b5e82a31acc1c0867b02a1090e9e590d8842f27ac8114057842e41d400e821700ae2f7443c86750cf61a0463c8bc307022ecc59490e30473339c5af42178fae015a0f6c1ed04c1015e5ee8ba1108a2f0c327801d00f6172c63c821704723b1c6788be700ae2fbc98892cb0f4a1cac43d8d21139223d41e98973102a23b46914057847233c45af8ec7003a01ec4228bc30b961c8c02b84410bc234844258b77063a26da11cc217047234bc3918de3278a11e476b423999ce21145f7887b19c20f44118c7eb16ed085e5ee8ba1108a2f0c327801d00f6172c63c87a10fb21f2c3df8b4517ce2fbc39592cb18be23d411d881521aa2dda101cb4516be1b841d1827883e7023c23587f083c70ccc568418da23600420aac193017d034606880d90fdd033605085d719e5029e37886e90a62007403d4099810a346444b808501323cc429888c5014e339c94c81551772) (ReplayFast.packedGroup 6 0x228a0c5d18517fe0e4a0c4cbb10b8a227a0c3c0e3246105ae18e82ea828f151c35d869082730f3476c40f9998e217c94a85f30bea125c25c80d10e761cdc5f540cf8cde494a059c7c717c102c65ad80d7164902ae29f89a680af1cf402b40a5877211443aa838d0716108c05f835d0bb60982023c52f008d0006000844f000217a405280b11c5e1f2c05540b18022029407c8001133e209c45d81c92132267c2d0882711761fe43fe8e4f0e9a0b440ab916a814b03e4052899f104e37dc179821511750296008911b000303e44228000811738f471182f30c65002e41383ae8003002c0008139028e03e400e807b110e171405886c701162da45dd8b51051e0c7449594111366376c5c9408b8002002c09c8147013203e400e807b110e02c43638647011602cc06790fd1382029403f90c70021033e44385c50d8e2dc45f0831d1bb612f44d992bf130a1ca46248691104e40ca059c0b328222e6a059d411003a01ec2e28b9916ca296c00f8d191665007e3238397003d022e5ac8b5728222a2c5a6400b9c06000609c8147013203e400e807b110e171405886c70bd246a4045800116922d645278b5114de041c4e089c9198e272c4b985f50be61a4406784950ada002c3a88ec7165a1f1c1ce823b0e360c9c1bd400b81f2007403d80b10d8e221c04c85c5011604e40008b4916a229bc4e089cb0d2217a48d48cc70be615b42fa80d5019e293c0a393c916ae27347368327101e002a000c08b0bd246a409c8147013203e400e807b110e171405886c701ae430c4d989bd193625044c2892105d21a44349854502c205ac1548d09000201fc82d84571c82205449d8f6d034a061c53789770dde400459784f1098e02cc5b787a71c7102ce00e85e9209e02ca0c3cb69063a08443998827177d02ce00e807b0b8a29bc4bb932709ca02cc3f88c310996253a0b5c0f9003a01ec04580b1218626cc4a081391d8e05ac27e8bba82d703e400e807b011602c486189b3128202642f481390d8e221c1e785c5028e46a4174872b042236dc18c82e720b6115c7538f6c811704e40a380f9003a01ec44385e916262c8c588831d02d6061c715808a830f3b1c0b5cb11148e2c6c0a38b2302722c4c2f491a9013203e400e807b110e171405886c7161e0aa400f8b2102d61ccc59280b30d0a38ba0b5c01d00f617145898b23148e2c4458782a9003e2c8411d831d00d6273443289331256257c95f896b1382273c4d984ef06fa1bcc3488ff727f202cc2b6871b0f0a2c9447d82a1053a03da00fc31d00d61cac37a820d139a219449592bf09e625144e089eb12ce26cc25f86f319aa4fe400f414783161efc0c485e902d604e407c8011003a20dc3a28187028e1e620c5c73d0f7205ac07c85e907ca40644168e911e210626763869701f105ae0c487b902d5062611480f882d703e42f48ce7182620b40b54187803a1e243cc825f222a44620b5c73d0501051e1af9222827304e40a385e919820254342414781f2051c6df8010828f0efc7d94139a02e03e4662801082631ecc4794127969a035c58b40ad815a06240b54101826214e207cc873016102ce00e87d1024d02c60588d51016617a40508ea91612026405887d72822339c67080f8816702c43eb83db0bd2040403d8b0901322ee405887d72822339c63a8e0b1366250405941018bd22c2404c8bb9016205743ca807f16aa1c1c4e09411235202ce3eb9411163e383c6708b6c816317a405883d10166378c05040b38bd202c475489110bd204e46128bd502022e5c6828bb9013202cc3df90ef058104e670180b0820302c41e88fb31ced02ce2f480a117ae3aa408040b181622d541e285e906262c7c5cb90b314d6446c6f18d1917aa309451180a117ae2cec03d8ea90e5601142e28c59136a26cc4dc8201040a20344ce8ee31f7e3bf403f870b135d02c602785e906262c7c5cb8343031614c40ce807b0142057403f937108261c1c48d896b01622db480b814717aa04e459d885f204d02c61a185e900f605749b8807f01ae0e642ad875b1ece111c797895d045e32940588e331676355c0c380b303aa04c4497419d963e035c2f48313216617147058139136626f43e5901712ce2db418e8ad9143e24aa0c5c5e9003a01ec2e28139114a38ba0a8d05b077244bc05c8d490b5244920a3c5dd0d0a24fa09cc04f163e2e5c11588fe82032ee404c8a8a81f300a45b6408b86262c5c58c8b210c322c7c03cc6b5281101de48184250ea9015e3dc82fe8013015c00480790f2a2d7c03b87d7176605445f38bfd14fe50445948fc517864bcc5ee92711a322d1483a864d09561c9203cc0770fae08e40048bb300f232cc5e180a100ae2f7465a838112ae17140a88be717de1cac03b81e117fa0d0c0458b450dc21e9c4da84b728222f745d98a7f16521d8c06b8211136625dc64d894109e62b843c1408b80f22f0c00480a107022f745d9805712ae17140a88be717de1cac03b81e117fa3a6c59487631b4a08444d98b77063e25045c68af901fa3c3a03cc08b00ee19d400480a107022f745d9805712ae17140a88be717de1cac3eb81e11bba220459483b900f20842045c0770cea33e45af4079863a2dda03bc07702723f54045810102a200245d989bb17422f9c02b8bfd178601e4324838115160b045f784e501f104e60048bb300ae))) (q (q (ReplayFast.packedGroup 6 0x110403b8a5d08ae0024298917b04ee04cc132872908e618e46a288c5189d09de1008ef50e9615741fd87fe84cb01dc22b80a508aa08040c0833d18de04cc204874505661fdc3f9826501923d4409591bf0ad109be0c08269025619fc75a80d284d319c4793426581d24c9403a81050b3616941328605048509962c286070487276c3874105934646fc2dc8ff8817b0cc477a841f25be349c05e8ef2814b175c6d885d704021b5c2af86cf23261ac48d582b3040610244348eda80ef01dc052810507723ecc0528a4302a3004400440d3830219fc65140a584860ee47d980d3066e3464052801080ef01dc004815104a50966004825380023b32121c077001108f63058d9d0c2108e603f8b8a846f14c45fd42178a96151c3f741ff865e0e3c7f890d8838b0ec4197843d0e023c5a0d9c7430e7a038c98e83b104850676281800c82f7209c0ce88ba80f701ec10b817b17962f1c03d8bcf118e06cc52e8bd3000a04f486d8d2f048e1c8c4168b6b170211841c485a5032a280c8948b39179a340c11c419586321f0c76b417b838a2f4412381c517a205ec52e8ba682f72f1c03d8bcf032a199c0bd8bc9047a2d4c5c0831f0bd207fc0d991d1118e2edc09e8b6b17a613bc69c8e210dce278a0ffc17b1792065425e8a111282284c6638bc700f62f3c33381b3176e48fc38c81fe832b01ec5e7823d16a62e0418f817b17922f1c1168ba70cba06cc1298bd3176e06545e68b950ee6299c7108827073614748e88dc7088608dc8164253978e01ec4638bce832b08b43f0817b179201ec5e7823d16a62e0418f8773178e2e9c32e8253132a284c46381b323a24da45e98b6b074a0e9c22e8b39163a06540894253827a06ce03d8bcf178e231c1888bd282f708f45a98b81063e07145e8807b179e2f1c533822d174e19744638bd311420c4435988a3176e04f45228c6b0b0616040bd8bcd1a061ccc49a89cd257e084468a893713d6284c7fb86ef03662e5412987cd10ea3c2c1d28b3883671ea44f484ef148207fc259881b0d3a06cc24182fa84a707145e8807b179e1e843d58b39063209464518e83148908f603d879319522f4211ccb85179108b603d8793123d08ae29a835d038608960c986348443070c0f942178f262f4210ac807100a13520dfc181045a06fa109c33708c605560aa840a84070c0c0e485a90019027e15c82b3013e00342a9915f04ed0806229868a83c3234c43a41d586320f0424341cd8e2e0474137833b10763d247868642838b01ec3c941878442061c69f418b88ce0cdc4198f6d029a070c0c541bf8302182c30684d301d201d2017c153005e0cf40be840b1c9a0ae400641718632121c1538e6f037620c20a3c0ab16ea29749f5400b8e7e002a05bc0ab27d62dd2055ca53037e2c4c68c8b2f039a2dc40a3817116de1cac3d381d516f200745b58b6d038a2ddc14586b703c21914338867b16d2264c24c8b6509de43f462f804512be27044e282350022272c4ce87e1101a1a4434984b51cb2153c05b80aa83c307145bb828b02e207545bc8b6d003a07345b88b6f0e56051c0df8b1319f246fc008834d16ca431c5b48993093219a489b91a082e305c45bc81d580b60da45bb4171828e05c48df8b6482e3016c5bb8b6d003a2dac35b828b0ea2051c2f481cd16e2346459781bf162601143d686690f9634ec5b48499132613bc87e89c1138a272c4ce86911cb224c40b887ad09de19a439987e511e907365b6805b0f7e2ddc46281d516f2004441681cc83ab1d145b688c510222de20e6c05b16ee00045b387bf1a321e5439e8ccf089a3d8c5268f5f0842098c7d141c594ba051a0dfcf51028f2d9c000805b16ed02a633e80a882273dd469c4109912206fa06dc89504761eb4480839d008a25ac4b78979183231c41f483e704f6490c0b3829f0e05017e0848bf308562fb49e7883d0102017c39487f90b420b9a02fc01d17f23cac5e793cf02122fcc6fb8bc10b9610ac5f6845d11be20f40e28457171605bc5ba844101b62254432893512fa271c1f386910536017a06dcf2b179e2f042e588df112a2f6c53d8417082610544e6893516ba270468a89c70bfa45fc3488693164e2e7c0b483ef1762300c089923f01b615b41c14109803a2f3c22b8b8b08ba05bc9e7844114f6388c5e088df0b9607540848a5d17f23cac0a3889d0ae9051e00e8bcf0b96115c5c5889508ba05bc4994109803a2f3c5e085cb08ba237c22b8b8b112a05bc5ba93cf0b0e11045ed8a7b176211f460189cd10ca24d4499895f257e27044e385750926188c37981470d72122408481cd1216243c291853b0a1208f416588fa839b11745ba8bc1180600745e785cb11be115c0b78b8b112a27344e0862302122f6c49a89c70d723454089844114f611f44998575186a22b40e680db146a104c46541d58fc21ca40ea41cd980611f45d88bcf1782172c46f889517b629ec4e68935126630d44e08d15138e15d43118113028e1ae40848509081e036a0e2c1c50e5207345f981d5a07a1ccc5f689170f6e09620e6c47508ae07349e741c588ea115c9e781c517e6073641e88530ed616ec8a541c5a79e388c00e8bcf1782172c22e88df08ea115c0b78b8b279e20cc0e292c3148907162068bcf112a110453d8bf91e5606fe4998574833b11ac234800d106631f42d087fd07e2) (ReplayFast.packedGroup 6 0x27244e5892112e61a4c34881371d9e05ac0d680ad0a920402024c0a500ee02ac1cb82470012000418e805700b2004c2f0823b0092057409e807b175e4a544e6833512d62e44a08850a809302ec05282470012346403b80ab063a015c00985e1237e3d440248b17018b02f43ea40499ea246fc03b80ab047602941cb80bb00b2091c00480991a320c7402b80130ca601241a0861b173a3bb427580bd803a21ca05dc2470012000468c80770156029418e805900ae004c5dc8bd717b22ea459d8733237e3d445cb874f163d029602c805b001202640008057002601dc05580a502ae33e467385311d9a19143d087d7118a233c5dc8bd714fa2f6458f8387172d029668c805b0012000402b807700b202ac94c8b59169e2cb400e8f51237e211c410409183de0b4a02cc0130072016402d808b04b1016602c874109a2423a02cc5d52636175402c93250ce2183c19e82ab1a75016633885d500ae268c31f85a50e0a144a02bccad00b2015c3dc8077199e37042688d3b00cb1cf40f84063813227bc5dc405980b20024009801080b3469402bc0570002016202bc0571bf6016c766800880b3091c004405780262ebc0ae807b0bc201dc055813d174a015c3ca8b4f063a016ca08800917523cec8d48b191a66383c13287e91381015e03b8e810026015c01cc011005f016c0044013a18e14c4123800900023b248d28039005e06041ae85d70a6a064c31a809102c202f4115822d0b82018c02c800900ca310c46680131ea2447a009c5310132221c40a854512a61a6430989cf0cf627b446288252726004a032c02f0072060415d8948805f36c4032802f00b205dc8054065805e00e477a874b08021ffc24f806513ea40ba032c02f1dea10043a587ff093e155c6d880a5066208f48d286e2805f00e402c80c51dea36c401780bb00ca183c30891a501a50196266806500e9034e33d80a500c63bd402c86030dc6155c4a785a7104a145a05dc03900b203140178ef506623d447db40a582a630da04bc8c5001100be01c8059018a1d2c6d8806300ee025c0cf80ef032e00bc4eb80ba812f00e402c80c5012e127c3fa89f50c21025e01c8059018a3bd43a580630ffe0fd4052867b012e060c318883d0a2e053c3018ec50345025e031807700720164062874b014a19fc4eb8db10ffe054c77a83f526421c3c04b81a303ae402a04bc6030336253c0e585a7012d02966d8803900b203143a587ff02a6018c306819b014a02ee413870f0396402a052c06300ee3d14094406380b200e403b85d51b62018c0528173018902962ea86711aee01c43a584c909a2127c24e84dd264218fc31d81e70bbe046c2d4871480c717546d880590072018c03a8269014a02ec062c33d1c3a04ca05dc5d500c601d41348ef5066224447db40a581763bd43a5855719f5018e2ea8db10ce200e415980630c1636d413b806590d20cf424f92fa80c700e42ea867100c610b4159807300ca42f419e8c370dc5019601c85d50ce2018c21682b300e636c41fb817d0dc5018e1598403080e21a419e92fb186e12941e440599e2a060405282b300b221a419e80630ce21fe460d85571aee01d2031c0a500b2100419e886900723c540a982b90566060403b87f91836155c2ae8075012e35dc33f89d711761c3c0e5819b032e184202cc0391e2a02940a982b90566060403b8ef5191a01643a287f7018a101407280d300c6182c30681bf00ca15fc99283390a2a416c121870f0b56072c04b4063a34a19c400480391e2a02940a98c8d0e8a01dc77a80c5080a1034394818100b202ac08280c91de6416c298812b04de2d445de8bbb1a32018a137c107111104ae338864504dd041633880391e2a02940a98c8d0e8a01dc3228ef501ca034c0628405081a1ca40c0805901fa04ac0e3827c81cb00e40628405081a3c5464687450e52060402c8ef5014a054c15981a10db601d42c1810501ca0324134860f01fa0534322827d918209be2988009013201dc03d8039015630a468c9299110e0c741328bbd1776018e0318b3684cb172c82a862281cb029415c8105012e00e478a81530566031420281a100ea160c646874503023bd4779932501ca181482d824303961c3c8df86368487120443e410580723c5405281530566031420281a100ea32343fb87451dea01dc0488265264a181482d81050b4a090a132c18104de0322062c0a500723c5464687450fee060477a815305720acc0b980bb02ee01d40068269018a160c2c0860f0cf60992062c0391e2a32343a281811dea02ec05282b302e601d413482b902ee00343fb8153018a184433d857f04cb14542d588bb0e1d054e15c82b302a6470c8c9800d0b42393447784011601029601c8f15014a05f44349257067905f677a817d0815029601c8f15014a099413bcef50176102a132c265014a00e478a818110d20cc419e8801093e182c33f8fb720622832132c03904ee46ac1ef40a584ca029413bc57d0ff9029601c826513ea0292132cf1503021834308867b07c22a12052c7fb007201d478a818110d21cfc75c86e3018a184433d8a84807302941fe80391dea05f40c0805902e602ec1ff83f304024b7c41491bf1a322a144c087fd0b3e184201cc0a507fa3bd41ff8db10e9a175c01c85a2814b02946d882bb1f16080205ec2bb061502960c080bd014a)) (q (ReplayFast.packedGroup 6 0x16c004802f078a378c678911b015603340084039805e000402d8009086201ec01c8531008a172c45b4045805e0f146f180390a62016c0048257000200bc21880390a62016c00488b7007214c40178cf90c8a339c3d0800100b600242188099078a378c04a851b025a33c488d804501560294120822f18be4a6a022c09509de000401784310a6233e4322805b0012026488d80d3002601fc192895f118a1cac5ea403980f600bc1e28de30002025428d812d19e2339c88d8431108602ac02285cb00722c840598b3c808b000404a851b005e04b42188ce719e2210c05583c51bc6039201cc05b0012004c03f8001012a146c017812d0862339c678884301560c941e28de319f2191404c911b00720ba45918b3f177a27044e4839d020e26544b98379104e23b201cc05b0012000404a851b005e04b42188ce719e2210c0558cf90c8a02641e28de301a6004c03f8e890091000601783c5012a00e402d911b19ce33c467c8de3001224743d086450142000404c813d17522eac5d28bad18be08bc7f381e910e500e6080805b00123b34017809500b6002428d8cf90d0a446c114402f805e00e404a851b1bc632bc1e88685108a02ec01cc02f002601fc0228f51007200745218531001223143df8de319c24a645dc8b1f072a02ac2f2896b269900e603d802f0072016c3df800900c601540084063805e1efc67080ab00b600247a88045012a004c03f8531253223142b18b1f1382018a02cc20b11550116316802e807300bc3dc80950a361cf47638d3b19c20192017c095005e007452180a10a62002468c8f510072011480b80ab118a2d545eb8bb900b22cea022c02f0072290c004807710f202640224077805e290c00e803901423d4468c80090a62025400991f10dce011466080ab0ae64a6446282db177201661a08b1e808b025428d802f014234645118a43003a00e47a880090a62004c03f86450ae64a6446282db14d62ee458f8bd507462aa4277862912b900e60508f51010d00be437807b0202016404b8b4f00ee011401786e70dda1bac11b80a70e1a00e2053c70d252a2ebc009807f063e2eb404a8ec712222cd458c87ad00b6405c00480ab1fce158c20980db13d61e0422093aa808b016404b8645012a146c7a286a6805f040404b8b4f00ee00bc02d80090452040404b800926560162017c10100b2025c5a78077175a00bc5a7807b012a004c03f8563128a266c4f5932b0e1a2444763889916322cd43d6804507460b1c80b80ab1fce4fec02b827b04f208243814077802601fc18f8bad00f6025428d80d3027a2e946828f3b1b46270444f89cd0ac62ebc03b8838812f29744378097046e3d44053805900f6004c03f8009020602ac0828b59177a2c8c2b190f8820b029c02c886f012e08dc7a88009020602ac68c807b012a146c009807f0092172c87e89c10ac62084596410399c23484421409794ba025c02c40a78ce2025428d8f51198234ec31b83391c5e21da02cc101012a146c43780a70c2a2ea45eb867100b208dc0248cc1015501663388f511982004c03f80ab088e19c49b88b55012a146c58f863707321c4407e837900b225aa053c10100f60254009807f17522d545eb8bb914ba3d442e58009163e02642b186571382368a04ac0a7012a2e44080c001005d025608080950155040608080a70fae4ff467688ad12b2339c01791a9002601fc0008099174a2c645a780ef1c1d040602d8009014e094a05dc05b04b1029e8df80a7172619c405d8cc1015632bc0248b9a817714c45cb88c5005d029e05391bf172d029e52e8f511a32185400480a719c2210c43940a79ea246fc0558d19002601fc19280a701a621bc59980bb162e296c083839d020201ec2e58a79095627044e48237139625cc35c8c6306f60bac220844504762e6c8728b9d14ba002435b8691101603da080c01d1486025c298407d80fa05b202cc56300b103be2b189c081cb01245de40d3802601fc4378895111e034a032c76709a20192069c07b003a08da062c4ef0b96257a05dc64f017502f600e807a8177194c58b40a5865e2a8447890d880ef0b3c0044049809201dc3868297166d01de03b867100b638bc0a840778092346459b404980921b9c03b80a5013200ba052c6711346390c07e84e50476099c009807f064a38bc28f92691446167203bc98f009301243f0823b04ce004c03f801d00f60dac52e8f510e1a002458d8b93177211b41ce804500ae209c8e588bb284e11042c38d3112d625bc2b18c1918e22d4413d827922360b14147870305ca1e02024c04900b329740044049809219c4717801080932efc5c9846d009206345a84057864a073c081844502ce0dec4b681b480931ccc11d801300fe0c942b18397128a25ac4f58e4518ae45949fd81b11ea213b42918b1b12aa011482b401390de01dc055801300ae0164052831d1a32091c0048001017601245d28bbd177e2cdc8df8f51047611b41cb8b93163619a402288c5046e390482d88151eda4a5c0d289f113e60f8c09a8973058e09ec13c8a211025012605d8247001202940008d1900ee02ac18e8057002617840248b3f166a46fc7a880c51665012605d8059048e002404c80011a32029402b80770026178405583d7072e01245f58bad237e3d445cd8b230c9e011405e810700f613ac35b85fd1382) (ReplayFast.packedGroup 6 0x1fc52780bd115a11740058b5b11922d7c52e82471a720c4439181131176021c4ac8b4b0dce05345a88b59034a20541ca83b50e662cb43d58c2b10ea23d4195832d143218846389242829b24ec22e822d071205340de8391071a12340fb83190e460982116c45d106622ea115c31f1fe5073600580108037006c0e641718f8605c20ebc4ef03ad061e7e9818680671eec01941b380de06ca0d3c741034d08a634686e2844b1a3436f42178d1a18d2109c68d0db9082e3468de680f71abc03d42098d5201ea101c6cf00f507ee369807a83f3155403d41f18daa01ea0f7c5e300f5079e2eb807a80c71e9403141cd876207320b8c3c102e103761cf80dc80532c2401441e18f6637ca0ebc65505d9073e8d4835a8227117408941cb8b9619b20c3c11706e900ce0c38032837f224c5c241b5876e359a0d9c1a103f506c62bd809681a31f3c3ee402380460342070c7c901c1009e013876c835b11646c241a7a0ca06ca067c615019d068e2ff833e832f1ad46ed40eb877603aa0c9d1d7012d06362ea8550830f0f1c0c3418b905a29320c4cc3d046d05d63a48174830747f404b417f8d3e02aa0bed05d011505ee88b805c82ef302c11c4173a7c608e20b7d3df00d905b68d8808a82d74e3403f415da57202520abd2fd00b905564d8808482a74bfc11c4151a54e08da0a7cf1b046d050e54080a68283127482840f581ea02ca08ac831022903ae08e82991e9203aa09fc00b003104f6356807a81d709548e3839110d203ac286920b0406190a09acb4f01522d3208ac7c304aa1e749128d41095221a408a412190d21d2412e874702420e4a000c001188d017e000805e826700040c4412d80021212095c00111b104a600088de820b00040b7408d80020232029c00100a5040e000903c8203000433240e580023eb206dc0012501034e000901e819b000493e40c780024a1205fc001159902ee0008ac0816b000434140b380022d0a055c00117b5029e0008a7a814b000434340a180022fca04fc00116e9025e0008bf8812b00045cf408f80021a22045c0011781021e0008c02810b00045d8407f80022d7203bc001164d01b60008bec80bb00045f2402d8002002c940401d9e6e172c05a9001126a271c349400b8002002c036802d17ca01745f6872b003a01ec1888bc10b96237c41390d517b600bc863816f00ee273449a90831382271c8bf8055173e15142dd82ad133e1ff4424800c80ef0004005806d005a2f9402e8bed0e56007403d83111782172c41390d5005e05bc49a89c700aa15144cf893b239901b6413817b1142228c21b890d148900b6863802c808b001401791b127be4fac88b85cb0e56474418e910e805b0004005802f104e007403d90d50622001402e804517ba2f5c5b68bb917aa2e0c39587a3064a172c03680631382284c5cb80851dbe474458f802d16a901169f1805d0622001441390d5001600bc00e807b008a051c8d893df1192445c19285cb0dd21cac736932f139a2ca49658a13005a47445af404580ba0c4441390d50016007403d88ad12b201dc99b844123621ba40224077915a0c444ac805d000a209c86a800b005e1b9c8d893df27d6232488b80450e560c947368a7f1766110c9978b290a3a4b2c00b8b5e808b001401791b127be4fac46491170e560c947368a7f17664cbc594864b2596005c02240638e56172c0a0865509de018a032c65509de0782031c9cd0285016e0008b75178214dc5c5400b80b6002a01cc03917b9016e0d388271e2a1cfc3fc809f003a115c27c89a9266e05fc347400b933e002c39f88270ff2069c00e85a11276254c9da40558002007403d8bc10b96237c0178bf91e561a42025c00117f2007403d86e705e6001479b8bc280330064047809308ce0cdc00e8e0723160bf4109401980960062024c0011ce9006600c833708ce0e341c9824d050a0a24024918505e6062c76a8388809301548ea883300224e8200cc33708ce0e4c00c886d03f227441304019866e119c1c9801d003209840fa80490816070c8974019866e119c00e8e5f0fe2031c02d82bf0806064c00c405b88ce397c19b801d00de006600c8221105a475202ac467066e01541c9805b1d2a37c469482f90122018c130873d10da1dbc25080c680c70154787405b866e119c02a839300b607d417c83f90fe1016e02a8f0f01160cdc233839300c6016c180893b23a9018e19b84670816007402481c31179016e130882d22521edc8ea85a5230a465202ac467066e007402a81550805015602a8467066e007402d82fd1c0d016e3f882bf00de02fa02ac467066e007402a82b5009501569278048809744bc0e382f31eda381a024c403044a102a017c02f0c560074932402f805e04fc863917a808b0e6c5af403980022fe45e1804b14f100be00085b4802720d40064009800229ec5c58bf302d2059410b4001805e016c6788039003a14c4000801305b5000601c801d0002025428d853100b60024017812d1105004e02280550476012404a8039003a00bc88d8001002610c4298807f088e0f146f180d3073a1f1c1478fe880ab00e400e853100b6002401783c51bc6095a024c039003a14c40178cf100b60b6c01c801d0002025428d853100b60024017812d1106218c42f8039003a000404a8531008a00bc218805b00121d3c45b40458072)))) (q (q (ReplayFast.packedGroup 6 0x1844305848f1c32158404740bf8092043a05dc645020202fc83080ba821f01fc18f823901ef006406d40d9842602e605e80da80fb12cc3174049848e077c11c40078ea20124003824704710186228840301720a1c2438e951c7d007e7f792c1012100562128afd1a3a22ac4178afe80131f040c340078ea200240248007015608dc3768162800f028440288070ea20124004801503be17a439681d1000e018403f801f086a027493b816302e222ac0cf822500e6089c6ea91211c49007e2f482371116022c04385c3126a24dc7d780fd003e1104696401f911624cc4e780ab014e45140b186b5003d018600385e9046e222c40388050e5a02ac053816500c2207440f807d0116021c2e18933024a25ec68a893727f23ebc27d85950a7206ac1f6407d903e207440a8807100a1cb4053807d01b22bf4059820d1ff613ec29c81a5085e27747cb8095110a1f0446b82710242003206cc72d1d1d01f62e2816280c3059400382371116201c402872d014e07ac06c80f7026217242e3810f116a081c5158a2912c225e44fb8ffb07da018428489ab125201f42a64131846e222c396914481ef1cb405580a703c1036644588070e5a02ac05384490896058c2e286b5026201dc06c90c301ee14a206cc6b50b8a03644e786b883d717a411b888b0e5a02ac053808b010e170c4f18933024a45144fc8d15190e4fe42c6859482cb08dc403872d0156029c3f381e102c7228c45081f1148904c607580b3026202540a6c7c10299036606c878b12c217e43ae8ffa821f17a405580a7228a22d42e185ef1456022c26a878b12c21b247fd875d041a1b9405980eb0201001e3b982371116201c402872d014e027c2238ca900fe001c0b282a30fce451445a85c90b8618242f78a2b1452244c49e84d512c225b44bc84111f5638cc2ad839702c60914087837e82cb001c03f809f088e222c39680a702ca22d440a881d103e2bf4059812b041a07ac2088ca71ff507ae27d84d50a7217bc499886512f625cc7dc83ec82cb28ac5148fb112f2400c29d83e708221352003c07f013e111c445872d014e001c152820702ca17140f98afd013e02cc095823303d63cba0f9c815106222d40d28a2b145225844bc8ffb11aa0fb20b2c44710ca451447d8815046605920e8c0a10ea20124004801503be08dc036800103a232a404f888b0e5a14cc514900312f228ac4f68961088e45145188807100a029c03f9381016607cc2f784d508223fec719855b07ce1d640b1807705461e3c6c9822f09460f2c04a41f38e5a0a94103823f11f507463a88049014e0284055872d100e002411b8015100a077c00081e100da222c654807f03a20494432937d120e451468a893712ce27746388441045a07cc10480b30f4e083480e8e391ff608bc013921519aa0e8c03b422d8bd202ac053808b010e1bbc9fc859483a30dac05380ab0e5a201c0f0888b100a171c0f980230c1217bc4ba899109aa1b240e880b3041222d4515878b12c23fec7d5875d0756197c2fd41d18d92170c04585c70f4e08347fd896312ba25946338c7107ba276480e8c971c72364c45a85eb045e13d4220858b242a1c9c0e8807683e71cb4152820703e602cc3d3823520a623ec4f941f3854a222c10488b5145225e40f94209987e07c445041f393860f9a0f0c88b0b8a1ad44999145139e112422588db0d21059e07e811d02cd077e18f8ca900fd059e704808a802b1d4400a804882cb2bf4059407b84124c3403d401f9116207440f87e50d2a059c0b287ec80131d440248009002b297404240098bd20024188808680131d440508049002a002400e40159b4e005400ec3110115005605580bd0d6a17144488807100a1cb40538615117622e48e5893b001a166c42687a1195201fc0f0806d151602543ed80b3003e08b404f81f708ce08e2004c0ab017a1ad432380a11122201c402872d0c2a04a40538815106a20b4419806d001a069400a89c113d60024755801d19b602cc27887a7098e1e0200ac0bd0b96028444880a7198e272c4e681f71bfe17cc843831b047202bc3c6816103be07ca004c751015602f435a86470b9602844488049100e1cb430a8129002a1d5c70292bf136626143489087048e08e41958008802b20b403680bd0156191c30a812913823aac27885cb0c4603f466d89eb1066205439680a70f0208bc241809f002a1dda116c0bd0c2a04a44e08eab09e2336c448872d01561ad400e89eb014e08b440a8f6d0f020694263422d80be22ea0f0c0ab017a1ad46978723105a24ec0e4800d110a166c04a884d03c21f0c05941f79122272c0fb854b0d2107de4e589cd210e0cac3614159908244a42d291f2829b141c6fc856e821305345a48b5500fe02f4456800b16b622444648b5f14ba091c1888b4f12b22d2c89b8b51000a056435a8109169a4cc45ac882d1a5e3d544938b571fda501a084cb55017a01fc4648b5f14ba2d3c35a831102b200145a8814d048e44dc5a588ad12b2002c5ad88911692293c0fb87cd1146459c2068a450e521cf408485bd04ca2d641b68f0b18562cb20fbc07f16aa23245af831102b200145a88247169622b452e8959017a002c5ad8891029a2d245ab8fed037e39b45968b1106320f2c3ed8d47035e453c6ac8a0e82d720b457e8858826b2d5403f816b0cba199c09a414d96aa) (q (ReplayFast.packedGroup 6 0x1ebc4a6812b072a0c640358f0b148a10dc2d6857f0b02213c6e78b6d102a010c33383d909de05f40198155097a14944cd89991afa326c64b8e8d0f0101ae04f8b4907d6017e5bb88c9013d017604f812b16da0c64463824916f1015621c8eea8063027c5b68031118e0542029c3cb0fb60c64180824b105e0382018c09f129a04ac18c87db079606bc6a38d591cdd00761a183a501e9006e5bb80191719001e39c873b00450006050805300da1ccc0008237017a224400d80070156017c04285c50d6a007444b88a3062229140458129010e02242b5806b017e232c28d8989146500760558001046e02f402f80850d6a171405080070036014c03687331122017400e87cd00aa0c640a58e6f1da601fc41a8031001a4554108807680ab01743e6851b012e02ac05e80850d6a171403687331122015403f8311011201c4495889d096208e44ae8771027e01ec73e405580ba02f4448806d0e66015428d808304720c4403840959cca507c8e44071901202ac04286b50b8a01b43998891014e022c09480e5010e022403589cf09861ae404e40558f9a02ac05e80850d6a1714080804d0622022c0948089014a08744af401d8142000411b80bd00be001c00d805300da1ccc448805d012a01543f2807101661eb44a8801c80e31f3c18c814b1cde33ac42b8ed3203620d4018800d1f0601c445e81c70386455443388690e8203ec0644055812a01b418880bd0156022c02a88f921f9017e003805d000208dc52e805300be02ec3e78319029639bc2df80b9242233ac7698835043e219c43488bd001a071c0de81c31862425406480e9087d02ee000823700be001c02e80a100a601b439980bd1122006c05980bb007a386418880bf8252025404580c7018900f643487410e860c4408982b704c200f205dc06d0e6602f444880ab013e0c4404585cb066a24d404a8937015217f403b40b99c321f3c18c88170ecd02764c581e48113021c95f4053800e017439e8001046e02243db8fa3031620b43b39129013a1664029409d8842214413f8262807b00f41c94089800e0174000823700fb436c039cd4d0e7a1edc7d1818b105a1d9c10d922304be44a40ac82f710a2014e2938f828003001c02e80010e7a22b406d87b7052501263e78cea8003001c02e801b0092014c03980a100da1ccc00088ad010a222c05585c50dda1ad409991451382036c0a583190f9e091c03f8359047208442238077013e059c55a405380a608e4456824701b501ee04f80b3072a0e740958077083e0cc484d836301c63992029c0a10156006c024808500da0004059805300e7058c06640538e66222c05385c50dda1ad44998865228a07844e7844b08920b3416190870d2205a42a58549098e23ec029404994ba033201ac73d0f7a3b02019c5d51f0d007e39e87bb0069006e4318861000e017405580a1014e007c024808500e608e4082831f00fe069c00d809710162024363871f017200cc03d808b025207dc4e08a7901fa162406d407b8be2036a019c0850156196c0438095067644843e6803319ba443200dc10504720c7c03f81a7076e0cac192832d010a04bc18d80ab014e10d493b809d038a3a64065821b06ca124426785790036244c0458129010e01f40f781f903e201ea03ec86310ba1ad46ff89b3128226147d7869303560432039c24700e6027c18e807f003e020c06d4073848e03da024c01f000e01740248073119e01fc18e809f00fa229c07b407d800e017400f804900e6233c03f831d013e109407b4073863608e4082831f076e01fc86880f1238a477426c85648093007c003805d009208e4082831f076e01fc0d181a703a6392a024c01f119e01fc18e809f234a03da00fc86306362174003805d015601dc024809f020a0c7403f841f00fa02ec3598219011201cc05f801e80e7001c02e8049020a027c18e807f00fa02ec10c808906364bc4114800700ba0124082809f063a01fc03e80bb04320224359841f00ee218c42e80ab00e6160c3bf84e1017f0584060808b025202fa044c20303f601d4111826b055e14ac21d808881770124082809f063a01fc4a580b90092027c18e807f020a252c04b807710c6217405586b701760c444d4808b0252058405fc8fd0bf902ee024809f020a0c7403f894b01b501f604280ab0092027c18e807f020a01f44a580970d8e107c03b88630636217405f80bb06ce007c0b080c1011604a447e8a6e81830c4406d40bf863a01fc4a580b8817701fc0c889a901b501f6024809f063a01fc03e8ca9012d01f644b80d880930c6c003805d0142012405f807d01b20eb412d8f21034607f42c0844d03a61dfc08c8e4b011f074c12d804d075a1d042478761184e2134047853d0b4e146203ec3ad012e0c6c05d812101aa219c03e8f21030246ec0fe407d812e03047a48129014a01f486d80da80fb03047a4808b010a219c38f804d016601dc053806d03fe01f4061809509961f346ad40d58636048405d83ad10c221740538e1b00da052c059804d021e0214060811901aa07f48e2818508521aac62288eb0472039c4d9832b09221c2a08cce1b0b2623da06ac08500ee029c0458129014a01f404a87cd015f16f40d4407d90c621843d6811906aa13bc11a80d5015e01f4160410f875a043a090c3ad01561adc363808503ce043e79081fd09b2) (ReplayFast.packedGroup 6 0x5411b81290142040c03f809f048e2974448831d010e01b402d4037802a2974654800b18822ed45b08be917be2fc435a8097039e2a2c0298ba2806b00cc18c8015076a00dc5e28033002a0c641da8037046e2fa402a8bf10f46058c5ef809701a6017c2e580351a0649a401d843514ba07545da827118a23b4c3ed8ba28077017c68185cb00aa2fc418c811f04ca257c07e84ef156a02345d140379a7211747538112806b0c640408a5d1952002c0308bb516c22fa45ef900b0d6a062422d9155017500ce0128015006600940b18121111a00d42e5811d0e5a29744638ba9006e2db4456803b16aa0c745ea8031004a005400289cd083a284c63a8875079a016404e403b886a0f0415381d5048e06ec02c8076806b009401d8c41006900ee52e8c41195200dc0128319002a00140b180e700763a0457480710fb63a0c7698225033603aa01dc88d006244dc01d812080b30c643ed8e8300a6291402c403780aa009401b803480ab0c643e180d6806f009400a800500aa058c08e80e90f4200dc46381cb177103a618c80d791462914a0088a0811b1f6c1ac405580be01540b1406180be0c644298dc722961fe43fe88690e9a228c0d684370579017e1da842508a2346a02ac88d004a00540028af11952297402a851b118e02345d44055911a009400a800515e232a452e83b5063200dc7698f0b04e2121c52285bd011a2e4201bc7db118e2e5a01ac8c717ad00ce4638bb8804b0204000401586320c4465480150f9e180478580330086009403040339aca406a012cca9002a1f3c6758f491e160c6476984f9006e1cf441880351f060154012401594ba0054188803300be49a402180d717be08dc5f48ba3176a0c1c5f883050ae203a40158d03023e058c03cc5c500f103a65fb8b61150608dc0188b7910ea0c745098d7d198e201c64b8805040e1b9435986c915d2085468185ef1399035e06b8ea10066010c06b8305002a017c074802b1a06058c046c571011903a6038816281af017c00040438086014a02fc033002a0c44040805f060a15c40b180d717be2d845f48ba3176a2fc435a81970b8a1cac6e88cc7142621d401883450056502444a8b8e81af0054019816300be02047508571060a2234038802b011b231c5ea85c516aa2f5c5cb937117061cac4928fc9120e0d2c8644071911a231c5ea8b5517ae2e5c5b6872b061900ce02f803280c30c643ed8e83148a371c1ac88ab218a0c0c86e40218f462f5c5b880211645017e18c87db04a100ce00a8311006608dc5b08ba3176a0c1c5958bf10ef228dc1d380d714261acc030403382c601c400a80010066046402f407180e2058a042c82b2642452c9724071802a020418c8033076a0164212805f9d42017c2e2888d0ae20404087810d118e2e0c5cb8c75124900ce7508571020200c443a8a13198e22342e28071139a36f40198b55032e2d32038d3c9021e1cac086406184da03a2027c42500c1005652e87c30632005408b81750a0e3a0c7a48a45004a20c442a81b70b760032012cd4f1f520232010c0d7063a24d443282111a2a35cc4b386c50d9217dc56c820f004a008407f8136802b248c08d8ea302360c643e1804f0062310449180851e16005457e914b226e340c40a883100e24554220812516c22fa45d18bf716f21cb418641259a0604842e2811d0e5a27348a28a13018632fa08ec8c717b1021618283190f86013c620892302c6171408e8b6117d22e8c5fb8b79010a2244186411d823a04864638bd4823b1714042805f0067223401880330b8a0c741868127083903ae2128201091502167f6872d173a1ebc25e8084809f0ed4075804f1b15046e620800082330ed42128451147a0cdc76890ff221639cc9e182be821b2f545d5810d1641043e5eb8bad1646043635a87e2820b197406440ed8786076c076815e81f72c7c5aa8e51175103de13882d681eb11448854043823a03d40218ab5033903d614c86771e923052074d38b1155039e2e28eba81cb172c1b940ad998e02b47fb85908013002443389d281c72f645b68bd717060c9444f40e196ce19745b640ad8b8a331c05640d9975e19745ec40ad939617d4056908680eb228445181a10e7e1fec3fc82d518d601d206ad1990e25032610688910b8a1cb443a837314260c841918d7d198e201c3af80c5004d031e43a8c4d14261acc1368f58818b171435f92dc8187198413940c18d76008a05fcbaf0e5a2eaa05dc7e3165502ce0118352816335f466389cd0692325a055c5c5097e418a053cdcd170d02765ea87af172d025e37486ed178902263d78ba2810b2c9405883a7149101c60ec831910ae406c4c185810392070409e406d8632002c0d780130f9e1f6c3e18103017e01b2018c03100e201ee005800080e300c4038808101b501de23b92b308e222ac57f92a480870764021407180620002029c0531b8d00c6018839b021201ae5b0805f918e2d52021c11b0cee3b72018c12b013e253401883190f9e010c5bc805d835e004e18c8e6f1da6004a018c031013e055c4a6812b072a0c640218b79001606bc0968139090e117c0068833244202f44558a5d10a616041124043813e00ce4638b6c8063055c09580330f862db45b8803102ba027c02f88c716f202f452e831102aa05f44c986b5151500ce0ab805d16e21cac018815d013e))) (q (q (ReplayFast.packedGroup 6 0xc0bd8003000e00c41ca8035003a0e9c3ed8319006e002c22e8d4b21fe463c7ee91e0800f000c765800302f6000c01a8009000e19745ee8027839a00da003c037017a002c0088003004217145f78bdd17ea4da435a8a13198e42bc40380c5000e17ca004c003004e0404043865d00122f744618bde804f1f0401a8037017a002c41689d10b8a00ec01e802714261e7c4648e6f167500f6010800317ea0dcc7378b448077000c18f92a2806f000c06d40358006042406d403390c60d141a38d10805f008405840278042158c96c89cc80472f9c4618be88043000c017401f864a08ec71c8c572486015c40c86cd0e0615e41028274801b1ba473640039952000c04080030001001e7fb802680072974001824702c60514010800d000e0404043830501c204d406c81770622007c2d88035167623945eb4007804600f40018145048e340c010913702c600c4006803306222284451885901ce1acc2068a45086e15ac2c1803700761e843e688751426284413689cd279a4bdc7cd8351252a03e40038b9c80771d9c83c8770806f2e245988c2b170d00ce01180370005008e0018145048e340c010913702c600c40068b3b16da2d545d48bd9170617146158bd70f6e1cf442c8a2f17be12c4011896b1382284c50a8e13045e2e5c3cd850709ca3ab45dc40238b8a331c13682d91ca617dc2f98f9b0181005640c8445008d000e52e8163004200c40068003000a039c0118015048e002c08491371a0600947aa8d2f0e4620b422084610712161c2d2909d0f4221d45098033017e2732019c6b51426284466389cd185a25047e19105246a08bc27b837716dd00968ce9269183900560118003000a0084018800d112e00945f48bc515062de45b08b47029e2ed43cf831d041a1ad45098c4d002a09b425f83d700d100964638023800600140108031001a2f545358b3b17722db485a8b5517521ec43cf820d01920c745098a110bda2f641368d6912821cbc85d800b021610345ef801511561be41eb86b30159000e18880230066000c0118311004200c4006803b17d22d1c0a78bb5004a1e7c35a85c50b66284c183921c8007008c18880030067231c2d84003804200c4188802300661f84006919d112e21d45098d7d198e09b4001803b17d22de45b08bb5063a031405580d48077231c0114033801a4674463802597d22fdc5b08b47020a2ed2011c311004200c40068bd516762db485a8b5517520c740118bd9048e00ca011c5c5041a1ec43968a250191008665480210046051400040238042009401d8023007b0424020402394ba00840128023007605141238163001a00d422e88a1114600f4522858315ea082c81b403b800a05141238163001a2cec5dc8b5526e22f641d285cb1856008c5eb40258be2009401d8041918e2d8201dc025004229742f88037828a091c0b1800d004600d2012c02516a900d600e88c717ee2d1c08f8bb517e216c4015c5c5185500960108163001a009452e873f013601d44508023010a05fc41486b3036a03ea012c02117b229741239371001a2cec00e8163175217140118bd71856040418283b705de459a011c7b70e7a01045174021804200d4011842508a228f419b80f50056058c73983d509160c5c15f8e9519ea085c0d98ae8804700842f8802500d6058c01a80210be20094006801d00462fa45ef8bf7168e053c0828a5d1769008e012800d003a058c01a8d03004217c44638bd516762f645c193710f6208343968a5d17523f242f680230b8a201c5cb89eb02024df40a689dd12ba29f45eb875f1f5633548298026806b091c52e80210be20094006816300d600ce00e803317d22f7c5a38b8f023e2ed42d888950d6a171446e879e8067007444688c717aa2cec5c19371175208342e28023060a16cc5eb872b125627744ae8ff52039008e18f801d118e223c5ea8b3b17521ec4106879f1426331c136885b215e27341a98f9b1f56335439780270aee008a010c021006610942288a3d066e03d402783b7161a39cc1c983d5091607d471f403382c600840128005001a340c019845d2426297486a810902261c8c0738815106600740d29269233a06d443a810d021e284c50c8a1102862734638894126e642dc19193131c7233a42634033801a00cc6818005118e2fa45e28bf716c211fc5a3811f01c900ce681800517aa2cec5ec8bb916aa4dc41d280e48043009452e800b02c6091c00ac0e7000a003400a8be917be2d8423f8bb5168e2e3c08f86b50f3e225446e4015918e2e0c5aa831f001a007400288c7111e2f5459d8bb916122ea43d8820d0f3e031c5098497097e09b48578f9b0165003600687cf01d100360198015006a32a4006808b178a2ee45dd8b6916a202f41238a5d00160c746818ba51f86093c1868b1b00a62e4a006c033006a058c01b85cb002a00c401d800500aa091c89b8d03001a00846978723032a3d82010d2690ae23072006c033006a058c01b8055048e340c89b810914ba005401d80050062172c18c82670a361f6c7418d47148a014c02c80211eaa34bc7d4800c804349a44e68a13004101665ea8bab16de0b74590402190ea4da40108bac80ab005401d8005006a00c40198163006e172c5f48bdf16f22fdc5b08097063a22443968935139a24dc509941b10ea014c044403b806600d40b180370b96) (ReplayFast.packedGroup 6 0x1540218089003e052c011804d001e0114192802b00061c24017402b80560102007c001029617c401c800e803f00f402a8089008600ec00580470e66013c05e802d0f464da45098a19142230646388c2d0092008c4038053008a06fc6cd832518ae174c2e8881508823acc00f405380020eb40f482f104c207b4029901280930004044800b008e02f418c8d8700920114030800d064a07544a3802f113e10cc0ee81b90b82171478c863d0cde010202ac001007e005c01185890be234e43d580fd00f224ec531804a804b00041d8846e8027004c01287ab00d10096000802702961402009c0690026009c01b800b017a009404d800510ea284c4648bb90b96038a012c0010296002c19783ad08ba07a42f882f1045e0014091826110ea052466e8a19102a1f346388904802700041e18027029600dc00580bd00aa005c02d80df000e19140a3801310ea1ccc5098025064a015c2e5805e80b700dc00580bd060a21d450988c917521714071405580020f0c0a580bd03d217c469c801d000a1b9c49d887504c207b45098a1123ba30cc66389410196039c705932c804b2d8c5bf8b7b0b960092029c001065e0eb422e81e9186608bc1789297102a05242f8812280931f6c6a3403980020cbc1d68f2103fa136400e8e190b7a023a018c001075a33740d380ed03fa1d9c267815a801f1f3400e80a5009a02bc00087cd075a47140fe8e7b001d007600083ad0f9a0cbc0d38094800f00041e1867301bd0006003803700160424018801d000100c60038031072a117418c8d4b091a06649a88029863204ea012c7a900c9006e35b8ba880071f34337818d09ae033c0cf85430b7a000a003c037000e01ea009cbeb14ee2efc5b98b9d276e2d0432a81d710e9001e04d8039006e042400580bd000e001400980e7003600bc0208045008e00ec18e86b50dd2438c0218025007a20b439e87b7225213947c282c0804b00bc37487331856015401180530101006e04d8005006e042405e8007003620b44e8912909ca017c04c806b01de3aaa00dc037017a002c084809b27ca004c01c801b00d2039c00288c916da2cec18e8c2a8037001c01b80bd00164f9402d80671d021af4464806d013200a2009c09b000a00dc05e8007002600bc01d85cb0dd2006c01e8ccf0bce02140198023126e4cf200dc037021200e4022831d017a026c01785cb0016011c0038733113e006c02a896b10ea02043bd80a900e9004e04d8005006e0424003801313a2333c2f3809710ea232459d87b5172d004e0038037017a002c084809b27ca00e402e808d004a1f3c22b800b0172004c0248869044222f2012c0690e6600944648bb916da2e5c2e5806480bb01740348037017a002c084809b27ca00e439980051192017c0368099163e0c74083808680cf0014464806900be01ac0368099163e1ccc2e58c3480bb02a4003405b8f9e0c6402e4039806e002c0008067006e001c01c882d0e7a1edc89487670282213201cc037017a019c04d80e708ba002c00c8109000e027401e801500e2011c18f873300ae30ac4e0802306320ed4243848d0072016c0cc80fd1eb6034204ec45d0016006405e8005011a025c3e68875119201a403587ab17522cec6848319163e45546a383891a71026e188803680cf00dc0058001000e00dc08483110136002c00c8067002a0c7c05e802f0b9600f400580470e66015c4e0845d000a00ec0428c2b2212008c07e83b51eb625a204dc007006e1174416873d0f6e47cc66791291b02063a033c007006e0424188845d0016006405e8005011a025c43a88c900d2017c03587ab17b2172c2098b3b0e6608ac18c83b50196121c246806700b6066400140979426158c9f0408d800a023443a88c902fd02365098a110ac625040538b82804b1eac3d48b32800f001c004402180420092001c0030451022e01093308113000c0c940638042018a032c02100c9012e001804a8033000c00c4039800600e2043c02104c9021600182e08103000c965407f8006028a03cc003030501de001842680eb000c0d840718006377a036c003016d01ae001817280d3000c0b7406180064f1202fc00302d9016e001924a80b3000c06640578042273202ac02112bd013e0018a7e808f000c5fa404580062dda021c003165101060018bb2807b000c5f7403b80062f7201ac00317f900ce0018ba0805f000c5e1402d80062f9a011c003168900560018b8c800f000c0038be7039a000c0118007805a00dc01780030e561e8c01b8109005a001c005803302e6009c5ee8bf5006a25144f58a1326d219140c980050cce19ac2f885d5174202dc9fd8043168a2a946cd8015046100d60018037021200b401981730042000c05e872b02120c7c4e685cb062205b2019c003017a0c4409f8044805f000c0e68bee805b000c0bd8003005a00dc2f3802e801b000c01085cb084e2f740068b28805f04440018037021227440b9831f017a2fd45a28311000600840b6818301c9006e010800317ea284c50889cd26fa0c7400d4007800e002603d8036800f000c765800302f6009c00180210012001c1828031006a0e9c00e8395174226ec5ee8b290f5e00bc5f7872b006e00cc03c80bc805f095408a845b207d0026001817b000e0c1401a8037017a002c2e2801100062e844dd84270f5e030c0178a12800f)) (q (ReplayFast.packedGroup 5 0x14003800f001a006c22b8311003e004c0c88011012224ec9ad4013800e004c0014001800a00040018017007a1eac00a8022802f00140008003002a230c2b38bf0800b0004002919c8003000c01b8457003e006c0068001000e003c00583110042064400e8011002e39543c48090804300dc005800308ae007c00d8001000e004e739800d001e122c1ea83171d26024400880131349000600080198006274401b4001804a009c01e802900ee011c01680070086013c001800d0056006422b8311008a0104000802f0046172c32c81070476008406e879f219e0c9c194881b142218844a085cc8057009c01a8027118e00ea012c027017a0092014c0270016009602c803480030754000401f9292000200ec1e30001006e4d48000802f137c00040159cf20002009c0f3000100461b38000801f0cc4000400d883e0002003c0010006020c01b4005800600dc0008319083e26a422b9328800700440018005007223240064005802200dc0018017000e008c0248025000a007401987b5000200941978daf0b1234e400f893b1eda00f41879128800f000c00880150002004401b8017004a001405e80070036069c0f4801d005634e4373893b03da1dbc25888c900be01a45d48b9709de0b02003c001002e004401b80bd00060e5407880a901be001c8ee8645001e054c009804d028e0e7c59b85cb0dd2002c0b58b4101162cfa007c0010302001c05480f10b1207a40d3804b001e4c7426c80310afa12bc3c882610126145a00bc0370022000c005807e802b23240094011800200446a6814a802300dc2f38029006e000c0058011000200a401b80bd007e0c440138015005a00f40178045002e00ca014c001006e361c0148036809b2ccc1cf8b648097000419781fd00de49ea008c01100810126011839f0089010602283a1008500e601183a90085005e192806280272cec1cf8b6c801b2cec1d48b1e800700dc05e8013013600bc2e58003002a003401986550066179c01187b50072002c023802d10ea06fc508804512820102006c00121b6011400b80430cb2010c083800b017a00ec00685fd03162724117897315a90106000832f075a11742c491f323b603f4025403980fa0002018c0010c2218343b284d102f100ae00083ad065e00ac02887b70e7a00c407b8cab0169006e35e801a8057353400040138002000c01b800b002601cc00840138006436c01b400f80020f0c19781a708f5000e009803d006e0054001800f0065007e000800b008e1ccc05e81e90b1217c411780fd005e0204468400f8076199c3d480bd10ea28444a090fd062200ba001c0010076002c023803d017a) (ReplayFast.packedGroup 0 0x120064000800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  intro h54 h58 h59 h64 h96 h112 h120 h122 h123 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1587 96)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2752 u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z3830,Z845,Z845⟩,Z1471,Z2150⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3104 u122 122) u128 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z979,Z3936,Z979,Z979⟩,(R u96 Z1625 96),Z2269⟩,⟨⟨Z478,Z3382,Z478,Z478⟩,⟨(R u71 Z1155 71),Z4006,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1775,Z2419⟩,⟨⟨(R Z628 u69 69),Z3602,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1349,Z4081,Z1349,Z1349⟩,(R u70 Z1946 70),(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2823,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z886,Z3868,Z886,Z886⟩,(R u96 Z1509 96),Z2192⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1017,Z3952,Z1017,Z1017⟩,(R u65 Z1675 65),Z2307⟩,⟨⟨Z516,Z3439,Z516,Z516⟩,⟨(R u57 Z1225 57),Z4025,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1823,Z2450⟩,⟨⟨(R u70 Z679 70),Z3660,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1385,Z4111,Z1385,Z1385⟩,(R u71 Z1999 71),Z2647⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2849,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z3900,Z916,Z916⟩,Z1534,(R Z2221 u123 123)⟩,⟨⟨(R u65 Z408 65),(R (R Z3263 u123 123) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1056 u69 69),Z3970,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1715,Z2337⟩,⟨⟨Z557,Z3503,Z557,Z557⟩,⟨Z1263,Z4043,Z1263,Z1263⟩,Z1850,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z726 71),Z3718,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u96 Z1412 96),Z4129,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2064,(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2927 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z947,Z3918,Z947,Z947⟩,(R u96 Z1570 96),Z2237⟩,⟨⟨Z448,Z3328,Z448,Z448⟩,⟨(R u7 Z1116 7),Z3988,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1744,(R Z2378 u112 112)⟩,⟨⟨Z580,Z3566,Z580,Z580⟩,⟨(R Z1317 u122 122),Z4062,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1895,Z2570⟩,⟨⟨(R u1 Z795 1),Z3778,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1444,Z4147,Z1444,Z1444⟩,(R u121 Z2106 121),Z2700⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u54 Z2761 54),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3839,Z856,Z856⟩,(R Z1479 u125 125),Z2161⟩,⟨⟨(R u71 Z308 71),(R u57 Z3112 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z986,Z3940,Z986,Z986⟩,(R (R u96 Z1636 96) u128 128),(R Z2274 u112 112)⟩,⟨⟨Z490,Z3390,Z490,Z490⟩,⟨(R (R Z1187 u32 32) u56 56),Z4012,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1783,Z2424⟩,⟨⟨(R u6 Z638 6),Z3633,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1365,Z4085,Z1365,Z1365⟩,(R u7 Z1962 7),Z2621⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2835 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z895,Z3882,Z895,Z895⟩,Z1513,(R Z2196 u59 59)⟩,⟨⟨Z368,(R (R (R Z3209 u118 118) u122 122) u125 125),Z368,Z368⟩,⟨(R Z1027 u5 5),Z3958,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1682 65),(R Z2323 u125 125)⟩,⟨⟨Z524,Z3446,Z524,Z524⟩,⟨(R u57 Z1232 57),Z4030,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1827,Z2488⟩,⟨⟨(R u7 Z691 7),Z3666,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1395,(R Z4115 u112 112),Z1395,Z1395⟩,(R u71 Z2004 71),Z2655⟩⟩,⟨⟨⟨Z164,(R u120 Z2892 120),Z164,Z164⟩,⟨Z924,Z3904,Z924,Z924⟩,Z1549,Z2225⟩,⟨⟨Z417,(R u64 Z3276 64),Z417,Z417⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3976,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1721,Z2342⟩,⟨⟨Z563,Z3514,Z563,Z563⟩,⟨Z1277,Z4048,Z1277,Z1277⟩,Z1866,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z732 71),Z3724,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1416,Z4133,Z1416,Z1416⟩,(R u57 Z2074 57),Z2683⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z2943 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z953,Z3922,Z953,Z953⟩,Z1575,Z2241⟩,⟨⟨Z454,Z3337,Z454,Z454⟩,⟨(R u7 Z1124 7),Z3994,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1749,Z2383⟩,⟨⟨Z599,Z3572,Z599,Z599⟩,⟨(R Z1321 u122 122),Z4067,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1904 u69 69),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R u1 Z806 1),Z3784,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1451,Z4152,Z1451,Z1451⟩,Z2117,(R u54 Z2706 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u54 Z2776 54) u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3858,Z866,Z866⟩,Z1487,(R Z2168 u122 122)⟩,⟨⟨(R u71 Z312 71),(R u57 Z3122 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z3944,Z999,Z999⟩,Z1640,Z2297⟩,⟨⟨Z500,Z3422,Z500,Z500⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4016,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,Z1794,(R Z2430 u112 112)⟩,⟨⟨(R u70 Z664 70),Z3644,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1373 u123 123),Z4102,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1977 7),Z2630⟩⟩,⟨⟨⟨Z88,(R u120 Z2839 120),Z88,Z88⟩,⟨Z899,Z3886,Z899,Z899⟩,(R u96 Z1518 96),Z2203⟩,⟨⟨(R u1 Z377 1),(R u64 Z3220 64),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1037,Z3962,Z1037,Z1037⟩,Z1693,(R Z2328 u125 125)⟩,⟨⟨Z533,Z3472,Z533,Z533⟩,⟨(R u121 Z1249 121),Z4034,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1833,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z703 7),Z3696,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1404,Z4120,Z1404,Z1404⟩,Z2022,Z2662⟩⟩,⟨⟨⟨Z190,(R u120 (R Z2908 u118 118) 120),Z190,Z190⟩,⟨Z929,Z3908,Z929,Z929⟩,(R u96 Z1561 96),Z2229⟩,⟨⟨Z431,Z3319,Z431,Z431⟩,⟨(R u70 Z1086 70),Z3980,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1727,Z2361⟩,⟨⟨Z567,Z3522,Z567,Z567⟩,⟨(R Z1292 u58 58),Z4053,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1880,Z2541⟩,⟨⟨Z752,Z3739,Z752,Z752⟩,⟨(R u96 Z1420 96),Z4138,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u57 Z2081 57),Z2687⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u64 Z3069 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z965,Z3926,Z965,Z965⟩,Z1586,Z2252⟩,⟨⟨Z463,Z3352,Z463,Z463⟩,⟨(R u71 Z1139 71),Z3998,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1760,Z2388⟩,⟨⟨Z610,Z3578,Z610,Z610⟩,⟨Z1334,Z4071,Z1334,Z1334⟩,(R u6 Z1918 6),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u65 Z826 65),Z3791,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1456,Z4157,Z1456,Z1456⟩,Z2135,Z2738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,Z3862,Z878,Z878⟩,Z1499,Z2183⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u64 (R u54 Z3160 54) 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1003,Z3948,Z1003,Z1003⟩,(R u1 Z1650 1),Z2302⟩,⟨⟨Z506,Z3432,Z506,Z506⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4021,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,Z1798,(R u64 Z2438 64)⟩,⟨⟨(R u70 Z673 70),Z3652,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1378,Z4106,Z1378,Z1378⟩,(R u71 Z1991 71),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2844,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3896,Z905,Z905⟩,(R u96 Z1523 96),Z2214⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1045,Z3966,Z1045,Z1045⟩,Z1704,Z2333⟩,⟨⟨Z552,Z3488,Z552,Z552⟩,⟨(R u121 Z1257 121),Z4039,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1846,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z717 71),Z3712,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u96 Z1408 96),(R Z4124 u112 112),(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u120 Z2040 120),Z2675⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z2923 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z937,Z3912,Z937,Z937⟩,(R u96 Z1565 96),Z2233⟩,⟨⟨Z440,Z3323,Z440,Z440⟩,⟨(R u70 Z1097 70),Z3984,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1736,Z2372⟩,⟨⟨Z576,Z3548,Z576,Z576⟩,⟨Z1297,Z4057,Z1297,Z1297⟩,Z1886,(R u54 Z2554 54)⟩,⟨⟨(R u96 Z771 96),Z3762,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1431,(R Z4142 u112 112),Z1431,Z1431⟩,(R u121 Z2098 121),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z975,Z3930,Z975,Z975⟩,(R u96 Z1618 96),Z2259⟩,⟨⟨Z472,Z3375,Z472,Z472⟩,⟨(R u71 Z1148 71),Z4002,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1770,Z2394⟩,⟨⟨Z619,Z3591,Z619,Z619⟩,⟨(R Z1345 u59 59),Z4076,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1935 70),Z2601⟩,⟨⟨(R u65 Z834 65),Z3805,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1462,Z4165,Z1462,Z1462⟩,(R Z2142 u58 58),(R (R Z2747 u118 118) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u54 Z2758 54),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z847,Z3833,Z847,Z847⟩,(R Z1476 u125 125),Z2154⟩,⟨⟨(R u71 Z301 71),(R u57 Z3106 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z981,Z3937,Z981,Z981⟩,(R u96 Z1627 96),(R Z2270 u112 112)⟩,⟨⟨Z480,Z3384,Z480,Z480⟩,⟨(R u71 Z1156 71),Z4009,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1777,Z2420⟩,⟨⟨(R Z631 u69 69),Z3613,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1350,(R Z4082 u112 112),Z1350,Z1350⟩,(R u70 Z1949 70),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2824,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,Z3875,Z889,Z889⟩,(R u96 Z1510 96),(R Z2193 u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1019,Z3955,Z1019,Z1019⟩,(R u65 Z1676 65),Z2311⟩,⟨⟨Z519,Z3441,Z519,Z519⟩,⟨(R u57 Z1226 57),Z4026,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1824,(R u64 Z2451 64)⟩,⟨⟨Z682,Z3661,Z682,Z682⟩,⟨Z1389,Z4112,Z1389,Z1389⟩,(R u71 Z2000 71),Z2649⟩⟩,⟨⟨⟨Z141,Z2850,Z141,Z141⟩,⟨Z919,Z3901,Z919,Z919⟩,Z1545,(R Z2222 u123 123)⟩,⟨⟨(R u65 Z409 65),(R u64 Z3265 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3973,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1716,Z2339⟩,⟨⟨Z558,Z3508,Z558,Z558⟩,⟨Z1269,Z4045,Z1269,Z1269⟩,Z1851,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z727 71),Z3719,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u96 Z1413 96),Z4130,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u57 Z2067 57),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z2928 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z949,Z3919,Z949,Z949⟩,Z1571,Z2238⟩,⟨⟨Z450,Z3331,Z450,Z450⟩,⟨(R u7 Z1118 7),Z3991,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1745,(R Z2379 u112 112)⟩,⟨⟨Z583,Z3568,Z583,Z583⟩,⟨(R Z1318 u122 122),Z4063,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1900 u69 69),Z2571⟩,⟨⟨(R u1 Z798 1),Z3780,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1445,Z4148,Z1445,Z1445⟩,(R u121 Z2107 121),(R u54 Z2702 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u54 Z2762 54),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3840,Z858,Z858⟩,(R Z1480 u125 125),(R Z2164 u122 122)⟩,⟨⟨(R u71 Z309 71),(R u57 Z3116 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z988,Z3941,Z988,Z988⟩,(R (R u96 Z1637 96) u128 128),(R Z2275 u112 112)⟩,⟨⟨Z493,Z3412,Z493,Z493⟩,⟨(R u96 Z1191 96),Z4013,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1784,Z2425⟩,⟨⟨(R u6 Z644 6),Z3635,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1370 u123 123),Z4087,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1965 7),Z2623⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2836 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z896,Z3883,Z896,Z896⟩,Z1514,Z2198⟩,⟨⟨(R u1 Z370 1),(R (R (R Z3210 u118 118) u122 122) u128 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z3959,Z1032,Z1032⟩,(R u65 Z1684 65),(R Z2325 u125 125)⟩,⟨⟨Z525,Z3463,Z525,Z525⟩,⟨(R u57 Z1234 57),Z4031,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1828,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z697 7),Z3670,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1400 u32 32),Z4116,(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2005,Z2656⟩⟩,⟨⟨⟨Z187,(R u120 Z2904 120),Z187,Z187⟩,⟨Z925,Z3905,Z925,Z925⟩,Z1550,Z2226⟩,⟨⟨Z421,(R u64 (R (R Z3286 u32 32) u56 56) 64),Z421,Z421⟩,⟨(R u6 Z1074 6),Z3977,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1722,Z2346⟩,⟨⟨Z564,Z3515,Z564,Z564⟩,⟨Z1283,Z4049,Z1283,Z1283⟩,Z1869,(R u121 Z2531 121)⟩,⟨⟨Z735,Z3733,Z735,Z735⟩,⟨Z1417,Z4134,Z1417,Z1417⟩,(R u57 Z2076 57),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z2944 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z954,(R Z3923 u112 112),Z954,Z954⟩,Z1576,Z2242⟩,⟨⟨Z457,Z3339,Z457,Z457⟩,⟨(R u7 Z1127 7),Z3995,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1751,Z2384⟩,⟨⟨(R Z601 u5 5),Z3574,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,Z4068,Z1322,Z1322⟩,Z1905,(R Z2590 u118 118)⟩,⟨⟨Z814,Z3786,Z814,Z814⟩,⟨Z1453,Z4153,Z1453,Z1453⟩,Z2119,(R u54 Z2707 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u54 Z2777 54) u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3859,Z873,Z873⟩,Z1488,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z313 71),(R u57 Z3123 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z3945,Z1000,Z1000⟩,(R u1 Z1644 1),Z2299⟩,⟨⟨Z501,Z3424,Z501,Z501⟩,⟨(R u96 Z1200 96),Z4017,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1795,(R Z2431 u112 112)⟩,⟨⟨(R u70 Z667 70),Z3645,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1374 u123 123),Z4103,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1978 7),Z2632⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2840 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z3888,Z900,Z900⟩,(R u96 Z1519 96),Z2205⟩,⟨⟨(R u1 Z379 1),(R u64 Z3221 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1039,(R Z3963 u112 112),Z1039,Z1039⟩,Z1695,Z2329⟩,⟨⟨Z534,Z3479,Z534,Z534⟩,⟨(R u121 Z1251 121),Z4036,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1836,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z704 7),Z3707,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1405,Z4121,Z1405,Z1405⟩,(R Z2034 u56 56),Z2663⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R u120 (R Z2909 u118 118) 120) u128 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3909,Z931,Z931⟩,(R u96 Z1562 96),Z2230⟩,⟨⟨Z433,Z3320,Z433,Z433⟩,⟨(R u70 Z1089 70),Z3981,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1730,Z2362⟩,⟨⟨Z569,Z3524,Z569,Z569⟩,⟨(R Z1293 u58 58),Z4054,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1881,(R u54 Z2547 54)⟩,⟨⟨(R Z760 u32 32),Z3756,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1421,Z4139,Z1421,Z1421⟩,(R u57 Z2083 57),Z2688⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u64 Z3071 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z972,Z3927,Z972,Z972⟩,(R u96 Z1614 96),Z2253⟩,⟨⟨Z466,Z3353,Z466,Z466⟩,⟨(R u71 Z1142 71),(R Z3999 u112 112),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1763,Z2389⟩,⟨⟨Z612,Z3579,Z612,Z612⟩,⟨Z1336,Z4072,Z1336,Z1336⟩,(R u54 (R u6 Z1921 6) 54),Z2594⟩,⟨⟨(R u65 Z828 65),Z3792,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1457,Z4159,Z1457,Z1457⟩,(R Z2138 u58 58),Z2739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2819,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,Z3863,Z880,Z880⟩,Z1500,Z2185⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u64 (R u54 Z3172 54) 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1004,Z3949,Z1004,Z1004⟩,(R u1 Z1659 1),Z2303⟩,⟨⟨Z507,Z3433,Z507,Z507⟩,⟨Z1216,Z4022,Z1216,Z1216⟩,Z1799,(R u64 Z2443 64)⟩,⟨⟨(R u70 Z674 70),Z3653,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1379,Z4107,Z1379,Z1379⟩,(R u71 Z1993 71),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2845,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z3897,Z907,Z907⟩,Z1525,(R Z2217 u123 123)⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1048,Z3967,Z1048,Z1048⟩,Z1705,Z2334⟩,⟨⟨Z553,Z3498,Z553,Z553⟩,⟨(R u121 Z1258 121),(R Z4040 u112 112),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1847,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z720 71),Z3713,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1409,Z4125,Z1409,Z1409⟩,(R u120 Z2043 120),Z2676⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u57 Z2924 57),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z939,Z3915,Z939,Z939⟩,(R u96 Z1566 96),Z2234⟩,⟨⟨Z442,Z3324,Z442,Z442⟩,⟨(R u70 Z1100 70),Z3985,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1741,Z2374⟩,⟨⟨Z577,Z3550,Z577,Z577⟩,⟨Z1301,Z4058,Z1301,Z1301⟩,Z1889,Z2557⟩,⟨⟨(R u96 Z777 96),Z3763,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1434,(R Z4144 u112 112),Z1434,Z1434⟩,(R u121 Z2100 121),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z976,Z3933,Z976,Z976⟩,(R u96 Z1619 96),Z2263⟩,⟨⟨Z473,Z3376,Z473,Z473⟩,⟨(R u71 Z1150 71),Z4003,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1772,Z2395⟩,⟨⟨Z622,Z3593,Z622,Z622⟩,⟨(R Z1346 u59 59),Z4078,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1938 70),Z2604⟩,⟨⟨(R u65 Z835 65),Z3813,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1465,Z4166,Z1465,Z1465⟩,(R Z2143 u58 58),(R (R Z2748 u118 118) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u54 Z2759 54),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z849,Z3835,Z849,Z849⟩,(R Z1477 u125 125),Z2156⟩,⟨⟨(R u71 Z302 71),(R u57 Z3110 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z982,Z3938,Z982,Z982⟩,(R u96 Z1634 96),(R Z2271 u112 112)⟩,⟨⟨Z481,Z3385,Z481,Z481⟩,⟨Z1158,Z4010,Z1158,Z1158⟩,Z1778,Z2421⟩,⟨⟨Z633,Z3620,Z633,Z633⟩,⟨Z1356,Z4083,Z1356,Z1356⟩,(R Z1952 u118 118),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2833 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,Z3880,Z892,Z892⟩,(R u96 Z1511 96),(R Z2194 u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1022,Z3956,Z1022,Z1022⟩,(R u65 Z1679 65),Z2315⟩,⟨⟨Z521,Z3443,Z521,Z521⟩,⟨(R u57 Z1229 57),Z4027,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1825,(R u64 Z2455 64)⟩,⟨⟨Z686,Z3663,Z686,Z686⟩,⟨Z1390,Z4113,Z1390,Z1390⟩,(R u71 Z2002 71),Z2650⟩⟩,⟨⟨⟨Z161,Z2858,Z161,Z161⟩,⟨Z921,Z3902,Z921,Z921⟩,Z1546,Z2223⟩,⟨⟨(R u65 Z411 65),(R u64 Z3267 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1069 6),Z3974,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1718,Z2340⟩,⟨⟨Z560,Z3509,Z560,Z560⟩,⟨Z1271,Z4046,Z1271,Z1271⟩,Z1852,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z729 71),Z3721,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u96 Z1414 96),Z4131,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u57 Z2070 57),Z2681⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z950,Z3920,Z950,Z950⟩,Z1572,Z2239⟩,⟨⟨Z451,Z3333,Z451,Z451⟩,⟨(R u7 Z1120 7),Z3992,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,(R Z2381 u112 112)⟩,⟨⟨Z590,Z3569,Z590,Z590⟩,⟨(R Z1319 u122 122),Z4065,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1901 u69 69),Z2583⟩,⟨⟨(R u1 Z802 1),Z3782,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1448,Z4150,Z1448,Z1448⟩,(R u121 Z2109 121),(R u54 Z2703 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u54 Z2770 54),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3841,Z860,Z860⟩,Z1481,(R Z2166 u122 122)⟩,⟨⟨(R u71 Z310 71),(R u57 Z3117 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z990,Z3942,Z990,Z990⟩,(R (R u96 Z1638 96) u128 128),Z2276⟩,⟨⟨Z495,Z3415,Z495,Z495⟩,⟨(R u96 Z1194 96),Z4014,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1786,Z2427⟩,⟨⟨(R u6 Z650 6),Z3641,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1371 u123 123),Z4088,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1971 7),Z2626⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2837 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z897,Z3884,Z897,Z897⟩,Z1516,Z2200⟩,⟨⟨(R u1 Z373 1),Z3211,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1034,Z3960,Z1034,Z1034⟩,(R u65 Z1685 65),(R Z2326 u125 125)⟩,⟨⟨Z526,Z3469,Z526,Z526⟩,⟨(R u57 Z1235 57),Z4032,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1830,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z700 7),Z3680,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u96 Z1402 96),Z4117,(R u96 Z1402 96),(R u96 Z1402 96)⟩,Z2011,Z2657⟩⟩,⟨⟨⟨Z188,(R (R u120 (R Z2906 u118 118) 120) u128 128),Z188,Z188⟩,⟨Z926,Z3906,Z926,Z926⟩,Z1552,Z2227⟩,⟨⟨Z424,Z3317,Z424,Z424⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3978,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1724,Z2348⟩,⟨⟨Z565,Z3517,Z565,Z565⟩,⟨Z1290,Z4051,Z1290,Z1290⟩,(R Z1874 u5 5),(R u121 Z2532 121)⟩,⟨⟨Z739,Z3735,Z739,Z739⟩,⟨(R u96 Z1418 96),Z4135,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u57 Z2078 57),(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z958,(R Z3924 u112 112),Z958,Z958⟩,Z1578,Z2243⟩,⟨⟨Z459,Z3341,Z459,Z459⟩,⟨(R u7 Z1129 7),Z3996,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1752,Z2385⟩,⟨⟨(R Z602 u5 5),Z3575,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1328,(R Z4069 u112 112),Z1328,Z1328⟩,(R u6 Z1912 6),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z821 65),Z3787,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1454,Z4155,Z1454,Z1454⟩,Z2126,(R u54 Z2710 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z3860,Z875,Z875⟩,Z1490,Z2170⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z3124 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1001,Z3946,Z1001,Z1001⟩,(R u1 Z1647 1),Z2300⟩,⟨⟨Z503,Z3425,Z503,Z503⟩,⟨(R u120 Z1202 120),Z4018,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1796,(R Z2432 u112 112)⟩,⟨⟨(R u70 Z668 70),Z3647,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1375,Z4104,Z1375,Z1375⟩,Z1979,Z2639⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2841 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3890,Z902,Z902⟩,(R u96 Z1520 96),Z2209⟩,⟨⟨(R u1 Z382 1),(R Z3237 u59 59),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1041,(R Z3964 u112 112),Z1041,Z1041⟩,Z1696,Z2330⟩,⟨⟨Z537,Z3483,Z537,Z537⟩,⟨(R u121 Z1252 121),Z4037,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1837,(R u57 Z2502 57)⟩,⟨⟨Z709,Z3708,Z709,Z709⟩,⟨(R u96 Z1406 96),Z4122,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R Z2035 u56 56),Z2667⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R u120 Z2910 120) u128 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z933,Z3910,Z933,Z933⟩,(R u96 Z1563 96),Z2231⟩,⟨⟨Z434,Z3321,Z434,Z434⟩,⟨(R u70 Z1091 70),Z3982,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1731,Z2363⟩,⟨⟨Z574,Z3545,Z574,Z574⟩,⟨(R Z1294 u58 58),(R Z4055 u112 112),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1883,(R u54 Z2548 54)⟩,⟨⟨(R Z763 u32 32),Z3759,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1425,(R Z4140 u112 112),Z1425,Z1425⟩,(R u121 Z2093 121),Z2689⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3076 u58 58) u59 59),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z973,Z3928,Z973,Z973⟩,(R u96 Z1615 96),Z2257⟩,⟨⟨Z468,Z3372,Z468,Z468⟩,⟨(R u71 Z1144 71),(R Z4000 u112 112),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1768,Z2390⟩,⟨⟨Z616,Z3582,Z616,Z616⟩,⟨Z1339,Z4074,Z1339,Z1339⟩,(R u54 (R u6 Z1924 6) 54),Z2597⟩,⟨⟨(R u65 Z830 65),Z3801,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1459,Z4160,Z1459,Z1459⟩,(R Z2140 u58 58),Z2742⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2820,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z3864,Z882,Z882⟩,(R Z1505 u32 32),Z2188⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u64 (R u54 Z3173 54) 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1011,Z3950,Z1011,Z1011⟩,(R u65 Z1670 65),Z2304⟩,⟨⟨Z510,Z3436,Z510,Z510⟩,⟨(R u57 Z1220 57),Z4023,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1820,(R u64 Z2445 64)⟩,⟨⟨(R u70 Z676 70),Z3656,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1383,Z4108,Z1383,Z1383⟩,(R u71 Z1994 71),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2846,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z3898,Z909,Z909⟩,Z1526,(R Z2219 u123 123)⟩,⟨⟨(R u65 Z403 65),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1051 u69 69),Z3968,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1707,Z2335⟩,⟨⟨Z554,Z3500,Z554,Z554⟩,⟨(R u121 Z1260 121),Z4041,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1848,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z721 71),Z3715,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1410,Z4126,Z1410,Z1410⟩,(R u120 Z2049 120),Z2677⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u57 Z2925 57),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z942,Z3916,Z942,Z942⟩,(R u96 Z1567 96),Z2235⟩,⟨⟨Z443,Z3325,Z443,Z443⟩,⟨(R Z1105 u118 118),Z3986,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1742,(R Z2376 u112 112)⟩,⟨⟨Z578,Z3563,Z578,Z578⟩,⟨Z1307,Z4060,Z1307,Z1307⟩,Z1890,(R u54 Z2560 54)⟩,⟨⟨(R Z787 u112 112),Z3775,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1436,(R Z4145 u112 112),Z1436,Z1436⟩,(R u121 Z2102 121),Z2693⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z977,Z3934,Z977,Z977⟩,(R u96 Z1621 96),Z2264⟩,⟨⟨Z474,Z3378,Z474,Z474⟩,⟨(R u71 Z1152 71),Z4004,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1773,Z2399⟩,⟨⟨Z625,Z3596,Z625,Z625⟩,⟨(R Z1347 u59 59),Z4079,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1940 70),Z2610⟩,⟨⟨(R u65 Z837 65),Z3817,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1466,Z4167,Z1466,Z1466⟩,Z2144,(R (R Z2750 u118 118) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u54 Z2760 54),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z3837,Z854,Z854⟩,(R Z1478 u125 125),Z2158⟩,⟨⟨(R u71 Z303 71),(R u57 Z3111 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z984,Z3939,Z984,Z984⟩,(R (R u96 Z1635 96) u128 128),(R Z2272 u112 112)⟩,⟨⟨Z484,Z3386,Z484,Z484⟩,⟨Z1163,Z4011,Z1163,Z1163⟩,Z1780,Z2422⟩,⟨⟨(R u6 Z635 6),Z3632,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1362,Z4084,Z1362,Z1362⟩,Z1958,(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2834 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z894,Z3881,Z894,Z894⟩,Z1512,(R Z2195 u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3208 u118 118) u125 125) u128 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1025 u5 5),Z3957,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1681 65),Z2317⟩,⟨⟨Z522,Z3445,Z522,Z522⟩,⟨(R u57 Z1231 57),Z4029,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1826,Z2457⟩,⟨⟨(R u7 Z688 7),Z3665,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1391,Z4114,Z1391,Z1391⟩,(R u71 Z2003 71),Z2651⟩⟩,⟨⟨⟨Z163,(R u120 Z2891 120),Z163,Z163⟩,⟨Z922,Z3903,Z922,Z922⟩,Z1547,Z2224⟩,⟨⟨(R u65 Z412 65),(R u64 Z3270 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1071 6),Z3975,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1720,Z2341⟩,⟨⟨Z562,Z3512,Z562,Z562⟩,⟨Z1272,Z4047,Z1272,Z1272⟩,Z1860,(R u121 Z2528 121)⟩,⟨⟨(R u71 Z730 71),Z3722,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1415,(R Z4132 u112 112),Z1415,Z1415⟩,(R u57 Z2072 57),Z2682⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z2942 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z951,Z3921,Z951,Z951⟩,Z1573,Z2240⟩,⟨⟨Z453,Z3335,Z453,Z453⟩,⟨(R u7 Z1122 7),Z3993,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1748,Z2382⟩,⟨⟨Z596,Z3570,Z596,Z596⟩,⟨(R Z1320 u122 122),Z4066,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1902 u69 69),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R u1 Z804 1),Z3783,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1450,Z4151,Z1450,Z1450⟩,Z2112,(R u54 Z2704 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u54 Z2771 54),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3854,Z863,Z863⟩,Z1486,(R Z2167 u122 122)⟩,⟨⟨(R u71 Z311 71),(R u57 Z3118 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,Z3943,Z998,Z998⟩,(R (R u96 Z1639 96) u128 128),Z2283⟩,⟨⟨Z496,Z3417,Z496,Z496⟩,⟨(R u120 Z1196 120),Z4015,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1789,(R Z2429 u112 112)⟩,⟨⟨(R u70 Z661 70),Z3642,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1372 u123 123),Z4089,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1974 7),Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2838 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3885,Z898,Z898⟩,Z1517,Z2201⟩,⟨⟨(R u1 Z376 1),(R u64 Z3219 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,Z3961,Z1035,Z1035⟩,Z1687,(R Z2327 u125 125)⟩,⟨⟨Z527,Z3470,Z527,Z527⟩,⟨(R u121 Z1246 121),Z4033,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1832,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z701 7),Z3689,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1403,Z4118,Z1403,Z1403⟩,Z2016,Z2661⟩⟩,⟨⟨⟨Z189,(R (R u120 (R Z2907 u118 118) 120) u128 128),Z189,Z189⟩,⟨Z928,Z3907,Z928,Z928⟩,Z1553,Z2228⟩,⟨⟨Z425,Z3318,Z425,Z425⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3979,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1725,Z2360⟩,⟨⟨Z566,Z3519,Z566,Z566⟩,⟨(R Z1291 u58 58),Z4052,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1875 u5 5),Z2537⟩,⟨⟨Z746,Z3737,Z746,Z746⟩,⟨(R u96 Z1419 96),Z4137,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u57 Z2080 57),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3052,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z959,Z3925,Z959,Z959⟩,Z1579,Z2251⟩,⟨⟨Z460,Z3351,Z460,Z460⟩,⟨(R u7 Z1130 7),Z3997,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1754,Z2387⟩,⟨⟨Z609,Z3577,Z609,Z609⟩,⟨Z1330,Z4070,Z1330,Z1330⟩,(R u54 (R u6 Z1915 6) 54),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R u65 Z824 65),Z3789,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1455,Z4156,Z1455,Z1455⟩,Z2132,Z2726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3861,Z876,Z876⟩,Z1491,Z2179⟩,⟨⟨Z315,Z3158,Z315,Z315⟩,⟨Z1002,Z3947,Z1002,Z1002⟩,(R u1 Z1649 1),Z2301⟩,⟨⟨Z504,Z3427,Z504,Z504⟩,⟨(R u120 (R u96 Z1204 96) 120),Z4020,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,Z1797,(R Z2433 u112 112)⟩,⟨⟨(R u70 Z670 70),Z3651,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1377,(R Z4105 u112 112),Z1377,Z1377⟩,(R u71 Z1988 71),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2843,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z3895,Z903,Z903⟩,(R u96 Z1522 96),Z2211⟩,⟨⟨(R u1 Z385 1),Z3257,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1043,Z3965,Z1043,Z1043⟩,Z1701,Z2332⟩,⟨⟨Z551,Z3486,Z551,Z551⟩,⟨(R u121 Z1255 121),Z4038,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1839,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z714 71),Z3710,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u96 Z1407 96),Z4123,(R u96 Z1407 96),(R u96 Z1407 96)⟩,Z2038,(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R u120 (R Z2911 u118 118) 120) u128 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z935,Z3911,Z935,Z935⟩,(R u96 Z1564 96),Z2232⟩,⟨⟨Z437,Z3322,Z437,Z437⟩,⟨(R u70 Z1095 70),Z3983,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1733,Z2365⟩,⟨⟨Z575,Z3546,Z575,Z575⟩,⟨(R Z1295 u58 58),Z4056,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1884,(R u54 Z2553 54)⟩,⟨⟨(R u96 Z768 96),Z3760,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1428,(R Z4141 u112 112),Z1428,Z1428⟩,(R u121 Z2096 121),(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3098,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z974,Z3929,Z974,Z974⟩,(R u96 Z1616 96),Z2258⟩,⟨⟨Z469,Z3373,Z469,Z469⟩,⟨(R u71 Z1146 71),Z4001,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1769,Z2393⟩,⟨⟨Z618,Z3589,Z618,Z618⟩,⟨(R Z1344 u59 59),Z4075,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u54 (R u6 Z1925 6) 54),Z2598⟩,⟨⟨(R u65 Z832 65),Z3803,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1460,Z4161,Z1460,Z1460⟩,(R Z2141 u58 58),Z2745⟩⟩⟩,⟨⟨⟨⟨Z35,Z2821,Z35,Z35⟩,⟨Z884,Z3866,Z884,Z884⟩,(R u96 Z1508 96),(R Z2191 u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u54 Z3178 54),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1013,Z3951,Z1013,Z1013⟩,(R u65 Z1673 65),Z2306⟩,⟨⟨Z512,Z3437,Z512,Z512⟩,⟨(R u57 Z1223 57),(R Z4024 u112 112),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1821,(R u64 Z2449 64)⟩,⟨⟨(R u70 Z677 70),Z3658,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1384,Z4110,Z1384,Z1384⟩,(R u71 Z1997 71),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2847,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z3899,Z913,Z913⟩,Z1532,(R Z2220 u123 123)⟩,⟨⟨(R u65 Z405 65),(R (R Z3262 u123 123) u128 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1053 u69 69),Z3969,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1710,Z2336⟩,⟨⟨Z555,Z3501,Z555,Z555⟩,⟨(R u121 Z1261 121),Z4042,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1849,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z723 71),Z3716,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1411,Z4127,Z1411,Z1411⟩,(R Z2059 u112 112),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2926 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z945,Z3917,Z945,Z945⟩,(R u96 Z1569 96),Z2236⟩,⟨⟨Z446,Z3327,Z446,Z446⟩,⟨Z1110,Z3987,Z1110,Z1110⟩,Z1743,(R Z2377 u112 112)⟩,⟨⟨Z579,Z3564,Z579,Z579⟩,⟨Z1312,Z4061,Z1312,Z1312⟩,Z1892,(R Z2565 u58 58)⟩,⟨⟨Z792,Z3776,Z792,Z792⟩,⟨Z1442,(R Z4146 u112 112),Z1442,Z1442⟩,(R u121 Z2104 121),Z2697⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3102 u122 122) u123 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z978,Z3935,Z978,Z978⟩,(R u96 Z1624 96),Z2265⟩,⟨⟨Z477,Z3380,Z477,Z477⟩,⟨(R u71 Z1153 71),Z4005,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1774,Z2401⟩,⟨⟨(R Z627 u69 69),Z3598,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1348 u59 59),Z4080,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1944 70),(R Z2615 u59 59)⟩,⟨⟨Z840,Z3823,Z840,Z840⟩,Z1468,Z2148,(R (R Z2751 u118 118) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
