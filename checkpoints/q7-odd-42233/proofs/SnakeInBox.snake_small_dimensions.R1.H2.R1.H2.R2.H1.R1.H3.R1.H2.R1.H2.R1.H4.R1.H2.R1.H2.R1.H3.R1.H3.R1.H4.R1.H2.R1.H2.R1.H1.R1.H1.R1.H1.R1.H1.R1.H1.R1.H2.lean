import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1832371 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 131953878499386) (lf 141841429446674) (lf 141841429446674)) (lf 3959857203) (lf 1712209) (lf 69826438291503)) (node (lf 10330573028833030750216) (lf 855787295844221098) (lf 5973401673) (lf 14020088509751603462204)) (node (lf 11208532131) (lf 35738356162593) (lf 69825364418639) (lf 3309867)) (node (lf 129204227498147) (lf 40136939708425) (lf 57731273269289) (lf 3309933))) (node (node (node (lf 148439304618014) (lf 1638472) (lf 148439304618014) (lf 148439304618014)) (lf 101716973740197) (lf 5839151171) (lf 140203773452495)) (node (lf 837756402579759250) (lf 68723839311917) (lf 12765570287955625001034) (lf 17114710238)) (node (lf 99517145063587) (lf 869298094524989600) (lf 140202699612319) (lf 3391803)) (node (lf 11611234469) (lf 8560262142083443753096) (lf 13355938164155175485482) (lf 3187075))) (node (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (lf 1515577) (lf 102762974726248130400632852) (lf 132507057856721)) (node (lf 14832378013) (lf 139101174472877) (lf 999919527894007962) (lf 3383707)) (node (lf 10847144907794660253730) (lf 112713432342723) (lf 120960776274080) (lf 3375445)) (node (lf 11879702695) (lf 1679437) (lf 68727060930667) (lf 102265856147496))) (node (node (node (lf 116560313417877) (lf 128658296356966) (lf 116560313417877) (lf 116560313417877)) (lf 1531963) (lf 12617969311018801217558) (lf 1859763)) (node (lf 12819095707) (lf 69823216705567) (lf 139103053766869) (lf 3424537)) (node (lf 101716705222821) (lf 56630687948871) (lf 13208364209916567371846) (lf 3277149)) (node (lf 97318524526761) (lf 15906611405) (lf 1135039063399415980) (lf 117659824472116)))) (node (node (node (node (lf 13020446866) (lf 116561118134336) (lf 13020446866) (lf 13020446866)) (lf 3959840803) (lf 14027448521) (lf 132507192090831)) (node (lf 50031738740763) (lf 855786745484361882) (lf 14564384981) (lf 16980476092)) (node (lf 11476983971) (lf 106115691421881) (lf 14967070927) (lf 3391797)) (node (lf 129205167055019) (lf 110514274869385) (lf 15638257833) (lf 3408241))) (node (node (node (lf 13825851550) (lf 138551887888456) (lf 13825851550) (lf 13825851550)) (lf 101716973625493) (lf 14698586323) (lf 8855513644349823500462)) (node (lf 6241361947) (lf 106115557187765) (lf 122610379350219) (lf 140203706269886)) (node (lf 94569275629730) (lf 13356277955) (lf 14967087321) (lf 3350935)) (node (lf 12685025453) (lf 58829979607107) (lf 130307900334251) (lf 3416479))) (node (node (node (lf 5704425491) (lf 139652339056726) (lf 5704425491) (lf 5704425491)) (lf 4362543145) (lf 119311307415701) (lf 1085498367919587504)) (node (lf 8117414157133615939732) (lf 7084401006900703232156) (lf 51133398294557) (lf 3260685)) (node (lf 127005338427555) (lf 112163609419970) (lf 6913024035) (lf 3490133)) (node (lf 12819226795) (lf 7315497029) (lf 68726792478765) (lf 117659019165736))) (node (node (node (lf 253975) (lf 131957099724906) (lf 253975) (lf 253975)) (lf 11584834534455804051498) (lf 119311441748167) (lf 8389566517)) (node (lf 14966841503) (lf 106115691405471) (lf 14832804045) (lf 3195163)) (node (lf 6789194545579406164104) (lf 118211393167559) (lf 13208364209366475784230) (lf 3342687)) (node (lf 132503030849705) (lf 7449862223) (lf 1957999) (lf 128654940913716)))) (node (node (node (node (lf 147339658756124) (lf 126456722931776) (lf 147339658756124) (lf 147339658756124)) (lf 12550824099) (lf 16174948553) (lf 132507192058031)) (node (lf 10404369013426501156891) (lf 33539064504365) (lf 1777877) (lf 2089087)) (node (lf 15235113123) (lf 106115691323553) (lf 17114587351) (lf 3522869)) (node (lf 3020251173) (lf 119310502125705) (lf 15638012073) (lf 3359091))) (node (node (node (lf 82814444134824463330082835) (lf 1736788) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 846776247694688404) (lf 14430134467) (lf 1974385)) (node (lf 6241361941) (lf 103916399665325) (lf 122610245066955) (lf 3219847)) (node (lf 1368103) (lf 14161600707) (lf 14832836817) (lf 3522881)) (node (lf 15906349229) (lf 129207314784459) (lf 131407411765419) (lf 3359103))) (node (node (node (lf 5704687637) (lf 131956025983066) (lf 5704687637) (lf 5704687637)) (lf 4362543157) (lf 972894631594852500) (lf 958563)) (node (lf 2080595991) (lf 4362592315) (lf 68725718556701) (lf 3211535)) (node (lf 126455515504802) (lf 1630279) (lf 15504007363) (lf 3473751)) (node (lf 16040583343) (lf 13758980293) (lf 139104396091627) (lf 128654135607336))) (node (node (node (lf 5838725143) (lf 139654083887216) (lf 5838725143) (lf 5838725143)) (lf 105016045559963) (lf 999917878962176198) (lf 1900728)) (node (lf 12953329823) (lf 140200551866543) (lf 16980353181) (lf 3227941)) (node (lf 1400875) (lf 127008023044291) (lf 1071984270166999238) (lf 3424615)) (node (lf 132504104607917) (lf 16040730831) (lf 62129856897103) (lf 105565599039546)))) (node (node (node (node (lf 13691617436) (lf 139650862661696) (lf 13691617436) (lf 13691617436)) (lf 93091568025198314593337380) (lf 6107603027) (lf 131407411994831)) (node (lf 120409073885339) (lf 68723570860061) (lf 52233044189259) (lf 1720444884026638398)) (node (lf 29140078370853) (lf 869299194305118384) (lf 122610245099727) (lf 3473719)) (node (lf 4094009381) (lf 128107668971721) (lf 61030211084331) (lf 3506547))) (node (node (node (lf 14161191059) (lf 138552693194836) (lf 14161191059) (lf 14161191059)) (lf 1396149973103820822) (lf 8043744303020015894674) (lf 132507192107241)) (node (lf 12684861595) (lf 139100906021021) (lf 999920078253867210) (lf 3449251)) (node (lf 56628003282983) (lf 8338874188302428700867) (lf 999920078052524192) (lf 3457353)) (node (lf 3154468903) (lf 129207314768067) (lf 1071986469458493610) (lf 3473791))) (node (node (node (lf 117110136348821) (lf 1917034) (lf 117110136348821) (lf 117110136348821)) (lf 12953526453) (lf 52232641470487) (lf 811059)) (node (lf 10805829783) (lf 69823350956079) (lf 14832853197) (lf 3490067)) (node (lf 89464347826477860678565896) (lf 47834058006599) (lf 1053968771877191842) (lf 3391835)) (node (lf 35737416605737) (lf 14832771277) (lf 139104127639725) (lf 102266661453876))) (node (node (lf 14362591383) (lf 105015911276715) (lf 999917328870719638) (lf 2072701)) (node (lf 2885984291) (lf 1144019871287689374) (lf 1826911) (lf 3457321)) (node (lf 96218878664867) (lf 1035945575462789314) (lf 1071983720075411622) (lf 3359083)) (node (lf 1080969475564880040) (lf 14966972615) (lf 61030076833839) (lf 119859250413626))))) (node (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (lf 483379) (lf 62127843418185) (lf 110620845065368920025317422)) (node (lf 10330573028833030733832) (lf 855787295844221082) (lf 5973385289) (lf 14020088509751603462204)) (node (lf 11476967587) (lf 11806208975238779568176) (lf 69825364418591) (lf 3522861)) (node (lf 129205167038635) (lf 99135754527523827993837576) (lf 62129453998121) (lf 3285391))) (node (node (node (lf 1433759) (lf 126457259802696) (lf 1433759) (lf 1433759)) (lf 101716973740181) (lf 5839151123) (lf 140203773452463)) (node (lf 981871590655615122) (lf 68723570810925) (lf 12765570287955625000986) (lf 17114710206)) (node (lf 99517413499043) (lf 5033730115) (lf 140202699579599) (lf 3440955)) (node (lf 12684992683) (lf 1663051) (lf 131407546245347) (lf 3219847))) (node (node (node (lf 7748434236364146507923) (lf 128657222615126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362543157) (lf 102762974708232082422267924) (lf 132507057856689)) (node (lf 12684861589) (lf 139101174472861) (lf 1810525) (lf 3178765)) (node (lf 96218610196643) (lf 117111478853827) (lf 1859683) (lf 3391829)) (node (lf 12819243183) (lf 7315497035) (lf 62129722712141) (lf 105564391079976))) (node (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 34638710399019) (lf 12617996333166656798742) (lf 1728691)) (node (lf 14966579355) (lf 8523341871) (lf 121510733455517) (lf 3490073)) (node (lf 101716168319113) (lf 113812943986883) (lf 13208364209916567371814) (lf 3342685)) (node (lf 106114751783085) (lf 8707854109071898132676) (lf 1080994218401956012) (lf 119858847760436)))) (node (node (node (node (lf 4899282953) (lf 117660629778496) (lf 4899282953) (lf 4899282953)) (lf 12550840499) (lf 16174948559) (lf 132507192090799)) (node (lf 50031738707987) (lf 1548349) (lf 1777879) (lf 16980345020)) (node (lf 12013854883) (lf 106115691421857) (lf 17114587355) (lf 3424565)) (node (lf 129205167022243) (lf 128107132035271) (lf 128108608430249) (lf 3441009))) (node (node (node (lf 1543675923) (lf 139651399532616) (lf 1543675923) (lf 1543675923)) (lf 846777897163571364) (lf 14295916739) (lf 9372026984762365821102)) (node (lf 2214830101) (lf 106115557187757) (lf 122610379350171) (lf 3162371)) (node (lf 98967322140834) (lf 13624713411) (lf 14967054545) (lf 3375425)) (node (lf 15906250925) (lf 120410416455883) (lf 130307900137643) (lf 3441021))) (node (node (node (lf 46732801122323) (lf 1785946) (lf 46732801122323) (lf 46732801122323)) (lf 532537) (lf 121510330671253) (lf 1085498367919390896)) (node (lf 1302559) (lf 9298023808194401632412) (lf 68725718605901) (lf 3293453)) (node (lf 95668787273890) (lf 116561655931074) (lf 7181459523) (lf 3359063)) (node (lf 16040452267) (lf 7315628109) (lf 68727060930637) (lf 119858042454056))) (node (node (node (lf 5838725143) (lf 138554169589866) (lf 5838725143) (lf 5838725143)) (lf 11584834534455804051482) (lf 122610110881991) (lf 7852433461)) (node (lf 8191210140627843104918) (lf 140200686117051) (lf 16980353237) (lf 3277083)) (node (lf 8560081976655523119240) (lf 127007486189767) (lf 128108608643271) (lf 3514795)) (node (lf 132504104607919) (lf 14027448523) (lf 62129856929895) (lf 131953475846196)))) (node (node (node (node (lf 1417373) (lf 128655746220096) (lf 1417373) (lf 1417373)) (lf 12550824083) (lf 1080978823360118984) (lf 140203907735759)) (node (lf 102815008792731) (lf 33539064504349) (lf 14564368585) (lf 210015244632158)) (node (lf 8338730055520019054755) (lf 106115557171377) (lf 14967038111) (lf 3359031)) (node (lf 7315234859) (lf 128107132035269) (lf 1080992019110232232) (lf 3391859))) (node (node (node (lf 10134659219) (lf 126458065109076) (lf 10134659219) (lf 10134659219)) (lf 846777897163456660) (lf 14430134419) (lf 13577312605488510992464)) (node (lf 6241624093) (lf 103916399665309) (lf 122610245066907) (lf 3227907)) (node (lf 25841275035683) (lf 15235342531) (lf 14832836769) (lf 3547567)) (node (lf 8707709976289488486564) (lf 120410416439491) (lf 129207851638955) (lf 3383707))) (node (node (node (lf 46732801187861) (lf 138553095848026) (lf 46732801187861) (lf 46732801187861)) (lf 3825639465) (lf 990909030104334484) (lf 958547)) (node (lf 6375596059) (lf 69823350956091) (lf 12839352759550854397980) (lf 3244303)) (node (lf 1384489) (lf 43435608825923) (lf 15504007331) (lf 3490135)) (node (lf 8781505959783715651750) (lf 14832738507) (lf 132507057873101) (lf 131952670539816))) (node (node (node (lf 118208171532435) (lf 139654889193596) (lf 118208171532435) (lf 118208171532435)) (lf 103916399648939) (lf 999917878962176150) (lf 1769656)) (node (lf 12953329821) (lf 140200551866527) (lf 139103053717709) (lf 3309861)) (node (lf 58827831877675) (lf 127008023109831) (lf 1071984270166999206) (lf 3457383)) (node (lf 132504104607913) (lf 13893198023) (lf 69826572574799) (lf 109963645616186)))) (node (node (node (node (lf 385055) (lf 116561655005256) (lf 385055) (lf 385055)) (lf 93091568025198314593337364) (lf 5704933443) (lf 131407411994799)) (node (lf 102815008776339) (lf 35738221977645) (lf 52233044189211) (lf 1720444884026638398)) (node (lf 1315075283132653602) (lf 869299194305118368) (lf 140202699612375) (lf 3506487)) (node (lf 7315365933) (lf 7969930299079227113608) (lf 59930565173291) (lf 3539315))) (node (node (node (lf 10403111059) (lf 139652204838996) (lf 10403111059) (lf 10403111059)) (lf 1396146674166186006) (lf 1744981) (lf 132507192107217)) (node (lf 14832345243) (lf 106115557138605) (lf 999920078253867162) (lf 3482023)) (node (lf 6912548903) (lf 1613893) (lf 122060556402848) (lf 3375437)) (node (lf 7449468971) (lf 981897982156300482) (lf 1062978719843958954) (lf 3506559))) (node (node (node (lf 98966516703378) (lf 1966192) (lf 98966516703378) (lf 98966516703378)) (lf 12416622761) (lf 52232641372183) (lf 679987)) (node (lf 12819112095) (lf 69823350956063) (lf 16980353243) (lf 3522835)) (node (lf 128104447402149) (lf 56630151028807) (lf 1892455) (lf 3440987)) (node (lf 62125695672361) (lf 15906513101) (lf 139104396091597) (lf 105565196386356))) (node (node (lf 2214780949) (lf 105015911276699) (lf 1777753) (lf 1711436585663037532)) (node (lf 3422871587) (lf 1144019871287591070) (lf 69825364451415) (lf 3162411)) (node (lf 102816082665643) (lf 1035945575865450695) (lf 1908841) (lf 3391851)) (node (lf 1080969475564863656) (lf 16040714439) (lf 69826438324303) (lf 1523770))))) (node (node (node (node (node (lf 1597587) (lf 139650460008506) (lf 1597587) (lf 1597587)) (lf 417827) (lf 1513254010252525640) (lf 132507192090855)) (node (lf 1269787) (lf 855787295844155546) (lf 14564384981) (lf 139104127525053)) (node (lf 12013838499) (lf 11806208975238779568160) (lf 12913148743045081579550) (lf 3522863)) (node (lf 102816082649251) (lf 99135754527527676485861384) (lf 16175145191) (lf 3342703))) (node (node (node (lf 1695903) (lf 128656283091016) (lf 1695903) (lf 1695903)) (lf 103916265447589) (lf 6107586627) (lf 9372026984762366017742)) (node (lf 1946378261) (lf 68723570810909) (lf 12765561280206010400794) (lf 17114579134)) (node (lf 99517413531813) (lf 6644342851) (lf 140202699579551) (lf 3522875)) (node (lf 15906218155) (lf 58829979623499) (lf 131407546245323) (lf 3375485))) (node (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (lf 3825639465) (lf 102762974726246480931749908) (lf 132506789224625)) (node (lf 14832345237) (lf 139100905971885) (lf 51133398294605) (lf 3195149)) (node (lf 127004935774371) (lf 117111747289283) (lf 7181492323) (lf 3424597)) (node (lf 16040468655) (lf 7315529805) (lf 62129722712109) (lf 109962437656616))) (node (node (node (lf 188435) (lf 138553901154406) (lf 188435) (lf 188435)) (lf 34638710399003) (lf 12617996332616565440534) (lf 15168323762)) (node (lf 12819095703) (lf 8523341855) (lf 139103053766861) (lf 3522841)) (node (lf 128105521160357) (lf 118210990497987) (lf 13208337187768711561254) (lf 3277151)) (node (lf 132503030849709) (lf 6375989319) (lf 1135037413930401964) (lf 1474612)))) (node (node (node (node (lf 1376393) (lf 119859653066816) (lf 1376393) (lf 1376393)) (lf 12148170915) (lf 14027432137) (lf 140203907735783)) (node (lf 10404224882845128286226) (lf 35738222026805) (lf 14564384969) (lf 139104060407996)) (node (lf 15235080355) (lf 106115691389105) (lf 14967070879) (lf 3473717)) (node (lf 837765199746654370) (lf 114912455614601) (lf 16175145161) (lf 3457393))) (node (node (node (lf 1812111379) (lf 117661971955796) (lf 1812111379) (lf 1812111379)) (lf 846777897163571348) (lf 14295916691) (lf 9372026984762097385646)) (node (lf 4093911069) (lf 106115557187741) (lf 121510733439179) (lf 3187075)) (node (lf 98967590576290) (lf 15235326147) (lf 14967054497) (lf 3408193)) (node (lf 12684992677) (lf 120410282221763) (lf 131407411962059) (lf 3473789))) (node (node (node (lf 3557007381) (lf 126458467762266) (lf 3557007381) (lf 3557007381)) (lf 466985) (lf 990910679573217476) (lf 1085498367650955440)) (node (lf 4228128799) (lf 9298023808193998979228) (lf 68725718605853) (lf 3326221)) (node (lf 126455112851618) (lf 116561924366530) (lf 7181459491) (lf 3408215)) (node (lf 12819226791) (lf 100344827939109294114947140) (lf 68727060930605) (lf 1376296))) (node (node (node (lf 712727) (lf 139653681234026) (lf 712727) (lf 712727)) (lf 11584825526706189451290) (lf 122609976631495) (lf 15638143161)) (node (lf 1318945) (lf 140200686117039) (lf 14832803997) (lf 3178789)) (node (lf 8560118009301034123400) (lf 118211393151171) (lf 131407277777095) (lf 3359079)) (node (lf 106114751766697) (lf 14027448519) (lf 69826572574827) (lf 138550545711156)))) (node (node (node (node (lf 1679517) (lf 131954281152576) (lf 1679517) (lf 1679517)) (lf 837768498751226002) (lf 1728595) (lf 140203907735727)) (node (lf 120407194837147) (lf 68723570860085) (lf 1777865) (lf 210015244632126)) (node (lf 1351717) (lf 106115557171361) (lf 17114587343) (lf 3408183)) (node (lf 3288703013) (lf 128107668906181) (lf 1925227) (lf 3424627))) (node (node (node (lf 10403094675) (lf 128657088397396) (lf 10403094675) (lf 10403094675)) (lf 3825524759) (lf 14698569923) (lf 13577312605488510992432)) (node (lf 10805813403) (lf 139100906021045) (lf 122610245001371) (lf 3350935)) (node (lf 2751782947) (lf 14161633475) (lf 14564335777) (lf 3391811)) (node (lf 1433647) (lf 129206509461699) (lf 1071986469458690250) (lf 3408255))) (node (node (node (lf 117108525670547) (lf 139652607492186) (lf 117108525670547) (lf 117108525670547)) (lf 4362543145) (lf 990910679573102740) (lf 958515)) (node (lf 6375596055) (lf 4362592287) (lf 12839492372788972978204) (lf 3260687)) (node (lf 26940786663461) (lf 47833655337027) (lf 15772442819) (lf 3539287)) (node (lf 1450033) (lf 15906480331) (lf 132507057873069) (lf 138549740404776))) (node (node (lf 10604437650) (lf 103916399648923) (lf 972895731106496662) (lf 15571026104)) (node (lf 105563922088092) (lf 864796144299262110) (lf 139103053717661) (lf 3227943)) (node (lf 58827831861283) (lf 963883583378350274) (lf 1044962122311188646) (lf 3506535)) (node (lf 864788446912544936) (lf 14966972619) (lf 69826572574767) (lf 116560715481146)))) (node (node (node (node (lf 647199) (lf 117661166649416) (lf 647199) (lf 647199)) (lf 93091568007182266614972436) (lf 5704933395) (lf 140203773485263)) (node (lf 120409073901723) (lf 35738221977629) (lf 51133398278171) (lf 1720444884026638398)) (node (lf 1315079681447600162) (lf 869299194305052832) (lf 122610245099679) (lf 3522871)) (node (lf 90673421238059478307651620) (lf 8560262138234951729288) (lf 13355938164705535475786) (lf 3252619))) (node (node (node (lf 12013723795) (lf 119861129461846) (lf 12013723795) (lf 12013723795)) (lf 1396149973103722518) (lf 51132995624981) (lf 132507192107185)) (node (lf 10805813397) (lf 106115557138589) (lf 999920078253801626) (lf 3514795)) (node (lf 6912532515) (lf 46734143692867) (lf 122060556337312) (lf 3178833)) (node (lf 91277957943850287122169894) (lf 1053955576194228418) (lf 1071985919098699946) (lf 3539327))) (node (node (node (lf 116558702747794) (lf 2064508) (lf 116558702747794) (lf 116558702747794)) (lf 12953526441) (lf 12617996333166656897094) (lf 1666395640378834994)) (node (lf 14966595743) (lf 8523341883) (lf 14832853149) (lf 3375385)) (node (lf 101716705222823) (lf 56630687899719) (lf 61029808365607) (lf 3490139)) (node (lf 62126769446957) (lf 14832738501) (lf 139104396091565) (lf 109963242962996))) (node (node (lf 10330573028833030750228) (lf 105015911211163) (lf 48934106603593) (lf 1711436585663037500)) (node (lf 6644097059) (lf 1144019321196232862) (lf 69825364451407) (lf 3195179)) (node (lf 129204361732267) (lf 1035945575865442498) (lf 62129454243913) (lf 3441003)) (node (lf 1466419) (lf 16040845519) (lf 69826438324271) (lf 126456320278586))))) (node (node (node (node (node (lf 1597603) (lf 109964048269376) (lf 1597603) (lf 1597603)) (lf 417811) (lf 14027448525) (lf 140203907735787)) (node (lf 50031738724379) (lf 846779546229620890) (lf 119311441764553) (lf 16980476124)) (node (lf 15235063971) (lf 11806208975238511067168) (lf 14967070935) (lf 3375413)) (node (lf 129204361715875) (lf 128106595147973) (lf 15638257865) (lf 3375473))) (node (node (node (lf 1695919) (lf 131954818023496) (lf 1695919) (lf 1695919)) (lf 103916265447573) (lf 14430150867) (lf 9372026984762366017710)) (node (lf 4093878299) (lf 95507501207548606221221916) (lf 12765570287405265141786) (lf 140203706269886)) (node (lf 810742502202319010) (lf 97322144410151951708749891) (lf 9371950412022486253726) (lf 3277117)) (node (lf 11879686309) (lf 58829979639883) (lf 131407546245291) (lf 3391869))) (node (node (node (lf 3556941843) (lf 138552827412566) (lf 3556941843) (lf 3556941843)) (lf 466997) (lf 121510599237829) (lf 1085498367919587536)) (node (lf 14832607389) (lf 139100905971869) (lf 68725718605909) (lf 3244301)) (node (lf 127005338443943) (lf 117111747322053) (lf 6913024067) (lf 3473749)) (node (lf 11745452199) (lf 6241755205) (lf 68726792478797) (lf 116559507521576))) (node (node (node (lf 5838659603) (lf 139653412798566) (lf 5838659603) (lf 5838659603)) (lf 33539064487979) (lf 122610110882003) (lf 8389566549)) (node (lf 14966579351) (lf 106115691405487) (lf 139103053766813) (lf 3162395)) (node (lf 101716705222793) (lf 127007083520195) (lf 13208364209916567142438) (lf 3318163)) (node (lf 106114751783081) (lf 7449731143) (lf 1135039063399170220) (lf 126455917625396)))) (node (node (node (node (lf 1638537) (lf 1572928) (lf 1638537) (lf 1638537)) (lf 12148170899) (lf 16174948557) (lf 132507192058063)) (node (lf 10404368998033204142098) (lf 68723839311931) (lf 14564368585) (lf 139104060407996)) (node (lf 12013887651) (lf 106115691389089) (lf 14967038159) (lf 3506485)) (node (lf 1053937981860438178) (lf 128107668906183) (lf 16175145129) (lf 3482023))) (node (node (node (lf 1812127763) (lf 119860995244116) (lf 1812127763) (lf 1812127763)) (lf 828761849185206420) (lf 14698602707) (lf 9372022478413690945710)) (node (lf 6241394717) (lf 139101174472891) (lf 121510733439131) (lf 3195139)) (node (lf 98967590600869) (lf 13624729795) (lf 14966988961) (lf 3440961)) (node (lf 15906218149) (lf 129206375243971) (lf 131407411962027) (lf 3539325))) (node (node (node (lf 5704491029) (lf 128657491050586) (lf 5704491029) (lf 5704491029)) (lf 35737953542185) (lf 990910679573217428) (lf 1085497268139327664)) (node (lf 6375612447) (lf 1564735) (lf 68725718556749) (lf 3162383)) (node (lf 126455515512999) (lf 116561924391109) (lf 15772475619) (lf 3424599)) (node (lf 16040452263) (lf 14027432139) (lf 13429734148749316948012) (lf 126455112319016))) (node (node (node (lf 5838659603) (lf 138554572243056) (lf 5838659603) (lf 5838659603)) (lf 105016045559979) (lf 122609976533143) (lf 1900760)) (node (lf 4362346525) (lf 140200686117023) (lf 16980353229) (lf 3195173)) (node (lf 8560118009301034107016) (lf 127007486173379) (lf 131407277777063) (lf 3408231)) (node (lf 132503030833321) (lf 14966989007) (lf 69826572574823) (lf 139650057355316)))) (node (node (node (node (lf 1679533) (lf 138551351017536) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 5839167571) (lf 140203773485287)) (node (lf 102814874558611) (lf 68723570860077) (lf 1794139) (lf 210015244501054)) (node (lf 29139809902627) (lf 106115288670369) (lf 17114587295) (lf 3424567)) (node (lf 7315267629) (lf 119310502109321) (lf 61030211084363) (lf 3473779))) (node (node (node (lf 12013707411) (lf 131955623329876) (lf 12013707411) (lf 12013707411)) (lf 1396149973103820838) (lf 14698569875) (lf 13577312605488242360368)) (node (lf 10537361557) (lf 139100906021037) (lf 120410684874907) (lf 3416479)) (node (lf 3154452519) (lf 15235375299) (lf 122060556402896) (lf 3408201)) (node (lf 7449485359) (lf 129207314800843) (lf 1071986469458690218) (lf 3441023))) (node (node (node (lf 117110136283283) (lf 1884262) (lf 117110136283283) (lf 117110136283283)) (lf 106115288703145) (lf 1761367) (lf 811091)) (node (lf 10805829787) (lf 8523358271) (lf 14832853205) (lf 3326223)) (node (lf 89464347826477860678582280) (lf 56629748359235) (lf 15772442787) (lf 3359067)) (node (lf 62125695688745) (lf 14027432133) (lf 139104127639757) (lf 139649252048936))) (node (node (lf 14362534034) (lf 103916399583387) (lf 999917878962077846) (lf 15571026104)) (node (lf 2617548835) (lf 1144019871287689390) (lf 9298154428528259072156) (lf 3424553)) (node (lf 10994736874783114616866) (lf 1035941177416278210) (lf 1071984270166769830) (lf 3539303)) (node (lf 1080961229026328744) (lf 16040714443) (lf 69826438324327) (lf 117660227125306)))) (node (node (node (node (lf 647215) (lf 119860189937736) (lf 647215) (lf 647215)) (lf 93091568025196665124454420) (lf 6107619411) (lf 140203773485231)) (node (lf 120409073868947) (lf 68723839311925) (lf 51133398212635) (lf 140203773386943)) (node (lf 95119098552483) (lf 869299194036617376) (lf 140202699612367) (lf 3359035)) (node (lf 11879686315) (lf 8560262142083443769480) (lf 13355938164705535475754) (lf 3449251))) (node (node (node (lf 12013756563) (lf 1753174) (lf 12013756563) (lf 12013756563)) (lf 1396149972701069334) (lf 102762974726248130400632900) (lf 132507192074449)) (node (lf 12684894365) (lf 139101174472885) (lf 990912328639266970) (lf 3547567)) (node (lf 6912598055) (lf 46734412161093) (lf 122060287901856) (lf 3211601)) (node (lf 11879702699) (lf 1053962173398221003) (lf 1941613) (lf 98967321215016))) (node (node (node (lf 116560313360530) (lf 2080894) (lf 116560313360530) (lf 116560313360530)) (lf 105565532881064) (lf 12617996333166656897046) (lf 1859795)) (node (lf 10671579287) (lf 69823216705583) (lf 121510733455565) (lf 3408153)) (node (lf 101716168335497) (lf 56630687883331) (lf 56631493189671) (lf 3195229)) (node (lf 62126769446953) (lf 15906480325) (lf 1135039063399416012) (lf 116560312827956))) (node (node (lf 10330573028832359645192) (lf 102816351084699) (lf 5973401685) (lf 1711436585662906428)) (node (lf 6644129827) (lf 1581121) (lf 69825364451359) (lf 3244331)) (node (lf 102815948431523) (lf 1646665) (lf 62129454243881) (lf 3457387)) (node (lf 434227) (lf 8781650092566125297862) (lf 69826438291535) (lf 128655343566906))))))
set_option maxRecDepth 524288 in
private def p1832371 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x289627a84f30031288e27784f10031288600a80170591287e117822b0186017250ec24904060b4411b4a1b8b1e262a3c9c7930cb9286639b8382942f185450ac2f10d45284e29188be941f1234487438b941e184c30a860d0052149435280db01ca0e2a508c5250051283e28886a0941b109c244844e94170bb40144a098052230429286a4940f039423c4335897612f419a83bc940b02e425f46cf8f421b3a501c32b077928060618910933319744cc845c93ff124433749fd8fca27ee335883093f3080410c49f793be11724fac8bb046d27ce0ff88b293e312b433247458f3e1d12370c79f0dc127a64f487b893df16cc26049ed83fe276412187ab13d71c5c11c471d8e661c724f4c7730ac1279e2d9828893cb00fc05049e38c1a1a824f0c45d0ac2277e3b9875093bb085433249db8bd21a524ecc29f0cd219fa3c6c78f0f1923a621384708e931d24474821a93af0b4c34a49d58bde0d7449bc9370d25274e036824b0e960b5c4e8c99d0471273e0018007087127364448740917b08e445e82368da71b4c01049cb934a08e24e4c5c10cf51cc6002809f0e61271e33183b9111a09fc26049c5851619fa4e1c2950cfd236646c87a48f631ec43c3c7b30f0d27061058282937f24f433f49bd927a1a4a4ddc5eb0a8a15824dcc2cf046d23b603188ec936f07fc10c49b5859e1a8a4d9c057046126c64cd8664935f16bc14449ad80a208724d5c13b0ac51ade09d865d0ac61adc3c949a985ae24e44d3c237134b1edc38bc79f0e2d268e3db89a18f3e1dc24cfc54f0b6926763a9876b0e35266e00180050ab126663a687a90f25265e0ef8156932b19ac4b7474b80da117a360c74100da1b043a5845e9323264410d499383be18d24c8c9350e0d263e2f68692931b10dc050498b84b619c24c4c4170881261e26d868a8e630ef426046bf8d7e1cc24c2c5f70ac1260e101823893030d742b2497f8bee158a4bec06d12f70b4411c47138b0a19c236ec7130f661b724bcc28b04550e06230838100fd1abe3d186ae8d8b1b14010497780da08ea4bac1ff04710136026821a921301444844973851a0c12361c6c3002125c627c853c92df105c447c05108811ab6356888e92db0d7422e496b80a2086a482c42f120925a60b9817509461284043808b12cf0ea41d2888a8d330b4c34c496586560f441a648fd885212ea2edc96311de176c47e49638d161a2427a891092c31e9436087b1110d00f601e807491df0b0c477495f8c2205242b9495d81e613c429d495b87c2006427885e492b315c42ba86110295255e245883e92ab0f741a6495390b620842c187cc92a31844326494f929617742ed88a100322536161868a92971a1c34482c111412526129800b0105251e06c80e50639228627388a0928b0dac2b849438c9e071432347398f1e1ce24a0c2d70d2924fe33d893d91ca1e9249dc6070d4124e616b8696926f237c22e474f8f3e1d3a49ac7b30e9524ce0ef8158880f101c1f1492f858e0b14497493186ba1582497c5db00311da610582a904551b5e3b486b580421ad436b492d852a09aa495c6610b6d244e217891292530ca41bb45ff8bfe1a4a493c09f0511249615f868a8def1e7c37b49118bb6244243ec87d0e15248e43e874492430fec326491f8a46247631086a09237073401448a991521ec248cc5850cdd245e384872c922b096433947098f521c22489c50708e524462ee80188dc71dac371490f8b1a19ba486c7130f661caa373c7a10dcd242e2c888e687d31a5c1f486948dd31e8c37443e788ba0f9c3494909882e110a37cc28f0cfd1aee35d86f8920f197438387b30f21241628c83b70981240e2c4890184ba19c247fc60d0d4523f627986868f4f1ea43d348fb891619ba47cc4890ce50e2e24585110a7e11cc23b843107da19bc1c5837691ef222438346b78d6e1dba47ac4f908e5121621384850a2211ca478c42911e123ce1dc84c091e3135c25d47118d7e1c42477c2c100311af635e874891db0d4423a48eb8e9223a63b5870e8e6f1cdc3a1c7a90e85239e12d867491cb1ecc3d848e38a3611e237ac79d0de92386134871f8d821c7a46fc74f0f3e1eda46ec2590ce1121e213848708e9236e1008295043123663d9876c91af0aec00c48c787a6231a35cc427091211ca03dc1ff0f621edc36086b90e0e1cac38b821b060a01ec11c48d587f62332469c18b0b7923460a285890ae9233e30285bc8ef31e943d98778919b074401448858cd22212465c3d5034a0062464c3d5097d231e1ea8686918b198c13a84ba918705ec14248c185e60bc401448bf8c261a8245ec07100de22e245dc7190ee71e3c3b948b9827a04fc440c881000122de0228440916b027c25d48b380da08e2458c13b046d22be28f8028915b153c33248ab8d6e1d0c22048a98d821d02453c4bf114b10dc451c435001122862728018913f0ae42eb489d85720adc00c489b842222661098008912f16dc2de81b107aa006244ac3b10031224e30f86d18c3a00a2362c6d10d63004435886c4912317ac2b1488f8d560002446c555077216ea445c00100221aac3d086c291131ecc38945d78bb2175c00c488785ba1a52442c29f0cf9220e1d983389103008435787a30da121fe368802090fb1ae43d5487b865a0cac2da4879886210cc0044877828a15d243ac0b70031) (q (ReplayFast.packedGroup 6 0x288a364c0f1014200ec489408b88320804025808b0d91129e2a2873a8523136c283853a83b7129c250808b010e1314445419d852204640ed81730b8a0672010c02110fe1d9428284190d620cfc262843e953b0b4c5528a9d0d2d2c0e397872d0e561c2c39088e5157e27e41358b0304d12a961468aa4961b01442214b0b852e173433e4b0982762a02583c32b15fb0f441a4445d86aa11722cdc35515f903fe07f859a960b1c2c10d4b0387d21a5408b80d303760a4e43f85ed05252c063d3871495ff094c4b5487d90fa086a57ec42108b92bee365870084db17b4136887e95f3094c0268abf0d612bde1698a97851a2a5a57ac2d30d2d10b6216800895e729ac25f4af186520e1c1a44ae995d212e2577c4030b8618ca576c5570cc92bae1dc800895d3038c25f4ae7816e00d402d4ae5816e114a571c7210e591bf61e586b085271bf40bb404d84020a4c0264a9582e216da470c2970cfa064c13442e185c20b7c43f40d184062a52017c0d1005e023a3b0c201052a270c33e83cb11c2134c05480b104d6086c385872289a7134c35987608dd31ba436348e1840223822cdc59b02ed2b8636587810b9d2b7e08b888a95bb080455f821b0d6600b4375808e95b3080414a8adb07d21edc3da870b0f4e1c8455a8abf138609ac2678ad90dce1b0a56dc201052a008436786eb15b6270c33e84cf09a21b0c470cabf032623843834adb84021eac3d2870b0e3e09ac56cc201156a086c025808e95af1dcc36643e78a020f9a041c04f01052b56084818c91eb1c543da82390d2e018c47a4ad3929a175c4a54ad1882e2122567c2d1103126263a48988959b0dcc0144acb891a2a32564c5ef10212b1e5608696958b216c561c5ed10b12536273894c95830b4c4074abf852204644fc4abd8836152c36c4abb8f1a1d1a55cc41708bd2ade20b86d8956b0804149805380a6086a374c6f1023516862cf83c30b4109b637486fd02ee09b4016808e870b002c1c24a2d8d161a1c51684ba9567175c3444aad87ea280a517caad04d52816270868b0d0e06c42148a2f140a030c00c88c7097e00d45354a05836210a4270844f08a6124c1ef834900320cac5024ab18c0a15c2557c5ed110d2ab639287bc955713e403186b889eb1a2434584f50bad2aa6244866e95372a6c42b4aa78a961096212873a954b077c1814aa3827625fa550c7230eb625a41344a9f91be1a4a54ec6bf0f792a6e46982dd048a04ec4d28a8095330b744584a9783be093c1814a9585ba08e2549c7b50d252a4617082df0d892a3e045888a951b161c3374a8b950e13d427985d711de1a22394c1df0e512a26100873a950f1a1c34582c30bad2a164698a838e761ed2540c203046d29fe0be85b894fb0b44147830294f7062c2f04a798396073c0894a77829215e253ac02707ea16f43ab818c94e7039c03c4a7189021d2a537c3f906f925fe2a2897e921b234c4864a6d8bd61672535c0e30141243649c87f08f3f1e7c42d48d385ba1a5a3d9c557041a19923d4c42b0aaa19923d1c5510ae11e861168233041a04a23cfc5c110b11e7622880c508991e6e107842d0cc91e0e26f87828f33067c2db479786560d143c8479593861f923c9c01501411e462da87570bcd049e08181268f0712a4271875700311dae117822d035a04a23afc42907720ec4254834908991d76168824906051d661dc83388eaf16d40d285bc824f0684093472984060b44124813b046e243418140118e520042010c78300411ace3c186b280031e7400046f18f3a1bc23a9c7a30ebd1bf63d186fc8ddf1e8c37746fb8f421bea36cc79f0db11cee3d48792864f1ea419347358f521d62390c7a90e411b563d986d48e671ecc3ab41bd8e6606f20cec733033900c639980308e4b1ccc39246e58e661b92364c76b0d911c163b5875c8e071dac3a9465d8f36197236dc7990cb91b663ca865c8dab1e4432e46cd8f2e19721e6c73b07990c9e39a8326837b1c140de419d8e060672018c6db00611b2636c803080431b5401040118d9a0042363c6c700211ace364801080031acc000407b8aae234a020c24700f500fe01f80408e6310dc39849c38cd2270a4afc55312bd236e33488da919f153c46748d18aa623423b4c2590ed1280e1e88a0294d3151c2a486ab8002046c35587a10dd9299e00b82cc94cb19241f8864e94c70edc2a786190b691e3e1db83fe8eff1e3c3bf470b8f3e1c2a3bdc7a90ef5298605a831a94bf103c29e4a5d8ba6175400c4a5b83060a02367c6cf004129660d2818e8ecf144435246cb80221d9c3654a578cc60a0a04dc09b001129562e0867c94a714d43274a518c920f6c3264a4f81820062357c6af000124ae4958280949b0abc3444a4b8216042414047b18f6218d2524c1a10501291e09e85490ac529160c5828094870ff40144a4185160c6251fc36508e128f628d86a8947710bc3324a3781e202740754787946e15823b6c7870ed928e620f882e946f195c2304a358c6a19f44d8c7a70f11178614482810172225a22dc45b0475177e2ef80170bc1010602089b09467080c16e826a9463005400985e2945f10a4270868b11fa28b625c81b10172231c00c4a2b8caa194c514c06d13a3274451342f981ca03a435c42f785f2008c17b4a2780da120423049e98cb227a434a47718ace1dc43cf87b70d29) (ReplayFast.packedGroup 6 0x14f21abc00b06ad0e0e20f84fb08bd0d5e1ab8382967f13ec34b4b3d89720ff42da40cf8c3a147c35440cd819a033c34b4b3b93be118259cc7a70e5903ee07d80f704312cde103841d0e752cd6015888a96670cf4445497181da25c2598c47f0e952cbe33384c70cfd2cb620c84c708812cae14d8219032b06541814031809600c2594c7a713b12c9e0e882fa964b062417882889647130c29d4155853e0b5c0ff82430f6e1ef438587170d7e086411b815515bf0a7c181411982322b7a029c66b053a014a4b9c24305a225ca3a4c5890ce90e0620b847f00a219ac3a4821b0e0e1c3c49a86e307012c862c7825e9313014423f898892df1064335847f12de13ec3604b1f8b1a19da58ec66910fa19f2172c14b0af10356172823901aa1a5a046c02d011901a6172806904712c6e214845291ef23dc10d4b198e3a08ea280c4190a011c9e187853a854f1acc39382a6962f0d74513450180a21c32183c5eb0a8a1ada056c307015a0c0a010c50100412c5628586a4962706242db4b1185ae08da587c515117d2c362458914960717bc51a4af983be1d7256ec703144d2b6e1ae89ba932319ac20b847f00a226443a54ad994de0e6a55fc5730af22af62c3837495770bac3524ab98b2219d2558c6d50f492a961fa84be8ea3038417a46e5802a004c2f246bb88c2277c2b24301827601b41ae85810016289c3a887550d761b9438e815701020c0411e48818b1a0e821b0c35f06c2220254ec2c5058e006254dc71d0cb928be50284e10d161a1c15b82b913d70f7c00c49c3882e11fc5864749882e11fc0288749088525ae208839e926f0ca41be491788221502475c5e90c91224614181a305111d9614787288ec3270414381c914b11d7e214821d09ae2b9c25d875f097d09b627586870d1606c4136801907b614dc2a083150ea7037407a426d817e030c136473f8a9e2ac2392c76d0c691c363358295098e17fe10d88eb088117ce06f8074884315442a9800886ab10841aa84608b33151444844d389fa17fa24ec6050ae5117623a83f912510d6627d883e85bf07c418e42938832128a129c1f10c95007600e87cc80cf03e40c88176804317cc1ac8936803b0084033885b05ba091400e401f8152134a00ec253052a080400e829304a60b7c383801e85bf270c2638752803f094c4e184d1099e0a5426382010eca034c06a826b13d61c8a00ec01d003e13f456c4253852a0804129845d05271eac3d2870b0e3e239446d8abf04d209ac16f8695022e034c149445d8e4a1d82129c4fd07d224f43b041d78e461edc2cc4067852a08040eb847b0922122c24a806705ba1a5c3db87b50e161d3c3d38721138619f4585826904d6172c2e0825304020a5405486cb0e021b1c46d821b022e00b40bb801b15ba0004263849d105a117440d46378dca1d52033c837108a209c03387b711a5075e14a820110b60b7434b87b70f6a1ee43d387210f1a270c33e8b0b04d209ac2e585c10e1a1c2c46d811701521bdc36586b10e021cfc0bb801f0bea075c0dc866f0af618dc0ab800b08091c9627f84fd052a08044e18b0b0936132c266826b0d621c9443f87bd05bd1d9614a820115b22b7451782de8ea70a54100871f11ca09ac16f83e901a62b6a2ccc2690b321a5236bc7250f5d008601087cc8d931af436d445584a225aa136c4eb08aa150429d83ef07ae19bc1c98412833b105c3e3402184020674010826d10de205c169828d049e1d92136c4f90402098442d86c90922122c24a86d704da202c416828d049e1d4c48b8afe8daf136c343868b144206c416480b9017e12f429e83eb08251b2642d84f904c21b5c38686c90e121cb4407875385a62a92386c2410ce51b2613682010d9220c4407828d15fd1b26100880f051a086c41f80450d9109b610085030a0213ec40682d3051a093c552872f0e5a1cac385872111ca27e410d8abf04d60b7c34a8117014a09b236bc4db0a761a1c34580bf064b06c4164402180422172148ca0d08a213a4578421d8852135c227402190b6008424a895312ae008424a849108f6140c28084fb043a17b4148870d0e0e1c3c3c688e50d7a1b8c16f8831104221fc028896f15de1d4c4a480af09a90a4614887b71062019c41042918bda0b7c418882110fe2be4033878b15dd0086122820105ba2a6c19287b70e161c5c11c8a8100c6035409b813b043a17b427c826110ae20fc54682910d722084425883109fa0082282c6d70a092a6e10085030a020b7419287b70e2e08e4540845900de04dc09a86d9043a152c4404325910e17b410ec2c110b106760ce8a9a80cf002c20b805104a608043a286e10e161b64221807f043a013455f833f064a019c56f4a9b90b6203c1278a9c833b216c42e82011536254c1608abb0f6e1ed43dc87bd0e161c5c3c68b0308f6124424588590bda0674410883115de094c02686c7107e2af43a7841715721b64033854d00012c0e1608a9b04022c0c42c85ed033a208441f8aef04a6013416e823915021b0c0318065026a1ab44898aa710952c0e10082dd048a22ca55dc98f10b12a6e24a8a8d15352ad6349898f0bde21824aec4910ce50b0654384f105811d965818aa48043120c43f8583157e2ad457c802115762bba16fc2df0bea1a52364c4eb084e113a148c95d09b610bc14886c909750b065438ab30582))) (q (ReplayFast.packedGroup 6 0x316e0ef8a3498b315440044c57802604a260ac1a703ed293e1f6837493d70da423b48d78a1a305244ac3e1112a0c740608019034a0a1414080d70426136c051489587c206ac00c80bb16be0a0c0df821103ee17440c746fd84ba0c6418d81ed149d157615e88d6860b28345bc80c313d5033606684ba832f10a447e80cd8972026444a40b185ae15742a380b0815f0a7c39787ab0f6e2b7c182888513b2065c06680af0df92c8e14f872f0f560c144ec80ed164522f638b86d90a8e22f262ac65f0b7a1d5c56a4a5b891223a2497c2b714b51d4e2a087530a6d03ee4b1892f01f52cd6249890e81f71a2434384f3153902c614f8669048607fc34a87b70f6a1ef438587170f4e1afc11b823913b22214595821b01f602c41e58b3498a709644ae4c51824208aa627c68b125e1a1a133c7b70f6a1dec36c82670b3d3136006839a830f061c0144a0b8d421a8c07485151415312e3318123058a08c2624c6230d45311e15682ab0031311632f807b0b6e227c0d883d50bcd06661ae84fb103d06560cc8194988709241028135162131060bf8280987f19a43f24c3d8c12182c01442a783360a9a5a8c287050203845a84c3b85020a0c0c18c3981320062271c4e309be006261bc1ad025930d605c80a298672a7434481af046130c632f83df07c2114a539c87105ae2052237c46f14e530be334801c87b314ec29f83d9082530b628887670d420bcc46a847108ee10cc03a4c2b836206bc1194c2996722e82613c5d70b6d26c64d8863291c70fdc21784c111c612e45efc0bb17bd309601980748f4719842ba87a31847073c0a54c21889e114c2478348983f13a42768018983b137c25f469b85ae1a6a0c6c5bb0b6a072c0c64c1b8b6a16e42ab81c90319306627284e7153a2aca163c2c70d0d2d0e09d85810ac9277e12e8b4288c70d742408adb13be118a60bc3f3065e0eea60ac3b10032137404a84ba982716242b94c1184220022607c6230d512f7e06f8bde981b131c33d4c0b81320a1a604c5f70fd1301e15081dd06052d9e5b3873a811b129425080d3011930160398008926f03940214167926e059c0064c0385ba080c11f4c01882614da5ffc9bd0cf52ff63248bfb833e07d25fcc52f01e629743254a19801628625fbc9d7127a2e825fac48b08e12fce5d08bf1927a2bd25f7c3b707720dd258fc58d0822125458f853704ba0034440839f065225525f6c2030fb12fae1e983bc92f7090c4bd4ab1956219ea5f4c0e505e92f7e01d80a0871b1a945ef86a087130e241c683e293772b5c4dd4be78a462f9630e86a097c7187c3514be183a218a203ec1ff082e01b4028847f048e22cc38a871b0e861b8c3818441098601f247bc8f711650e761ce839f07ae0d325efc0e511a92e760e78028860f15fc183430189020c02386c4190e1927ce1258b9c932307fc4c84627848e27ca312c625004e189a0edc41903b52d9e32c8b6686030924180470d84021c3200ec217003914061008500931319ac4c44991848e26423cbc32d0f2d26b633589ac8d0719a43414aff8cd62bfa53ac3fd14e926162a2898495b715f456d4b818bee1a52596c667165929de2a98a76969f155c5c041938c2e2d3a07fc19301fd2b560e38ad497670fcc5d945f3807617ca4a2c94500512f76157868a97b7080c25349b7848626da0aac66902a911a6234866e97b304042ba4bd78006016a4dcc71d13721a8a5eac00501412f4e14a8b1c97a30144123821a979f0a3c57c487786ea21da5e6c669052a19f25e5c10b02952f2658c8776978f042c0a84bc5820604a25e1c2b50d192f060c585b691c710bc471498385a2260a5dfc2eb0d452ef60ff823a9777001c1ba4bb9922a016a5dbc00500b526fe4df8694926f220449b839e976b04040944bb3865e0dda5d8c5d10d0d2ebe20f84fb12d91e1e1ae8786975b134433f4bab8cce133c19f843e975317340ee8634974f0bec0848288974b10d433249358496199c028829f03fe23dc5ce406b80d6140c22f43e7926a23941f348b5886e22d22c1c5831267002c12a893297471edc3494ba1851e19f25cfc05d04612e7616b88b297370ee425c4b9986660dda1bec33306f92e5e04f8286972b0cb41a64b93813e12fa5c8c32d06912e3e1968b5c971b080c56b4b8b8e762e2638a88b2970f107c5418b3e970b0e7c49b83a095fb21ec57e4b83900a2a8c3ff4ae3800a01723aec2d104061d7457182689703062c2dd4b7f85620acc00c4b7d8b12239a5bdc25b00192656156809901911eee23f89948e0b1c143dd4b79884e12242264b7787c2031c00c4b7584121cea5b9cb7109e2288c48882b70d112dc6345868705722442163c5d7058e1a2a2e1c6510b860e942ce4b6f828e15ca5b6c0290a4a2dae17786a496d308341078008819b1a541f480cd036e21fa5b3cb37040a0002552c429154a23f25b2c1ff048608da5b1c0c300b527863ee87eb0fc215f41ae89e10bd61fa2584c84116121fda5b0c22f0072287a5afc0c701760a125aec3df06912d6e27d869296b30f441dd4b57817202825aac25906412d4e05e831c96a302ec0514b4f8a9e15e24b8c22d0462096c0944683853e1a0a1f2c46107ca117a03ec45f12e201f25a6c06d00f92d2e2c68b49892a19ba5a3c49515192d1624a8b1e9687163c33b4b418a9e186c589463b8c76) (q (ReplayFast.packedGroup 6 0x33c664c87ea99df21ac414884710ca2b6c4374ced83a21a82673c30f0a7d3376089800898f720e4147880885fb31ec0c68ce70952337407482fd01d222ba673c18d09ae339a3cdc79b001133ae14a828f0fb533a6021800899cf25944aa8005086a2bf2672c7fb0df2203a63dc18d09ae31ea0cac1d10329338e091800899b72f3c3e64c1b9956306a57ecafd0981326e01280e11406130263dc18d07ba25545ca8c9b18f532e601382fc993710d400380050d122a744ee4c7b831a0f741a7895512ca31ec261858d0b0e21746558c7f059e326a65ac53f195b0c3c3394c9b8cf61e94472885f19021a5263dc00515fa10d428584c098371e9c33d885c95fb02ec07080a0956b2dfc118418d997232b40c68ce315fa336c63d8ab518362c1c65a4afd997210a40c68c7b156a07441738afd19362c1c1ca8393089e01543a94ce3831a31ec55a85f919c322d40044cb99972063265ac159193716d42dc865f04fa12fa57ec1d110f6002253ac0e1001210dc25d418d996a2ad463d8a75195a10a466f818d000a00a455283fd193e326c57e418d956a31ec53a8cad0852063460dc3430011063658384bf014200540098b9103192bf657e8c1b0691337e21484b909762c1c64f8c9a996b2ad463d8a75085207440e481c319ba21ec57e83b100120e541c9844f00ae015400c8591025606cc65a875294eb259464e8cdd0052229425c8a7507fa2e5460dc017183533760e88a7f1835334645a8cd10971336e01483f5172710dc5c949b3841e26ca66cccd9107219ac3f64cd98cd2199c3ef4cd78be611e25c1c7fd17061f02584cb090f91335643685c110e1118e41a882d103620cc231883699a7202c403881115b62052663c201051a09aa65bc02705e931ee63d8cc7156a31b404f827b085232da668c32b0011331e63d8cad0852331a667cc3f10b933362148ccd0979302660487e6999b327c2274ccb80660022663c491198d332602b8008998f113c64f8c6c998b280c25c4cc386520dd2660c85b1042216442b8463107d0b962c482e4997f14240144cbd914a12fc65dc09f0011166609d859898f731ec65cc965156a229425f809f04f632de004832d0cc931ee55a8c7b12ca327417e89650052147c45284b8996b0c2c2a04c7b8046259455a88a5097e1e4c25c82cf0af6142c63d4c9f806a327a657c673061e1502654c79f0cf91e4e1a5834f000a1e4a653c39307ae0d3a165c015002e0b2a579c38706520d2a55acab515e632b40148ca9194e2ad45798cad00520bc463682710d1a10a450184b909f2026410882e7038607240e882cf190e32bc2bd8b810b1e21743cf8c3f10be1a5c3da87a7196719f4658c80f053e1f92657cc87000e32bc6288593068e006409181b2995f163432583d70691329e55a8af3195a329c014446380da118a235c46b06e932b607480e111f9077e0ef880e99571e7c42e4ca7994e32a62ab8ca0994f008c5798429000e000c63680a1193e005464d8348994b06140894ca385e600a2579caf3156a001c167857b12ca0d2c5a78387194603a401482f118f7161c63d4ca3969e0b3c2bd84bd013a00a40e882f114ee31ee2c88b8190be268e3e6885710b22e044d18aa295e7001c0018c7b0cbe0d344b2801515e612e2650c1d1039216da63dcab519420e54003834d12ca327400a8c7b002e328c2c8812f122a0bda651c0030142142c25e4c7f98fe2172650c007069531ee63d8c9d81d2038425e4c7b800600a448d80a1039212fc3318112956b2ad463d8c9d072a00942148003154a113c64fc0b7014132760128ab518f6001c0018349002a028455249819092219c4c0882a99370e54227492d840224b264cc7e70fc21fa456d87dc992f15e40858664992b15142b14c93906e105c4224c91906a15144194c8f885e11c2646c7f7082e1fd263ec395070e11c263dcab5004e00940038003069a259400a80a105fa147c25e4ab598fa2ad4003858d06920f4463d8429097214642c284f9169e1634167857b10be32243db869699171edc644c9a11907216441f8857104226161ae8984990321642fb885698fb2ad4003858d069531ee28f861318f92ad61088c810852321c5528271013209f463d8003191213e428c83f5169e2ad41ca8591068e113c641801898a3096c6284ab590b6217c55a87b71342216441f885715b62082644c211190210a45528271013209f4003800309720eac1a48019072a16442278c839906009c0d981f90ed2016a643c5530cc9209e431835d104d320663d8007069a25941a583d7070e161c2848c80990b21642a288569907041c3324c81969e18941ff4c7b8a3e31ec21484b907ee1a8263dc0070a3e0d344b2834b07ae31f41ca8c7a98ff199c4184c7d897210a41a6834b07ae0e1c1ff4c7b82b214da63cc3e10b6931de10585b70ba62974605cb7f181531d607280df051131ce0e682fa98e32194263884c9737084c14445f9886a2e6a09cc1390bf2158a637c3d707ba15024ddc54513750b1616285dd0d1131b62148aa5140612fa635c6170d512a3e0438a8e98d31b5c1354c678c2a1a8a632c00f02d1318e228879d00b51c3602887f10e1a205a630c3710011076e19e81da98bf104c2a041d987a60efa0cac1c30c9505661fe80e9119903be0ca81d902b1020e077808298bb193432381ab03e9) (ReplayFast.packedGroup 6 0x63466e8c8700b6147c0148665020e04346428a17199e0a2c2bd8c65069616446c386a298cb3214667828b0af631942c88347003206a40e98d8790ba17a465487ab1342215c6c1c9ab0f9931961a48593002e0b340f3825d18c9016e68b8af31882279c55684bf04ea21b41458cdd190e13e402d8d7f999e338642f88d90d261ed43d38ca910b932fe4c8884280b7279c68b886d15e62ab425f8099172616341a5805b0922113a620c9e715e6345c0c68cbf19a230e41088c40997f2ab45748cdd04220a040c28cbe99bb2ab465e49e795e6345c67089e7116a12e425d80cd118a02740d683b70012155c66e49e7831a345c6bf8cbd031a345c6bf8af313ce226644c866499c3345c0c68a451b0633826c2c27f0b75360e0c68d17148a32f425a88990505360630386a29aff2d3c25a895493cf198425a89e6948b08445224955842225526bec8d90d2530e625c84bb07a230e26bdc2d7102535e604e82888f63263c2f687b09aef0fe41fe85789aeb08442a98ca5029200a26b7c17f02252bce68b8429086e25946b48af29a43268c42f4af39ade10dc2148d0906961634004862515e6259465386631a2e063466a8d190052061414484b31a4135be214834b0b2216341a680171a1221b40c6812f086e198c32f8d6f001135ce43387d71056212418088189adf1a94351851f14f218a2684c5870695056e0ad81d297870b5c40848639022218c524c29f14a928f6331865f178525560c5828890db345c0c6820b10da25541ee844b09c62dfc5248ab492ab21b42148d17041625541ca84490cda2c1c11786651726041c00449559a2e21b4214820b089e015c6b7886d0852113c02b80091a2e21b4214818d089e255468e8b07147a2d3c684858f0af6217c6b881070ed2268e40782d7134535c610586649a13164c12d8672947b13e42148ae9089e015c51e851f00122d3c6848cc092ab015c02c89549adf321c004495584160d1c5bf801918820022436c95510d9287e3368a1e978700a40a18ca490db345c0c68965178615ec1a6834b194e2bcc63f80170b1a16442c38b931786082c58a8cd500122d3c64286251a3200a40c2828105160aa443681fb11b2215c0e981310ac621743b787a7195135b6259828899ab027428684bc90db21cc43388710fae20644368cd50bd6316a652cca5005135ae10582a9173d35a65a780089a4b16d469b862c9a2f349468b86869acf2b044d14d6590be333c6b24d558852349c2274d259a4a10a46898491043a35542c38d629acb1fec00e87e49aab3494248821d1a2610a46aa858d1ac535566928491043a344c2148d551ac72c1c6934d6184ba19ca6aacbf10b2235746928491043a015c2148d131aaa357e3d980089a4b34941a585870b2216345f88d5d90be2fb46ac8d570ff5356e3fd8d5385ba268a692c34b0b0e16442c68395069a005c00a8965194e25545f8818d1ab60b2c6928d53020e04a26adc395122934964aa8965069a005c00a82cb03f6354c09481030202000c2dd8d391a4a189428481d3005135665f6880310ca21bc3ea87ed1a4604ec2f78887048a269a6abcc2f0fd61f9c3df813b0bde093416e89a7110d35562148d2718da280c0128c9e999b104c01283ef1999354e4f28b9f046210dc6934d518f9a1d963b2880e991f1ecc6644bf1831a2c524f2c663097e2ba44f246f997e21be250ec37708ed275e2f789d68fe304ec50e47d98cfe33ac3ec89d90fe128f66478a3d07f60dda6a7c42f0a0e12e26a6caf515921a4a4c0c80510da219c3eb8ad1040604ec2a289810d99346e34b8d1b0bee35226a5c3f906ed00ee01d8008959f2b3c40249818ee626026a4c7fd05a62042568cad11075351e28684bd01ae14f26a2c0b513c92cf61db8b3c83c7078c0d94cdd830e3372564cac91029350e05c89e499bb16dc5ce8cdc83031d2c42140958b62060425e80950031350614f87f094c302e45304d3f8fee202c1688b089a7b198c53c88a496a7030c5a94d3b8c6a077e0ef87cc86c300a453b800880df01bc1b04d398a1a349269bc5b5039616ea69ac8870ff505f60be80090286044a699c847107224243f64d25897a14e406b80a09a2b34546368d25089d34c62868cbe9a5f0b5c3f84d2d999611d2695c557030e16da694c557030216ea693c4b91a4a12fa5f6c1ff17d934960718c9e9a470b744014d21872a0e4c29b4d1f897a14e406b8ccc95832b043fd4d1d960e0d241ee84b89a371ffc16988129a2f13844aa4d158972337c0128a029a13319c0144c9b85a2203a46cc8d90bde17b443048d990c617dc43442fd99e2236467b418d831a135c17e4a4384b208b217ec2fd1a2a290c21a8c9b065a0cac0c683dd069e16442c3857b1a12345a68cc50907fd345e1678b809a1310d44578d089a2b0634689c3dd09ae0d32688cc850f5a1dfc42c885b14da215a681c20b1a05343e2c683489a1b07240e181b29a17170440a4a43865a0cac21a85bb194221ec13e84c101d2290a457c2f1115d3426260827b0cc9341e0c185ba993703a464d4d0591361992681c21102553406330855719d1323e28d8c8e956b082c55a4cff9942060c2db85bb076e18b257ec435000a0ee457e4cfd8fae2bfc3f74cfb89ba006267cc7f5107600743ef4cf78fd627243f44cf5818a031c1184cb9804a32e2679c06d0fed)))) (q (q (ReplayFast.packedGroup 6 0x22636c4e108521a2c34382b5153a0f7c1ea8d271635139e2eb84e7113e1a2a60ccae718d92a4e0c18b9693af2a245494763835a06a40b444d598320b1a008c0110ec61352401c86f102e275c4014a3f947e2da26e1c4d9081a14da6e0c5d31b4536fe0948107020636826dec211050d36963208da5122136ee0e4828294bf0aac6238b9514bd0ffe1d583ff07c52fe60f5860b17f1263625c898d09790ffe31c83fe9b731c7411e4db78e2a08da500c4e112c62ec43438911140202e46368b1a9b6b14b46264db394ba182c53f4db1988e0b9c18e4daf800601724cdc99b1b5b084c3324dab885211326d4c7f704021f8261dcc4718752f162078bc49b4f02645ca8d991b4b02fc29e4da387622d3a6b7c2cf051124de1098d6f126e00a26d0cc0b076216ea589c55507722594589832c9b3f02642604c0b8416302c00c4d9d8cbe12b46834091881e02426cdc09f042635bc48282890a3a06240144a7b8aae084453d4d8d969e29141d88c469b17084c6b7419789c6065a692c5550772362a68ac20b16fe30ea346ca9d0d192f162e9805b01211d662aa8758975b00640798d248123174c1d884d907c500c637386ad012200c2312c2a51759123e214848f0c4906860d08bc498b7035c3ffc0b501e9099e3da82671a291ff63fe85f70ffd2a4602b8b1a94ab009428683348eff1dfc3dc42638f4e1dec1318a5488f30a3c62d438f88f20e3c23945a1885201646c64299852a08041344263852e0a6413185a11521366606684bd0cc616ac1434d978d2e1a4c53985ef1785365619c8008917f147c45f4d93856e22826c8c13b154607fc45d8b10972f084c5cb4d8f927e1a526c6c4e308a5362e1b283389b1310d425d84b901320eb400c4d6f813e22d44488b949a4b2e541cc4d158f4e295267dc2ab149635ba1ccc53d073214ea60dc66305112c4e3058b12972b136467d4b57976611e24b2c3b70c1216d2312c4d70899158e4e082870392063a1cac1ad05990db621784c1013e05fc0bd800906da0cb21a6c2590ed506362c485870c562d5a02dc18d00b60f7426b8cd2865b10d4014809d09810636196818d0d4a0e544a5832d1a2a016c1ee834f069a10d42c88bf112ca13042738005172a15ec2b180a1004a349468745639a2a016c1ee834f072a252c2c8896511422e542bd8d071a410e560c68b150ac6345402d83dd069e0d3421a8005072a329c4b2832d0982137405080d70a7d158e68a805b07ba2fc463f834d086a329c5ca896515e20cb4261818d0af6130426e809d0032341c31283ff005205ec3128cab190a217c60d88d910ae1dbc3c485630262074c0ea863510b5361e01280d907b135fe16e8ace85bf137429982df003135ce3e48841108604ec64a4d6b8cc612bc4484d6795a235ca69bcb7f04162e7a68dc13b0f8d34663f489d91025345e2058d18845f04941174d1589ae016a689cab50416068461c4ce18f6a1e9c6724cd38b0e0d3a5f8c58d069d2ee61ee834e8f27001403a44a9988e0a12196cbf100b6136c3c9805b095213e41ee84c31a26135c1968d31069e31fc69b858710be35f460d87b48f27016c1ee858d09ae0d3a0adc1cb038e15e202dc05b000a10d4195832d0f26056c25c4b5785ca164a535c4910a751e4e34684bf15d2199413a8b5682b7063458a815b00b60cac196810d031a1e4a530c05d0ed51e4e5dc8d31065610d40028ca70f2616442c3857b097e2984690479380461e4a530ca6b14c202d43368540977310d42488d1497030ff43154a418a1a00a24c7ccd3102517b62f6885a868320dc4c8884483c7082c15482590681056e02d843506562ba42848029065a04340c68b150a0e12fc04c8b8109f2078c0ad8435162a0cb40f0cc7f09f2199410581e11213279c42f41e18f6a1e9c42e885b10b21f94524880e82b70cb41948343068a0064484858903c218940ad828b16fe35fa484c17b0b26199413a8d03036622a60e281c10af1078e27c8bb918fe078c2c4825d03ce290467041e390be2ee40f14341850206fc18c41e3800e00140f1820b055235ac14081a10251078e63f84f9000e04ac0f1858706762164418883f10b61f945d1898f115224220f1c59319c20d0414581e29a23311c0f1c1e300312ee600284911772113a687cd6710bd337642f857b1ab529865308a6a988315ec6904b8180b60cac196850d0a1200a469b818d170214342c6832b086a0014620852d0f2610d4002844f017a2ee407a4c418a0e14342c684f918821e4e3c984be98832c54248844f0a82191466e885f0b0a16342bd8c8b188133765a98bb898cb11fc241881c9747208424188309703016c286850900520cac0c68b15065a34dc2c285070b1e163427c857b170214bc69081eb0c9617a442f8c8917452e061958435097e2c542c285070a1a163c2c684f9065a15ec332827510be31946448b810f6e2f0c436c6930bee21b264dcc9b0ff53196284831d03d600a2620cd1b0d2530e65bf8280967b078c681828095e70aac0f149e78d2e21b44c78a7283c705ec0f149399272203a4b6c41712d9056e0bd815b036521b649c8812821b10d45748b3d1a6e00a202dcaf31a2e21b44f38c410516016c25c8cd1187223141d183d1190e0adc6878ccf195621746888ca880b71a1c68b8c4115e6279c55684bf04ee09d404c8ae910da) (q (ReplayFast.packedGroup 6 0x5b40b78101186e04b419081af14a5238e41889571042217c3e6841705ba0d745c6426b83e605b40b7810102a2073c0e6864d0a6a0c7a00fc8e1003e09aa466c6d9015d22de128805110df2c1405747f5882e2bd43ecca890f691d8e0d680188d9300d405b805c8c2b07f432d88b70459168602b8670895b16043e6403f807e001421b83bd09810e660d78688872702e405f8335097a0fac29e405780ae0e4c26d89870d0e36940d8848f14420b242f180b9017e12f429e83b70732104a247c98709b6253447788c707b6351c4c644598d9210fa1c9c05705fb136c4c38687153a0f541ed8d471bc108d64a58259129a0afc49288a1033b06bc615819d045508be16288a1189d07ee6668d1e833b00dc02e405780ae215a0b4c19d0f8a1f243e88545020b2b5c4984057820a015c26b848f072614f447880d71635041602b842909ae0e3c58d8b0715d1015e30a810500ae10bc0fd405780ae0414667861502d221742c88bed10b620c43e6883f082e0c1c42c86d10b5905a642e861500ae2fb40828ccf0af6216c41887fb10421f9441f835d052a105c4dd88590da2203c121806d070104161178591020a015c667861502d22fb42bd885b02fb1fec418882110be20fc039841705ba11f41ae8d350f6e008411a4169885e12ec25c8bb319ad041608284c30c2a32ac6428057199e35942c887f5106221743fd82fd040232dc558410f8ff6042e61787e4820b130c02b8615045e042c12e822f172a185402b84c30b22042c0f6810f020a155c3398533001e0c8418f8763039a0542085c0730215047e43785ef10e501ce039885a8217333c08541058b2218545ca81ed0cca19cc299800f06420c7c0d88763194204140a8410f972a130c667865f0cc610dc21a8ded095a00242f4811f1a5205f40d581b10c5a32e418c810b90ba1f643d288e511790416087810513e2042c2dd83f702d20714316444b87c2179a117c61500ae3572111c83b13122122039c5ef10bd015e11180730c2a015c2ef80a180b60e3a02bc25b0b2210a430a8057160e347402d84b9068a179c2258c2a80af164422c825b085216840508d5f1522083c02b822f09c502863ac80a106f5088e03986150b26124c11188cd122a1a9435083b317c1233621487b3119a016c1a383430bce06c40d789b30011233621487b309261134228805700122bf435245ad9aa21fea111c0730af6088c68782590b5922f669a885e8b5b01cc30a8593092619ca111c6150b2610a4111805b068e0d0c2f381b1035e26cc6af42238c2a164c249842908a2015c3d980090f52088c339438f8852135c1a6c4910899098e03c804280e7098c3fd80730b221fd2039c615069a217c2bd80731aa50d36217861503f71a9447186a116ae2f9c46640738b2610bc246847106ca0da451f838f18fa1ecc3328bdf00e6053466585ad0b660d3417b81d303f61d960d381a90461098e42e8c7f0c2a15ec3b285df190a016c45e87fb10b620c442c883f10be37e420b89d10b222084641847d06ba1dbc01089bb04c627a24e8c57b1aa522f658a86a11bd22f8446a8df507e20fdc45e825b0ce60ecc2ae8dcb003226340f68533064122f62c9849518991d9663f861510b620c43fd883f082e1d9458a86d1059e203c14782030e521f342c8882106ba01b412589d08ecb20fc20b87fb0c2a216c2bd885f0bde1d942c8882108fa0d740108d3505ba080c3db82358e9e268445e8461046a159a3b2c61510b61fec2c987cd0ffa1d924d8c9b10cf51ff624a89148da31a9435082ed05de1b4230ac8570c2a24ec42f87fd193d11662448458993f16343fa87fb106220fc20b858d10420d742c787cd05ba2e3609d8981944e01b41268db90ea906760ce87c88c2b18542c78cdc8ffb10a426b88f1092229ac64f844e8feb122c22cc42f122611c45d98bde847f115c6428c7f13021ff411f87c5104a206c3f98417171a2a8a11fc9310ede1ddc3b9871d0f721a7411f84171be61cea11fc7f51a36080c11f84590d991ff66fb8dfb0ffa17dc20b835d1bde1f42604cc090fdd37ee41285f7105537e6640885e9bef20d42fb883a9beb009400a84d90756263230ac58f0af61a9445f86a10bd2185401482ef10ae32143fd8d830eee1c746e64df384061fea471c6a111c61a926f8c35d137537be1018ad71685238e4718be097bf12e45ef84c09bdb197c2568c790f2131a6101828f17420b446344d25901226b43ed43bd87ee0ef265bc417107d0ece0128cb68143009400283b301421302039c38f1a4a01cc0144d259a4a00226f5c3fb07ee36526f4c025004618a246bcb9511ae12e2471c3fb11c529b62a28a6c9bcf0edc3ab4de5876e1e426f1c7fb19bf0a3c4074c79876231e258dccdf1635378600a83e11319377e41c88470f761fb26eec7f111762d0a6edc2f31b16002264fc0d7193d376606d82f49baf0f4c2604b1b91fa327c58d496594ba259254ac28f0f4e1c845d082690b7e2a526eac82110ae20c44b6883e9ba70094013861305ea1a9a6e8c20304d5373e4078ba10ff52d5e28d80e501c22d5c2604dcd8f9a1fc44074b57871e2d5a6e5c50b09ba03cc29e4dc985e229ec0044ceb99d619f2086c555077204324f7c65f013e27bc5cb49f18aae16dc2da810f13e1371e2db86610511168600985a08eb310d43ac4dc5911a) (ReplayFast.packedGroup 6 0x26742d040ff8e861e9c39d89c50c29007e0b3811f0ff6142c28484f9003e215c61b86591062217c07f810b03cf195c41f885b104211f44ea410b801e085c42e883f10420a544b6874d0e122bfc20e87cc81ff085c24a88270096042c42e404b84ba2ae200fc6590a16142427c8217003e136c4c38687051606c451082c9017e03fc025883310ce20443fa8d4c8097196442f88310096104c2a0847b0a06195c42d89d5104103fe5d88c848097217c0f38073101e1a643db870b1889007e32c86510a16142428684f9092e007c025802910ce204443281b51a921be45f98697099e13443da87a70e42238414c86cb0e0203fa025c49709f2142c00f804b10be2b0441f88210d2e0d0646f896c8097125c27c850b003e0d0442f8d4d0f6e1ed438587a70e4215242a386590ca2085c42e8ac1101e1e5414a862511c2133c0254341892a163433b885f04821964328885d101e1ffc38b80b181622c4208fc8570ff6059c28584f90402047c26d86870d160d0447789fb07b620c4415883f082e1b6c381896d104120ae24a854108370c54339434189b61a2c145841b0681140e1008849101620ac42243418a0608041a08ad1082e324c405882b8bde1a643fac7b70e1611521a0c5030cd6080436a873b0e0e1ed410087f513e20d042f7869c8a07202441d883705a617bc34e87b70e2e140a20dc4db0d16085c34381b1059202fc10085d113f620c40f3883f082e1b6c39d87030f6a25b4403882b1bf61a620f3c495122d047e10081670a16142428684f9042e336420d883103ce211c43984170db61cec38187b512da20a4413811f1a461a72413c58d0fb1079e10b850d0a12142c27c841b106233644a181e718a2164441f847f104d079e628825d0cee14b424a800f0052079c18f891b02d9209e100841713320d7441389d71055314614a8201042e0074568890719f9250e10b841b10623364100883f082e1b6c381896d128631362c6882092871f6420b847f0db61c0c6ea47d9892a10444ef843d801a2e1220ec58f03e709740f989de8837085c66c8201092e007c3ec88491016211c37c82d3051a133c2688af50f6e1ed438586d90f4e1c8420e841b087a2384134821f0d8e03e400047f588aa20623ecc4170402085c3fa86db0daa1cec38187a50f6a25b467580290b7e31343ec858d0822250a626c80715ea20aa622c455101d29360f48a4c803f085c66c8201101220ec41c828d0df20b4c5f98af507961ed43d38721003d30de5698c8497c70bb45f14bd185da319a3ecc85f0fb235323fac66b102e211c3fa8872949b163c32446f18cd62f42247c48f1295012e33586c30d8e1ab4378804b0436087c127811a93af17bc4eb402f85ba00ba45bc29f116d099e2e0826680fb19ac03e48eb83fe23aa342c685149916662bf85989647155459149c38cd6270a182c33506090b161628a23189d30ce30b86a10a16153c28a86a301d2246c2bc8029039216f465083d5182d22de33388b68d5319a435449e78d22279a49bc09f126d30ae66a8d388c2b195430a4c1d8026369a431c66910c5303666c8d3284db124413648eb8cd623aa5efc52f1b692f4e1278d908ac7082c2b14b8d842233ea16fc4d905bd2dde2a98c96912b062c62246858d0a22525acc01718650d5e2c083568ec3082c3b044558cd611520f1c2e703c51896334862496af005c6894a7581d229d2591c65f1a012c6e1088ca48273151409c4b058cce30323d1c0070f452bf61008bd292f707fc4bd4ad7802636ca4b6c47d12d92a4630f8dc89513145c5b54a5395fa17e2457c0e9115d28fe1068c50860b06c41824a29885230724f8c2611afd05f6283817c93d313846d549d18cbe34f2235c3f908d526ce13a8d42929f035c6a2439386562d6219ac1b116ed059e02b8167066a0e4c56984db05fa261c3438a210bae02e405f866f097a14f424a83b70825253638b85a091ef0cdc2ac4503905a168440443c787aa178a1c9c1670703136c17e89870d0e06c42478a2107260b22111c2230fdd0cd60b3833509b62ec219ac167129e08bc26d89870d0e288448880bf017214f42058334854b01b441642a392461eea008c3c7002100c6036824708fe17bc20b857d13aa0d741c081050a06289c15182a50a8e15243a6875500621d0c5d586c291d7014412388f68fff0b4c147872f0f561edc1818ba10d2a07542df88ea8da314f43ff84bc8d530b4c4a645ad87661aa20b3c85d00ae23ec0b3417d885e122c239838d17e9059e0b38c7f00ae16b442b87fb136620fc410835d10b615f441884170ff6080c0be89bb0da221624d9c495136619dc42f825904ba042a4d9c4950cee2c545b582ed19ce102401445ad9062215c41f84170b5a203c3fd82031936092c498402f8e2e080c51986d904d200bc07f813f180516b60b3885b10ae015c33b8241101e1fec2d682031936096c3f288b312fb1c5c591494d851e080445b45a18406092c4be416780ae1684120883102ce2c7c12c88fb17da1fec41f87e5104201b414a838082cf015c47d87fb10ae31fc2d0883100ae203c1688203048220fc20b893108fe01b445987150e361cec3818c8508c224ec1ae8167104124c624a882106ba28a20b3c4110a7e14dc0608b9501ea009401181670c9e19342ea862e91c719dc24a800f04d6238c42b41f383e6))) (q (q (ReplayFast.packedGroup 6 0x2542ea8b9511ae14ec6cc8415051619c41208930812b00bc2b18503005e163c5b9866f0ce2090404a81ef02c205745ca88d7116a335453a865f0cc6079c08940958a060d2c04882cf013a19243278531097629d404a84150cc60a1c1458931926220ec42488eb0fdd24c631688311262202c60187e09263339c45bc931102222dc3f3462d908e20e447587ec8ac70274012858f1b16333403b862f01d619bc29985351a8e29541ea86468243070c326406f8a7a316c07a84bb017e295a018c8b5030a05ec4e2402f8062007e00f802f0fca01bc3fd403180621424286812106f613e4014883105ce078c41f841716621d343a187e51386264419d828b198206243ac8a45061f2e5c0044261817a0c82090c03109f220c442f883f082e01f66cb87b70e9e2cc2018c4970c2a20c442e807d10be18b413081210b26237401841218c5a125c30a883110ba01f442f826104ba00c410587690552049411681210ac500c642b883f082e31fc187882110b607fc018430f99e21f743f0877506ba2b7203ec62d0c2a01f442e84c309b22e546238a93061e0ba41738029131e197c2ab8cfa931f0b3c63f8cff1bca16fc2f48d8f10bd0c3e5ca8a93148a35ac67d407d8c2a20c431688b50bf20024108898f059e0ba41738029076e12f403d827107e214f418786c9045a20fc03e87e4931f22d42fc800918fe20c442e8d8d148a16fc14582a9131e1eac33e498f8e161f94378c1ff0de1250e5ca80cc91ef0ee42fc8b95066a341a316c62d0c2a31fc42e89ef1956217c66e8ca90cf60a2c2618ac9131e23dc4a188a491ef082c45a84bb097202645cf8665020e23da4f7cc7f10ba27bc32f8663086a10dc004818b19ae2c9c17d85bd112a12dc63b4cd7886e10d44aa8a7b148a12dc2f4828b1ad216fc42f867d0f4a239434a8ac985ae203a4f7cc7f10ba2bb467d8213013e362c45a8665059e130c4f788cd0516335c022804300c6217c33f87ab0f4a1c5c47287e512ea2b2434a4cfb801215541dc85f909b20d3c3c887591bd60dea675c6950f6a1e9c3f28885101d236646c8694931f236434a87b70f6a26843d3898f19de2214678462d8c2a027463f885d0c5a1e7c642885f11b23374654867b0516130c45a8cd5097629541d684150cc600540048283050e040c1678b9f0d2a1edc36c8ce783fe1f9266ec7ab0f4a2684472898f128323644a04cb9813a32e466a462d804a008c31686150a06333466e8ded09b213745ca8aed030600245cb893716fe018266ec503013a22d464e84bb14ea079c3318895050d335e4078c7f0fca20a60ff824310f91f56423886510520c043ea4ccd8a0602746c589550011140e01180250a0532e629c83cf14a9185626d89870c2a2f7415c889d07b6231c29e8cd501e927b6404883913da1f7a65bc0150026179a652c9a11355328e6fb8832964b2c9463b4c9f891a10bc238847306d20d94576842f0012332c6cd82e7126d325e576800899270ba4173802898fb1fb40ff87ed135b091c4d646858d0a2f7228ec29f101d11be217820b0cca2bb4004809f119a147423780290086089c63bcdbb050d31463278647038a07d25f5c33706662faa413c8270b7130de3d288e510d92fae2178cd709811ece3d98665119a0022576c21115d921b64368bc30d2d2ae6217847108e62ae41b48bea952310bc238847317662a42601c1ff116d2fe66e687fa97e708e40688d2e97d717cc5c2c4c117d612ea4bac24312e92c960618060957310bc2388473065e2a462f984c0950b06b40974a21885e11c45d984b893f7164433742cd83620b323ffc1b10ffd139e2738614934f269c34a487d90fa19fa4ebc1a1050124062c78900914f0edc45349c59b1200224ccc2070001250e51f891790ae216c42f87cd0afe268a471c20b0aae062c4648c770c1200a404e82871b822dfa466c09f0cbe27bc41384c09193182c0c48c76917f068409481ad172d20ae5498008904f0ec45bf47ff8bce112c464455f8bd6157a2b1c6c90ac51db61ae8b4281ff199c07f455f8afe166420ec76d1325033e20e80cf0abe00a20c7c891031d1fd604c8288816307fc12180b1047d1e5629082f30d491bee3e3824f1a3607fc58846f99342360a30ac6871b261a2220ec41d0426027c592455f813a255401185211bb6140e1dc832c883b187c0c48a910aaa0ee42de42c98bd229ea11fc1ff05ae090c46642358aaa2e92117c3b71b3e25920f3c3b903160022038ca17117e01c4290802880e3285c65186a480df059c28685090a1613e4117802910ae06d411a825910be20fc4188c7f082e01bc0f382c880df105c24a804b0cee15ec16488d30a921edc3e680730e2e1d3c4d0813b083a159c038806e845f215c41f81670a1208bc285885f046a09640b3850b0a12143401482dd11c607ac2bd858f047e2fe45e284cf8aba0c82017c02f0ff508be2c6822e883b195c232855f180508be24a84110cee2dec5c2402f90ae1f940b3850b09f220c4017822f09b61a1c34582c714622a741ed885f11b220fc4f8869d0f6e1d3c4b68821092a1d4a017c83f02ce142c63f883109f2125c20b841d0cb2203c42e885f051e1be45f982d315ea133c26887b70f6a1e9c39088e10d861b9c37d802e883b20c40b3850b09f231fc42f84170593080c542411f84b61644338410b8e96) (ReplayFast.packedGroup 6 0x1bc0b4857b045e34c46c58077146e00a412986e5149a07cc623828103fa20c46428821107e215c6fc897683e7005c26c81f284a7102c129805b172a362429e837901e60ffc00c422f978a30ec33086631a6208bc666802882d32dcc6988d8b02d201dc51b80290816193432381f1172a17940f9cd89075627ba0b4cd31199a00a420589c50c8d02562c7800f03e5024612e826b13bd01be0178095012201bc305823f1acd01be017809100de02540b481c9038614741878c408a572dfc138833507aa12f2187c8c911c62f142aa8b7f061d1476528864916fe302c5cb80130bed05a6013837b02d215ec0cf8d2082d312b45bf840f02d112b610589c10502026404f81a1173d05a66b3802706f6193432381bf02d208fe41089a3032b12b442b406f812200bc5b98c7f00de182c642885d10be08fc418406f812202540178b7318fe01bc27c8195059e070c0e4885d10be24c42bd86970f6e1ed438b87a70a3a14ac64485b70a8608fa295c83310121bec3ef451d8b7e32ca0fac697127a19f20cac06f09f20244013837b005e065429581f50cdd065603784f90122009c1bd802f16e606540fac57b033e217c645886c833f06245e2816917e2371c04f819e832b193432381bf03ca05a437285e5059a0f541ef8281172e198433182111b2905a62e98a5d069e02645cd819e80df024404a802f16e631fc0b4857b00de0b3c0e4885d10be065465386411346009c1bd80231a561d642db80090a8622d42988673048208fc41988090fbe25f437d419590be14740ca406f82d215ec048802706f602540178d8b00de329c0cf8d2080df008c0378b9502f6079432581d3066a07d20b4c091004e0dec04a802f16e631fc42e885f02d2103c1a7862f0386073432488cb131e20c2465ca5d0baa232c26e84370199263e642823e9197008c01387590baa00240978557163518be0b4840f16e618bc415c5310cdd18be0188991013200640f2864903a60b340faca4b0299067e53d8759001105a6011864d038607945ca806e812302540178d31012205a4105819f0c7e07d417d8d8b00de136426e8b7f13ae34da0fac63900b618fc01281e906f618bc06d88e3178a1d6429e8b7f00122a4c5ca419f805e02540b48d310122067c207840b0c8200a45bf820b013a263c14384dd172a06840c18731173d067e105819f03ea0bec6c581ef00de192c26c84dd172a17de0d78d3683eb082c01281f501b614f429f84d909ba2e5433687311a6e048c53041f5813a082c0f789c111220a2432582b3172a232c66a419f91c62f144e28b7f0c962c4c41581f482d300bc698809102d2067c31f863905f6009406d862f0a7a140c26e8b9500c2367457689370011067e0b4802f012a34c4048857b05f6217c04e80db14aa14f42fb8b95035606a40cf82870cc216dc4d14a55812a00bc5b98d310122217c0b482fb01ca02742bd840f0c82263c2618b951346217463f81830b6e150c3308b23050e0114145823f101220a43ef423f907e203c3f28417047d263e04e88b519aa295425d81e70cbe16da2fbc85f0af6192c28ec9c5134505a601780951a6202442bd816903d2217c0148609134505a60178b73012a34c4048857b18fe217442f85f70a3a07d40d58645035207bc0cf81fd125605a22fbc095013a263c0fa81a9033e0a1228ec51d081600a228ec85d1a6231fc32589c50dca0b34526828103fa05a603784c30fca05a4640851d137d05a65e18d7b0bee05a45e9880e949b29644658007005227be1bc8d16938b307452e498f812a00bc6988d8b013a333412f807701d619cc29a85331a8e192c1ea8a5492ef105c0824091812a00bc5b98977131e0bec012809d138a18bc28188e3069629d40048091172a2dfc54949c5841631742078b7f050e2ff40d28b951b3217924c7c02f12ee082c04a8b731b1607bc4c781e90052102c532860900de1b945ca805d16ad263e1058a510c922dfc68a85e50dca06bc5cf4977812a097c33841ef83ea067c0d4828083d30094666862e812b00bc2c7800f012a1424286802903d207bc12d867702da14ac0e7864c83df00bc2c780950a12143401481e9001e07bc59389318c9a22de295866e83df07a428685090b1e2dcc337852b0c9a193c5ce856302d608440b7c1af02590256017858f001e025401181e9116e096c0b6816f18e6050c0928d8b03dd230e5ca8d88916f00bc04a81e90046163c0078b73116e0b3c5938c73149a29440b5816d035e09045ca80190bca02640668d99082a0a2c498866e916f00bc04a81e90046009c2c7800f16e619bc33882411186026462d88b714ba0b344bb8b9d0c7605ac0d78b9492ef31fc326853100620a040e981fd026220c4642883f082e1cec38a8976916f07a401180270b1e003c526860b173a158c0b581fd022a217c642883f106231fc20b86d50e0e31f469282d7116d230e4c78991172a0cd446149918062306c25d498f83d2163c526864f0396158c29888c50509158e011802703962e74144828102d602641ca4095805e286c04a41ef972a271204ac02f0b1e003c5b9809505f600a4205806f09ba2e540f78a65034a06bc166816b178e0a0204ac02f0b1e009404e856301b60254317816111ae14f4323864d03562e5246bc40f0a6229520b0c58f0cdd0256017856301b60b3c04e858f16e6)) (q (ReplayFast.packedGroup 6 0x49431589910062274404c84b705020f8c3b141e783ce29ea0fac36103cf186c014416785ae269a093c573029204246bc8028824b15e41b081091af1044642c85ed10bd03362ba8b9d0ae101f61ba88d1001101c621a800719a101ae1fb83f30ae1017e2b983fb0ae900fe00f850b02ce2c541798abb007e125446084090a6e14fc26e80f4807f007c285816700e2007c28581670c2a31fc35085e9162a0bcc55d817d00be230430e83f707e2321465586d1101e217426184d909ba2e5442d803f1a6e04940ca830f0f161eac4c989c90fa1017e63f850b0d420bcc16788c10c3a0fdc1f88cab0bbe1b44407885d098613745ca87e501ea0a7c29f868308f61eac3d787450e161afc125806b00be130420a888e80bf0b3c13e827100bd01ae15289ec80bf0c0c0ea81b3022a26da017c01709b2033200fc01f0a0e122c0b3802f1522327c55c402f803e141c0b3842f09162fd402f802f04161994199806b1216245c10587b280d7141c0b3820b085e2fd42458a211766136426e8b9509822dfc04f8ce3173d017e283848b141e2a42017c01f0a0e059c217848b08e62fd441887e5005e0da41b2805f133600241088665022231d403a405f80c610bc57680091996366c109809f126e091c0ff82cf18ee08e414587150e121bc2017c01f0a0e059c30a848b1442130c0178cd910ba217c564807c805f007c2838167085e2fd45d984c1013e122c5108b9506da1854576800917d622342de85bf0bd2217442f8ac919d5007e00f802f00d6017c2c687d90a122c7a02fc06b005e1254025805f04161da41548259045a0684364828680bf01ac017849500be0ba417380290a12102465a4121892a012c21e405f83ce1434035802f092a012c34285090052049c2ef8cab0fca19bc02d8121001a130c0fa82110426340c02f800903f23444079899483eb14240fa8a6f06fa2e920facbdf073610346238db1037e0a020f3c06b005e12546e18c4700961a146c581270bbe32ac3f2866f175a048403b84c3146e14dc204802900622cf2093c06b005e12540258685024e079c2848029031207d42df809109f21f9441886730482003409084c3045e1984331821100120ee425f85bd04ea071418e80ed04a60d445ef833b107e11fc20b86c11385094e3f2883f00da11fc028841708ca18dc5a6422f987608d420683df15b107d60488d8d1b89079e017806b092a012c34287e51b16370c6238c3b148a00242fc89c7098616fc090c83119b2217441f82a30cf501ae0178495121e01aa086cb2702420bea035c06b04a6043448b84e703ce07d45bf85e700262a4c2fb41f589b20ec466a8b93164e0bec03d81c9001215542de41e78416079c2ab85550012027c46685090a1a00a459381c9104e31da0f3cca119fe08bc6d082fb172a10dc0f38cd4821b094c03584ad05160ad45bf82b118fe245c26c885d07622e4c08685bf10be2b240fa867d09f21e946c488e500120b2434a410d87622e4c6d1810d0011094e035811f005d08be6508cff05f62e5428680cc83f310341d683e283eb2b240fa406b80d60b3c0178497045e00440b48cb106f106d628680db197105a641d884910321fbc14f88ea80fb23643da87a71a3219ec67b89d91a1501be63b8b9718210046423883910e6205c3f682b90c4e11fc14e829b0e2a1d0c6ef8011181901ae01789fd03f208bc418806b10ba217c564883f082e0c4427c806f11b21edc38b86270fc901ae017822f106207e40da89fd10be20fc20b807d190a094c564806d08fe23643db87b50e9e1b643d38b3700d60f94230820502d221fc1af86ae84a7205c3f6894103fe2a0a03ec02f1062217c41f84170b22094c27c807c84a700bc1178d8b03f206244fe8495107e0de41458a45050200240fe85f9138e19d426185bf0482094c40b8ddf139a27ca1bcc83f10622b241b1c8eb0fc90c4642e8d970f6e1c5c407885701621f92037c1891b1601bc5228281001219841dc85f9138e16f426185bf0bd2363a037cd8b031201bc5ca83351ad6223464b406f9b1617e4462800900de155c53c8a7a83f327f4017822f062216440a7885d10be2b240fc891686232d2401742b9902e0b5c3164253907e2b2433d8b01116507e60fc8127005214246c58253042229140c5855700de044a129c4090a12002409583630aaa17e43c788f709862e542f4818303661a542df893e845f125426d868b05722274206875283d3105c59841698fce218c43041278a1a3332048c213124d01be09387f5072900be00f802f00de05a4105876905520964116800f0d920a1c0d0858f012105a6037802f16e633640b482e905ce02540148d311062102c0f48609138a094c0cf41e9832a08ba0cfc40b0a1219340f88311172a14f20b4c02f16e633640378169012a20c40cf85e90c160de40cac1951041067e017806f02d2009c5b9883106f633640f4857b033e08be42f8c8106f107a60f58a510c9a36c429a866e82d300bc5b98cd902d217a469881e900521824117857b10620de64108c85107e215c3f2841703fe0412117c02f02d201bc04a8d3103d200a43048c8507ee102c2f481f314ca16fc117885906f21df42cf81710502198c25c82df0cdd0de6642830f934209ae41f882110ae1db43e6422f94be0c5433841f383e22e5429e83170ce105a60178b7319b2) (ReplayFast.packedGroup 6 0x636014818505120c3c0e8858702d30dd453b4163914a055601f802f00220554520806f9682186c0c485bd096a0ee43ff806e82ab0784008406180c219f20a2ccb10cfd048e44d8101831e0a22035c1c5038215ca030c7a511ca242202fc1c7039615ca017c011007e009c6bb83f907fa15c42c4802f17961992017c027004a198c45284b3174d004601f80110a9e154c2a886610cbe00bc481805f007e00940af8009013e22d445f84dd0ed20184131402f807e00442a7865f005e017e1888420805f00fc00885530aa20094013800905f6362a008c03f002200bc2c2860f081601ac326864703562e5429e84bd03e6316a017c03f002200bc30a8155000e058c217814500be34242ef8101059e05a40c681ad0ed2040c0918c0a835b216c42f8ac30d2a1edc0bfc7170fca05ee313883e82d3084426c8b95095e311c199410182020634623817e820335ac5ca405f8422001c01f805f0ce219bc0808109092a0d2c2ef816906120c340d98287172a02640c6801882d3017c080806b171a2e54117414582c60554003803f002200bc01380250c2a05142c48d090bbe05a40bd818d16fe0bec256418d8756101a0bdc03f00220094013815502c605a430a802f028a177c0038d090b0e162410882fb02f605fc542811304ee12f41f983f70af105fe1088281050605fc04c84b7080e00620bdc17b149505a65ca82fb1ad505160b181550422001c01f8011005e009c012861500be01ac0a2810905f60a2452584af0bbe05a41a5817b080e2dfa0bdc953051631fc655885d0222079a0b4c49506d600341ce416386fa05520afc37317e9055601f8011114a00bc30a81550bbe016c14d8d0482ab00fc00888a5004e017c03584b90982136404f800906de0ce42b883f102960d3c24a839f02be19d20a3c83119ce3112017c379076e18646f388a5172a12e2008c03f005e16140a380110006001c108895f005202745c2842f0ce219bc24a88d700fa0dd42ba8109050e0a2418480db04be14f426c8b7e802300fc01781470b0a22941888009053a230c26c8011188e07c40aa802905d2251c51b4011807e00bc2c28147114a0c4400488c3053a0554196832f002105562c281e510562542008c03f005e1614452814706220a7426181f50c2a35c424b8571019a17a404e866f0a66004403b80eb059e05a466c8cb1137d051e2c286050e7e00c44a188c3085e058a018c1830baa16da017c03f005e051c003818d085e00c4481817b0b0e0dd40d680291aea078c5428154835b0844003800300460ba4315812482f7073c0b1c66f092a0dd2018c18d085e051c1088007005e00fc0b1858706ea00c40aa8d75004602743158287021215e20aac2110202040c1118578806306342178147000e00fc0b1858706ea00bc30a85890422000c0188d75004618ac09282cf10ba05545bf8a1f09b206d2018c28b031a10bc0a38007007e058c2c383750c2a00bc2ef8cab18fe15ec0018101035a15e45ca85e9060600c4200885d0cfa1eb43d2878d11ca18cc4388a7302f5058e0a38211005e00fc0b182b91aea008c04e862b050e04242b942b984220404081857304470c0c1404163831a00fc2178147000e00bc0e78375092a19d4001861502c62dfc159822516f613642068d751856280c1d041638422058c5428d75004618ac09382cf10ba0556088815482c708440a28c130c56071453c830302c6158a0c6c37d028d05ee0888694828f229430a802f007e051c2ef85891ae20c440958009031a230c57982ab005202740bd41f598c22fd20c6c615007e00bc1888009028e16246b8812b0bbe32ac63f857b03ea199442e817b013a09fc014818d09862e5433d81b30f5e075435f822314e61fac40a87d304922b7a111c67b0f5a1e340888634831b362425c81b3065e22a20bdc311001216246b8812b0c2a177c26084bb065e2e540c6817b1a1a0a120fac615007e35c40178cab18fe16242bd828b0cca2314261885d0cfe1eb43c6811102aa34ec5394147805e185401f88a5039e35c41888c6100120a74197836709b22e5419684c100460c3c0a385df03ea2bcc62386fd025507d630a85df007e15cc0e285e9172a05ec26188a51ae2125c0fa8281036607f408a812b001e05b4120822319620046439881705ae0042111ccd904460ae433f89bf0f561c2c16b8d2483eb008c0fa414782f6008c6b881c1028e177c09581b303eb26cc33241e782aa29cc0ef8a34805f00fc0178003000e0e6c2c381f9085e0dd40fa803f005e0e6c0fc842f0b12079c0c58211013a0a1c14588950ade0d8c089852b056236fa1cdc03f005e079c0c58211073610bc187809d050e0a2c1b1852b1b462dfa0aac7e5101e217c0aa87cc86c70b3c4188363107d079e66681e687370df4017c8a5007e1854017894307360f9445a8a9300520cd45a043e580120ee4014861b0f210e6e28188988623027c18888b4872b0054533415582aa1a521bcc3b706f10df61088c87007d0de630c807a86db009c01282fa86bf084427288a1113a0cce0bf82868623375c398430f819a246c46a85728607074431542c98b3a1dfc34a42a3886e36b214ec4b909760274066832f00110a6e1b7888284a7240c342422f80be292c62383e307e20fb42b841f98422321a0e7c5750ae2073c3154031807e226c004834b0cca))))) (q (q (q (ReplayFast.packedGroup 6 0xde41bec489084e0df20dfc489084e06fc55486730b12096c019837906fb117435c43798912109c1bc80e7804a039c4948a5a86f3309403a844f000a13cc1a4436b8b1e2aa2019c42708a2318c01980050d72352c23a43678d1617645114125890204921b1c50f13d50d563448687056e288a1a7c29f10dd0d2e08888bc85371984331833884c7329c19c83cf07d60efa0fac419082e20f20f1c3f107fa14fa0dac42b085905f615f868882db1a24343812789de2a72092c57d03e9033e12882d713e61c5c057406f819e142c037803f036a0a6c0b640cf819e2c5403780910a1600fc1a5834f0d4217a416781b518660e044f1817d18fe32ac0f1865f086a10dc338866f04821254092837512a615d4098880f17420d543d58717024d078e03780910a1600fc61980cf162a0a6c3a886a1036a2e1413180070aa215d40a5898b03c5033e037850b007e278c067885a86bf203c1aac4790f99033e037803f18660244285838113c61a842f4857b0b1231fc65580cf0f1234ea1a7c06f01221fea1a5c50b00de00fc0488c3307022172199c5d50f321922196c4a71b6d0c962e385c90d8d0c466768766861f16244c5430d99ea2e7a181c32f06e90b96381846085ab07742e28634857322ec2cc41938d16064c343426384c6130214ec17b0fc9098e1f9832f1709088e2ce8779195105ee64d817a842b2c2c59c8c0683eb0d740368a2706aa1e1c32b865b084617c42b288b305aa22e20f3c6ef10fd06b64308843104a1db43e8419394620c92092c42110ee0022067ccab0f4e373c42e406f80de124c54681f480df01bc28d807d8d720e3452d406f83ea06b4214806f0a9e185c06781250a3e148403e80291986056c0f385b6824b185c2a78c6b053a294c1ba81930ae22ddc0e682e480fb01bc06781f5085222b430b854f0a3e14843c1812508a6349c01b8aea80df07d40d6806f057201bc1c7895d03ea10a4188807d0446347400280070aa219943d1825b042901f61c7831100de2c1c0fa81ad0a3e1484661830d1aaa00a4311826280df07d41818919071e2c1c0fa842906220c3c03e8d1d0aa201bc196430f871e0c4421481f503f22c1c28f852119860c345c9830e8623016c51785de861f3164066430d89be13845c885df00b60332181c1f5071e2c1c4ae866d088e06d43ca8b931986108406642b98b0a18343378263836a1a84351852105ea0734131830e85471624337429d8c4216b214dc6230d4109de2a8866484c715dc2a8846a84a71624338422f853e20a2111c3291a3908462268b071aa90756249890a819f033c10881d483eb07540fa80cf0423084445786a08423187446041f58922142c02b866e83e72c1c2dc81e7960e2e3c2de41d58852075428f86a107ee135c25c41e5831a196c18041e385ea1a7c07084c1170a0014003833713b90786408880b100e06343e141d58852135c1c7850b1989072e51789e8838b10a42708c6d0d1628bc5b18452837f124c4fd41b58a3e24720b6c16d005106ce334887c835b135c248850b162a1c9c4ae418f831a0d7432b8a26831b0d7409d824d00da2f245a1416d8a422daa0b1c61b16dd055601f816300b5051e63f84d513f904ae30d85bc824f2a044004091805e1e540484125800e00a41ba862314ed04360a387e4812300bc048851f007e00a404fc6231429024601f802f00fa2474014407d85e2303a037c62106de15c2030c91d118100be01f8011005e15442a9854f00c20274074806e80c300fc03085850022024403e8d30812300fc00880610b0a22dc284810d013e00a404881bf12a1027e01f8421005d0186030803f005e154c330865f0022141c284890300f2108404f88bf0052010c3b48b2480c30044284803f005e1984210809f005231dc008803f005e153c27c828b024a31fc655806110b9049626d889d0247231c5c9409985f60402037c023024500be017803f00de16140088109148201f630881eb12a229442978db080df0044286801100de12cc21784350cc600fc284818d114901be017807d15a6004401f806f01320de40144099807e0044017807d15a60264037802915a601bc2c4814b1aed0266084806f005101f60178011007e01f41298bdd05ce12ac0148b8106be0fe4172810880fb004401f807d0cc610d421b842f09660024284818c80fb00fc0fc803f00fa16246b8812b0bbe161c01780110a0e142401482e715e60264004837502b6024204ccb95005e00fc008850900520b9c03e85df00b632ac2bd84f9024a0cbc25f809900320f8c297866513660c7442d81d510b21ec442f412585ce056c19c84b5075a12a203ec011007e0424014830f00be01f43318d6c80fb00fc0088109061e00a402f809100d603340178d71024a001c1088d7502920a2414084ab096a311c2ef8a8504ba05b41c4850700f9049601f801102120c3c014805f012201ac066802f00120cbc092831d0a5a19ba092c02f188e136425f82750cc900be01f802f002214342c2810900521844035893082130fe41fe8570805f004401f802f054604240038211190e28ec259818d004603a44aa862b024e2af409241098546228c08480110a1a0a8c33281550011058e1ef8cd282ab136c4c3889d13660eb425f4109805e004401f81550cc610d421784b302c6063401180e905122554084862b157d) (q (ReplayFast.packedGroup 6 0xe842a7866510f2062c21e444b8416009c0c48c77050207442f9844b046208b426e8aed0cca117409484650aaa122400b8a7f01220eea26ec65f086210bc237c5b70b7a0f541dd445d804e082c576866508ea04a4232855508de005c1dd8a7e8897082c63b80350d92109c3d48c96874308a4105843d0342062c11888790cca15540048ccb006a0a0c22e802901d20e84225445d804a2f9c17d443d85020a1c26e80e117ce00a2114c20b0ed20aa412c81a1045a0a0422e828705ce00a401a80b70d9217cc0518427091211d421e8228844f197c5bf8227089e0f7422844e5913a13cc5b842c78b12163c2728127858e049c1de44e588ae124401f81f508f6138642d882110ae21641ae8adb00da2cea0cec4ef03391376143828101c20bea26cc9cf190d135648f88c10d4a3124508405580aa002225cc03f106621344b784c317ba31c225bc1ff135912d6486886710321f5c3f8880489672c144918b2c8093199c20c8483165a10fc5d5804f00922cca257c43511e512b60c58dbc884b151c21244ab8aa6052453c8572893b0164246c4ed089d11e65118537058e1a1c1ed85e288cb06bc094445f8cc62d8222ec2e90501112e0748a06833b28c40ce85e284af162412b8670887b24141db8519085e12e405d86190a9e298c3ab89650bae112a21cc54f093910b6085847f107d108e12c810a881b14443534409933a0e0a203cb3f11be0e0a00ec5850b1200721fcca8917c60fce014851517c90f7e6ec83d8877f096433b43bd8d1613c455943378b72225c325833708160eea1d6c71717f1042e41f880f02161fea1d5c3b30d460ff435243a188e612345cc42b5886211ca0d2c44d089e0f7c43a4103856a1a2c0d2810300de0c36270802e834b0ad4344868b07c2082c00181a5156600643b0803516b1069600980c512e1040e15a86890d160f841058b51034a289400c830d018a040c4b843118a220c421b3c355113e0d9a1cfc7b70cb232921b7c9f70acd0da637187030102117c07684f907b10d3e1c184fb153d0c0620f84fb13a907960f286570601063e09d824503fe01b40c7899d17790a9624a82a4866319a416b824303fe0d3a152c58d12d508a61fc83691521088622883dd141907f606384f6838f30a453e41c1984615d2080c5370a7e030407a40eb892a012a04ccbe317ce2db202fc4910439010e3d4879a80230b142c2898b0022001c2a88959065e010c30285730296017c2de40438b0a262c00880070aa20264021885e813316143068573029607341ce88b70d4d01de568806f03e9010e2c2866f092223744c58011000e15444ac8043012223ec24a885d0d220bdc63f836f065e001403b8671048202642f48611005203ac0428de3080d0266348842b12b20d442b9813102960e7c1d0806b0f56337c32485bf0cf9010e2c288fb0d2219bc2488c7f0132262c00880070aa225641a880050ce2090424a88dd10ba040402185e90ae604c40a5806b14a219242df86e51a6e378c1d6867c8203161447d898b0cde12542488011000e15444ac835103ea1a4463f8099000a19c412088dd020217a42b98131029601ac52886490bca1b940d88d37173e10ac0fe8a9b081104060fa8957101e208451382d70871026600885851316001c2a88959066219c41108664808720fc32c8ac9101e1a543db871713e500462c2866f092a262c47d88dd0086004404c855317b102662c2898b11ba23ec33784950086004404c860d0bd219c41148221044a068439f8241092211ec0948959002e1d940d785430cbe0ef432782c5116e14c463f84b9020207041d582a5081a1fea0e0c287050203845934101859e0a0421540998ae215dc2a9814b176a07040d7864880870dd45278027077d00462c2866f092211ec4c588fb11ba1cfc00889590cbe19841628423012210b40e385e90c1e18441f9810101320b3c072800900860114152884b07fe1d04472869510bd0a96416883b054a20bc1c1843991be1a521f9c6c918b608c41f983350c76038c29341c78aee052c0e081cd038e294461c442d8b0a183450b814b0aed108e2c282c511ba108c30686a10d4615dc28b81cd05e9108e2c2898b002225642a18671048219bc24888fb11ba31fc1d587fb18f61036407828f10e6211c20b842287571fec2c288fb131619bc248873f11ba217c3388241081a021463f89590cbe150c211842d0aee052c01381c112a222dc5c281f5875607d4416442d8c1e184441881f5005214345c244238856080c32e86d90e3a1edc20481310aee17a41c0440d8856108c09885770bd2217c203c4070f6a0e02203c72114661fea008c5850ce20904337849111f623742a985710aea17a4306860f173a04c4203850d00221034215cacf13e234ba211c4090e2a1c846e887fa881b217c20487170f6e0e02075c50d097a14cc0754409950233cc11e44078b0a19bc2488003041a23ec21c8c8687ff2cb442e43f384622ad4158840f18a10f9634a869307870d6416b880c877f183c62e43ad873e1eaa1d5c1f514710e863f987f70f8232344c0439f8e2e1d3c1cf87f30fee3234513439f93e22a021cec06b12a10e6e2c788e6871b0df4494802518490a9e57e8d411639029e33d867f0786029c15343898e5623943978717121a2aac5f940e781ce30921c0c8871a5e1a521bcc4890066) (ReplayFast.packedGroup 6 0x163c0be84771b0e01d2107c14710be03ec3f28427106210bc00f820f101e0b5c16288790cc6197c46c8695031617a426e836d0bc1083e41887e500a2007c215820f058a0b44658826d10510b464018864858b208424180510f6e01043a28cb107fe214a161c8fb091616240d141c1804a070207ac0f5057f036c1ec40838106132445586de857317341508b0281eb0f6403480f484db131c3f188550d521fe2107c809100e120c12b417d86ee0fb40128100828f10c40a3817d041e122c1888511185a2fa41d98a1c84c319bc5908672841f083c29186a4841f083c352425790121f6c386880c841f051c43c86630cbe119c29280290d4619bc3398a7902ca097a0f3c879030e13720e0c37300ea11da0bec147035221e42c4846911a1051e2198a890ece122c2888a0b00ea145a09bc01f106e1f1c41a8307106503ee12582470fb5031e1078c6100410306043849104da19ca043c2c50182021c2c685850b1e1f943e6882110ae20c41bc818f107d030607d80870b0a163c2bd843b003e031c060813716e60b045f68c85033a1dbc42b8df91b0504de04380c70b1e0982060c0c717a2030458780288183021c06380c105de18e4352817d09f204da063c43b003e051c0e08b73058a0e2c07d80870b0a15ec0638bed09f21a8449d85e9190a20fc08288568383313404341bd85a211720a3c2c5028e031c42581bd06b2217a0dec0870b1e06a624581a384be19ca07dc1470266021c2c685850b1e051c0d1883f01f60de20d1c65b0cae107c40f87cb031a21320cecc850e7504de0638147010e16342c2858f0af61f9467387cd1042215c09d8245026e217c1c585db107e07d4418847d06ba25b41b787550bd226e20abc2cf05ba1a143fd4137810e15ec2c288570b1e1f3409d824516e60b043fd885905ba2a0445d897e818f051c04385850b1e15ec09b838b0fca1f34407885710be04ec5e982d716ca216438b8bb10ba21edc344869d018e17a451184ef034606a419b4137810e16344108157026e021c2c2858f0f9a1fec41f880f10ae0d746ee8c8509d62ec20abcb73010e16142c6858f1062208441f847d0f9a1fec4078dd510ae26743f84147810e1614500803e826f13944b14135907e042c20f884a8267212c20c8830823f0b7445940ef8fa21f144c287c8810f021c48880ef0d160b0c5b8866f189e0a2c2458491023e1c1c086411f91120a7208ec4d50d4903be04385dd0ba2256a060c6a301d21a82044c3591095021e3438689018e19bc2778019035214c4327406987b200540608c00804307042b8401f98fe27f409388590042203c00f882113fa31fc28a811f0f9a040c3fd8b4710ae0ae43f84021803e20844fe8c7f0a2a18c40ce82bf150e05f455985d909e5007e63f85150c62007c40782c10339007e00f885f18fe008427c86a10bd227f40b685bf00d220fc1bf81030ff614543298651010e215c1ae857d0ac22b743ba40878bd218c418787cd12a6264c4a6878a804327f463f883100d220fc23e837f020614543188653084619cc33882c70b2630cc0ce842c803f0dfc4fe8c7f02061454318869101de0084425801f05fa051c0b6830f09f221642df895303be1ec2010c83113fa31fc08180ef15821454034883f0ca611f4010837f09f60c0459f88570f6e1ed43de874f0e6a1dec2cd86bf13fa31fc0818ac1101e1fec28a8631061e1f344a981df010e0a2c57c408798fe27f408187fb0a2a18c432983bd10b22b142e184f10f6216fc34784c3094625a40448087151e1b1409981bc81df20c4034883f08fa27f463f81030ff6145432980ef109613ec180885704ae146c3e640ef857e261a034c9fd161a20c41ef885f08ae27f463f81030a2a18c4335880f1582255c47d86730af6090412d87cd03be01a427c82fd109613fc27e80ef024e0d2a077c00b0f6e1ef437b87170d7e24cc0ab8c4301de047409b81e680d320c44fe8c7f08ae255c339825b0f9a002c12088fb0af614541ef885f101e040c56087fb0cd61954329865115ea26a43db87b50f7a04dc09a86f70e2e1afc499898300d22be4077811d00c6019414586ed12260ef436786ad109621641d3833d06a60c9a28ec175151d0f7e28a8c7f13fa14741ef851f020618c41d587670a222f8435043df8c620f7a28fc9fd18fe115c28a863112ae05b4288847903620ef228ec5150c6202640ce451b80da09343a5899d01a1146638284a08a2b145442d426184b20afc34482bf1222177432182610f41145663f82c513f913c632885c502e6167a26ac51509e10f7e5a387670916144418884d5123e0f7a0cecc7f13fa096415f8925033a05f228bc8d508ed142e2e58a8e8a0f02f4281c31b0642070c0fb44f3818a096408f87a089e3145c01444ed8ca20b22232c375149e2482172c2e50db510f631f854101ba14da1cbc84500da11fc2034391898e212a0b5c5d102d62172109c20b050d05be45d89aa82d7181c30285a50c161824014843d01c218f431c85a710ae119417b84ad050e0544105821302de0024338866f001f097c0b5800f07220e5c14d446581b618f416782e9064211945f687fb09da1eac38b8241116209743e644ed8b7e139e5e687e488cb18f406d8b5488bb080c54d8a8088972fdc407443d81b603a419a863a8743197c2db83f70b7508a6114820b0896))) (q (q (ReplayFast.packedGroup 6 0x37e434a423d8f6e010401f82a5107e1e7c1b5800d00de217c56489a10e2e063c152883f008200fc244842f190a1f3417e813b168623b411e42a5854a212c020803f0b7e0e3c248805b0cdd0a960c7800d101e0a940f287cc854b107c0c7835d008232143cf8a270e9a286c16c41d7922a00ca0c7c04110ad06360ff89070de101060c7879f031a183442f85e905ae1a540eb8c3f0fca0a7c02041d780221e7a0c6c18d0ff61e7c2c285bf0c8e0b140088411106202443f288211096131c2418051165a1d143d589d9031f0034407418d831a217c16e879f00221f9414a82c51062161447588fb107d06363cf858500de212c162801111f6063441887e517da20fc3fd84c7052a1c4c1208988831b285c0bcc4d50d4104862e38858801b1e7c006858503ad00363cf8c850242007c418803f109604cc26381790fca014467386d50e822cb4222847b17460cec4ef8411001a22020bcc121007e04cc4258831003e215c642879f10b217245868259107e2d14410835d08fe131c0368a2705ca1d3410287430091048642b8c850f3e12444ef87cd027604845868259077e20fc5a2857b00da20840c6848106ba196c35d412182f2217c3cf849113be00343e682fd10ae21642df87e519ce0c9c41f818f1042163420882a502420fec3234327827612445548a0f006615ec1be8aa300c62f220bcc79f0922277c3e6885718a62cd433787e51042063c41f851102f200cc1c68af1063313a450643158e8a1b64102804885c3144447442d9987e339c39d41d791f627fc0eb8b471041075e418879f00221f9441f837f012a075c3fd82d90122217c42584c712dd075e3e682fd107e105c23f88590b8e172428082950402212c57f898900de1c1c38584d110be1ac41f382e103ad0c3642c85c90d890bf612687cc85b7157418d831901e607c400c42d98c1a2efa06fc2d901be000a16cc03b01be0012168c4ff05b61a5a162c4911231083e2488915084e2de424e875307ae083a161c49315190a9e5b4866484ef15fc4588659135509b623e830080fb144403e422f8bea0b6434a4223979a1b5c14c420f88260fb428788e883fb007c3a087a508821a0441c41cd836a19920e2c5950445020e02780828387007c67c41c18cd208ba0bcc17917e9047e101811e835321e469641a3914a334205fc6691491028e30b899e812f2b4c02e4009812e002201bc037001100e601c8008806b00d40044005800a028a001c003014501d60018074816b02fc05a84ac830f1f5440b4185849609343e1417f82d20bcc17883f282d31a94351861f09a905960b2887082cf31c4419415d8642057418d4165906e0e5c428416382c60592095c029030e04aa0b2c0290c3225120aec1c31829056e27d8341167d053e583879716ba16d20a4c4f5056e227c5128686819f00bc2488161005e01742ef80a1005e052412d80ce829300bc24886748213075441040cf80be031e1c784d7183100be0848901007e00bc2c488fa805f031c037802f00ba1f94215885f17da21740a48809019e20b20a4cbed101e092c14f805108aa24d4153870b1086075c3fb410b8ae60574326410982120174655806f005e007c42e885f101e04445fb87fa8213240c01f40c7861e00fa042c20d018d017626d8087028e01bc02e8109005e10dc343868b03620f1c25f8085145a13e4145885f0ff6279c3da87211465042602e8437028e01bc017868b124a0a2c47788c7097e02146a7885f0ff60b74519817f0e4501760438147007e01bc0178149084201744a5890314621a2c49289e5150a199421a80090212161c33284351476123c698850914f205a2084c087028e00fc210814900de00bc02e894b14622794332843500121a2c47783db1206249454284ab0212351c0144109804a04246f0405d810e051c037802f0326021c02e801514621a3202ec149028e00fc037802f13ca0174004843504ed01760a3805d007e0524037802f13ca321c62580190aa628ec20a816d05fa0f6c27c875308f6042a0a4c687010e0f542f181b10d15051e502812380de0c34048868b113a048c0e2406180c21a920a1c1cd029d04be2f78166822b051c213801f085e10cc21888790cc61054245814311f615ec339824104ba0524043858510be21740ad837702f213e4289802902ca2fb40c28115025e005c1dd8ad7190a067432e87150ede1c445c188db0fce2a643df418597da00a4213801f10f2198c20a865f14f2079c0ce8c850ede1ed436c8b830e460b7422e869d026230240898171053105e604388fb0916109c217843308ee01d406c853b0a7e103c32281fd128d056e213842f08660094287840b00ea11dc29f853707f60c5c07984f707c2192a0a4c143091619cc12e88fb086606142c981a30292143c0e0414982fa21e4331865f00520524089815b02f211b451183d9062a1a2a0d1c12f150a0e620c2c48b028605f4339825d11f6051c213842f086610c443c86630b26068c236850f00520d840b2861b0309068e213843300ea10bc43c866308ee07042b6802903ce05940c2ccab10ba212c4188b050f4a23941a5417d804a03c428983d882cb06141738289186a0a020a1c8fb02fa143c2898029091621e4331865f035216242c78143041e19cc0b28113147a061c0bc8a23032505f624581a311f60b0c24584330862) (ReplayFast.packedGroup 6 0x339c42b87290102165403b808b0a8e1524055870b0e2e086c10c897b005629a2055c7230f56331c28588848117090c10a845d0e761b6436a813f027a1cb439187ab0e0e25cc1348885043602ac0bb85cb15f501de03780771095020642b824310b6085442c800d190a17ac0e2822318d20ea41d2851c80fb013461f806f1096339c030817f190a32a43d586d900ef04cc20f807d107d013601089150ce6203c12d87cd009a2174040885b00ee01840bf885710b200342af4077809a21740108915101e020442d80770ce6096c3e687fb07660a3c5e787290e5e215c38b8b470b4203d4288883e810301dc16780210ce6096c3e68241122a203c03789191696215c410813b03ca20fc06981210a221fec00f81331276080c196885880ef1a9401084d5009a21740b4800d0ce6096c337857b122a1a8c04f8c670bd2215c642885b1b06077c392404d8042245403780c1020604cc418804d0ece01dc352404d818220c403781330206008448a804d03a20c44350807789f210b2026c103004224541d5816d010e135435080f508f22d1c2ec8628804301bc348847b0916124424a801f00ee0414167811d0ff6059c619804d061e022c41089570f9a002c101806d049a08e45c5871b0a861b8c3818081144e1d2c076835109f2008448e81730cda03320b9c66316d2098c29e8bb903b20ce2066c6650ed6117c01c8c5715c5022e10684d8809b04740b38c33020a0b3c348848b092201dc24a847b00de022c2a18bed0ff6007c026890301f6203c5c5881d107a20b40b98842811704745f6816718661fec08282cf0d22122c248807700de0334129804d9096013412682470f7d013641f806d003e21644598b8b0e2a1c6c3f2854b0e861c2441887cd0f76013425b808b098a0462066c11d02ce0414245849112ae11ec120866d0ff62fb4167869100ee01b445987150e361f9438487030e96118427c8351123a0334177880f051a04320b3c16712ad05ce3f08da900a20a3422a87070e1e1c7c39986bd198e09a422084430936127c0b9817503b5059e245811d0ff61a442488077003e1254410885706ba080c513874d0eaa067438e85a107f2203a08ec49500c2122c08282f305e200a426a86a10c2605fc248869100ee11ec2708956820b122c248849508f605a44ab810500c204740c0410592ae05a4348848b092201dc24a847b00de1fec082818f02ce027c42b801f037a07843f48c990fbe06343ee41e1803e06f433c8201052a0784412881b0a8a170426380510daa07f20f0c01f03c20d744dd8858837b1f8c40f820103c206f20c6c18d0edd07862be8856837b21346f8884e83031a4403b84e082cf06f40c781050ff605a4348848b092201dc00f849500de06043a687430f4e21642e0809f1046059c2a68b74830305a442c8105031e17040c087a70e861a44245849100ee06f43fd801f092a01bc101873b0a9a07840b3882283c312440828181003e1fec0c787a70b822e840f0880e82cf19e400f884d1066059c02482970d0107860f088dc83031c5423d84910d22122c03b8957037a041431887fb02d207dc430830f0302168427c88130d4e0964311862101e200a20fbc71512ae06f43fd885703c223742d0880e83c311ec2488691091601dc4ab81e10d4e13e43a541e18cda15ec1878105031e170431887fb0922007c2f486230c4200a41af80f181e20c6c18f82bb03ed06f6082863112ae05a4348848b092201dc24a847b0ab61382024c4c70091063e08286310ff605a4348848b092201dc00f8495013e063c0de8cef10d62f6c3b741bd92ae063c04f81050c6205a4348848b092201dc00f849508f601bc35284f90a521a2c145874b08c61d340de8925026906f65f681bd0e76151465f41bd8fd215144f0418f813e215a082c10510b5063626387430f4e129c1048049052e1724340410582d2216408288ff10ad04164ab848b092212542a2869100ee007c23d806f031a37cc36d865d020a1c0c38e82410cda063c58b87c4831f021c3fd89011316168412b41058db61c0c3a584f90d4e17a4338857b0b1e04143e2418d8a8a1fec3488077003e063409d82030db61b3438187730e9613e435385e90ce215ec64a418d8a8a1fec3488077003e09040c6825917da1b6c366865d0e061dcc38e874b09f21a9c2f4813b08b615a20c6c1530a8a156c0c6820303c106362a2801f027606f208eca170239027e624811c80c3018404f84d4827312544fd4121892219bc59a82c501a612142888dd314b60ddc3c982f901b2103431f853e801b1e7c0068b4b1041020e1ee8b90801b00343cf82a5107e08f442580830272106409041398fca0034407829f187e0104642879f031a0486418848904c1020e152883f0f3e04842448a1b010504863cf839b01061f34020837f032a003440782a5107e063c642879f0242217c06987fb1bba0d441704121801a01044d140d3942e284c50440838f9a002c006880f0496063c11e884b00823214090801f106210642638483010621642e483250d860b9419e80d316ce1dba069c23d109620c4263818f003e106409087cd00160034407824b0906020c0208c8510b2172418a875b06fe06545a189ab02720d6c2cb830d0942034c25242e58906116421f8205040e1d1c356873906ad08f6020806f10be003411e8ac905b3)) (q (ReplayFast.packedGroup 6 0x18400f8ccf18a6203a00dc06100e2075c00d803d0222194442d8857195610744d5403d80360924030807103ae007c0218b3510ae04ec12482ff0caa00f43bb871d0fe208ec3fd80d300da20fa01ec8570276054c667801f0ca226ac2b285e906a21a8435180e904d6109c244808b01a611d400b82cb00ea309401e89708087215c09d86550ca2217c6fc816f1621006e097824902a6018403881d70746007c32a8651199e215c09d81e30e2a1c643908773135615942f48351003617542e98a5d00b2008466780430ff60bfc00f86550ca6217c16b81070cc22da42de829b02e20d0c134808b051e061a083cccf00861fec00f86550f52041c145833504d205c42de865f1841041e4b88231020e06842de4043841601ec5bf897080370bfc00f86550b6a16e433085550aae05c40d08cc904621dac145801b10be0b5c13487fb0312010c55a826f03de19b4528401b851616e432a801b0d4609bc3fd41e3827622c458882cf1b02217a097c24900e2195442d8857027604bc03b41e18416062c0e641d9851e1d72066c0cd0b3101c60388061199d01c600f849100e1071e664844e80e319cc12c81d9048216142c485870746007c32a86530f9a203c410800b03c220fc03684810042217c4f989d30e3613e4044836900e237d40e341e180fa007a0edc491003d07664ff801e83af007c0e8c57b13fd072e1ae8a2a838f135c0fd417b997605ea0e2c47106e60f620dec00d0cf502c63f0841f0fc502be12180af0e2e02c20d4c7c7105a206c2c081a88373216c043885c83330b5c0368935080e1f8a0adc2d70bde056c3e4813b049204bc1cf869482b7056c2f7813b04921dc40cc869b0f6e1c5c4d0827682b71f2c3e2815b0f8d06a61ae813b00da12041268a270d761d5432c8b18833b2d3c1e981788327307c506419191ca222425a418f8b7a0fd423741638b16153c0b140df81be11d20c6c3210356140a09cc03f092204e208dc2051331045e25182650d2d04262a785711bca0c0c3c84105808e051207cc3e501220e0205fc1090fc9027e02884831291023e1a1844c80d70dc408640678a1a12ea023c391106100b632386490ae615c4205841100d62eec0a5401b8b7205c44da82688003008442f808f01520004248867304ba30ba000c01b101e02a416284910e421c2414a86690402277c12388db0436011410e8047109600b451982dd00020a62016c42510ad00063848669048e086c01680a5022e01143d3811900020f0426586ff0d02171c03381b9037608dc38b87b70d3a124410e808911f6283c04f808a808f1c2414a86690402091c10d88db0e421f3c3e582dd008e109414c819101f21aaa054c8310e120412047c80f0037006c31887a713b21c84169892d015222141e586690402238436587810b9e1654006401b8f4e276439082d3125a02a444283cb053219a410088e10e120a540c6802d0d961b0c37987010dce006c12189f8803703e408d89d901520b4c42d80bf152e019c395801b0bea2394047849b0d310636334821b043e093c07c86e88303005c00984f682ff2edc228417b914a068c55684be811b1acc36386eb00020c8c046409d89ae027428688fc82f3001c2ab813e82eb2d1c0ba41778e9e02240f4883e82eb216c42b885f0ffa203c2f787cd0afe0b5c124813b0d2a04bc3db86590df10596539816482e7229433241698e6e0e120a1c7fb052a06ca089c4891232075a021c20b0f5205a4021818b14f6050c089416d81c2000a0b4c20b0aae089c664823082cf082c021818b112e12b20aac217185e356209fc5b70b760fdc1dd413d81121a4a09cc1cb007d020e2138489141a020c2284125883e091c0ff8b8a824312041c1411d883e29c2088c02102210436245843117ea11d42898792820b0a5437840858a9e28ec5b4808507720dc40aa829a81eb198c22640ab8f3a02ac22840718416024402f842909ae0e3c4788c8700e200d2066c8bb116101f6213848b00fa2fd423a85130116309418c40ab976e2f5c0d4407d955201f404fc42709160a4203ecaa900fa109c055832915e20e3400a856b013d02ae2458aa900fa109c019879d0ad60dc404fcbd7006e199203ec42709162aa4339820f04b613a42c9808b0ad601f2045c42709162fd423a8513184a1e4c1a4845081032dfc114407d86e20a9a00ec01f003901de010885e809b153c682404181860a12015c79306ed008602086a30bd201040b4802b009a008433786730af6090412e8ce70f9a1d9c04f883f10ae3214036813b179226aa020c02b00420bb41778029008232b40f1404180560bb40bc402b809a00ac0108260805700ac42e804100c3030400f404180ee216c02687e5101e090c6738021008201840bf885710b20c1c25387cd0e2a1d343b78139185a2084092883e808301bc42580410056217403b804d19ce203c3f280210ff6326c1d5828d00fa21640c984c3154213e435286a103a22f8417a8b47057d01f602680210ce6097c0b4802b10ba0eac010806f0272030407a8ba309f2144409a404180ee0134673804100c205fc64286d880831c2c015885d009a1f9440787fb051a0134060810c8057216c02687e5101e090c6588c3f00fa1fec64d802b1866010465481c70f56077c38b858911f605ea015c85b00fa1fec0268c3f0fca090c10a806f1096) (ReplayFast.packedGroup 6 0x10ec01f884b098e00743338d7119c101860118027000e01d41bb847508ee079c27c806080cb008400e8011087600fc42f80510f6e022449c4051804205dc42f402f80ca2c12016c5b717f6192a00ec01d014a008442f843b005a00bc12e89030ce600fc41087e508f6122c425885b00a2091c0ff883f098e050c18084b8805f00b405286790876008442f866712a61f941238c2f0ff60244425811f0832131c245811511f6216c2c9855b00d6013400681bd00fe04444d881ff0f5613e427f84fd1b1e100455886e10e2e057c23981c500d20b8c29b806301da1b3c36984f7177a1cf437a83c1080a03f404f8140805b00bc42584c70832029421d8667005a1eac3a287e51746223a016c0a5005e212c26384190c622c14597819b005a1f9433381bd0b2a189421d8ce717462b841e48458805b00bc4258b05165e066c2df843b098e199c0de8595003a029404a86310a8600b43f2819510ae18942a4882117461f34570804907920f140b4402d92321614302848b005900be052843b0042217c00e80950cf2199c24b803f012224642c287130ff62fb42458241005e216405687ab0f4a258438b88e50bd217ec2fe88d301aa02a42828543156d02b600684e68153161448c848b005e1c4c2b88573005a1b940548007065e052c011839d17aa22dc29884bc8153122c2358375149e11940cf8313062e0b7c29e402f8a9e181421c873f06662b545f788ce803b029421d802110be00740178261091602b4425803f0a9e161438986050e7e097c199810b172a22dc2fc8a4e805f1f9400e80210876217c07d8105007e02442a787fb17da10ac05487150f6a08dc443802f185d0416052843b0042217c333884b020a02b43d38118805f17a40988c12803b10ec010885f021e02b4425803f012200bc3fd87e504be0074338410f8042217c21d848b04c2049c263884b012200bc08741278fca008442f8667028a1e9c0528119822a122c08c880e8247201c405826d102102b624b80ad0fb61f8423f8198815b131c02881c112de202a052cb4b0042125405687e5014a048c3fd802110be1aa440741238cf2008424a80ad014a03ac6b240a5892a008421d8091014a2d2c05687e5023f008442584c710be25bc41f40ad921605d2052ca0f08760294048884b098e02b407587e5101e276414f87ab0e161bc208cc1ff05ae090c47a40ad88760294048884b098e106433380ad001a2d1c3f28c8503fe2ac2056cb47014a1f9442d87cd10ae0914010885f03fe10ec048884b098e106433385ef0afe04ec4d382cf00a206cc1458a4510f21adc2a18d0506ca0432052c4950042242c5078174812f0d7c42d407f822226f40de406582ee1eaa030cc370379016657180130a0d014e42e815700fe014c03081b90182208402c87e480bb22942a785090a1a12c409540598042049c02e80870222217c3fd82ff00ca19cc24580f90f6e080c02c883e80cb096c1208021024e017442580870222217c3fd82d30406221c4d387b70f6a1ee43de87170f1a1afc4c1895300ca216400f8aa705aa2bbc41882ff08321b640ef80fd015a222a030c07f00a6008442e8157010e06e4030814700fa217c17f8821107e0224240813480c3008442f87fb051a080410b82d305fe007c4188ba3188a094402887070e122394444871f0e5a331c57b87cd00c2212c09c858911f60a72030c4190bfe126c49c405380fe0bfc42e81570042217c043810306ce0d5409180c1022201842df884b01f61f9442d82d70d2a216416b87b70e2e25d40ff87bd0d7e1c2c59588e50f6a20c40ff8aa70832014c39d854d104201940e5888a80ff21740ab807f0206339c1aa8103010e025c12080fb0ce60abc5ee853314460c840f6818c812f040c3f280c110620084091884b10be203c052883f12ae358404b40a5901e2f74261896e812f021c1b38111020623ec24581150b2619cc12f868502fa0b3c1738acd03c901fe42e81570042217c04387fb101e0b0404b81111096075c08f88fb091604542bd867317da090412e87e5104201f43e682dd003e20c45d1813300160794028807f06a2018c032818708e60cf419f84f90d3a1edc052870b023212da03fc2390dba01fa0f2c48b0042217c5fa847509f2018c4e5869c83c7107c41f411f90ba055c3fd880f03ae008404b884b10be1f94410883f048e047c03684810811075e04b8c53122a237458681f508f6008442f883f0112146c16387cc8397131419f8403074a0f320abc85d019b125433785910042217c0e58157010e2d1c24a80210cde164433982410396245416088570af6217c06688690fa61fac551813b03fe27d2066c1cb0582216424a866f0b22072c3e68b47092a19cc120891510ae339c06641cb80422d1c24a86730cde16442bd885f04be040c0938d5a814b1ed439a87b70e8a132422080a50945044e2448113008619ba0c3c4831432110a0b8cb6914a612bc4a7831a82df17043be87ab14da126433d4153803613b2097c01518f20ec44c68c5515d1048660b837707f616d2083c65f089d00f65bc803d1419039e126811f134a2aba038c717023d016603687170e9e27cc4038121101900f6073837c80370184667803d003601c400f88570f9a096c0ea882111f2203c125883f0042072c16b885e80870f74578808a807b314c00f401b8036)))) (q (q (ReplayFast.packedGroup 6 0x6d40f084ad05162dfc15981670bd2056402e80db05e6217c34a87b50f4e01840ce8b4f079e0196248853880c321742df83e107b619f40ed853880b3082c3d48aed1ae2323c67480e500b20174030818304de25c2030c2130b7230c45bf405d91262c9a02cc5b304262dfc1e983d108a501460378429013a2bb402c82fb00a207241098b7f076228a202cc4291926229c1db84df09c61304623818302b20a1c3308de680a310a40a4885d09ae12fc1dc8d050a9e013e00b87e48023004442e40498ab20732023c557178100be06b831c805b29144aa80e30172000a015c1b5011e06d4226844f068e015400c4027836a071a011c113007900763b989a10f7205bc6be4017901e215c010885f0022124400e802110be1244213824303fe0b5c00b88f509862ca200ec01d09ae005a00ec85f05ae20fc334884b083e02ba00bc2d70cd20cc40578045082a113a008c8310017008c2a180110042217c333843b002e153c562800b109602443fd801d10b6255c42c841704ce0d2a00ec0a50046005c005884b087602443fd854f019e008442f8011158a007448a802e8017008442f80110046005c2a78ac5001a2c143d288e516b61ebc35f87ab0dee1d1424b801d014a00b44ab8b7d0015005e21d803f1096131c008801d014a008442f866700562cbc0de80270516096412d8ce512a608a400b402b8042004433c843b007e212c263841910be029441084830046150c33387ab0f4a1d1436c873307fe2eac21f8203040e0814027885b005a215c046880f0afa077415c40278042217c05286791042120c21d803f1096106400e84c70046150c07f87b50cc2199c59781bd0516155c2aa822d008a1b2466583ff0e821b5410187fb13820b3c59f883f0916009a011c01d00562c34008843b0042217c42d883f005a00fc048802312061fec42c80e70f9900b600e8b0d107e105c17f82170876008442f86671096022402381770eb61eac3db829309422cbc59f8265014d008e01f89030122245412c8023005a0574079852d02e2290c6d7817280470aec2ae82bd172a0ec44f2866500ba26340118c9d01e100b6119822b00b22da2015c011003a029421d802110be00ac245802d109600fc0488b7d0ff60214562802f801a254c3338096805b007405280110056122c33c843b0042217c20c802d0f561eb43d287af0e8a1bdc3c688e50d7e2084407885b17460ffc5d5804f00162df447388570af601cc26982d1045e2ea4362400b90b6203c41089530f9a09540058583132e03dc02482d7180d00b6263801d0056199c59781bd19ca0a2c6b88229147e21e2015c021014a217c632802b109620fc564806d080d00ae01080110876217c33380910ff600ac0068ac5089500ae407843b01221fec1018021085600fc0158011014a19e442f8667005a17a454a87150e5a1ed45e7869709f200bc0c288b30f9100be2c48c13025e0422016c203004210ec42f80f90f6e1c5c4f9883e8057004442d4017883210ec63281650246005c0ad8840802f13ec3a588df1b2d004600e8011014a00ac32f802d0916009c00b8075004a144c5cc8bf4804f197c23a84730a1e2e6200bc01d00220084016848b002e00ac330865f087600fc4258a1b014a19e442f85f300a200bc0138023173230943c984710462156427c828b165e1e9447281910d2e06246b7402f891601a4205802e80a3122c2f980111436053433988fb0cc200fc0108225034204a41438013034e060417b87530c7e102c0e9802f973200a40868c04805b019400bc02b08760074008803f1096008442f8b0d002e155c006802e802f00ac2a1801d122a11ec21d8011007e212c26382590042106458680ff0f6a198450d885f0ed6011425985bf00a2005c3d5812912f22cba015c43b003a004401f884b098e106450d802110be00ac46e8259122a2c3401785bf001a01443ad87ab0f6e2cbc14580170f4200b409487690ff60d6408b4017802e07c416d8061059e276c325402d8d920a2c010885f095a36bc3fd80f3018a045c19084f90c8a14f2015c02b09160192015c0a5003a286c00881950042217c016840f00ca00ac04089a28057008442f843b003a004401f884b005a103c015840b0052032c33780650cce01ac03f8b050f4e1c5c28986410ce609042638419014a1fec2158203012a32145584095840608e447a80630862048423b407f803a004421d803f1096131c50d8667001a020467080210856217c1f483810ff6007450d80110042217c03f8601036e06ec3e781d9102101fe006859500d6007450d86310d6a1e141d6860280d70074008843b007e212c2638a1b0cce1eac59781bd051608a4672402d805601ac00e8011004210ec01f884b1436029442f8069047e00bc2df802c80d7007400880210cde10ec01f80a510be17a431f806901f201443db406980d20094289853f01b20ad450e40698052143c080402b814a007450d8011032a10ec01f884b098e008442f8667004600ac2f48c3d037a1eac3d289a111ca1a4c5ad84f91ae6122c47d8b0d0c7e0402015c43b003a004401f884b0042217c0158259122a2c340f580610c9616fc01740618a6a103c267402b8046009c21d801d002200fc42584c7014a008442f866700ca122c030887900d213e45fa802b08e501a6010801d10be01a46b8890c80d3) (q (ReplayFast.packedGroup 6 0x2c16b8691001e004c001867b0cfa02cc15081d10122328c4178835105a324416484cb07522e1c08d86c68027003c0018013002a034c42f8019134615ec47d40198032005400dc0870021006600a8a0f001e008a00ac0150026003c0018021122d0056004885d001620c400185df10ba0444009800f004227fc62980a110be15ec667884b10b61f3442b8c851356007442c4013801e001c0df885d0912058403e837f01d6005c05f400f800e003c1628acb00f9003e0098003000e0b14088802110be003c2c38821027a1edc3a7884b0112047441f4013800e0b140608021000610a426b838f03f2068c0bd85df0a121544194805b039d003e4ff800680130304003c831000b002c029400380a6002c4188007000a06d44aa8429148a02e400180d7004a00b453540058036001c576800f000a226c68280350a9e16bc14080090182307c1558b5700d100265768005001e00d46828107001232ec00d809b1126009a002c00f000e1ea42aa827f000a16ec195801316be2b92009c00f0f5209fc2aa80050b760cac105849102fd001600787a904ea09fc1058009003617a400385bf00262d7c1f085d70032333c0d580150052017c017800480532174261802100be217c5ff83c31b1d0056003800f0f5209fc0098b5f0099004e3d4820b001e004c22980b7176d004e1a280130922014422740138036003c0098093187a05242f3400f95da006c003805d0f52082c00a85a70b4a0a140d88335113e00a41a280190952179c09680c3119e182c31e8639089e054400786708053114c0618bb6802b001c00d805d0f520054014803b068a011400c4029800e006c02e8051002b001c00d805d002a00ac06180c5017a0a140c4803906861124018802918be10f44ff403187fa0fc429c402b800e006c02e802b065616c45af84528057001c00d805d0f52155400485bb04e61234249802b0146224c30e837b0536111c06480dd0d4900ae0048007003601742aa848d15da16ec01880279096217c23d85e9107e01b41a740098036001c2138aed0056009c004805c804f109c244879d002a009a015c02b084e2bb400d80070082006402c804700aa017644d89af1a090156213804100320164028c7a9009b082c5db4047806a1ea42aa83af1b090116330889b0656341a020c0070056010444886611136341c197810c8083001c21384890056010415582b7056209d43d4804d00d101060c18281050a198444d8d07111a0cbc06f402b884e122400d80070b46169c1828d711a0a0a140158a5d00822b9c2284041868601f2015c01316be0692013c3430652022a00dc01b004e226c330800714f6060c0da802b0b6a21ec1d78019007312443ce402b804e226c0158329000e29ec0da8041069900ae00d85ab0056009c44d820b0cc20a6c1a180530cf201840a7402b8036009c44d820b000e29ec0c181b51516124460f89ff089a113c5db879710f6190c5a94027800e29ec00d8183036a1ea40e68039050601042488027089a00ac5c880c1072a106c63740418036060c60f40398036060c60f800714f607343d480350922041a018c189030602740cb84e300520fd45528cbd04fe08d200dc00714f6006c01887a9006a0a22018c01b000e082c44d8bb715ce010200dc01b00620f841e985b88063001c00d8b5f14f606d40188a8b188e0a044958491113629743cb84508037001c53d81b50036113a018c00714f606d400c80391a0a309c0188797007712442284039800e00645ab86610a9e24bc0344007829200e4003802106d9006e229849303e5001e01c800704fa09ec3d4801b036a32ec01a800901c201740e6854f04e200ec2dc8c31003206bc118806880770eec1c983d308a500e6003827b003607342a187a91976212c01d803504e20b3c5458c9305d6290c022885f199e1f9401c883e808b12241b18082807307fc5c3401b800e09ec3d4827d15da155c214816d002a04fc00d8a8b008a2bb400d8429000e05b413d8c93017602d42ab87a904fa01ec0c783eb00c9006e003827d15da10a413d87a90aae05b400a813f01c20174237818f06da24ec0a48cb6800f014400d8aed0aae062c2568025000e05e45a7804719420e841e781590052036c032400780a2006c25680250316155c00382ad188e0c2c44b83db02b214f2003c01b095a227c01c82cd00a2062c2ab800700420db4237804582d632da012c18b066a067200dc039036a015403587a90aaa09e400d848905f201742de832b065e02aa00dc14900d61ea413c855500aa06d401c805110960b3c42e80450b7a16ec2f4805d0b7e05ac01280db01d20bcc42f849107ca1ed439a801b098611341a183450826019200dcd8f0ca6006c33484a109f61f82022c85d00d61ea402a81b500720144167832b076a230442f849101ea114426180450746212c03787e1016213ec28c8b3e80d70524035406f8382203a035c055036a34142a7803900d3013c42e40618922098202ac06100aa0c244ae406199261ea42aa83b504f216f40ac83f1092232d202ac05115160ba464981b50072226c68282870a86060c2d485b300aa33a40c9807880b31224110405590960b3c02a8ccb003201641f78c1f07c61124657405990ba30fc35c87e5024a20fa01cc20b0f5201641548a43095a00e4647405980a2040c16780590cbe) (ReplayFast.packedGroup 4 0x2cfc3db874f10422ebc42b401f80321244010885f0006005c3a4842b17da090400f84910852087426b80cf15ce1d7c0338162803f212c59f87b70e2e22ca00ec429043a135c6b1838e8033061442d802100061fec029885f003a006441f401d80061fec10180530042217c1c48cdb101d006640787cd179e01c43974017809e014a009c00f141e0b1421380030ff6014c010885f0916080c16e88f5007a1e9c26184e901160d4442b80030ff6004c32887cd10423774407401380063392007c49102c1003601e80430065000e006800f00a6005c0058003106209744ae4003801a085c00180190922004c063821c8027003c42b884b0026078c0078053001a00644ff857b0cd2008442f81ff0026000c64286d90d9a1edc3b9801d166a06b455180ee803b02246be401980a6002c007800d03fe004c001809103ea20cc0d48b4b026d0036006880f0fca0056029800b18a620c2006c07700a60054001800c802b0b5c00c87b50f4e1edc4d0800b001e004c0018015003a008c00f8091105e20d4419882d192219ec33e8b87148e0b2426682a1040e259a011c00305fe0b5c00c87b50f4e221400a87b71342004c00789a30fca0754641401d8d22003c0018df880331a44007800305b1005600a82d70d22003c00188591bf2054a00ac7b50f4e))) (q (q (ReplayFast.packedGroup 3 0x55200bc83f0926003c02587cd0926003c59a891500062fb416186730482026442b8c850222109c337857b135604ec3bb871d0476018c2438365070e1e742288bd7006e0122009c00f00061fec009802100a6314c248885f0ce62fb43ee82dd048200045c44013858600840078b35092619cc001825917da09743fd885f1aae014a007c00700061fec010885f0922005c162800f0cde19cc120801300321c5c3db8ac709f2015c044401980061fec068806d1a7d005e00c801d003e12441518016803f075403e883e803b00642488003003e075400e80030ff6008442f84910032007c5be880f03aa2084425848105a6) (ReplayFast.packedGroup 2 0x842000c001000e122c004837f001a2aa2000c7e50042217c02980051096002400187fb00021d34008841f09f629c2008c0030ff6014c00087150042217c007882d092219cc16e824704ba2c22004c8210012033400840098026208400b883f001e124c48a8b351596124c00487e510be003c00187fb0096)) (q (ReplayFast.packedGroup 1 0x240c0e1400780360016000800f12060004162800300a619e40108d648003000401f800709ae0012003c001092200fa002c001007e10a4004837f0006) (ReplayFast.packedGroup 0 0xf002a000c029800500160084003800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1832371 : (runProg 6 (evenMask 217) (s1832371,get4 s1832371 0) p1832371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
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
  intro h50 h59 h60 h61 h64 h76 h91 h112 h114 h122 h123 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u12 := (R (R (R Z4025 u50 50) u76 76) u114 114)
  have u27 := (R (R (R Z4070 u50 50) u91 91) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have good : Claims4 f s1832371 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4086,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u57 Z1223 57),Z2011,Z2824⟩,⟨(R u12 Z552 12),(R Z1476 u125 125),(R u12 Z2232 12),(R Z3183 u61 61)⟩,⟨(R u65 Z821 65),Z1595,Z2399,Z3524⟩,⟨Z1037,Z1803,Z2657,Z3816⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4106 u50 50) u114 114),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1297,(R u57 Z2078 57),Z2849⟩,⟨(R Z627 u69 69),Z1496,(R Z2297 u61 61),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z873,(R Z1639 u128 128),Z2424,Z3591⟩,⟨(R u70 Z1089 70),Z1851,(R Z2726 u61 61),Z3866⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4126,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1375,Z2140,Z2897⟩,⟨(R u70 Z674 70),Z1522,(R Z2328 u125 125),Z3341⟩,⟨(R Z921 u3 3),Z1720,(R (R u112 Z2487 112) u128 128),Z3707⟩,⟨(R u71 Z1142 71),Z1905,Z2755,Z4034⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z4153,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,Z1428,(R Z2194 u59 59),(R u121 Z2943 121)⟩,⟨(R u71 Z726 71),Z1550,Z2361,Z3434⟩,⟨Z988,Z1763,(R Z2615 u59 59),Z3746⟩,⟨Z1190,(R u70 Z1951 70),(R Z2801 u114 114),Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4091,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u57 Z1234 57),(R u112 Z2042 112),Z2835⟩,⟨Z596,(R Z1480 u125 125),(R u124 Z2252 124),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u65 Z830 65),Z1614,(R u112 Z2410 112),Z3564⟩,⟨Z1045,Z1829,(R u124 Z2682 124),Z3827⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4111,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1309,(R u121 Z2096 121),Z2855⟩,⟨(R u6 Z642 6),Z1508,Z2304,(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z894 u66 66) u114 114),(R u65 Z1670 65),(R u112 Z2462 112),Z3613⟩,⟨(R u70 Z1097 70),Z1869,Z2733,Z3875⟩⟩,⟨⟨⟨(R u12 Z425 12),Z4131,(R u12 Z425 12),(R u12 Z425 12)⟩,(R u27 Z1380 27),Z2158,(R Z2907 u128 128)⟩,⟨Z682,Z1528,Z2336,Z3376⟩,⟨Z937,(R (R Z1742 u66 66) u114 114),(R u57 Z2503 57),Z3713⟩,⟨(R u71 Z1150 71),(R u6 Z1924 6),Z2762,Z4038⟩⟩,⟨⟨⟨(R u27 (R u12 Z480 12) 27),Z4158,(R u27 (R u12 Z480 12) 27),(R u27 (R u12 Z480 12) 27)⟩,(R Z1450 u61 61),Z2198,(R u57 Z2953 57)⟩,⟨(R u71 Z732 71),Z1563,(R u112 Z2366 112),Z3443⟩,⟨Z998,Z1777,(R Z2620 u59 59),Z3757⟩,⟨Z1196,(R u7 Z1978 7),Z2806,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4096,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u121 Z1260 121),(R u112 Z2054 112),Z2839⟩,⟨(R Z604 u5 5),Z1486,(R u124 (R u112 Z2261 112) 124),Z3211⟩,⟨(R u65 Z837 65),Z1621,(R u112 Z2414 112),Z3570⟩,⟨(R u6 Z1063 6),Z1834,(R u124 Z2693 124),Z3833⟩⟩,⟨⟨⟨Z391,(R (R Z4116 u50 50) u114 114),Z391,Z391⟩,(R Z1320 u122 122),(R u121 Z2104 121),Z2859⟩,⟨(R u6 Z651 6),Z1512,Z2313,Z3320⟩,⟨Z898,(R u65 Z1681 65),(R u112 Z2472 112),Z3619⟩,⟨(R u70 Z1103 70),Z1886,Z2742,Z3880⟩⟩,⟨⟨⟨(R u12 Z437 12),Z4136,(R u12 Z437 12),(R u12 Z437 12)⟩,(R u12 Z1387 12),(R Z2167 u122 122),(R u57 Z2916 57)⟩,⟨(R u7 Z697 7),(R u27 Z1535 27),Z2348,Z3384⟩,⟨(R (R Z950 u67 67) u91 91),Z1746,(R u121 Z2528 121),Z3721⟩,⟨(R u71 Z1156 71),(R u70 Z1938 70),Z2781,Z4043⟩⟩,⟨⟨⟨(R u27 Z493 27),Z4164,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1457,(R Z2217 u123 123),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R u112 Z775 112),Z1575,(R u112 Z2371 112),Z3491⟩,⟨Z1004,Z1786,(R Z2641 u123 123),Z3787⟩,⟨Z1204,(R u71 Z1994 71),Z2812,Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4101,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1291,(R u57 Z2070 57),Z2844⟩,⟨Z616,Z1491,Z2278,(R (R Z3235 u61 61) u64 64)⟩,⟨Z856,(R Z1635 u128 128),Z2419,Z3577⟩,⟨(R u6 Z1074 6),Z1842,Z2704,Z3840⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4121,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R u27 Z1345 27) u59 59),Z2112,Z2886⟩,⟨(R u70 Z667 70),Z1517,(R Z2323 u125 125),Z3333⟩,⟨Z905,Z1687,(R u112 Z2483 112),Z3656⟩,⟨(R u7 Z1122 7),Z1895,(R Z2750 u125 125),Z3884⟩⟩,⟨⟨⟨Z466,(R (R Z4148 u50 50) u114 114),Z466,Z466⟩,(R u124 Z1414 124),Z2183,(R u57 Z2927 57)⟩,⟨(R u71 Z717 71),Z1543,(R u112 Z2357 112),Z3408⟩,⟨Z977,Z1751,(R Z2537 u114 114),Z3735⟩,⟨Z1174,(R u70 Z1946 70),Z2788,Z4049⟩⟩,⟨⟨(R (R (R Z525 u67 67) u76 76) u91 91),Z1465,(R Z2222 u123 123),Z3158⟩,⟨(R u1 Z798 1),(R Z1583 u91 91),Z2382,Z3512⟩,⟨Z1031,(R Z1796 u67 67),(R Z2646 u123 123),Z3801⟩,⟨(R Z1214 u72 72),(R u71 Z2002 71),Z2819,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4088,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u27 Z1229 27) 57),Z2023,Z2829⟩,⟨(R u12 Z553 12),(R Z1477 u125 125),(R u12 Z2238 12),(R Z3184 u64 64)⟩,⟨(R u65 Z824 65),(R Z1609 u64 64),Z2401,Z3534⟩,⟨Z1039,Z1823,Z2666,Z3823⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4107,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1298,(R u57 Z2080 57),Z2850⟩,⟨(R Z628 u69 69),Z1499,(R Z2299 u61 61),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z876,(R u1 Z1647 1),Z2425,Z3593⟩,⟨(R u70 Z1091 70),Z1852,Z2727,Z3868⟩⟩,⟨⟨⟨Z417,Z4127,Z417,Z417⟩,(R u27 Z1376 27),Z2141,Z2898⟩,⟨(R u70 Z676 70),Z1523,Z2329,Z3372⟩,⟨Z925,Z1721,Z2488,Z3708⟩,⟨(R u71 Z1144 71),(R u6 Z1915 6),Z2756,Z4035⟩⟩,⟨⟨⟨Z474,Z4154,Z474,Z474⟩,Z1430,(R Z2195 u59 59),(R u121 Z2944 121)⟩,⟨(R u71 Z727 71),(R u27 Z1552 27),Z2362,Z3437⟩,⟨Z991,Z1773,(R Z2616 u59 59),Z3749⟩,⟨Z1191,Z1952,(R Z2802 u114 114),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z4092,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u121 Z1249 121),(R u112 Z2045 112),Z2836⟩,⟨Z599,Z1481,(R u124 (R u112 Z2255 112) 124),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u65 Z832 65),Z1616,(R u112 Z2411 112),Z3566⟩,⟨Z1048,Z1831,Z2683,Z3828⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4112,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1317 u122 122),(R u121 Z2098 121),Z2856⟩,⟨(R u6 Z644 6),Z1509,Z2306,Z3317⟩,⟨(R (R Z895 u66 66) u114 114),(R u65 Z1673 65),(R u112 Z2466 112),Z3614⟩,⟨(R u70 Z1099 70),Z1880,Z2736,Z3876⟩⟩,⟨⟨⟨Z431,(R (R Z4133 u50 50) u114 114),Z431,Z431⟩,(R u27 (R u12 Z1381 12) 27),Z2161,(R Z2909 u128 128)⟩,⟨Z686,Z1531,Z2337,Z3378⟩,⟨(R (R Z945 u67 67) u91 91),(R (R Z1743 u66 66) u114 114),(R u57 Z2505 57),Z3716⟩,⟨(R u71 Z1152 71),(R u6 Z1925 6),Z2767,Z4039⟩⟩,⟨⟨⟨(R u12 Z481 12),Z4160,(R u12 Z481 12),(R u12 Z481 12)⟩,(R Z1451 u61 61),Z2201,(R u57 Z2956 57)⟩,⟨Z735,Z1564,(R u112 Z2367 112),Z3446⟩,⟨Z1000,Z1778,Z2623,Z3763⟩,⟨Z1198,(R u71 Z1988 71),Z2807,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4097,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1261 121),(R Z2060 u72 72),Z2840⟩,⟨Z609,Z1487,(R u124 Z2263 124),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z840,Z1624,(R u112 Z2415 112),Z3572⟩,⟨(R u6 Z1067 6),Z1837,(R Z2696 u114 114),Z3835⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4117,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1321 u122 122),(R u121 Z2106 121),(R Z2880 u64 64)⟩,⟨(R u6 Z653 6),Z1513,Z2315,Z3321⟩,⟨Z899,(R u65 Z1682 65),(R u112 Z2474 112),Z3620⟩,⟨Z1105,Z1889,Z2745,Z3881⟩⟩,⟨⟨⟨Z440,Z4138,Z440,Z440⟩,(R u12 Z1389 12),(R Z2168 u122 122),(R u57 Z2917 57)⟩,⟨(R u7 Z701 7),Z1538,(R Z2351 u48 48),Z3385⟩,⟨Z951,Z1747,(R u121 Z2529 121),Z3722⟩,⟨Z1158,(R u70 Z1940 70),Z2782,Z4044⟩⟩,⟨⟨⟨Z513,Z4167,Z513,Z513⟩,Z1459,(R Z2219 u123 123),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R u112 Z781 112),Z1576,Z2372,Z3495⟩,⟨Z1013,Z1789,(R Z2642 u123 123),Z3789⟩,⟨Z1207,(R u71 Z1997 71),Z2814,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4102,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1292,(R u57 Z2072 57),Z2845⟩,⟨Z618,Z1492,Z2280,(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R Z868 u2 2) u50 50),(R Z1636 u128 128),Z2420,Z3578⟩,⟨(R u6 Z1077 6),Z1847,Z2707,Z3841⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4122,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u27 Z1346 27) u59 59),Z2117,Z2888⟩,⟨(R u70 Z668 70),Z1518,(R Z2325 u125 125),Z3335⟩,⟨(R u27 Z907 27),Z1693,(R (R u112 Z2484 112) u128 128),Z3671⟩,⟨(R u7 Z1126 7),(R Z1900 u69 69),(R Z2751 u125 125),Z3885⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),(R (R Z4149 u50 50) u114 114),(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,(R u124 Z1416 124),Z2188,(R u57 Z2928 57)⟩,⟨(R u71 Z720 71),Z1544,(R u112 Z2358 112),Z3410⟩,⟨Z981,Z1752,Z2594,Z3737⟩,⟨Z1176,(R u70 Z1947 70),Z2793,Z4050⟩⟩,⟨⟨(R u12 Z528 12),Z1466,Z2223,(R (R Z3179 u61 61) u64 64)⟩,⟨(R u1 Z806 1),(R Z1585 u91 91),Z2394,Z3517⟩,⟨Z1032,(R Z1797 u67 67),Z2647,Z3803⟩,⟨(R Z1215 u72 72),(R u71 Z2003 71),Z2820,(R (R Z4083 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4089,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 (R u27 Z1231 27) 57),(R (R Z2033 u8 8) u48 48),Z2833⟩,⟨Z580,(R Z1478 u125 125),(R u112 Z2250 112),Z3204⟩,⟨(R u65 Z826 65),(R Z1610 u64 64),(R Z2404 u48 48),Z3543⟩,⟨Z1041,Z1825,(R u124 Z2678 124),Z3825⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4108,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1306,(R u57 Z2081 57),Z2853⟩,⟨(R u6 Z638 6),Z1500,(R Z2301 u61 61),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z882,(R u1 Z1650 1),Z2427,Z3596⟩,⟨(R u70 Z1093 70),Z1860,Z2729,Z3873⟩⟩,⟨⟨⟨Z421,Z4128,Z421,Z421⟩,(R u27 Z1377 27),Z2142,Z2904⟩,⟨(R u70 Z677 70),Z1525,Z2334,Z3373⟩,⟨Z928,Z1724,(R u57 Z2499 57),Z3710⟩,⟨(R u71 Z1146 71),(R u6 Z1921 6),Z2757,Z4036⟩⟩,⟨⟨⟨(R u27 (R u12 Z477 12) 27),Z4156,(R u27 (R u12 Z477 12) 27),(R u27 (R u12 Z477 12) 27)⟩,Z1431,(R Z2196 u59 59),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u71 Z729 71),(R u27 Z1553 27),Z2363,Z3439⟩,⟨Z992,Z1774,(R Z2618 u59 59),Z3754⟩,⟨Z1193,(R u7 Z1976 7),(R Z2804 u114 114),(R (R Z4056 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z4093,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R u121 Z1251 121),(R u112 Z2048 112),Z2837⟩,⟨(R Z601 u5 5),Z1482,(R u124 Z2257 124),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u65 Z834 65),Z1618,(R u112 Z2412 112),Z3568⟩,⟨(R Z1051 u69 69),Z1832,(R u124 Z2690 124),Z3829⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4113,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1318 u122 122),(R u121 Z2100 121),Z2857⟩,⟨(R u6 Z647 6),Z1510,Z2307,Z3318⟩,⟨(R (R Z896 u66 66) u114 114),(R u65 Z1676 65),(R u112 Z2468 112),Z3615⟩,⟨(R u70 Z1100 70),Z1883,Z2738,Z3877⟩⟩,⟨⟨⟨(R u12 Z433 12),Z4134,(R u12 Z433 12),(R u12 Z433 12)⟩,(R u27 (R u12 Z1383 12) 27),(R Z2164 u122 122),(R Z2910 u128 128)⟩,⟨(R u7 Z694 7),Z1533,Z2339,Z3380⟩,⟨(R (R Z948 u67 67) u91 91),(R (R Z1744 u66 66) u114 114),(R u57 Z2506 57),Z3718⟩,⟨(R u71 Z1153 71),Z1926,Z2768,(R (R Z4041 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u27 (R u12 Z484 12) 27),Z4161,(R u27 (R u12 Z484 12) 27),(R u27 (R u12 Z484 12) 27)⟩,(R Z1453 u61 61),Z2207,(R u124 Z3098 124)⟩,⟨Z739,Z1569,(R u112 Z2368 112),Z3488⟩,⟨Z1002,Z1783,Z2626,Z3784⟩,⟨Z1200,(R u71 Z1991 71),Z2808,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4098,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1263 u91 91),Z2064,Z2841⟩,⟨Z610,Z1488,(R u124 (R u112 Z2266 112) 124),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z845,Z1625,(R u112 Z2416 112),Z3574⟩,⟨(R u6 Z1069 6),Z1839,Z2700,Z3837⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4118,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u27 Z1330 27),(R u121 Z2107 121),(R Z2881 u64 64)⟩,⟨(R u70 Z661 70),Z1514,Z2317,Z3328⟩,⟨(R u27 Z900 27),(R u65 Z1684 65),(R u112 Z2479 112),Z3623⟩,⟨Z1110,Z1890,(R Z2747 u125 125),Z3882⟩⟩,⟨⟨⟨Z454,Z4139,Z454,Z454⟩,(R u12 Z1392 12),(R Z2169 u122 122),(R u57 Z2918 57)⟩,⟨(R u7 Z704 7),(R u27 Z1540 27),(R Z2353 u48 48),Z3386⟩,⟨Z952,Z1748,(R u121 Z2531 121),Z3724⟩,⟨Z1163,(R u70 Z1941 70),Z2783,Z4046⟩⟩,⟨⟨(R (R (R Z521 u67 67) u76 76) u91 91),Z1460,(R Z2220 u123 123),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R (R Z786 u72 72) u76 76),(R Z1581 u91 91),Z2374,Z3501⟩,⟨Z1022,(R Z1794 u67 67),(R Z2644 u123 123),Z3791⟩,⟨(R Z1210 u72 72),(R u71 Z1999 71),Z2815,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u7 Z296 7),Z4103,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1293,(R u57 Z2074 57),Z2846⟩,⟨Z622,Z1493,Z2283,(R (R Z3237 u59 59) u61 61)⟩,⟨(R (R Z870 u2 2) u50 50),(R Z1637 u128 128),Z2421,Z3579⟩,⟨Z1079,Z1849,(R Z2721 u61 61),Z3854⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4123,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R u27 Z1347 27) u59 59),Z2124,Z2889⟩,⟨(R u70 Z670 70),Z1519,(R Z2326 u125 125),Z3337⟩,⟨(R u27 Z913 27),Z1695,(R (R u112 Z2485 112) u128 128),Z3689⟩,⟨Z1132,(R Z1901 u69 69),(R Z2752 u125 125),Z3886⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),(R (R Z4151 u50 50) u114 114),(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,(R u124 Z1419 124),(R Z2191 u59 59),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩,⟨(R u71 Z721 71),(R u27 Z1547 27),(R u112 Z2359 112),Z3432⟩,⟨Z982,Z1754,Z2607,Z3739⟩,⟨Z1178,(R u70 Z1949 70),Z2794,Z4051⟩⟩,⟨⟨(R u12 Z550 12),Z1468,Z2225,(R (R Z3180 u61 61) u64 64)⟩,⟨(R u1 Z808 1),(R Z1586 u91 91),Z2396,Z3519⟩,⟨Z1034,(R Z1798 u67 67),Z2653,Z3805⟩,⟨Z1216,(R u71 Z2004 71),Z2821,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4090,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 (R u27 Z1232 27) 57),(R u112 Z2039 112),Z2834⟩,⟨Z590,(R Z1479 u125 125),Z2251,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u65 Z828 65),(R Z1612 u64 64),(R u112 Z2409 112),Z3563⟩,⟨Z1043,Z1828,(R u124 Z2681 124),Z3826⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4109,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1307,(R u121 Z2093 121),Z2854⟩,⟨(R u6 Z641 6),Z1502,(R Z2302 u61 61),(R (R Z3262 u123 123) u128 128)⟩,⟨(R Z892 u66 66),Z1661,Z2434,Z3602⟩,⟨(R u70 Z1095 70),Z1866,Z2730,Z3874⟩⟩,⟨⟨⟨(R u12 Z424 12),Z4130,(R u12 Z424 12),(R u12 Z424 12)⟩,(R u27 (R u12 Z1378 12) 27),Z2154,(R Z2906 u128 128)⟩,⟨(R u70 Z679 70),Z1526,Z2335,Z3375⟩,⟨Z931,Z1730,(R u57 Z2502 57),Z3712⟩,⟨(R u71 Z1148 71),(R u6 Z1923 6),Z2761,Z4037⟩⟩,⟨⟨⟨(R u12 Z478 12),Z4157,(R u12 Z478 12),(R u12 Z478 12)⟩,Z1433,Z2197,(R u57 Z2952 57)⟩,⟨(R u71 Z730 71),Z1562,Z2365,Z3441⟩,⟨Z994,Z1775,(R Z2619 u59 59),Z3756⟩,⟨Z1194,(R u7 Z1977 7),(R Z2805 u114 114),Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R Z4095 u50 50) u114 114),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R u121 Z1252 121),(R u112 Z2051 112),Z2838⟩,⟨(R Z602 u5 5),Z1485,(R u112 Z2260 112),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u65 Z835 65),Z1619,(R u112 Z2413 112),Z3569⟩,⟨(R Z1053 u69 69),Z1833,(R u124 Z2691 124),Z3830⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4114,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1319 u122 122),(R u121 Z2102 121),Z2858⟩,⟨(R u6 Z648 6),Z1511,Z2309,Z3319⟩,⟨(R (R Z897 u66 66) u114 114),(R u65 Z1679 65),(R u112 Z2470 112),Z3616⟩,⟨(R u70 Z1102 70),Z1884,Z2739,Z3879⟩⟩,⟨⟨⟨(R u12 Z434 12),Z4135,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1386,(R Z2166 u122 122),(R Z2911 u128 128)⟩,⟨(R u7 Z695 7),Z1534,Z2346,Z3382⟩,⟨(R (R Z949 u67 67) u91 91),(R (R Z1745 u66 66) u114 114),(R u121 Z2525 121),Z3719⟩,⟨(R u71 Z1155 71),(R u70 Z1935 70),(R Z2776 u50 50),Z4042⟩⟩,⟨⟨⟨(R u27 Z490 27),Z4163,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1456,Z2214,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R u12 Z751 12),Z1570,(R u112 Z2369 112),Z3489⟩,⟨Z1003,Z1784,Z2627,Z3786⟩,⟨Z1202,(R u71 Z1993 71),Z2811,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4100,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,(R u57 Z2067 57),Z2843⟩,⟨Z612,Z1490,Z2276,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z847,Z1630,(R u112 Z2418 112),Z3575⟩,⟨(R u6 Z1073 6),Z1840,Z2703,Z3839⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4119,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R u27 Z1344 27) u59 59),(R u121 Z2109 121),(R Z2884 u64 64)⟩,⟨(R u70 Z664 70),Z1516,Z2320,Z3331⟩,⟨(R u27 Z903 27),(R u65 Z1685 65),(R (R u112 Z2482 112) u128 128),Z3653⟩,⟨(R u7 Z1120 7),Z1892,(R Z2748 u125 125),Z3883⟩⟩,⟨⟨⟨Z457,(R (R Z4147 u50 50) u114 114),Z457,Z457⟩,Z1412,Z2170,(R u57 Z2926 57)⟩,⟨(R u71 Z714 71),(R u27 Z1541 27),(R u112 Z2356 112),Z3390⟩,⟨Z976,Z1749,(R u121 Z2532 121),Z3733⟩,⟨Z1170,(R u70 Z1944 70),Z2787,Z4047⟩⟩,⟨⟨(R (R (R Z524 u67 67) u76 76) u91 91),Z1462,(R Z2221 u123 123),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨(R u1 Z795 1),(R Z1582 u91 91),Z2380,Z3510⟩,⟨(R Z1027 u5 5),(R Z1795 u67 67),(R Z2645 u123 123),Z3792⟩,⟨(R Z1212 u72 72),(R u71 Z2000 71),Z2817,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u7 Z297 7),Z4104,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1294,(R u57 Z2076 57),Z2847⟩,⟨Z625,Z1494,Z2285,Z3257⟩,⟨Z872,(R Z1638 u128 128),Z2422,Z3589⟩,⟨(R u70 Z1086 70),Z1850,(R Z2722 u61 61),Z3861⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z4125 u50 50) u114 114),(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R u27 Z1348 27) u59 59),Z2138,Z2891⟩,⟨(R u70 Z673 70),Z1520,(R Z2327 u125 125),Z3339⟩,⟨(R u27 Z916 27),Z1704,(R (R u112 Z2486 112) u128 128),Z3690⟩,⟨(R u71 Z1139 71),(R Z1902 u69 69),Z2753,Z4032⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),(R (R Z4152 u50 50) u114 114),(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,(R (R Z1422 u76 76) u91 91),(R Z2193 u59 59),(R u121 Z2942 121)⟩,⟨(R u71 Z723 71),Z1549,Z2360,Z3433⟩,⟨Z985,Z1760,Z2610,Z3743⟩,⟨Z1181,(R u70 Z1950 70),(R Z2800 u114 114),Z4052⟩⟩,⟨⟨(R u12 Z551 12),Z1471,(R u12 Z2227 12),(R (R Z3181 u61 61) u64 64)⟩,⟨(R u1 Z811 1),Z1587,Z2398,Z3521⟩,⟨Z1035,Z1799,Z2654,Z3806⟩,⟨(R u57 (R u27 Z1220 27) 57),Z2005,Z2823,Z4085⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1832371 ok1832371)
