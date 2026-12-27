import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2457881 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17248936145) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 3408231) (lf 12013854883) (lf 12013854883)) (lf 103916399665309) (lf 122610379350219)) (node (node (lf 647199) (lf 1711436585126035516) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 14630469637) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570617411) (lf 69825364451407)) (node (node (lf 7822230218758660702340) (lf 3178765) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702697) (lf 16643981329) (lf 11879702697) (lf 11879702697)) (lf 113263389532354) (lf 59930162520133)) (node (node (lf 2214830101) (lf 3440955) (lf 2214830101) (lf 2214830101)) (node (lf 31339638497305) (lf 125358956118106) (lf 31339638497305) (lf 31339638497305)) (lf 5839151171) (lf 16712016103))) (node (node (node (lf 1597587) (lf 811091) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 3424627) (lf 99517145063587) (lf 99517145063587)) (lf 1432213954964602910) (lf 51133398294605)) (node (node (lf 401425) (lf 210015244501054) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 1105937) (lf 102815948431523) (lf 102815948431523)) (lf 11953868503918561476612) (lf 1144037465621381278)) (node (node (lf 18143619768329) (lf 3162391) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170915) (lf 138548666662936) (lf 12148170915) (lf 12148170915)) (lf 14832738507) (lf 130307766132933)) (node (node (lf 8117414157133615939732) (lf 3162439) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12416622745) (lf 139653412798566) (lf 12416622745) (lf 12416622745)) (lf 1531274456545771588) (lf 7315677259))) (node (node (node (lf 581639) (lf 16712130791) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 3416479) (lf 56628003282983) (lf 56628003282983)) (lf 17114325151) (lf 123709890977997)) (node (node (lf 10134659219) (lf 17249067261) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 15033171975) (lf 11879686309) (lf 11879686309)) (lf 12027736546106338197510) (lf 123710025179297)) (node (node (lf 119307817394325) (lf 3293473) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339638464533) (lf 119858847760436) (lf 31339638464533) (lf 31339638464533)) (lf 7449731147) (lf 108202919607636519910162470)) (node (node (lf 12819095707) (lf 3391829) (lf 12819095707) (lf 12819095707)) (lf 34638576115739) (lf 52232641470535) (lf 8389500973))) (node (node (node (lf 9887797121271134814212) (lf 1153058410315186360) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 139269) (lf 22542605918217) (lf 22542605918217)) (lf 17248526497) (lf 8265136760400524181660)) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 12080021521) (lf 7449600047) (lf 7449600047)) (lf 1044953874766020804) (lf 6778806339)) (node (node (lf 87421711769747) (lf 3178801) (lf 87421711769747) (lf 87421711769747)) (node (lf 846776247694688404) (lf 14227783764) (lf 846776247694688404) (lf 846776247694688404)) (lf 1513254010252525584) (lf 9076870068535266164902)) (node (node (lf 8264866511433774596240) (lf 3277149) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9224227823600260169882) (lf 136904298930329) (lf 8523735087)))) (node (node (node (node (lf 548871) (lf 15906709681) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 3211625) (lf 1351717) (lf 1351717)) (lf 12685058221) (lf 138003676356763)) (node (node (lf 1433745) (lf 139105067049149) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 15301640197) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 105784551419033653416149022)) (node (node (lf 47830433718291) (lf 3293453) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686313) (lf 17046683665) (lf 11879686313) (lf 11879686313)) (lf 5436448843) (lf 59930430971941)) (node (node (lf 6241361941) (lf 3178813) (lf 6241361941) (lf 6241361941)) (node (lf 1405189058262794264) (lf 139652607492186) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 102157552558725185994768402) (lf 1908965))) (node (node (node (lf 73733) (lf 2056439) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 3252619) (lf 125906229436579) (lf 125906229436579)) (lf 17114325179) (lf 68725718605853)) (node (node (lf 1450129) (lf 141304358887647) (lf 1450129) (lf 1450129)) (node (lf 102266259726498) (lf 11274616839) (lf 102266259726498) (lf 102266259726498)) (lf 15369543875) (lf 53332555735073)) (node (node (lf 10330320810210796666888) (lf 3293463) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1466515) (lf 116559507521576) (lf 1466515) (lf 1466515)) (lf 15906513101) (lf 1062977070778040516)) (node (node (lf 4228128799) (lf 3162443) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 1531274456545656852) (lf 7449894955))) (node (node (node (lf 1630343) (lf 2023655) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 3539325) (lf 96218610196643) (lf 96218610196643)) (lf 17248542909) (lf 139103053766869)) (node (node (lf 10403111059) (lf 2105599) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 15435874311) (lf 15906218149) (lf 15906218149)) (lf 127007486173379) (lf 123709890896033)) (node (node (lf 6789122479188201341064) (lf 3227941) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464594523139899412) (lf 136351522422836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 100949364644900102929465414) (lf 131407277777123)) (node (node (lf 14966841503) (lf 3539285) (lf 14966841503) (lf 14966841503)) (lf 11584834534455804051482) (lf 1540282755446358038) (lf 15906676941))) (node (node (node (lf 1286277) (lf 17114833147) (lf 1286277) (lf 1286277)) (node (lf 89462576903014139050622984) (lf 10200743941) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 855787295642878112) (lf 9298167940976408625308)) (node (node (lf 86321931657363) (lf 3260675) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 14227767313) (lf 16040468655) (lf 16040468655)) (lf 1044953874766020744) (lf 6913024035)) (node (node (lf 120409073885339) (lf 3309875) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416508055) (lf 126458065109076) (lf 12416508055) (lf 12416508055)) (lf 1712335) (lf 57731273498665)) (node (node (lf 3422855203) (lf 3375457) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 52233044189259) (lf 16040911055)))) (node (node (node (node (lf 9518817198302440767492) (lf 17248886961) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 3391851) (lf 29140078370853) (lf 29140078370853)) (lf 16980091037) (lf 9224371956933029609626)) (node (node (lf 1695879) (lf 1153060609606910140) (lf 1695879) (lf 1695879)) (node (lf 32438613270563) (lf 16643981317) (lf 32438613270563) (lf 32438613270563)) (lf 14161600707) (lf 123710025195679)) (node (node (lf 10268893331) (lf 3244303) (lf 10268893331) (lf 10268893331)) (node (lf 3959857203) (lf 102264782405656) (lf 3959857203) (lf 3959857203)) (lf 5436448837) (lf 13134568226422340206628)) (node (node (lf 12684861595) (lf 3277119) (lf 12684861595) (lf 12684861595)) (node (lf 16711622837) (lf 138553498501216) (lf 16711622837) (lf 16711622837)) (lf 14698569923) (lf 15638241449))) (node (node (node (lf 1122437) (lf 2056419) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 3449251) (lf 125906229502117) (lf 125906229502117)) (lf 17114325167) (lf 68725987057741)) (node (node (lf 1812111379) (lf 9445881521099734106302) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 12482723847) (lf 7315234859) (lf 7315234859)) (lf 15369609413) (lf 12986944728738600452128)) (node (node (lf 10330428900450345582600) (lf 3162395) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538930286643) (lf 125355600674856) (lf 33538930286643) (lf 33538930286643)) (lf 8707854109071898132676) (lf 1062977070777794724)) (node (node (lf 6375596059) (lf 3342667) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 121510599237781) (lf 1630363545496010794))) (node (node (node (lf 11342651529) (lf 25233924152) (lf 11342651529) (lf 11342651529)) (node (lf 127005338443943) (lf 3441023) (lf 127005338443943) (lf 127005338443943)) (lf 12819243169) (lf 123709890928845)) (node (node (lf 14161240211) (lf 17249050849) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 16912449543) (lf 3288719399) (lf 3288719399)) (lf 14027382921) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576584) (lf 3227943) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447589) (lf 12482953274) (lf 103916265447589) (lf 103916265447589)) (lf 13893198023) (lf 128108608413863)) (node (node (lf 10625473221738958618640) (lf 3473751) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105016045559963) (lf 15101272277) (lf 139104127590605))) (node (node (node (lf 1679517) (lf 17114816699) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582280) (lf 12080021509) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1153025970560958624) (lf 53332690001999)) (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 14630469649) (lf 12819226791) (lf 12819226791)) (lf 6107537483) (lf 15369789635)) (node (node (lf 837756402579759250) (lf 3473717) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16577257623) (lf 14630469718) (lf 16577257623) (lf 16577257623)) (lf 15101206733) (lf 1621361843598295080)) (node (node (lf 6644097059) (lf 3514795) (lf 6644097059) (lf 6644097059)) (lf 68723570810909) (lf 52232909905995) (lf 140203773452495)))) (node (node (node (node (lf 1204359) (lf 1071986469257216176) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 3285391) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 53332555817045)) (node (node (lf 927837191354318982) (lf 2089087) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3959775267) (lf 17046683653) (lf 3959775267) (lf 3959775267)) (lf 1613893) (lf 140202699612319)) (node (node (lf 1253401) (lf 3178773) (lf 1253401) (lf 1253401)) (node (lf 3959840787) (lf 123155503644696) (lf 3959840787) (lf 3959840787)) (lf 7315497029) (lf 130307766132963)) (node (node (lf 14832378013) (lf 3178821) (lf 14832378013) (lf 14832378013)) (node (lf 12416524441) (lf 138553766936676) (lf 12416524441) (lf 12416524441)) (lf 51132995625029) (lf 16712016041))) (node (node (node (lf 1105927) (lf 1859763) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 3187075) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114325179) (lf 105180088500219139439820828)) (node (node (lf 3422740499) (lf 9408965512754617893054) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 704519) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 123710025212113)) (node (node (lf 88520954929289) (lf 3178785) (lf 88520954929289) (lf 88520954929289)) (node (lf 33538661834773) (lf 139649252048936) (lf 33538661834773) (lf 33538661834773)) (lf 6376005711) (lf 61029808365639)) (node (node (lf 10805829783) (lf 3244369) (lf 10805829783) (lf 10805829783)) (lf 34638710399003) (lf 990910679573217428) (lf 8389501029))) (node (node (node (lf 630801) (lf 141303956185305) (lf 630801) (lf 630801)) (node (lf 15503515811) (lf 57349) (lf 15503515811) (lf 15503515811)) (lf 12685090977) (lf 139103322218653)) (node (node (lf 46730922074131) (lf 2105593) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243499) (lf 10200743953) (lf 4228243499) (lf 4228243499)) (lf 15638077637) (lf 9445746396616225063072)) (node (node (lf 50031738740763) (lf 3457321) (lf 50031738740763) (lf 50031738740763)) (node (lf 6936804533563976614036) (lf 126456320278586) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16040714439) (lf 9076870068535266394310)) (node (node (lf 15100813471) (lf 3440987) (lf 15100813471) (lf 15100813471)) (lf 9224227824150620029098) (lf 14564368537) (lf 8523735143))) (node (node (node (lf 385041) (lf 68726792364093) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 14227767301) (lf 128104447402149) (lf 128104447402149)) (lf 5033730115) (lf 69825498701855)) (node (node (lf 117110136316053) (lf 3383707) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 15301640209) (lf 1450033) (lf 1450033)) (lf 113813212455107) (lf 1035953273856082082)) (node (node (lf 2214830107) (lf 3211577) (lf 2214830107) (lf 2214830107)) (node (lf 1107986675349635222) (lf 16643981398) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 6107603027) (lf 128108608659625)) (node (node (lf 11476967587) (lf 3457381) (lf 11476967587) (lf 11476967587)) (lf 12685107373) (lf 12765570287955624935450) (lf 17248936173))))) (node (node (node (node (node (lf 286725) (lf 17248936113) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 3424615) (lf 15235080355) (lf 15235080355)) (lf 139100906021045) (lf 138003676373211)) (node (node (lf 647215) (lf 1711436585126035516) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 14630821978) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644359235) (lf 69825364451359)) (node (node (lf 7822230220957683957892) (lf 3195149) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702697) (lf 16644186232) (lf 11879702697) (lf 11879702697)) (lf 119860593524939) (lf 59930162520101)) (node (node (lf 4093911069) (lf 3473723) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119913) (lf 126458467762266) (lf 66524279119913) (lf 66524279119913)) (lf 5839151123) (lf 136904835915945))) (node (node (node (lf 1597603) (lf 811059) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 3473779) (lf 125905424130211) (lf 125905424130211)) (lf 1564859) (lf 68725718605909)) (node (node (lf 663569) (lf 1720444884026638398) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 1187975) (lf 102816082649251) (lf 102816082649251)) (lf 11953940561512599404548) (lf 1144036915530023070)) (node (node (lf 31338296188951) (lf 3211543) (lf 31338296188951) (lf 31338296188951)) (node (lf 12148170899) (lf 139648178307096) (lf 12148170899) (lf 12148170899)) (lf 15906480331) (lf 130307766132901)) (node (node (lf 1302559) (lf 3211591) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 138555109113976) (lf 16711622837) (lf 16711622837)) (lf 1531274456545771540) (lf 7315677227))) (node (node (node (lf 1122439) (lf 2040055) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 3441021) (lf 56628003266595) (lf 56628003266595)) (lf 12819341497) (lf 139103322218715)) (node (node (lf 10403094675) (lf 17249067257) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 15033491552) (lf 12685025453) (lf 12685025453)) (lf 13893165251) (lf 123710025113761)) (node (node (lf 101715094446217) (lf 3391779) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363464596172608782372) (lf 123157382692916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6375989319) (lf 13208337187768711561254)) (node (node (lf 14966579355) (lf 3424597) (lf 14966579355) (lf 14966579355)) (lf 34638576050203) (lf 52232641470487) (lf 68726792429645))) (node (node (node (lf 1286289) (lf 1153058410315055288) (lf 1286289) (lf 1286289)) (node (lf 57728185999399) (lf 1187845) (lf 57728185999399) (lf 57728185999399)) (lf 12416589985) (lf 9298167940976811344028)) (node (node (lf 46732801187861) (lf 3195139) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 12080783412) (lf 11879702699) (lf 11879702699)) (lf 972891882010476680) (lf 6778806307)) (node (node (lf 102815008792731) (lf 3211569) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163456660) (lf 119860995244116) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448525) (lf 9076870067985174806694)) (node (node (lf 1335331) (lf 3342685) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 16711884953) (lf 69826438291535)))) (node (node (node (node (lf 286739) (lf 17248919729) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 3228009) (lf 29139809902627) (lf 29139809902627)) (lf 12685058205) (lf 9224371956933029675210)) (node (node (lf 1695889) (lf 141304224653533) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 15301910628) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161584323) (lf 105785658228184424664121374)) (node (node (lf 47830836387863) (lf 3326221) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450157) (lf 17046839422) (lf 1450157) (lf 1450157)) (lf 5167996997) (lf 57731139018789)) (node (node (lf 6241624093) (lf 3277117) (lf 6241624093) (lf 6241624093)) (node (lf 1515701) (lf 125359358771296) (lf 1515701) (lf 1515701)) (lf 14698586323) (lf 15638241449))) (node (node (node (lf 172037) (lf 2023651) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 3375481) (lf 99517413531813) (lf 99517413531813)) (lf 1564847) (lf 53332555767885)) (node (node (lf 1712273) (lf 141304358756543) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 11275395112) (lf 1417261) (lf 1417261)) (lf 117111747289283) (lf 1585320401457348688)) (node (node (lf 10330428900450345598996) (lf 3408153) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550824099) (lf 11274993704) (lf 12550824099) (lf 12550824099)) (lf 14832738501) (lf 1062977070778040484)) (node (node (lf 6375612447) (lf 3195211) (lf 6375612447) (lf 6375612447)) (lf 12416524441) (lf 121510330785989) (lf 6644391979))) (node (node (node (lf 1122313) (lf 2039929) (lf 1122313) (lf 1122313)) (node (lf 11342766243) (lf 3359103) (lf 11342766243) (lf 11342766243)) (lf 12819308721) (lf 121510733455517)) (node (node (lf 12013723795) (lf 17249067233) (lf 12013723795) (lf 12013723795)) (node (lf 15906349229) (lf 15436144742) (lf 15906349229) (lf 15906349229)) (lf 1035941177349128326) (lf 141302345474209)) (node (node (lf 7969714099905612644488) (lf 3309861) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608667668) (lf 138550545711156) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448519) (lf 128108608643271)) (node (node (lf 8191210140627843104918) (lf 3359063) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455803985946) (lf 1540278906820018198) (lf 15906676909))) (node (node (node (lf 1417349) (lf 16980599003) (lf 1417349) (lf 1417349)) (node (lf 89464347826477860678582308) (lf 10201636888) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1153025970829459632) (lf 1826911)) (node (node (lf 99516071190675) (lf 3326211) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 14228267092) (lf 11745452199) (lf 11745452199)) (lf 1044953874766004360) (lf 811075)) (node (node (lf 102815008776339) (lf 3375413) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819259543) (lf 136353669906516) (lf 12819259543) (lf 12819259543)) (lf 15101206735) (lf 66527500754985)) (node (node (lf 6644080675) (lf 3408225) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 52233044189211) (lf 16040911023)))) (node (node (node (node (lf 1204357) (lf 15638077617) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 3441003) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971885) (lf 9224362949183415074970)) (node (node (lf 1433759) (lf 1153060609606779068) (lf 1433759) (lf 1433759)) (node (lf 3959791659) (lf 16644087928) (lf 3959791659) (lf 3959791659)) (lf 15235342531) (lf 140202833862863)) (node (node (lf 10671562903) (lf 3260687) (lf 10671562903) (lf 10671562903)) (node (lf 3557187619) (lf 116558433779736) (lf 3557187619) (lf 3557187619)) (lf 6241787981) (lf 13134550210374361710628)) (node (node (lf 14832345243) (lf 3309887) (lf 14832345243) (lf 14832345243)) (node (lf 1515689) (lf 139653010145376) (lf 1515689) (lf 1515689)) (lf 14698569875) (lf 2040041))) (node (node (node (lf 1220741) (lf 2056403) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 3473785) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325151) (lf 68725987057693)) (node (node (lf 3422724115) (lf 9445881521099733975230) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 12483354682) (lf 4094009381) (lf 4094009381)) (lf 15369674949) (lf 1585320401457250336)) (node (node (lf 88520954929301) (lf 3195163) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638579237) (lf 126455112319016) (lf 31339638579237) (lf 31339638579237)) (lf 1695823) (lf 1892455)) (node (node (lf 4228112407) (lf 3457359) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 119311307415701) (lf 1630362445313294378))) (node (node (node (lf 6198790635083801870468) (lf 206716307046456) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15503532199) (lf 3473791) (lf 15503532199) (lf 15503532199)) (lf 17248542897) (lf 139103322218709)) (node (node (lf 7748434236364146507923) (lf 2105597) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 16912539772) (lf 4228259887) (lf 4228259887)) (lf 15638143175) (lf 9445746397716005191840)) (node (node (lf 7969822190145161560200) (lf 3309863) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916265447573) (lf 119859250413626) (lf 103916265447573) (lf 103916265447573)) (lf 14966972619) (lf 131407143526599)) (node (node (lf 10625756950164884652048) (lf 3490135) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 103916399648923) (lf 136904298930389) (lf 139104127590573))) (node (node (node (lf 1679533) (lf 16846119099) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678565896) (lf 12080685108) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1153024871049330848) (lf 69825498701911)) (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 14630920282) (lf 16040452263) (lf 16040452263)) (lf 6107553867) (lf 15369789603)) (node (node (lf 981871590655615122) (lf 3506485) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855785096216887446) (lf 15033172054) (lf 855785096216887446) (lf 855785096216887446)) (lf 1843409) (lf 15638257893)) (node (node (lf 6644129827) (lf 3375461) (lf 6644129827) (lf 6644129827)) (lf 11658617006051033448476) (lf 52232909905947) (lf 140203773452463)))) (node (node (node (node (lf 1335431) (lf 1153052362329948336) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 3482023) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705583) (lf 53332555817037)) (node (node (lf 1187857) (lf 69826438225983) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 17046741118) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412128323) (lf 1144037465621479630)) (node (node (lf 18143619768341) (lf 3195157) (lf 18143619768341) (lf 18143619768341)) (node (lf 11289668610479358230546) (lf 125354526933016) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 7315628109) (lf 128108474425541)) (node (node (lf 12684861589) (lf 3195205) (lf 12684861589) (lf 12684861589)) (node (lf 16711622825) (lf 139653278580836) (lf 16711622825) (lf 16711622825)) (lf 51132995624981) (lf 7449976931))) (node (node (node (lf 73735) (lf 1728691) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 3219847) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866543) (lf 105181121531399715726917660)) (node (node (lf 5570224147) (lf 141304359002361) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 1106006) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 141302345490653)) (node (node (lf 119307817394327) (lf 3211553) (lf 119307817394327) (lf 119307817394327)) (node (lf 29140480991253) (lf 102266661453876) (lf 29140480991253) (lf 29140480991253)) (lf 7449747535) (lf 61029808136231)) (node (node (lf 12819112095) (lf 3342673) (lf 12819112095) (lf 12819112095)) (lf 33539064487979) (lf 972894631594852500) (lf 7315693645))) (node (node (node (lf 237573) (lf 141303956054201) (lf 237573) (lf 237573)) (node (lf 15503581351) (lf 1105925) (lf 15503581351) (lf 15503581351)) (lf 17248526521) (lf 139103053717709)) (node (node (lf 46732801122323) (lf 17249018081) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 10201735192) (lf 7449468971) (lf 7449468971)) (lf 15638143173) (lf 1859683)) (node (node (lf 50031738707987) (lf 3522857) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163571364) (lf 136351925076026) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040845519) (lf 9076870068535266394278)) (node (node (lf 10805813401) (lf 3490139) (lf 10805813401) (lf 10805813401)) (lf 9224227824150620029082) (lf 136903762026649) (lf 7449927759))) (node (node (node (lf 647185) (lf 208915598770268) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 14228168788) (lf 128104984289447) (lf 128104984289447)) (lf 5570601027) (lf 52232909938767)) (node (node (lf 117110136348821) (lf 3178761) (lf 117110136348821) (lf 117110136348821)) (node (lf 1369121227842879504) (lf 15302008932) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 120410416455883) (lf 1876069)) (node (node (lf 1946378261) (lf 3277113) (lf 1946378261) (lf 1946378261)) (node (lf 1107989974287171734) (lf 16912449622) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 5704933443) (lf 16712016103)) (node (node (lf 12013838499) (lf 3506533) (lf 12013838499) (lf 12013838499)) (lf 12685107357) (lf 12765561280206010400794) (lf 16040960209))))) (node (node (node (node (node (lf 155655) (lf 16040730801) (lf 155655) (lf 155655)) (node (lf 15235113123) (lf 3457383) (lf 15235113123) (lf 15235113123)) (lf 139100906021037) (lf 122610379350171)) (node (node (lf 9961593105864873607174) (lf 141304224768237) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 15033171973) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644392003) (lf 69825364418639)) (node (node (lf 7822230220957885309060) (lf 3244301) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450159) (lf 16912449553) (lf 1450159) (lf 1450159)) (lf 119860593516738) (lf 55531981545509)) (node (node (lf 6241394717) (lf 3506491) (lf 6241394717) (lf 6241394717)) (node (lf 66524279119897) (lf 136354072559706) (lf 66524279119897) (lf 66524279119897)) (lf 6107586627) (lf 15638257833))) (node (node (node (lf 873787397950718084) (lf 679987) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 3506547) (lf 99517413499043) (lf 99517413499043)) (lf 12819325103) (lf 51133398294557)) (node (node (lf 1187977) (lf 1720444884026638398) (lf 1187977) (lf 1187977)) (node (lf 95669055742114) (lf 10200743943) (lf 95669055742114) (lf 95669055742114)) (lf 13758931139) (lf 1843297)) (node (node (lf 18143619751945) (lf 3227927) (lf 18143619751945) (lf 18143619751945)) (node (lf 1532083) (lf 98967321215016) (lf 1532083) (lf 1532083)) (lf 14027432133) (lf 128108474179749)) (node (node (lf 2214846491) (lf 3227975) (lf 2214846491) (lf 2214846491)) (node (lf 101716973658265) (lf 139654620758136) (lf 101716973658265) (lf 101716973658265)) (lf 1531270608053633044) (lf 7315480619))) (node (node (node (lf 1237127) (lf 17114783975) (lf 1237127) (lf 1237127)) (node (lf 10846892702916925472774) (lf 3473789) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12819341489) (lf 123709890977949)) (node (node (lf 12013707411) (lf 17249067257) (lf 12013707411) (lf 12013707411)) (node (lf 15906250925) (lf 15301640199) (lf 15906250925) (lf 15906250925)) (lf 15503777987) (lf 141302345474265)) (node (node (lf 119309428007061) (lf 3424547) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608782356) (lf 125356405981236) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449731143) (lf 13208364209916567142438)) (node (node (lf 12819095703) (lf 3473749) (lf 12819095703) (lf 12819095703)) (lf 32439015923739) (lf 52232641372183) (lf 68726792429613))) (node (node (node (lf 1417361) (lf 1121531562716496056) (lf 1417361) (lf 1417361)) (node (lf 57727112241161) (lf 1089553) (lf 57727112241161) (lf 57727112241161)) (lf 17248493745) (lf 9298167940976811278492)) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 12482723857) (lf 11879702695) (lf 11879702695)) (lf 1044949476048404616) (lf 843875)) (node (node (lf 102814874558611) (lf 3309873) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819308723) (lf 123159530176596) (lf 12819308723) (lf 12819308723)) (lf 14027448525) (lf 1908841)) (node (node (lf 2617548835) (lf 3318163) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 1117015867454554264) (lf 69826438291503)))) (node (node (node (node (lf 548883) (lf 15906513073) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 3309929) (lf 55528088969251) (lf 55528088969251)) (lf 16980091061) (lf 8191345281055680184474)) (node (node (lf 1302663) (lf 139104127525053) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 15435874309) (lf 1400875) (lf 1400875)) (lf 15235326147) (lf 123710025195727)) (node (node (lf 10256524826167014998022) (lf 3162383) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1450153) (lf 92369177608216) (lf 1450153) (lf 1450153)) (lf 6241755211) (lf 59930162274341)) (node (node (lf 10805813403) (lf 3162431) (lf 10805813403) (lf 10805813403)) (node (lf 12416622761) (lf 126458870415456) (lf 12416622761) (lf 12416622761)) (lf 14295916739) (lf 16712016101))) (node (node (node (lf 303109) (lf 2023635) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 3408249) (lf 125905692598437) (lf 125905692598437)) (lf 1564831) (lf 68725987057749)) (node (node (lf 1204243) (lf 140203773386943) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 12080021511) (lf 3020251173) (lf 3020251173)) (lf 125908377182403) (lf 12986944728738600452128)) (node (node (lf 10330428896601853558792) (lf 3424537) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550824083) (lf 119858042454056) (lf 12550824083) (lf 12550824083)) (lf 15906480325) (lf 1044961022799544484)) (node (node (lf 2080595991) (lf 3244363) (lf 2080595991) (lf 2080595991)) (lf 16711622825) (lf 117112149942421) (lf 1630363545496207434))) (node (node (node (lf 9739988966106397196292) (lf 25233924200) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127004935774371) (lf 3383707) (lf 127004935774371) (lf 127004935774371)) (lf 12819308705) (lf 139103053766861)) (node (node (lf 14161207443) (lf 17249050873) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488486564) (lf 16643981319) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027382981) (lf 141302345441441)) (node (node (lf 7969822190145161576596) (lf 3162407) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447603) (lf 139650057355316) (lf 103916265447603) (lf 103916265447603)) (lf 14966989007) (lf 131407277777063)) (node (node (lf 1318945) (lf 3408215) (lf 1318945) (lf 1318945)) (lf 11584825526706189451290) (lf 1540282755446259734) (lf 16980484301))) (node (node (node (lf 1679493) (lf 16980598971) (lf 1679493) (lf 1679493)) (node (lf 89464347790445215167578120) (lf 11274616837) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1153025970829459616) (lf 53332690034775)) (node (node (lf 117108257235091) (lf 3350935) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 704529) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 811043)) (node (node (lf 120409073901723) (lf 3391797) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819161239) (lf 138552693194836) (lf 12819161239) (lf 12819161239)) (lf 15101206733) (lf 66527500738601)) (node (node (lf 2886000675) (lf 3440993) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 51133398278219) (lf 17114718415)))) (node (node (node (node (lf 1335429) (lf 1153052362330144976) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 3457387) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 9224371956382669815962)) (node (node (lf 1695903) (lf 1139548160517701820) (lf 1695903) (lf 1695903)) (node (lf 3154468899) (lf 16912449541) (lf 3154468899) (lf 3154468899)) (lf 15235375299) (lf 140202833862815)) (node (node (lf 10671546515) (lf 3293455) (lf 10671546515) (lf 10671546515)) (node (lf 3557187603) (lf 10201251864) (lf 3557187603) (lf 3557187603)) (lf 7315529805) (lf 13134568224772871192612)) (node (node (lf 10805813397) (lf 3350935) (lf 10805813397) (lf 10805813397)) (node (lf 1515673) (lf 126459138850916) (lf 1515673) (lf 1515673)) (lf 981901281160872082) (lf 16712016041))) (node (node (node (lf 1351813) (lf 2056371) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 3506553) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819325103) (lf 68725718556749)) (node (node (lf 5570207763) (lf 9445881521099197104318) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 14227767303) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 1585320401323032608)) (node (node (lf 84122774184073) (lf 3244315) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638579221) (lf 136350717116456) (lf 31339638579221) (lf 31339638579221)) (lf 5436465227) (lf 61029942616163)) (node (node (lf 6375858207) (lf 3178833) (lf 6375858207) (lf 6375858207)) (lf 34638710399027) (lf 121510330671253) (lf 1630363544824922154))) (node (node (node (lf 237585) (lf 206716307046456) (lf 237585) (lf 237585)) (node (lf 11745419427) (lf 3506559) (lf 11745419427) (lf 11745419427)) (lf 17248542881) (lf 123709890928797)) (node (node (lf 1220629) (lf 17249050849) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 17046683655) (lf 7449485359) (lf 7449485359)) (lf 14564253833) (lf 9445746397716005126304)) (node (node (lf 1269787) (lf 3408169) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 123157785346106) (lf 101716973625493) (lf 101716973625493)) (lf 16040714443) (lf 131407143526567)) (node (node (lf 10805829789) (lf 3359067) (lf 10805829789) (lf 10805829789)) (lf 103916399583387) (lf 123709622493337) (lf 1135037413527748780))) (node (node (node (lf 918828892453732484) (lf 1144052860663316666) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 12482723845) (lf 97318121824421) (lf 97318121824421)) (lf 1597507) (lf 53332690001951)) (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 15033171985) (lf 16040583343) (lf 16040583343)) (lf 6107521091) (lf 15504007363)) (node (node (lf 981886983952629915) (lf 3522869) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1107989974287270054) (lf 15301640278) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1728595) (lf 136904835916005)) (node (node (lf 87650737709102135901454371) (lf 3391845) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11658900734477227884572) (lf 12765570287955625001034) (lf 1144045712428351662)))) (node (node (node (node (lf 1597575) (lf 1153052362061512880) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 3359091) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823216705567) (lf 68725987057755)) (node (node (lf 139273) (lf 210015244632158) (lf 139273) (lf 139273)) (node (lf 96218878664867) (lf 139271) (lf 96218878664867) (lf 96218878664867)) (lf 55531042021443) (lf 1008928926708908190)) (node (node (lf 13745439023113) (lf 3227925) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482931) (lf 126454038577176) (lf 1482931) (lf 1482931)) (lf 14027432139) (lf 128108474425509)) (node (node (lf 14832345237) (lf 3227973) (lf 14832345237) (lf 14832345237)) (node (lf 16711622809) (lf 136354877866086) (lf 16711622809) (lf 16711622809)) (lf 46734814781461) (lf 7449976907))) (node (node (node (lf 188423) (lf 1126035161941164210) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 3375485) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 105181121517887267174711324)) (node (node (lf 3422773267) (lf 17249067261) (lf 3422773267) (lf 3422773267)) (node (lf 12684992683) (lf 14630469639) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 123710025212065)) (node (node (lf 119309428007063) (lf 3244321) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538930286629) (lf 116560312827956) (lf 33538930286629) (lf 33538930286629)) (lf 5302214727) (lf 13208364209916567371846)) (node (node (lf 14966595743) (lf 3227987) (lf 14966595743) (lf 14966595743)) (lf 33539064487963) (lf 990909030104334484) (lf 7315693613))) (node (node (node (lf 368669) (lf 136904835801273) (lf 368669) (lf 368669)) (node (lf 8486285992611741450374) (lf 1089543) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12685025441) (lf 139103053717661)) (node (node (lf 29139004497941) (lf 2105569) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 11274616849) (lf 4228243495) (lf 4228243495)) (lf 15637979273) (lf 6913040483)) (node (node (lf 10404224882845128286226) (lf 3162411) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163571348) (lf 138550948364346) (lf 846777897163571348) (lf 846777897163571348)) (lf 8781650092566125297862) (lf 8781695141208057757862)) (node (node (lf 15100813469) (lf 3539291) (lf 15100813469) (lf 15100813469)) (lf 9224227824150619963546) (lf 16711950553) (lf 7449927727))) (node (node (node (lf 253959) (lf 208915598770236) (lf 253959) (lf 253959)) (node (lf 128105521160359) (lf 704517) (lf 128105521160359) (lf 128105521160359)) (lf 6644342851) (lf 69825364451415)) (node (node (lf 6641530511650192507012) (lf 3211529) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 15435874321) (lf 11879702701) (lf 11879702701)) (lf 120410282221763) (lf 57731139264581)) (node (node (lf 4093878299) (lf 3359035) (lf 4093878299) (lf 4093878299)) (node (lf 1107989973884518550) (lf 17046683734) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 5704933395) (lf 1908967)) (node (node (lf 15235063971) (lf 3539301) (lf 15235063971) (lf 15235063971)) (lf 16980091067) (lf 12765570287405265141786) (lf 16040960177))))) (node (node (node (node (node (lf 286727) (lf 17248919785) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 3506535) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021021) (lf 121510733439131)) (node (node (lf 1302673) (lf 139105067180221) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 15033475168) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 69825364418591)) (node (node (lf 1237015) (lf 3260685) (lf 1237015) (lf 1237015)) (node (lf 11879686313) (lf 16912621692) (lf 11879686313) (lf 11879686313)) (lf 1679437) (lf 59930430971973)) (node (node (lf 4093878293) (lf 3522875) (lf 4093878293) (lf 4093878293)) (node (lf 66524279021593) (lf 138553095848026) (lf 66524279021593) (lf 66524279021593)) (lf 6107586579) (lf 16712016101))) (node (node (node (lf 1089541) (lf 203416228479026) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 3539315) (lf 125905692565667) (lf 125905692565667)) (lf 12819325087) (lf 68725718605901)) (node (node (lf 1319057) (lf 141304358953183) (lf 1319057) (lf 1319057)) (node (lf 102266259734699) (lf 10201653272) (lf 102266259734699) (lf 102266259734699)) (lf 14295802051) (lf 53332690051105)) (node (node (lf 31338296188949) (lf 3277079) (lf 31338296188949) (lf 31338296188949)) (node (lf 1466531) (lf 102265856147496) (lf 1466531) (lf 1466531)) (lf 14832771277) (lf 130307497435301)) (node (node (lf 2214846487) (lf 3342663) (lf 2214846487) (lf 2214846487)) (node (lf 136901614280873) (lf 139654889193596) (lf 136901614280873) (lf 136901614280873)) (lf 12544200348022960848916) (lf 7449894987))) (node (node (node (lf 1368199) (lf 2089207) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 3506557) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12819341473) (lf 121510733455565)) (node (node (lf 14161191059) (lf 17249067233) (lf 14161191059) (lf 14161191059)) (node (lf 12684992677) (lf 15301927012) (lf 12684992677) (lf 12684992677)) (lf 15503843527) (lf 123709890961569)) (node (node (lf 119309428072601) (lf 3457315) (lf 119309428072601) (lf 119309428072601)) (node (lf 11363446580124630417428) (lf 126455917625396) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449862223) (lf 13208364209366475784230)) (node (node (lf 14966579351) (lf 3490133) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051498) (lf 1540282755446358086) (lf 16980484325))) (node (node (node (lf 1679505) (lf 9445854497302006923448) (lf 1679505) (lf 1679505)) (node (lf 57727112224777) (lf 1187973) (lf 57727112224777) (lf 57727112224777)) (lf 17248428193) (lf 9298154428528259072156)) (node (node (lf 83418980732527781374738436) (lf 3227907) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 12483436602) (lf 12819243183) (lf 12819243183)) (lf 1044953874094915720) (lf 6913024067)) (node (node (lf 120407060603027) (lf 3195187) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819308711) (lf 125358553464916) (lf 12819308711) (lf 12819308711)) (lf 15101206735) (lf 66527500755045)) (node (node (lf 2885984291) (lf 3342687) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 1794139) (lf 17114718439)))) (node (node (node (node (lf 548899) (lf 17248886993) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 3359083) (lf 55528894275619) (lf 55528894275619)) (lf 16980091053) (lf 9224371956933029675162)) (node (node (lf 1433735) (lf 1153060609606910172) (lf 1433735) (lf 1433735)) (node (lf 3154485291) (lf 15436128358) (lf 3154485291) (lf 3154485291)) (lf 13624729795) (lf 140202833862875)) (node (node (lf 10256777031044682629126) (lf 3211535) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1466419) (lf 98966247473176) (lf 1466419) (lf 1466419)) (lf 7315497035) (lf 13134568226422340206660)) (node (node (lf 10537361557) (lf 3244351) (lf 10537361557) (lf 10537361557)) (node (lf 12416622745) (lf 136354475212896) (lf 12416622745) (lf 12416622745)) (lf 14295916691) (lf 136904835899561))) (node (node (node (lf 565253) (lf 2023603) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 3424633) (lf 125906229469349) (lf 125906229469349)) (lf 2089151) (lf 53332555767837)) (node (node (lf 1543675923) (lf 9445881521099734106334) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 12080701492) (lf 4094009387) (lf 4094009387)) (lf 14295867589) (lf 1585320401457348640)) (node (node (lf 10330428900450345598984) (lf 3490073) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482805) (lf 123156577386536) (lf 1482805) (lf 1482805)) (lf 15906611405) (lf 1062975421309026468)) (node (node (lf 4228112411) (lf 3293515) (lf 4228112411) (lf 4228112411)) (lf 16711622809) (lf 121510599237829) (lf 1630363545496207402))) (node (node (node (lf 9740061023700435124228) (lf 206716307046456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745435815) (lf 3408255) (lf 11745435815) (lf 11745435815)) (lf 17248542905) (lf 139103053766813)) (node (node (lf 12013756563) (lf 17249050873) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 16644104312) (lf 1433647) (lf 1433647)) (lf 15637995717) (lf 9445746397716005191888)) (node (node (lf 7969822186296669536392) (lf 3211559) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103915996995733) (lf 116560715481146) (lf 103915996995733) (lf 103915996995733)) (lf 16040730831) (lf 135805324288199)) (node (node (lf 53328528793625) (lf 3424599) (lf 53328528793625) (lf 53328528793625)) (lf 11584834533905444192282) (lf 12617996332616565440534) (lf 16980484269))) (node (node (node (lf 1417373) (lf 17114816731) (lf 1417373) (lf 1417373)) (node (lf 89464347826474012186542088) (lf 11275378728) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1153025970829394080) (lf 69825498701915)) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 1187926) (lf 16040452267) (lf 16040452267)) (lf 5167996995) (lf 15504023779)) (node (node (lf 120409073868947) (lf 3424565) (lf 120409073868947) (lf 120409073868947)) (node (lf 16577454231) (lf 139652204838996) (lf 16577454231) (lf 16577454231)) (lf 1712333) (lf 1621361843598311524)) (node (node (lf 3422871587) (lf 3490145) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 51133398278171) (lf 17114718383)))) (node (node (node (node (lf 1597573) (lf 1153052362330144944) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 3506539) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 1810525)) (node (node (lf 1695919) (lf 1153060608667254972) (lf 1695919) (lf 1695919)) (node (lf 3959808043) (lf 16912523388) (lf 3959808043) (lf 3959808043)) (lf 8338874188302428700867) (lf 140202699612367)) (node (node (lf 711652314142883974) (lf 3326223) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959840803) (lf 119856968712216) (lf 3959840803) (lf 3959840803)) (lf 6241755205) (lf 13134568226422339960868)) (node (node (lf 12684894365) (lf 3547567) (lf 12684894365) (lf 12684894365)) (node (lf 2039993) (lf 136354743648356) (lf 2039993) (lf 2039993)) (lf 1744981) (lf 1908905))) (node (node (node (lf 1613957) (lf 1859795) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 3539321) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12819325087) (lf 68725718556701)) (node (node (lf 1812127763) (lf 9445881518900173848766) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 14228185172) (lf 7315365933) (lf 7315365933)) (lf 8412670172895966150788) (lf 123710025212121)) (node (node (lf 119307280507029) (lf 3277083) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661834789) (lf 138549740404776) (lf 33538661834789) (lf 33538661834789)) (lf 5436465223) (lf 61029942616135)) (node (node (lf 10805829787) (lf 3211601) (lf 10805829787) (lf 10805829787)) (lf 34638710399019) (lf 990910679573217476) (lf 1941613))) (node (node (node (lf 368657) (lf 136905775456473) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 3539327) (lf 127005338427555) (lf 127005338427555)) (lf 12685090993) (lf 139103322218701)) (node (node (lf 29138736029715) (lf 17249018081) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 17046757502) (lf 3154468903) (lf 3154468903)) (lf 14564335813) (lf 9445746397715736690848)) (node (node (lf 50031738724379) (lf 3424553) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996881045) (lf 125356808634426) (lf 103915996881045) (lf 103915996881045)) (lf 14966972615) (lf 131407143297191)) (node (node (lf 10805829785) (lf 3391835) (lf 10805829785) (lf 10805829785)) (lf 7010609527555859234970) (lf 16711885013) (lf 1957999))) (node (node (node (lf 253969) (lf 2072701) (lf 253969) (lf 253969)) (node (lf 92919941079177) (lf 12483338298) (lf 92919941079177) (lf 92919941079177)) (lf 4765294659) (lf 69825498701903)) (node (node (lf 117108525703317) (lf 3547567) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 15033573472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175256455500821782594) (lf 15504007331)) (node (node (lf 1286173) (lf 3178809) (lf 1286173) (lf 1286173)) (node (lf 1107989974287270038) (lf 15435874390) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 5839167571) (lf 15638257893)) (node (node (lf 11208532131) (lf 3424613) (lf 11208532131) (lf 11208532131)) (lf 12685107381) (lf 12765570287955625000986) (lf 16040960233)))) (node (node (node (node (lf 1335443) (lf 1153051262549885104) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 3391859) (lf 95119098552483) (lf 95119098552483)) (lf 1432179320012783646) (lf 53332555816989)) (node (node (lf 270353) (lf 210015244632126) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 1187847) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 1144037465621479582)) (node (node (lf 31337759301653) (lf 3277077) (lf 31337759301653) (lf 31337759301653)) (node (lf 12550840499) (lf 136349643374616) (lf 12550840499) (lf 12550840499)) (lf 13758980293) (lf 130307497681093)) (node (node (lf 14832607389) (lf 3342661) (lf 14832607389) (lf 14832607389)) (node (lf 12416622761) (lf 138553901154406) (lf 12416622761) (lf 12416622761)) (lf 51132995510293) (lf 7449976875))) (node (node (node (lf 319495) (lf 17114800375) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 3391869) (lf 56627600613411) (lf 56627600613411)) (lf 17114325167) (lf 123709890978005)) (node (node (lf 5570256915) (lf 141304359002337) (lf 5570256915) (lf 5570256915)) (node (lf 15906218155) (lf 14630838362) (lf 15906218155) (lf 15906218155)) (lf 12027664488512300269574) (lf 141302345490649)) (node (node (lf 101715631349909) (lf 3277089) (lf 101715631349909) (lf 101715631349909)) (node (lf 33538930286613) (lf 12080300084) (lf 33538930286613) (lf 33538930286613)) (lf 6375989323) (lf 13208364209916567371814)) (node (node (lf 10671579287) (lf 3375445) (lf 10671579287) (lf 10671579287)) (lf 34638576115755) (lf 990910679573102740) (lf 8389501005))) (node (node (node (lf 630813) (lf 1153058410315186392) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 1106053) (lf 1384489) (lf 1384489)) (lf 17248526513) (lf 9298167940976811344076)) (node (node (lf 46731190542357) (lf 3162371) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 11275477032) (lf 7449468967) (lf 7449468967)) (lf 15638143185) (lf 827491)) (node (node (lf 10404368998033204142098) (lf 3309867) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 828761849185206420) (lf 139650460008506) (lf 828761849185206420) (lf 828761849185206420)) (lf 1712209) (lf 9076843046387410583718)) (node (node (lf 15100813465) (lf 3195229) (lf 15100813465) (lf 15100813465)) (lf 9224218816401005428890) (lf 15101272217) (lf 8523735119))) (node (node (node (lf 385031) (lf 208915598639164) (lf 385031) (lf 385031)) (node (lf 128104984289445) (lf 1089622) (lf 128104984289445) (lf 128104984289445)) (lf 5033746499) (lf 52232909938719)) (node (node (lf 7822122132367603810436) (lf 3227913) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702701) (lf 15436226662) (lf 11879702701) (lf 11879702701)) (lf 120410416439491) (lf 57731139264549)) (node (node (lf 6241361947) (lf 3391803) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 123159932829786) (lf 1515577) (lf 1515577)) (lf 6107619411) (lf 15638257833)) (node (node (lf 11476983971) (lf 3359079) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 122610379350227) (lf 17248936169))))))
set_option maxRecDepth 524288 in
private def p2457881 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x227c68f823d0d0a074c49c88e1121a325c0428a8d05aa094c6674d6588323072648c8ef13ea35146484d63924228e449c4d058a72341264bc31d190a10641be8377047a0e3464b4d61873e33426afc86f116535761cf8c8c91ef23dc51b4cb7805e00ac65b4d5b863e0fdc1ad4d27873e0c34234491793ce23b604288ed122d33060838cc111b2349a6acc84310c5355e1f483c899c7351c44e4cc1820e29f446c8cc114e20e5c4218ccd14ea0c44016802b068e25cc47a89c719c5330608388d9072e04646604d558afe19b42fb4d53938229044f54d51904a16926a7c16f07c135363e480749a971034449495b91ee256a6a4c7e31139255e51889569a8f31644f94bad86fe346451688ef138227d451f8bad14c6009c6658a791a8a2a24117835b0812102c03a840d096a2a5439787b710f93516017802d18992eb66658bac9a33298c0138d19081621343b28767151208bc5fe4d43805a00a418e838b19320dcc424823d151a1dac1374d418f8e34fe25987289a771f343e7819500e9318669d8c609a7b1f3440f4c6198c2213269dca63004e1d943b38c571512102420584450ad201d469cc7c9103d34de0ee8d358f9a33ea698cd31153234ce423842f193134c6699882b10922a3469889bf1456332c4268bad975a29e2699cc9918ea11241298a8d18ae21345158d3191f2292c450867311ba2a12697cbb512dd34b65da89c29a571b7439e4d298dba1d0a693c37f108604646608a710702349a660c843063a304c6608d03085621843cc8d290f022a32694ca5b004e1ccc12e801f03ee0d6c1af840b0bae03fa693cc8914d93496372873e999b108c6664d23921e1f840424d2184a61d6a676c325087233b268fc673114134764218c349a3733f44aa4d19909a315e3b2876718ad345e44e8d1598b227a2689c02d005600a4098834b19fe24aa688c2f10131343e47889ec9a1b271c43f88f5148d342e3bd885e9a1319dc683c6b31a0b14ec44e4d038746218a680c92f11ea28d44284cff948225b267eca4113e933ee3e7807499f328d467bc9f1125d2eb63b287670ed62a245d68a6c99eb1f643a34cf38ca233c625785b699df23c45174931947224c2676c87107b533ae3ef889e99d302140af890f19cf28ec4994ce5864a0ff41ed4ce39996218c2eb8a7889f313e424b4ce199320e2c4248471151a325466fc30d14d9337622d83da99b719cc66cc7d91139335e62d88a099ab171c2a2889c99a710341c5846c99a30c342384ccf84d229b2666c32506ed332e017802b198533262ee86d6998f1b945198be30e7d331625a8074998715dc2d24cc190860c741c88376997f23cc4ac4cbd8f1a217a65dc4ab0b6d32e63e98074996f18b42d44cb592d623e4525889c996707e41524cb18fce22c2657c65b111d32b642a8cab90fe32a65168ca7948228fa652c61d194723bc51f887e983300bc0158c18994311c413d8860993f0e8c4304c9d90e210a45e04c9b8cde228264cc31d07160dda64bca6d192b1dac649c02d005230c6618826e9897312c4ac4c8594c229644288a2b11f2292c450889f0a8e3212648ca89191f08bc1ad4c8d861a11ca643c58b190d322e2628bbe99131e644304c878c7e183a642c7e50109320e47b897499030c341444c7f8b4a31ee63d89c098fb25b463dc8ef18f328b44284c77881e01d263ac31d071a0de2639c8f5138d31c63898c6f8b4a31b64fc8a1b138931ae1a38c69938e319e4f8897298cb29044e04c6397ae25c2630ca2b18bf23e45258c1c98bb227c62dca2b18b329345254c5798ae2a22629c6dd18a5315e52d8027045e0d6c41c832306421cb4254802498ab30345154c53805e00b43898c5197ce214a627c61d10fd313636e87129897286c5194c49949623e4623ca2b10a1311619483270049254651489509887233c620c39710c130fe1e3897d91f225f261ec30f104d30ee460888e98730c4461bc02d00560d1a61ac39710c530c64ac88f3186130ce3c484b309d530c65198852985f175c42f4c2d885e2a62615c4bd0b8e151c39e4c29939e309e5188a50984b0e8c611c8d910c130864888c1f9452269260ec7d9113d19ee2bf867b097a171a60dc38b182930662bc85a4982f1f9c40e4be597ca25b260ac40d08e5304e18e884307220de2608c40d1121303e18883e90685303652689fe981714ac03a4c098dba1c42603c0f30b7130162048074980715e44134bef8a422fba600c4790a1613dc2518bff935228e44cc4bfd8e5a1cac29687cb00e92fd62ac8bf497f71fcc2ac809897f31b7c3dc87ac97ef29345074bf585ea02625f9c6f700492fc636f87b497df148c4474bed8b4212e424c849697d71bcc41e4be98fda22f44574be793ea2f965208a2c97c7286c5024bbb977600425f0c0d50b452f7e104872e97bb0f6c0e4860e97b705bc3074bd9893a1c3a5ebc8f313f12f562e485a317a32f444e54bd391c600425e8c8f9137d2f16008821717892f3e3268074979b243c5e5c06111ca240a5e4c8df00212f1e0088bc580c2237c51c89009787272c47c8a2b10992f0618f83f707b52efe41c882f17612ef627f8496977702144718a3b121d2ee64878084976f21ec5dac8f114852ece50e8a4d14552ec6129875e975f03e42dd4bad896608bc3964bab896616da5d4c0330186063c0b8808700e9) (ReplayFast.packedGroup 6 0x1392725c7d90e79391e06a8b070f72177457b8e471bf53926339889c9c8f15dc3168e450b4531be63787149c8b34b44414e4390e222c2720c5dd15ed2eb65da8e1290b70e6c56f485990b62c0c42c83ad07462b7c10a8ae290b3216c581885911b22eb271fc89d1c6b19cc57748598412216c5818e3515be085457186fb0152029c033806510b211cc238840d0faa1e0442d8b0310b202ac054808b0112206c21787f49c6b02a4052879505152ed65da89f69c430e44710485b90b623bc5168e349c7b1d9c4264e3b8eca213271cc7d90e7d38de1c584729c6b082405480a51c5e2b7c4268765051638ce1bf88509c5f1db4426485b90b62b7c10a8ae3071638ba718c581179138be42d8adf042a2b8c1048e2107c6216c56f821515c628fc70ac40d1c2938b605580a70116021c468888f0daa21a443586a29c5710345714e1b9c3a386c2d1849d1c2138a63be87f49c4f0f8c7094e258c5a21ea711c57b0afa2f1a710c31d06b5387e19083230049387636f87bb093e1c3a70dc6df0e1e16a42d087bb0af6384270cc0ab01521edc40f4e179c122bfa70acb071c271ee443e4e11953e298c04d80d901be2f1a707c4b909c93836435860a9bf321b41ec4bd3815602a43db87b9103e234c583485b90b62bfc10480a9014a37e2471ca3b11c52396472849d17a52f365e680849c1302ac054806700ca1f9c60b8dfd8faa20626fdc5d715d5216e4e082090dbe37f46fd8e0910b62c0c4268a2b11f227fc4648b0b0fb202a4052873f047a1e5c1424e0b8f6a1ebc28784f69c1302a405287970515381e1d3828a9bf7270405580a91bfa37ec702c7b71c071e5c40f4e018152029c6e34dff81ba0d126fec209015202943b287670e160a2c58183a70bae178c5718aeb15de2b6c661c0e1198537ee4fa82090dbe1c3c24c80ab015202943cb881d050a139414587d7047a12e41bf874113fe23e4515885307362c0a60bc0ab015222f460b4df98f0a094c1424df7920201826fac42f116137ce05580a90eca207a6f8c66b0da937be38585a49bdb1d943b6876715be36c457f4ddb8cd619bc6ed4deb884611a26f4c87f1bcf32a44284bb7976e28ba6f2c42908dd378e2bb8de181c2168a6efc785070e2b7a6eec38510a1376e3058af29bb317745814dd798de1c3a6eac5c70b4a374e25c8dc09ba317445754bc991c22f226e7c5df15b5373651f8dcb8f7221ea6bbcd771381372651a8c730b45371e21784709b8b03841a24dc38eca370624c84e49b7f31b42d04dbd85260a642fb85f502ae056c27a84f1178d26a651c89a89b77122428f84b69b7307dc1b4835e9b6f162c3074caf91a636d463b87cd195d36d644988910cba34d26d9c37f07c611ca69cc5711a7136c61c98daf84a60a2263bc41118ed36b629485250e5136ae3f582570eb536a61c983749b47368c6d3c6570fa2223a6d1ccb91b4536960ee86590da5368e44788910cb231da6d0c52f00ea19643ea4d9f8a5612da6cec7eb1039366e032806701561f5440f4d959b221f443e98d949b331bbc3964d979b221f3c3e68d95979e01d46c9c411112536464478891081e2f3a6c7c86910d62e946c6c66f17092f3e3278bce8be3220c51e88f9141e28743d685f1104d362e3f685691039362621788691165361e2ef86d69b0b10341ae4d83898e1d624bac77d0eb523de4ba88f7109d33ee0cc852f19f53606186846a9aff12a43964d7d97ce21326bdc41906ed35e640f82e9102935de4778d75945a21326b9ca511ae333bc4264d6f863a0d7a6b6c7b70e5135ae02881509ad323d46654d67896616fa6a1c7b9151134c66328a2c91eb271c42788f514693466163807487530ea44314ce1847a0de266fc9cb0b8d333e1bf8860998321ec64bcc591479324e5488c931086016c534839d1859324e46c8a90992330a42e34c859462273a630cbd10b8d315e52689ca985b178c4314bad908621824acc9591519016e0838cc1152229f402d8387070a29b4538892f86fe2eb464c892f18592eb618e837f105621245468bad1a320f8c5168c57192125666a28a88925f298c52d8c751932093c1298419085a02645468d3118c1016e6608a9112b229c453e810b1926212454688471532016c530802d005600a44288a2b145a28d447c88ef11ea27fc525896d125e0d1c61c81311046325c0e9893911c224344c68c85083e0b7417087470b8a227264bca6114b219cc68f889d1a921f944c8c085083e244c50c899092b3330453e810b192621245468847153220bc5488107005600a44288a2b146a23e447a8a4b125e04c44ac88dd192d25660e68851146623cc4ac838b00b6298466781d3127223844868c850832350c66f8470999f214451588f914960e2c68f841906e608f46704c9790922a344238a9919b62a1264ac22f0f161caa649ca7d19822a44085810719262a64428842f193229c4016802b005228b45198a3511de23cc47a896d12b224bc1a3834b02620c3c1f181cd06ee0df41c9823d14da09a417c88c908dd324e016802b0052009c4288a2d146a23bc47a896d138224bc665813114f2325c538834718720c3c53a8ccd08460e4c1be8a6d047a324c64a87650eda2a3454482590dde12cc3968729059208ca64bc851146623cc4ac8a2b11f2292c02d8a61005a00a452c831d19320e2c20c83791142)) (q (ReplayFast.packedGroup 6 0x2bbc06a872093ff210c68147218aee2f521a8caef0c2e02ac052808b010e2a8c033806314ce17fc33386a30cc227fc45f86b706a2396c3904c0398ae28aa390c0ab014e02945518a670e422b6c0a580c71ca91c86575883b180620cc44887211cba03540708ae3187a0d826fdc4b909c530f60328a67071a1f1c11a4721937e23e44e5866b15d615dc05580a500ce299c2e384b909c613a4390848b096d300e05480a708e50d462ff8e6500ce018c33086b70cce021c04586a3117e27fc579883b106e20cc4168aeb15de19ac30b888d085e30f456d8dfb06ee22c43eb8e61139623e44df83511bc62b8a1a8c9cd11de275c2bb8a9f14c6026c201835115ce36f44e688ef143e28444e588f913e626fc2d084990e5e2bec36f8c030f5e0c5c38387bd1c35398645883e30aee02ac05280891546398457185c709720df41c6825d0e9a13a2730c0e11cba31a47304e65810e018c06881729cc30224032837f068a0c4457382a507c137ee0438aa3019a045a61ecaeb0156029c0528aa314ce30f46fd814b1cb7033472ac0250922122c2714c3d95de029c0528c3d1c830e3c0a94c3d8aee029c05280d51cba0d4c4df815111f2041c61e4e19873a218a6fdc06314ce031c0814c3d939617224ffc023003e17fc2ca45b18dbe21643c985b10e2227cc47c8a1d13fe37ec41f86fb015602a4052806714ce230c704881d1b362bfc3eb88690e7a12e42eb84e515d612dc2458577091a30f441e4dfb9c822c2c3c988590dbe1bec05580a90ce616c438889f311f2292c6fd881d1c2b1f5c7244dfb815602a40338065119a22743ea89f98fae2062479c68f0da923c62bb85a090b71e4c42d88f111e622ec58387b91cb523ce478885b0bae2bac2bb88590dbe1bec05580a9014a386438889f313f223e447989ff138a169424c84e50972382440e8aff0fae1cf242dc6fb0eca23c441f885a9ba702a4052839b1b5d216e4618e0910c22bfc3b4885a91e3177457b8b0b0ce6175c575857710b21b7c05580a50b6223c44df89c511f223cc4e589f90b8e374c38a48f18bae2bac58585dd15ee19cc47880ab015239743168b07119a20746eac7d7113923c62bb80ab014a292c52888f911e226fc4e78dd491c3374c2e345b18f7238644668b06820b041456d85e3020a2b6c6fd8aef160621640828adb0bb203542d88b07028a02a405288e10eca1db43b38adf1b5e2bfa470caeb0aee1b7c54f8a63013621345158a2d11f223bc4e58a4b138227d472e85a50e22387430b862f093a1edc3de806112022f4c4708b0b134219cc44e85c70fbe1f6426045b18f7216c42ec8aea8b6316c46fdc5df15ed16c6316887b148623c44e18e5d15dd041606a88591c2a041458385b11606177457b8e5515de21ec52188f1138637ec72ec5770b45396e36f88590bba2bdc583871113ee23c4521887b1cab18b46fd4a0f839e1aca2d8cb0700ce019437d87d50dbe16c458585030dbe298c05580a901361d943b6876715be2bfc40c87d71c2e21445158a2d11f223bc5078a4b13ea28fc5fc87af113a1c54709887b08f2142c15785e90a7e062c03084f71352240270bc0a9014a0dfc6d745b18dbe1bec28187650ece385a281cd7d0e21041628188c102090d3e5f38710820b1bec08c834f0a0621a40318a67112616c408280ff003e008406383231caa3966423883c9caf1d9c5d9c8271766214a72ac6f90efa3822281c09b015202ac5318a9f10b2035470a8b0b11a61b7c08c834f1cae2bdc72c8af30cde3954449886d15ce396c57585b3112e022c03385031cba27cc47c89cb141e28745258aef106620c44148b0b1546299c2bf85c7104e12e4188849715c603cc0128e650fee39a457f87d91cc21eba734c8311052399e12c87629ccb02ac054808b011220743fa8e6384b21d7a72ec09b015202ac5318a9f10b22c2c57b866f112621b45738e5b15d61b7c04580890e221d9440e87d70fea2bbc2bf8e5d11f2283c50e8a4b0f5e209c730c3bf114939765158e5d1cbf175c5814e5d8eca02ac05480a50eda214456f84e506fe1d5c1444e5b8dbe15e430c85a3137e271447c88f313aa283c4fc8dbd0e221ebc3b287d71039395603380631ca9396636f885902320d3c70a88d31cae022c043806700c6299c43588930b6203fc01080c70186140435086149caf395c579886b0c86224a72bc0ab014e022c04385e71cae16c435186d49caf179c58580d50df602ac05380a50116021c033806314ce2bac07f8579004212dc57786a30cfa1b5430b85a3137e271447c88f3139627e42e3871109721d942724e558b621982729cdb115bd38563dc8b0711a63852714c5010c2938561a787b70f722c1c61d80ab0152022c0448e191c52206a61dc869117a22421a7ce150f722c1c206834e97a721a461d434f9c2a0d3c58183e301aa21645718385069625b44778a2d17a62152728c869111d2f4e3b28bd29c2b0d3c58183e301aa216470a8ae3070a393e63e834a9c2b0f8c36f835706a6393438889f711e2290c70a4e4d815202943b2876d05162b7a1a7c34f15dd391e37c883c869f0f8c7238119119a0d3a42bc7f510390d3e726885710ba0224551806314ce175c3cc8781020a03fc1a7801f018209741bc4e4d8df602ac052808b1546019c0318a670bae041407f83530042218425b88410996) (ReplayFast.packedGroup 6 0x227a761c41906e9319e3628c6700ce018c76186669d9728c44e785c69d931e3475c4ec78dde3b1642487589d871e2475c4c6798ce1e244454ec19806215275fc22f15c53af625c85c69d7721a44574eb9896602ac05284ea9d63054c56d4e9b909a397e69885a09bb31f1c05580a9119a1e1c40f4c678f8e02ac054806300ce319c37787730e52207c46884b30cc1319e3e380ab0152022404587f5117a2442362c6c515dd3056377822f0ef21cb24e3ca2d10a924ce4e38c6706891b1672f86c51bb1237e05480a7074630522cac01f00461652362caf306a2018c03386c50cfa2c2c46f8eb50ccd24463c4881e92031b7c38848f99222021246fc5d11cbd22de5db884c916b22d441488b68d8b397c579857f0d8a2a7c04d861711be2c2c4808851145a28bc5158a41146229344e089d7143e29444e585f50bee227445085c70b920b842a281b3016e02144878a3b12663a6c575865311f22c1a74dce5d02f605741e087a7104d39ae3b987289203237c5858e5f0d8a24046e7cdcf070a1adc571490186fe397c36286171d362c1a46fce5f0d8a396c72f86c50c2e214446f86530bbe2bac7358ada91bf2bcc2bf8a2b149a272c2e485c7145a290450f89d7147e2a7c04d8a630c2e2c1c43d887f0bea17dc28783e302fa0adc23f8155016e01844808ced14722b9c46f83bd00221bb44134e5f95e6018c03386610cca17647588e5e9d6f1f1c61d4ddf815602a43b28dde9d633ac458583511d6b211c6c44eb18b5e185c57b866f15b62bbc2bf8eb5146227b45288eb09d6b02ac05289cf145e171c25c8e3b09c93ac668f866f113a0b842bf8a9f01361abc35581cf1a0a02144868a39136a3ac45168a4113ae17d428485609d671f5c40d4eb18152029c68f8ddd08322b8c206838b08d1385e1c38e1715bd36264608d8893df27c44f74eaf898a125a714c02102de38a2756c2a507b13aae2eb88629d53185c43f4ea7918a02a4053842f1d4b0e5c2384de98bb2054a525c3e910fd0d4652588c906a2292c30b8de89d4710e445848ef91de28fc43d4ea198ae27a274fc793103937a658380a9014e10bc238846f06fe0e5c1f18de916053a5e3be878915fe1b7457d435186a2022c04386490ca61a72525c3510116021c350863f0d4523e605580a91d2e1d944278a2b145a23e44778a4b147e227443d87d70f6e206a74bc0ab01523a5a74ec0ab014a1d943b684eb09662bea74dc0a9014e11c4239841907c6228474ccc9710fd3a5e40f881d0f6e1f5c74ac87b1d27325c44e4e1b8156029470d4e918d5e21fc747cca713d53a36687884c9d170c941ec4e8581aa3a12744caff0efa305a743c4b909d13a1624c85ba9d0708546044e81842a1c4a445c0ab0152207444588189cff02ac05488cd1cfb1dec40e4e7b91a6207a73cc7b70e1d308661080849cef03841a34e7594a239ce5188a029ccb038472acc7b0b45306e0708dc910a52fb63d3889c8d6f02a40538c1a86a3022c04383510d6e1a823a4c31d07b50d46033806306a219a4347866686a3211c043808b0d6e1a743008aeb15de0d443a48e55064e2c0c41c866b0c2e2a8c5338329004a2fb44288e0186fe38025f6c577145628b447c88ef139627045f685c69cab0e5c45d8e418f2621825f9c78d10c11d261a88e41107a021c04586b70d3a181473280a9014e2a8c53388c10e922fcc37886f3004a39542f28dc7028a04f40694e55872e38064608e0097e72fcc72a87931605395635b8e651096179457d88c1014e02940828e551ce30e540a44a1d91f228744134e6f803e008437c4749918220f43778e090e9237d2736c9cd1482287a72ac13d1c012fce05580a50762124c24684e4876302ac052808b1546019c53384cb096e13921d3c8bb0eca1da44308adf07620e9c42d8adb01c22b8a390caa314ce1bd45f946b78d6e1c82720c08b010e019c03186030cce21a43514ddf903a207c3f387c715fe1d9c57d47219c822bac5778ddf16061c8433586171caa2b6c73580a9014a2134428876506fe0e141c38ae315be385c1458aff045e38f457d4e6b8152029c51688ef138228fc72e80e115c60e2c23983e3081a21fc5834e659c822bac5778ddf16061c8433586170116021c3508e5515b6396c4288a2d11de2704730ce5d01c234cc5714e5b8152029c1bf8dc69cab15dc05580a7014a05440a5837f01aa39744df89c111f223bc4e58a2d0b8e214c25c876509d13906045808700ce018c35d86a1118219a2687cd0f145d377e045808700ce018c68e86bb0d4222ec3344d0388322282630c3e310fd31366308e5c987b08541a549ff842a3132390caeb0cd6185c045808700ce018c4ff86a10cd21c845818bd5917620fc61a472195de041c2bb80ab014e029439085c901aa272c68188f915c626fc51580e10b422b6c24c8dde93ff041c5758aef0aee19ac30b80a7014a1aec4ff8ae317aa2c0c2e487211396035407088f915b628ac719815297ab2bac30b866b0d7627fc571810715de15dc61e8adb01c22f5261ec0a7014a018c5338111073a040c0a949ff987a340c4ff8b029a07041c57785770b92272c47c89bf1456340c2d04ddf9c82054a681c4991a0600840888adb015602940458aa309d6138c3b284cb1bbe214a720c37f10a6386e3b284ea9a07029c05280871546390408b4c3d820e))) (q (q (ReplayFast.packedGroup 6 0x33e40974ca190ce0dc41c98aeb14f632846c5830d0f1611c423582890372065c1fc813900ea34e40f04d8b9942219c1b88393156e29ec186847108d606e41fb83f90f2e0a2414180510472007c08b4ca190ce0dc41c9884316d6211c5b78b6110520c94575830d11ba2d94339884d1dd228b43eb8a410f2e28fc1448f4700a206e423081e1031a0f6a4e5c55f09c5219e6c58393199a272c5b58aeb11b232843ca830d10ce11ac09d81970bba07826c5c393199a06e4650c3250726272c5b5837511b232824e5cb611e7e2dbc1c9832506ea093c6668ab715d6272c3b288c9061a11c46c581b90131272e79f8b6f10e20e4c192837504a62da4125824f047a3334083884d146628ac50d8a4d140a272c7a681bf19da0f841fc82a49e9b2adc57580991e9a22e43eb8d249e9b19ac34b85c91e9715fc5b14f3f87260c941ba825316d21f6479f4f4991ba15cc40e4f4795d629ec238846911a60f8c1fd83f916da21f403a87b70ade206279fc393064a0dd41298b690496093c6668ab715d629ec79f87650ece0c345b38f41167a3cf47768ddd162604440288f17004a026426184a90ad2139279ecaeb14f619cc79e8b651e8b077446e85731e87353440f4f4187260c941fb8c8e9e7f0c941ba823d198e213279ecaeb14f619ac339867d16ca2d8c46e846d07f60fe403a85710c821b5279dcb6915d629ec3b287670ed62d9c594830d08d20fec1fc8d4d1e7301d479bc4b10e513cd611e810706e535363e58d4c934328e44d04f338e221c5c37084a09e63094c1ba4a039462280c39f4f2f84b20df2796c58b0c92224c6db8f2b8c160b2c0c88bef00e90dee37784c70ebd0dce1bd882f06e534864248d209e53214460185cc9e4f290c4f6863310fe060c3574e638dee21247314f2585de0a92791c65d0cb601d2790c6570cb201d278fc6710d6614dc2e34f1d88b611241ba4f1b907e230c42f4f1986be0d6c0cd80fe9e2f10b408983769e2b21bc4398b5e9e272e244388b529e2300dc3964a1f943e209a787c2230e5534460238d109e1b10e477f4f0b8fde10ec4584f0986061fbc40e4e71806600dc2dd47878f0e1cc2736c4411165318e10a8c631d05394e5678098921b28e44864c6398c60d0a700c4890a0136262eb8b84999300cc0cd8d349387209c73685c6934b00cc01b85bc92db1f9c46488ae91171d3c5838bd516062bfc57d861711162386768884c91172c0c05480a50eca1db4729474f95f62bbc36283510156029430b86430c922bdc575857712da2bfc3a787651d0e222c58587d70ce622745288a311386273c47085a08e9f0d445ea8b030d8a190c57b8aff15de192457585770156029430b884d1d36269451584990bca293427184eb139612e43a785c70ce636224e0ce871615269657f8aef0d8a1924575857717aa190c57b8b030c2e213474d8a2d145e28ac24e8a41146229344e089ed1396168c4d2867319922c2a4d2c119153e026c2e385c90d561abc29b81a7030213044d28a29127a0742664c3511d0d27d6042810d12262864493496d97aa2c0c57d876717861b143248bd515de190c30b835116062bdc66485e515f62bac2bb80a7014a25b458586731c7a17245168107148227042d180d51ce125b657d86dd16061d9c7008853145a29044fa896d10b21c443db8c3b07c610341fe8ae315ce3c1e18883429deb1684770cc6d0e25332657d8aeb10d6332458586dd0ece1ccc2bb80ab014a021c0318aa3011638f474d8a331456126450d8a4d1bf628144e584e30e86172c265823d020e00842c8848f0c2a3bd4423817119bf10e41be4cc98ece15dc3398e3d1d3628ac24c8a4d1bf6337a621c11b1cb92f563628cc90c922bac6218aff15de376457d8ee1107e2f541d385b09dc3332462187931dc12f565ea8cc99992175c6218cc91e0b1e4c76d4dfb815602946fd4f03907e2c2a780c31d06b933261a880ab014e018c033866911ae332277fc32506f9387e5338aa31c3d3b262eb8ec89dfb28c44e14c438f02310c42088d910bd27de51889f69887019c62180630bba175c3344c4390821e4c6214efb93a627c452a889c925b28c44964ef59dea311424786149d031b743b48e809df303cc1ae4ef3810e018c7794ef7872611ca6c4cd89161531165338aa318893bd60438063064a3bce19481709de31bbc769c31d1079319e1d58468982f106444f46c586a202ac053806300ce1b1460b86610cce235436b4c1795de319c3be8c169d0f22f43f388451d75305e769865315ee2bcc336857f18ce1b1405580a51116305c3eb8b0b113a294451889cf1d0e171a777c5c70e7a3b8e5f189d09db702ac0528aa3011613a427584a70995319e76d8b0315fe319c57d87671da6194c57b8af31dc62bbc777884716153bbe3368eea9ddb316c44e4ee39db62c0c57f8c6715f61d9c769865315ee2bcc7768ee316153bb63378eeb8fb23ba66b9889c9dcf213c772ca2f1462294466c4ee39da60d446c44edb9db61b1468e4ee18112022c3fa888a9d4b02a405384191d49342e4208d0a9dbf1f5c73f8edd8fb22bfa613c827113a309c5104edb919e3b4a76cce75113921963c088649daf236c5814ed58f0a36c2769c6c500c6019c33283510156029c46e86d69ae335c45214ecb90f63b2c5214ed1945a37365208dcc9d9f32a44274ecd8fae) (ReplayFast.packedGroup 6 0x3ec67d88fb58f722e6a7d9c1c302e13ec67978b9a9f5f022c04386a09f5b041457d4fab8dbe3ea63dc870e9f47282c797c6df0e1d3c4601a8f108d3f00d4019835e8d371a7c04a869a9c53024404686a09b47071c08b4d97895e138a672c6f50eb1318e1ae8363064208d2629ca93160601d2567cb8b0c3a2e02551caa3159e21ea56bc5bb033a16da569c3230b1e20f2567c87d07d22d0c30e8b409597277c30e8a249567007c1918ab2958f34bc43e4ac3808a011c1b94abf80e205c255dc049008e1d8a553c1f9154d2ade10a8c0e956703cc557c35f06ba0b1c11a4aa3954621ea555c5d710c92a9e15d823295472d5430e8b529543084c60443a7907e0e9a533c8d31f45297e3b48c6294b723546d14a4d90e638a2520c86b1b2d28ee3b38c52804b29fc0124a2994f628a2513ca97144d28965438a2494472a4c5114a219536288250fca73143d286e5358a1a94332a3c50c4a0b9516282a4f8ca6f13e1279653b89e493bf2a0c4ef4a3990923cba518c42319c90266533809893b7299c4ed49d794ca275a021c031008500e652e8038932b009c4ca40538062014a026c09d0099013e04e804e809b00ec026404f8076013a04cca5f0131007600e80988037006c04c401980320262012cabb004928a655b8024944f2b4c0124a2595860092511cacf0049288656b8024943f2abc0124a1b954e009250ccacb0049282e563802493e32aac01249e5956600924efcabf0049276e551802493af2a84012408f811e0092046c08d004901260248024808f011c01240438086009201cc0390049265652d8024812302440124045808a0092030c99500c100464ca8010810b279404249af93ca26ba4a0c9e5128124a64f28928920f286448348eb943223aa474ca1911d11626514858891cf28a447349d59452282a4a4ca29129124965148924923b28a448e48ff945223fa18dca3b0635274e51d89de935728ec4d5491b9476246a4c6ca391319257651c895c929b28e44a64921947224824a2ca311289242e518890a937b290450f49139482244a4d9ca4113ad25fe520897e932f29344ea4987932e261a4b4c9f113b5259e4f889d28a93286c2a441f5943607d2413ca27104d251e5128826928b288441349439446209a2c4c9bd0b1115264d985488637259c18d491592d20c6a0fac94703e9244e4a181f4921725140fa4085922a0212483c913010901864858060920b241403048eb920e0182008c8eb002123a6474801091cf239c0084fa390da3e8a7d3c851171d33ee0538cfa98370e1460d4e298b2638a26cbc8d31b2d3c162eb8f049b730c9c6dc4d9b8152366a67ac6e519e93e96436889286f71ddc1bd4f2f864e3cba798c8491f493c5e4248f309de30e5478b4e8390923bc26efc7691d05374e45e8dde9b571bdc6d54da591aa3692672c86d19c92fee0248bfa85f7028417d41d1813e07420e9c09f03a5039e01580e6843b00b410e4219805a086210dc02d0435043e01e810e821b00f40864245807e0912123c03f048d12fe02084be8983010426044a3805e128a600c02f1801128601784a097d321a45f4404d805201322b0c0a30ac1013e014804e81cb00ac07248df919e237a3c1c7831ba5367e01b8d9e8997012426540fd806603f2080c033020103fe01980fe820700cc08140538086014a0f0c0a703c12fd60248bf4822f011408b423b806a08ea12ec04704b912de01b84b6847300d411c4235806a08d211bc035046d08ce01a82329b17029c6c54e018a3e3802789cf151e2536ee01b8dba9f4b0c947984fa387fa33ec2394fa183ba11ca7cfc1db08e53e762ad854d10393e6e40b854f103d3e664368f5c8097108c0254f9780a213a250aca1b14293e560cc86609f2709dc2724f9180a2054a7c7cc491c9125be518896e9f1b1ebc5168a11948228427bbc18d08d9243e4228e4292073dec3ef8085121e28ec4818f770f821efc0304f8b89621cc27c4c851147f28fc5164f8783860f6a7c2c57f16c13e0e06b812a99f7224467d88929f03062443f490d921a02127bfc2bf05493df634988b49ef718cc7bcc3f110fd3dde43e887b07e20fbc31880609eeb19e44504f7381ba0fc41a24f7183120d12484c06113ca24227b7c67d1edb15fc2e34f6b8c3a2d8a294c8170a5220727b4c1bd08e13d9e0ee846e9ecb1b745b348e391c60042663ccc7109d3d8e5b487d916dd3d8623d8061094224144ceca2913393d7e4db899b9476266a7aec3fd1121273e2bf8a31139e17227adc4b90b993d6602881489eaf07342344f5585760a927a9c20103fe0f62756c83110721bcc7564f518fae3d3e25c87589e9b187443d4f47841208f41414f4580a213aa7a1cc9710f928fe5208a3f10f93cfe15d83d89e7b19bc66c4f3b8cde3ba2650c4a90e5128be11e828890cf0f8c235404b95d629ec192839310ce20ac41488491086211c5b48b6116d62dbc02587650ece3cec1868b671e823cf459e8ca1162637745178a3113da3d140e68aeb14f62d94359855f1b160f6c1fd84611e85362e0db818d03c13286186805103b60a2c6a6822d1e71012e1c9804b10ce210c5b5884716de21245b48a058fb221345198a1b140a0dcc11e8d2480970e4c433884316d621245b4882b020e0dc465087650ece3cec1868b67039a0a247a0805100962cf458983851bba)) (q (ReplayFast.packedGroup 6 0x12e40838843072e0ddc41c883b106a0c9c1948ac3200631dc4498f9508d9400e5f784970a5a14ac4474ffb8af20c4430c900b139a27ac2e385c90d561abc29b8c93034e3fec1c08d630bee276477e90031289358e0d3815702b607446b1810c9ff7028c29b8041042a15e480886e10dc6400c4df89c9132e320c2fb85f51e0e055c0ad85091ff5400e37186e10dba010472e80db2005404605182150af20c444a28947104e27646398c830bee17d472e8f0702ae142407083e5201f0744806c8eb127d402e2bc90098622401e36f89bca00b010429e9003898200444d34fd9842a15e45be8aed15722dcc30c8fff13d6293c450841d08360e5c7f983811fb13ffe55c8aed14fa0c444de8fe50dba0dfc5bb88411ff31e044304fe99faa2e245bf8b2d170e2dc47f4837f07022c5c616c84318593fa62bb821515e62a0c5788abd15023f944aa89cd13d6293c2e385c911422274083841d08361514421839711da21841b989bb0eca08f413582f908e211ac0e68c770d66141c2b04fe58622319467f89bd068e3c1c37086e301c6036c1f28bc91bee3f8e3158d69893e168229ac5351ad23ffc5d14d698a6a3f946b48fff16b935a66b48b6716522d8c5b08b3d16da0e0c2bf831110d221444598a2d108a26f436e8b689ad335a47ff8b4a9ad30c447f185791fd235a45c88b2f171621a41c188b310a221145168ff9171935a62bc83110c3235a45cc8b3110d20e0c4598851108a28b45ca90018dca26f26b4cd69166e3ffe434884711653fe636e89bc9ad30c441c1876d042a21446b48e9b145a28ac51a849f093a319467f89bd18ae27bc72e83430dc6171c35580e301b60f9402080a3178d3fa65ba8b7b16561db4434884d116628b442289bd0dba2dda7f1cb81165a3f8c3b68d749fcb14d47f48fe516aa2d4c3368b509fcb3f945a18ff5968219b459f4fe586223f94516885107063ad459b4fe996ca2d8c3368b609fcb3f8c2bc89bd0dbe2e2c3368b749fc72e045c38b7110d215dc45989bd108a1b745c145359faa3ff429a8b6b15222e3c59a8acd172e2e145ad8b79169218642bc83111fc629445278a551dfa25144d989ef1ff239727f1cb5b0622186410a8b01159a2a447fa837f072a2c7c37ec0e1068e31a472e45359ffa3f5437e8b55169e2ac45728b2716ae2cec5a98b510eda18642bc884d1e7628b45158a3518ca26cc62b8c5913de39742fb85f50b92228435580e301b614d237ecffd1faa1bf41bf839510a228b45158a3518ca33fc4d98c5718b227bc450889d083a106c7f1831118723f945978b3116522b745548b2b165a15fc7f44fe5913a33fc6328fff16ce2ba455a8b6316c22c4c10a857f0b8e0d1c4de854501ae1b847f24fff9ffe03841a3821517162dd45c086191cb93ffe5528ad916323fcc58b4ffd9faa2e945cd8b9315322b545848b3916be2df47e38b6f17122d3410a857f109a18641c18311145a3a6c6328cff136626f424f849d0b460d0c2fb86e3016205ec7fdc3e5178d1bf637e8b6b15222e3c59a8acd16022e5c5c28b5b16f22d2430c857906223fd45288a4f14aa3bf44a289b313de168c7fcc6e10dc617dc35780b102f603845e481591fef24e40e84ff5862215e430c82151142227420e841b1fb20e047f989ed13d63bf464289451366168c2e386e10dc617dc058854517753fce2bc86190d561abc6828907127e07440bc81811fe317dc2d18efd13b13f664508ff113da27ac4b789b31fb23c1a7f8c3110d5e073423683e31fdf3c1c7f6c96b1fd71b7c50e46fd8dfa2d545a78ab115ca2c9c5ab8b5316a21db430c8579109a3cec5168a2b146a31944d98c5718b227bc2d185f70bea172445086ab0d5e06040588535835a057429a82e11fbb339c5dc46fd9fba3f9c5978b3716622ca45928b2b165a0c442bf86191fd6294477e8cef128a168437e884c9fd718645548a6f14da2b7c56e88a1113a107420d87d71fd221343b28feb13da3bf44a286fd0b413fae35586af0abe073440a846d082234d27f4c619145a28d463289b3137a27bc2d185f70bea1b8437186ab016214d45dd4fe787062cf45a18b4516821db430c8579109a3cec5168a2b146a31944d98c5718b227bc2fb88a102b2106c7f14fdd90a228b45158a3518ca33fc4d98c5718b227bc450889d083a106c7f1831118723f745978b3116522b745548b2b165a15fc2e386190bea17244de85450b42168c23c80af1fcb1b8c5dd4fe3967a2d0c5568ae116822cfc30c85790b8e168c35785f70b9215140c080b102362ee448d80e49fbb21445158c59113a28b44d983111fba2d9c5c58b75170215fc30c89bd1fc31e9c2fa4fdd90a228b467f8c39062228ac62c88a10836107451a89ef18ae28cc65f876d042a0d0c1f183e707ca11b423581cd05f209ac139823d007e02741b981071fba2d8c5b08fdf8afe17227eecfdb16fe2dcc2bc85c89fb71abc684862b17993f661dc85f69fab3f547eb8b7f0cfa2dca7ebc66f0ce62dc27eacb9316fa19b45c44d8f9b1e2e3a7e9cb8f0c3a2e127e8c54d0aae13a27e7cca91c253f3607d8fcb88160d727e4cb930c3a2e227e3cb9b0eda2ce27e2c1bd03c13f0e6a68075096a1cba7e0c2ef05e6081a7dfc2570ec53ef67098b969f771df43ac4fb980da01a433289a48a0b154c2824fb78aae132a71cc6e51c71) (ReplayFast.packedGroup 6 0x28ac3728c571706171c3b988491e9d41061c18c391142106c20e889d1042165c80d8ac115ea1bac37687a70fbe17f447c815b11cd406e1c18c391142106c20e889d104221445158a3518ae27bc2e385c9202a0104241854520353b1e1889041166a2cb42bf89c3137a12e45168a4f109a22743b287370fae3b1c5995041862240fc4de857f0b02160c5408abd15e22e141c18851146628ac62c88a1113a107420d87d70fb21f7c5c188f90ee61bbc42488e70eb6082c14c823d03e940fe5168a4f205e40ea81ec7c70dde1ca281dc89d0fb22e7481cc7c720571dcc80ec6ef1a7d04867ea869b076604848158b4517362dd45c083110afe40745cb903914a225143728b95155721045555039913a210c1cb88610fb21dec5ca501d96ea15fc1888b8b15f22b145988a890b2e40bc5168a2b146a33fc4d989bd18ae31644f785c70b92228444e8545090606cc20d901b91f2407410588e70f4e406a815c69b076604840bc8fd520562de45be8b2b14fa2bb455c8b3f206f0e0c3b6902f042a0c445168a2b19fa33fc62c8343114222741f383e5083a106c36f87df205b1c445dc87bb179540ae7ea902b169a2c945a18a71155a2b845a48b410eda15fc36f884d1e7628b451589b3137a315c62c83170632171c2e488a10a8a06cc20d83c111f217f423f88e6a0573f54188902b0dbe40b45c48a81157a2bc45968b85042a0e0c3b6902f145a28ac67e8cff18b21c441a188a1113a1f7c3dd87bd07ce40d620e903388362f32816c3110afe2874515902d174a40bc59c502d862215fc4de8a4f128e259c50e8a2b1142227420c87d7205a2cd471e8851109a270c2e48b3306fe1d9425c810710921d64818c83906ed40b6188857f143a28ac2cb8215205e2a44188857f137a293c450894712d2259c50e896b13d240b44e1502f87062142816d01d0b9140ae1888b2f16fe2e3c814c57f0706409e7f388509ff322743ec8d8990860e5c7fc8b7690c7210c1cb8d8910c540963b28710a047210c70c502182b62f1a70cc5db1c31407e48e8904a03b06cc80a8041083622742a28907121a247c49f901f0bee1abc0ab901ca03f0c4430f861b1bee0f941a48f07015e0e040734aab872e2aaa80ec3b903a20e04783501b816e17f280bc041083622742a28c219842130280ac0a3013e1aca0bcc843072e3aaa090c121083210bc0bc501197162dd43368b8095e72bcc00e80190036277a804c383062215dc30c8851145a28ac51a8c65137a315c803c9ef0b8e3ff629a86aa9ff7358c2fb4fe7a00e28b260cc6e5172900462518011133d2b0e490810c8a6b120c29b85a30b42036c288901482f33f540bc85351ffa22845288a4f14aa3bf46428cef13de2b0c7fd9011202e15fc2e385c918322ca47f38b6a983326cc60c86190b4617d42d086ab0d5e0604057847f0a16028c804501796f23f9c5955011972e3f9c5985009808240447ca8b251fff0c444de4ffb965a2e147f3cfe710a12b0e5978b8f1fce3e9a0bccfd516aa2d3c5af8a7515622d5c59d8b5316a2186445081790af2294463289b3190a23c472e85f70bea127407180db158514d67ea8ffb16de2d9c5b18b61167a22842bf85349ff73f547fd8b7516fa2cac5b88b3f16e6228410a85791ffe293a7fdc5771ff62e245c08b410a6a22827fdc5771ff62a245628b8b168a2e6c30c8311114229445278efd190a25144d985a11cba171c24185f50a16036c80b4ffb8aee3fec5a68b25168629c45568ae1114218645288a4f14aa3bf464289b313de168472e85c70b9217d4357849f093a060405790109ff7212c80488a117263fec59c50098aee14d68048a4e824314d44258121107e22cc4348b6d16ba2e1c5c88b4b16f62cdc5cc866d1ff540664cb8bf71b7a1eba090cfd502422d545a78b5f14ea2ac45728b5716762d4c5a886190af205e463289b30b4239742fb85f5093a038c06d8ac312ce315c52a89e91142227435781a90a820b847eecfdd02b92b0e2e385c91f2a06b44de815d0626239c49a4179969e2d545a985790c322b9455889cd13d6293c2e385c90d561abc450889d0a6e069c17088ed120e26ec49b81790bee276477e85a1093e15820bcc1a7016e05e40ae41219faa04845a68b3d164a2d0c5a28a71155a2b845a08b3f0c3215e45618c65136616842fb85f5093e12740ac815702b640442e3896714aa228444e841b078215045dc89bd0dc6238a808ccfd1f2a26f418b88e7200a2414801c7690f7a2a827cac6dd0dc64012561cb3d1686400c59f412186223f540908b6716c22db45b1857f200e2d8c2bf8a7b15d62b0a090c3111faa3e545448b31158a2be45c58b9b16ea2e0430c857f024231944d989bd0b4239742fb85f508fa038406d81590a1640442e390178a7a4056251899913422f24809c6e9098140464b38c5714aa27a4450900b88363fca7f4c41b13e904862bf861915f22b144aa89cd13d6293c2e486af1142041c0e681a708363fcc421839708e20e04090886106e60be43b2823d04e13e561888fd51fd215e47ca8b2f15ba29b45548619201631944de85a10dba1c145998fe5199f21043c08ccea0172cbc59590038c3215e44e689eb0b921abc08381cd10860e5c238886106e60ddc17287811fb30c9c12e4f958af23f544258fd91ff62e445438af720122b0e4e685c70b92)))) (q (q (q (ReplayFast.packedGroup 6 0x42ce4358d35179e223a857d037113a29444b7907d062230dc43588931122185c5ea864f215a0d1c851d0a3215d42c63b48a4114d62a3c2f18d0aa15f03843db8a5513de29444fb90ab0e2e127c80a900f0d5d42b6528896f062230dc10a90ab9a6a29746b18a7ea15315ec3758944a14f19cc59550a58aee1722851c765188142862bb8944a13f3974595507d86220f9c0718344a06f29bc56f8a409e5b0484796907d206e2e9a84ec1bd08dd426e00e8019008d40de81b867316f542661a2817b0791425628786eb20bd143e3d7850f0f6940de5b68b3717460e0c4288a2b18b222743eb9037173242543b2876b173e1bbc42484b30eb63ff6396872903ee3ff284acb37070621445158c591142106c20e889d145a33fc8328a33197e425459b82090fae2c1456887d90fbe2e7c48687730dde21244b0875b05f608f41355095913a2db484a90938fae2a5c3ec9093173e03c4377877310921d6c3968259095a011a84acb6d0b16425484bc4b30b7942563259093960e2a5c3ec8b9f21233534847c6ef211b1dcc395503797462a545828ad1206d41fe6ca8b9aa0fb41f483f508b8dbe1eec3d7504f842a1b746ef87e5209d40b636f87e12059421610a876d120141f62c58649134a41f484383832109421e83e886b0c92224c1f1888f210e42243e3858b0c92269457d8a40a11308543b688f791ee3c1a843c58b0c922694842cb031481420e10a8716a0fb21ac3248893111e162c4d283b315be2fbe795841118ee2fbc296861320fa16f2837ccef10a13cb60908f2d02f22db231eca95160a1abc359851300c2278c31e4f2d876641bc5858f2d16dd41be837907e99d30b6c6745081872e11aa795c86b1126223c795860ea0ff29ec5758a40a0df0c441d9906f1e5941ee2a98e00a0df21ac324889307c62bbc7d78db71d4a055468f906f07913cb643586491126223c165858b134a3cb483d819b00ea2fbc309907d81863eca83dc58b0c9241e62eb85b8a0ef1ddc6cc505f8dda238c82f50338af221445168a2b18ca26cc62c85a10bee17d4450889d02b2142c2a09032a0bf417c5dc5075913a107420d87df177141ce2bc831120e31db47f3884ea0df261c52b506d89321692835c2151fc941a63768bc8a0cf18bc3158bcaa0cb0e0c762c3111d89418e1a3906190421674389505f883641763f0889ea0b7082c1088e22a0b318642bc8311070203846f089bf1392265c64185f707720d1282bcefd0b4131ae0708c6b1bc141562bd857d1791414e82389bd20a3161c473504f8e262ee428c8bca9d0b33fc1a380d5136616e47428617104217da826c41d1141412e57e8ac917993a1667e8cff0e263a141a35049933a12820faca2d03ea28ca823c6eb0b0a26f2821c1d10d6907d65f183110dca26f42c3858520161cfc3ee88f911ce0a6410581f4a017090411f8bbaa0133bb442750078e5a1ca47fec2c904653fce3e388149d8f0e0c4274ec587ca08441a14d4193422662649c9a91bed04867ea81210df635046498b6d170e2e445a58ad1160a2a545bd8b37174e15dc30c83111ac6228420e841b207a2e8c1c18851145a28d463289ef0b4603847f94d638aee294452a8efd190a401c4a24c938df63f5481e8c93174a2e4c54c8ad516722df45b78b8920122d32649d03d1faa324c5b08b7916562bb455c8b71167e2dcc2bc8619070621445168a2b146a31944d98c5913de168c2fb88a101c205648054c93a07a3f546498ec5167a2c945a18b49168215dc30c8ec714a2293c52a8c8519de26cc4f785c910a217dc35783871ac53b1e44e87d70fb2410c5a34ec59faa40f464983111ffa15fc7638b2f171e0e0c6138fa71d8a2e327fec31116c62cb45c285770706309c4288b831d8b28ac3778c5718b2171c44e84b90fae3b12763c3110df615fc7fe8c271d8d3ff62bf8a5114aa3bf46428cef128a27bc2e38041208e21441c18b2914da3ff2823c04116d62a447fe4ec7862222743eb8ec720871bbc42487c7102e1d6c395830b04b208ca763cb9d20862ccc1c186190f8e2054428855f146a27bc3554c9399262d0c5a48ec71681324e3b28311208e15fc6498b8f109a28b451589bd18ae31642e3889d0e721dcc5c650478eca2d8c5c28577109a28b451589bd18ae31642e3889d0e721dcc5c14c9386221d9437d857f1926309c8234c938afe294452a8efd190a33bc4a289ef0b8e1724426804119262dac7fec6191ff9411e18887651142107420d87770afe2e748218afd1592213430c8a35183627bc7f95045930227646de83c6a0872d8c5b4857f184d40fe30c85a29a8304846a08c2f8f1a210c617503d8f1a31064218c40984f1b943ec8c26a077293c44e4f4f8dde1dd442087589a83165c0908fd51a822e1c5c88b4b17462dec59b8ba70afe0c441c18851145a28ac67f89b3137a316480d4d419a822d345a18b49168229cc5718ec70f8e32bc4188d3e9d8f1d9479d87d90ee62d1a6a0cec7174a2df45c4857f06222ce41c18851145a26f436d8d410dca1ddc5d04ec79faa3b1c5bc8b2b07063d3c5288cef109e1d943b584b3207a2dda7a7c89d0fb240e45bb4ec79faa3b1c7a786db0dca40ec5994f4f9faa3b1c7a78a5119de40bc81f50418dd62f2281fc6db0dca2e7481dc7771a813d3e81f89b319fe208436d889d0fae40ec1c1904110a2) (ReplayFast.packedGroup 6 0xc445be857720fe2c8c0708b0b153621ac6ca8b9b1fdb08547f68346a0ff2ce47ed90b9174940de59c8b0b153621ac6ca8d9117361edc10a90b10dbe3f9650e89f30e213f6e5858b0915aa2a6454d886b070621445168fe520fd1e1e19383291441017681b805d0f0e0e0c7ed50958fb22e727edcb031526290202ec7870622179c81b90bf00ba21445168a33145628d467f8a11197e31644f78c3720fa3b14783834701b6038485190b72176258420e841b076e3b7c33b889b121a42546fb4edf9dbe07447ed4961862221445168cff068e038406d8ec520fa30dc5158c59146632fc4bf889f114219e433b90b3208224345dc88fb12c2339c0af83cf03da013417d8268a1670b5416d82df04d20f3c0af893511fe0132851c31119fe30dc3b682911fca00ec01f826e85230274050827280bb430c20c841d083642fc85990c7113a1f7c85f90c7216a2c0456685e7121a43144b5897318e627bc4be8b01159a2ee4673890d127223e454883112192428c02e83e51fd615ec2be815f11ce0a441e650a3921a26d45dc906721461aac865c05f0ac1432607180e103a21abc2cd8feaa18f19cc5bc50c596022c0c5498a91062241f47628f07068e37dc1f180e10a0e2c7c1ca846d08d6076c62982c51b21430e85f90b31a3e2de2860c2d505be09aa859d0b516022b345818a9315220c445288a4f13ee25bc83590b3068d42fe2f3802d042a082c10890b510a228b467f907d216e42ec85ed0812156107420d87df208321445168c65208142ee4358a5d153e365456250ab90a228ac62c88a10cee19e444f8a2d19fe41f44bf8c65041600b418890ab042200b48338d22a16f21ac532809b1b2a2be2855d017215615ec2d0847d137942ae47488e7126e23e40af90aaa16b21ac5498b031b2a2e5a859c8210b3a1c543db8d90a1570b6c1e750a990a228b46328e550b52415424f8df6a14724345dc8df720ce127c2d4508190a228b467f907d14563164632889d113e19e433b841b2083243447c8bb91bee419c24d901711cd3f9667f8cfd062208543b690631fc9405e2be80db1ca9126e2bd849b0b413fe63c488169e570f8c4494edf927224ec48690671d4b341435547878f0e3a943398aef210136464358d909d4b40dc1c08ea521722b6a752c311206e3a941c08f2b1dbe42cc85a89f313f6315c62c89ef114210747fc85770b8e405450e87390906405a76fc86b1122223c2078ede9e5721ac1048215068242cc8558891111e15dc2078617179e397401b8a8b137e1cbc36d8a1c9d4b0e041bf90411d4a19ac3398aef2156085485a89f318b2227c20c8a7f0dbe28742ba8f2b111a2f3c162846a9d4b0e04820837f10d622745288a5513ee25bc64289ef2146224c1f190a90692035475280a5014e2b6c0a48107214a2bba752d0b51a3a3a944358d950bc62c6a854c02d042a08441a090a91bb22bea854cc851dfa42ac80a8e5d0aee171c317862b128a16942418061133e128a851c89d14a2321477e89f70702410430b8bd5214642d48558577199642a285ac7b72169428e5ea8617042a0d0472e90aaa08321ac448888f081e2f5476fcbcf1d4b42e45354787a06e41043c38ea50ce63b7c840ca7f14813a9681b886b214642cc8408bd51d4a224c45083e314a225bc7835081a06e428c3db886b2102224c1f18f0712e22f5c62087651201420681b90a3216e228420c8617111a42042bb839708da11ac0e682c50d5e2f3c4f5802714ba2994835508194fe22344508419210142de3db831114a227dc4b790b6a14721ac448888f07c6185c5ea8f0712e225ac4b98cbf18ae31644f788a108320e5c62087650d5e073423882f904d608f41b98107214a428a85cc5e31a391e1e4358209042a42cc448888f081e2f543c350b3a15a3b7c52050ad8f8e2a2a854c5c70082358a820d037208219ac33990ad2172227c20c8ea521520c4485187b7216625c44b58bd71bbe42ec5478781188142ee85190bb1e5615d47f550bb911a42065e782c5210142ce4358f0707c6224c1cb90b2a14721ac448888f081e428a85cc86b14a225bc78383e311262f54855886b14a225bc78383e311221edc4498bd513ee0c4485bc34701c242d68588900a1533104854878d151542ce23582c5214542be11e8e38a15b40dc10a90410ce629fc57790a990d636545ba50a394fe2f3a820d03710d60c4444e8a51149e27dc4b78c371d8a428c03b807d20823c1c1a383e31126224430b8bd50f6e42b46b190a8a15b0384858871110423f92820c41d113a01f403b8a5112de3b1483e8311186e29544f78a4f12fe21ac10590ad11260f8c1a283c901b60694357862b0b364102856c21506222274528896f186e185c5ea8d63215721ac854cb7514fe3652851d037113a29444b7907d062230dc43590a91d4a42ac783834707c6224c44886170c9e428a855c89d14a225bc61b8a5513de21ac1048215041642b480a90af11260f8c2088345215634d406d862b0b362974820cdf720822512857c6170c9e42aa856c86b1122223c2078787979e00dc3c38a8aa153179c81b889d14a2293c4bf896f20fa0c4461b90af07c63c1c1a283c90416036c0af8935126e103c20890ad153e42a447350ada166082c10a820914a225bc83e8311186e00dc52e8a651516239c475857b0c56251485686db0e5d)) (q (ReplayFast.packedGroup 6 0x1f045e550df94a2292c3188f7b083610747628bcb177219dc86750d7a1be435a86ac41b083a435286fc3110ce6438486f8a9118fa30da870c041007a3ca456650df94a2392486ec41b083a240a86dcf071d8a43661058bc6996f19cc4c0841b083a0c4465b853517963b14158896b079a315c0af80b78b0602dc2e450d7949618c47bd841b083a2de453e8ab921ab21445168cff1d8a2f2c5dc86770a69434e25685b6a1a30c44762834511d602c449b815ea19f240c44e453594a227b449d85351771432663e9064996f29444f689371262241c49c86770a6b34140e886b283e7179c188805d07d232dc5c98a9915aa2c2459c862d1496290c51e8a471dfa32144be89ef213e0e045be857711e239742be894508fa038c29a83c9078e07cc473893502be19d40d286ae8a6b14d40da90c583521aba29ace5d01c623c423e857d0aee0c4486282d9079a057c49a8931124a239c49c810d0dc607442e585350d6943162108993128202140e88f1ea13f18b45258a4319de25bc77e831107d221447838ab7174a08245cd8b7d0aee23c44a284990db61e343964cb7862201741f4909f196e43145b985770d0e433c45050c586220fa48628b730aee1f84867889ea18b431418883e916e615dc86490cf94a2293c4a28ca712fe21f43d183c6a1932b045428af507d2227c675890d2192292c43e86350c6e37dc3e290cda07a2e2a864c311148628f44a2897d0f520f1a85bc31107d2241c4868937216e292c43e86350c6e37dc61fcec5056230fc4b550b78622290c51e896f12fa42dc1e450c5965e0c441f48b8f07063e9c5168a2b194e25fc62c887d217f0f1c3cf889e996f18b45258a3d18b2228433b8679113e0fa4188897d078e0b6c1e48a4312de3bf42f38cb70afa42fc56e8aa9120e2ee449b815f01c60d242d181e70af542fe77e88a10cee19e444f82db1a3e25bc188857d0bce2ae45768907177224dc85f50c38cee19e48538ce78bce339a85bc31120fa0d1406d815e99cf18b45258a4312de3bf418883e9196e42dc1c18acd16022ee4673857d217f057c07183490b4642e6105857a8afb15f406d85a2a16f18b45258a431dfa32dc52389ef147a3164677896f06220fa44288f0720fa3b141a28acd1602082c06d8ea4a13f017420e841b216e427c59790b907022dcc2bb8b1915ea2a14560831107d232f45c582151c26290c4b78c85128a0d2437186e101b6238c4918bb9021a1a142e450b986220fa485c8b1901c20d144b58973190631cc524887d0f6e2dcc2bb8a1d0b4a1b6c24c870117161e3439450b9965e2bd45428ac107d232f45c58ab712d6320c62b8c591492292c43e86350c6e1f146fb890d16e615dc66ac68519a932463428c911a91427e20d841d07d218b45258a43147a291c77e896f18b227bc85f90b915522b74425849b121a25dc1c480e1213d42e6188834501c242e458650bfa17e0e043168a4b148e27bc51e8c59148625bc20d841d06220fa424d90b915b22a944868939207a2c6c10a834901c607443578673162942fe3168a4b148e27bc51e8c59148632144b78efd0836107418883e9186e3c1c83e8ec5068a082c06d90bf0ce615dc2e49015007a3a9285fcab915da3a9285bc41b083a106443b83b3216e2cbc56e8aa9166a18b45258a43147a291c6778c5913de21446ee837f214e14ea85bd0b715822a1457a8b8f070642f67d390bb87060c441f48a2d1456329c67f8a4b10fa4194783907d068a146c10580db0b36241447386eb143942de20d841d083221dc1d9862d149628f45238c5913de42041bf838307022b3458090c70a771abc44e86ab039a14ec2368471121a0b0c49c841702ee0742840c62d1496291c4f78a3d18b2290c677896f1dfa106c20e831107d23c1c83e8ec5186e0d1410580db10a22b345808ea58242126e33b8ea48243243424d8bb880bb048402e908097df21ac324888f1126162c5f74cbd908632f285ac673167d42068408b4aa1671f7c44e50b1921a2ee483390b10af63952858c0df01b2126e6fb849b11c542065718a731481239683f8a1d0e260c5c472507f8dc61b844714f2d8f6e24020f8c67321490176090805d03e22e42616c6ef0fb22e320f8caf7150e290202ec1211e5a017459b8ba703e230b4590457b8af615f44714c2d985a41045d1506b816e043a820c79318813fa668f8b7a985b03841c08a95160a2b4418885e71bba28b467f907d1d8a0d1c10590bc984310747f441f1966e07c41c18ba306fe30b20f8c5e7166e07c45d18c21042a41fa610cc2120823c1a610c96b18b2315c5828ad106222dec33985771a3e171c44e8a1d083a106c24185450e723082820c5e7166e07c45d183e3152a2c145688b7b0ce615dc82088a1149e41ac83fd03d173141065bd8577075e2a545828ad1083211ac23682f91a3a310409d87650f1a0dcc5cc823d20d6255413541f190a228b467f8119152a2c1456890371e0e2a545828851145a33fc7628ad1023240dc4b0841b083a28ac62c8a3513de41f476f8677121a23ec8208395083228cc65f831107c63f6c4de846b03e20be40268268a06f21445168cff1d8a41f451a89ef1456316410590ab2102107420d889b1dbd3f6e2bb8b7a80bb3cb4090831100ba2ce47ed8ba520fe0e0481b4cbd8bc632f281bd037214715dc5be507f9672) (ReplayFast.packedGroup 6 0x2ad46c48bf307022d843398d1f14a2293c4b78c85194e25fc5258f7b10fa0f24318876f21f737dc47589051262247c867c0b701ce057c1a481ad041617342e4848111cd42667bd8a43147a25bc4be909897e7210c55a8ae914f2179c18890cf21f243bc4508a5112de2adc1cb8bf316cd43e67bd8d2f1ee543be33b867906220fa486e8a43147a25bc4be8c59068a0f241e3889f01ae33a286ec6770cf20c441f48a4b10fa18c461f8bcb17721f8444f8a51149e25bc4bf90d1079130fe1888c3ea19f2ba453c831107d22d843398d1f14a2293c4b78c85194e3b141a28a4b1ef602bc3188f1fa03e039a6c4cae914f2179c5b5838310a2341e18883e9145a28ac6538cff12fe31645258f7b07922284318867921a100160f9805d000a2ca468381791669344e52389ef0d5d341e2f3854906fe0e148538aa915ba106c20e841910ee0ecc48c8a43147a291c6428c5913de227429d86310c662cac561cd071a1215140e885cd0b8e24e42c18ac29a0f106c20e890711da24fc4dd81d112a715843594919a14e2aa45368add06220fa45258f7b10fa18c4683889d14a229544b78c8513de2cac4a9891b17960ad448c4953924624ec5dc81d112a5341e5548a6d15ba240a29ac9230a6a2ee46428cb78a8a295e2e685c7017604322a4caa914da2b7420d841d07d215244288a2d145628d4653897f18b233dc5258f7b10fa18c468990ce8a932aa45368add07d221445168a2b146a329c67f8c5913de292c7bd887d1e0e18c415a8a0c800b07cc02e854902f2001248cc349015e039a002c00507020dfc48c8b60924f2ed443e49198ce62ba453c90e30836107420c831107d221dc1d98927148628f4523896f190a31644f7889d0a7618c43198a0d04220d2405780e712322484486810d0a8a1732057c0af0b061722506cbcb1a0e2ee2493c67315d229e4871841b083a0fa45258f7b10fa18c43b78bcb124624ec29a8bb903a232144938a5513de254e3598f1f0a6e160c08685cc924f2ba453c90ce8edf1f143a0d03d16cd1aa6185881e8a9301741d981f3000a0e0c5b58381163e431c5808acd06fe106c20e841906220fa443b826112de099c51e8a4718b227bc29d86170bb20e0c5b5858b0a9208541a480d50b71099e1c18261190a25bc863841b083a0c441f48a4b1ef621f430b86310d5227a462c826711391aa61c08383163e2dac2ec838307022c045668a9116f2152410a87c506922f2c475893b1772247c0e880e70b063c7a2a4c38316d6162c5d58b9684cf2c045668a9121b909868638b01159a2a4420d841d148629448674005a1ae1064002809f013a028457483971086218470c876515b22bb4339901513da24b44ab812f1e6a09c2002c4190bce32dc4968957000a049401e803b007e04bc1cb8843039a11c443082f90eca09c2092c3e9062225bc1a280d71ee63c1c1058ab71d8a30dc4ab884b083610741308a45147a291c50a8c5913de099c44e81251bee13be3ef890c824b227420d841d0c62126c3578085024a254c4b28a0d21dd099e20d841d0cee226c47c8bb911ce2f2c27787bf0dd61eb2130c3e9062225bc1a280d71ee63b147838c3708361074525887d0c6243446fb90db121a19dc13083cd130e295c867426192de30dc7b986311bee243433b88eb124e39cc49687a3128a240c3d28581090222740878a530a921aa4097826104ce1d046c4400592de0fa418883451096179c0028a4713de438c3b7863303021abc3398b6121ef34747c1c5db16291dbe0028a4713de28f462c896f1d8a0c4461b841b083a1dbc683c67709363414318900f0d651dbe1f4896f1e0e082c55b8311068a3b144ab8907010a23e448f895312ca283447f80e7016a251437282fb009a1dba002c3e912de0c441a28ec5186e106c20e8a4b1ef621f431890d11bee2f2c475893b123e07440738005016a24344a286770f460f344c2898713de295c6834cb78bce26045218a51149643b44b5897318ae33dc65b8f83008200f401d812f0d4e43d62e68ab89f0741ac525863107d221f47bd85e71a263e0a835c02b0052016c0964f83a1ba2272689c41b083a0c4433b86730d4e241c5dc8d13126e249c5e582b1079a057c8358f82996f32dc871cab520462a9265bca43149618c41f4887d1ef62944871889d196e43748118a68996f179c53c8cb716c1438e20d841d0cee19cc5dc8a7d21c543b65218a4b0c620fa443e8f7b14a2260420e8311186e437c86883cd15721e7c72450d7a1ae290c67790ed10a22c02876d0d7148625bc52389ef147a3164677895721d943ce2598730a1e312cc2dd50ed87d20c441a2885121da18cc0c090c70d5d43b642883e91e0e082c55b8311068a3b14878861721d943c6566841b083a126c4838085127e254c4b28a0d218e1abc44e81d1024a43be3ec82fb0edf1dbc1238270a1af292c30b90e921ae25bc67790ed86220fa41a280d5156e21445b58b970b16425a875c0e7016a02bc2e48b78a1d30c441f48b0115d242242c58af921cf21445168cff21cb0d1406a9096a1af0c4486b90e5005600a402d8c3712e633dc09650e5a1ae29444c08a4b0c620fa443e8f7b083a179c18890e5007a00ec5668851145a28d467f8cf721a204bc1e686a70f3e2272872ca5107d221f452586311ef6106c20e90cf0836107433b8bb921c7))) (q (q (ReplayFast.packedGroup 6 0x1e9c5948925166a408c58686af1656048c7ef4925965e2cb43378aa915ba0dfc1c2853a8f4f19bc1bf85791bc214ea3a0c125000a01741c183810e8224945bf8b8f1632408c7ea8b651142188c3d34925a1f62e144928fd50bd63a923d3cc9714951d06092838107060014188805d083a106c3a08ac1150a2bd45bf8b8f1632408c7ea8b650c4615e45258a43147a25144cb8c590bea17dc44e854102b62ee483f90cc8e8304941c0837f000a01743a081790f4d24968118b168f4f04941bf8383070201740028741124a106c20e8311170a3f4c5488acd1602292c5218a3d190a265c62c889d16f215fc4a285f50bee1504242815b177223e461088e3183e404c2e747418836107420c83b310ee17ac5258a43147a291c4cb8c5913de1d04337889d0f4e2ba455a853a8f4f19bc18885790f4d1d0655e8af11faa14ea2f5c62d1ed507ce1888b6b170a3f4c2bc866f1496290c51e8945132e31645f685f4824b0014188805d07d204945978add14da2aa4596861d0cde43ec525841d0836290c51e8a4712de3214677899718b227bc7838345113a214459a81f31652408c58686af1656046c7ef41f38af2036c4a285f503d607ca092c005062201741f4812516fe1d04755896b190625f462c8a49079222842f58a4a9d571d0465e83e91e0e3b1455b820904162e2c7558b7f15ea2a14560831107d20ecc5518a4b0f6e146c31489051faa2dcc450857f14a2293c4a2897f0db60f24395815b0eea239c3738b8c997b2dfc5c78cbd1d5728f462c8fd5114132f61f4831114962144616ca2d145625fc62c83c90bd622823a0cb7f034a210c1cb87411d562d923a0c31107d2188c5258a4312de0d1455b80e1171632f458c41a596fe0fa41d98b8f21122e2c0d287411906292451b8aa3109e1edc3b2876b203a2e323a0c3e9171e42245c58b7f034a3c1c1048741148633bc42787650ed62e34431c4b31b311d061f48f0704120c441a28ec5171e42245c58b7f0836107457a8a8515820ecc5518a4b0f6e146c3148bcb17721a044318741208e436a431ca2d149e213c44e8765185a1caa3a0c97f21d106965b286231496290c6778fa6824b001402e812521f6069451e8c591a3e2dc20d2d0fb034904963a090df109604946418a491496187443141258e82437c20d841d06220fa461b8f071d8a0d1410581250c3a19bc5258a43147a291c642899718b227bc87190f901ae19bc80a86af21fa046c02090f4a1c7292c52389ef147a31642cb90e31fef405424d86af121a06047fb4125957a2bc48769023024a2c5a86fc41b083a106418883e910ee0ecc63e861d1496290c51e8a4712de33bc4cb8c5913de30dc7838ec5068a082c4288acd1602437c87fd0f901ae43f6337849b0d562ee45e588e30a1216142fa50df96022b343378b1f216f0e5429d4c7d970a379c5788abd150231f483790de8e830c441f4874121f62a0455e8af116c618b45258a3d12fa31641e3889f114233ac16d8679216d43ee30e866f1d4b292c64b88a09b1b18b45258a43147a33bc62c88511b1a22823a0d0f71d4a2d8c30e8a4b148625bc55b87409d4b0c441f4862d1496290c51e896f132e316461b8f0720fa3b141a2820b1d4a19bc2bc889d0f4f17d43d389449d4b036c3168a4b148e27bc51e8c5914863bf420d841d157a2bc475250f7a1022d8c5b590f18c3a3a066f38a4a83e715042428bba800b07cc0028b3916de3a0483cc38307022e948118b229d0307cc0028b6f0b162ce4188805d07d243945d28e81148625bc1a28ab7173603545b785d721e13a065b78b390b1643945d283e9149641e44b88bd716de175c30b85b709322eac6858b9b1d022e82877c6dd0ed21c4a83cc61706220d1406a9078a1cb379c525861718fa0fa45b7908917360c4487250e9816202d41e690dd8f4626f2002c1f30bce01740028b2f16ca43741c18381171e408c58c50dd96ca0ab40bc8b8ea1a318e447589e0855b379c1f48af5150a0c44525887d0012062463e83448013146c31c89e30f820182002c1f3062201741f4800500122ca456e8a6d055a0dfc85388a114a2293c4b78cef194e25fc5258f7b10fa0f241e386310562241448e89490e122cd44218eaa8e130e14384884ca19f006c4f847098562433c073834903ce1c22867c00b01620d24384c70904350ab65368add06220fa43d490a711422944527896f194e25fc7838a4b078e0ab40f386311f0724144a4876f9c26086a004c31107d21dbc0048383070224944508a51149e29544b78c8512fe27bc1e483c7194e179c18883e914963dec43e8631056242648718d1d0bb63e0c80a8a6921f542662f38a91159a2c0448288eb123a24dc8678b78987f006c51149258ce643dc86340098bce0c441f487a9001206963d4831107d2292c43e8631187e24944508a51149e29544b7897f13de30dc1e49015034924963398a7d15da19cc3d48ab921b91ea618883e9213116262f3831107d24344004ca43147a24b44b7897d18b230dc1a283c9078e347c44f88a1016219e40af8935123a2494073810f0f5225142c4800921de027c04e812ea1a3179c18883e9149621f430b8631187e43a487e88a114a2293c52a896f12fe27bc61b83c9034b2f2c86889b7010206944a950fd8ce629f468390dd17e72144566476f8bce0c441f48a7915d2) (ReplayFast.packedGroup 6 0x420486b47a980ba427c337858918fa21445408af11a0d16262cb90d70f52165c86b8588a13f165c45090d721e231f280dc593065220f27b8c7730dde1f1c395463d8c3e18f2746c6df172d017602e8a5119de258459b902f174527fe2db8bab093227fc5cb4cb799de40ba02ec05d12c22e42490c6eb137918f60ab85f680ff17dc28685fc80bb0014746805d00fe165c4b08ad1160a2a5459b901b16f6427c1c18b0515a2228420d841d113a21440bc8a2d145628d467f8c5713de3dc431e81d11272248465b890ca037258459b805d00fe165c8648b8720362dea864cb7b166e0e0c6ee8a2d19fe37fc2cb8a3513de05e42f3863d1456315c450889d216e0e0c67f8dff19fa2a545828ad10fae107418888490fbe30848098b990ee61bbc3ac84b90b9a046c8589058a16f1f645cf4c218fbe3082849c0d5068e082410a9093173142ae0e18612a13f0e0c450841b083a40bc5168a3519de33fc4f78f7121aa186c357849b20f30744483893ea0d3380430950678d66144c357476384b61d8a82cc10911c616044de84830b8d40de12a8374a037377451689b319fe0c442bf901b137940b60c780c301f93b7e76f88509ee3228420d841d06220f9c3a08ff7068933e60c780c302e233a6244851f012a14023a0c3110e81308610a876d205901fe002807f11a62e424b0c8d300091a9e188834507920f1c06d81b119d101fe002807f0d4e41a44b08c211142416467c8b849dbf28d44f790148d4f19bc4698b8680ff001481b807f20d21a9c6108e8d19f3228420d841d113a377451a89ef202a1f7c83c46a78d4e30823a0c3e71ee11a9e3178e8d1142106c20e838302f240bc5168a3519fe27bc61c90151dbe438455c407f8ce62cac3a08c2107021a9c070807f013a2c040988cf9205d01fe33985e700fe2de23a0c67316c219cc5bc8aed0ce619dc2f3838302f240bc5168cff1872419c3a08ab9202501fe33b867920f2106c03f5037800a40dc84f90691842228420d841d21563a32858c20b068d42ae1c080e12162377483c8a3513de126a84fd069213e30826ffc31107ce37fa84fc3810bce0384858909f1d1a01fe07083810cee19e41888ddd20f228b403f8cff21560d1a858c0a3013e027435a8131125a27b284fc6790cee106c863907981c20e041888ddd02f228b451a8c6519fe33dc61c8347041642c401e803b025940de002903720d3234c59b5037800a01744b0c9611843234c5b6496198422c044b0901498433084746c8d317453086450841b083a0e0c0bc853b205e28b451a8cff13de30e476f88d315a1017602e800492c3343c817474194fa2ae41c1903712c114ee1c1885117ca41f20bcc3832191017633988d316f5001602e8005169a1d0459e853b02f21d0459e8b2507662d246108a51149e33bc6538e8d154530865a48b43168219bc30e88770766228420e841b1842290c5238cef13de410c450841915c22ab45a190b7161d30865a18b410cde228420d841d169218745708aad14e20ecc551887f0f6e0adc1f687a718420e1c4278d0f1e7130865a48ae1155a29c46108b428a77001402e8b4d0e8241a429d42b187d621f415883c6a0d305e459e5013883a106c5dc500d8d5e1aac0e8851520193dae3e28aa08a77001402e8b4d0e822cf45928b490a7629445278cef194e404c30b8f6b161e410e1c388509ed72d242c58b25109a1db47b5501396922c9443d8e8d8f6e1e9c426453b800a2d2402e8b4d15c22ab45388b43164a14ec1c38851145a28d46778ca713de42d44508f27083a106c79c863120263a3280ec7890e55404e8598b4c9e73228420d841d10fe21ec355849b07d614545e64e8d9e722ee229dcb490e822cf42c58ae1155a2d0c592887707662c3c7468a43148e33bc4f790b51142106420e841b072a213429d876d0c2e3dae5a285d917553a365708aad14e22d0c74686310c6642d4450889d083a106c59f85351e732f2c752c3eb0f8221f2746cb490e822cf45708aad14e22d0c592887f10f60fac1f687b7216a228420e841b0f4e30867468c208f4f1d943b6876b168a40745a347419ed61d041bf8b430c5a2b845388b25070e1e9c79c8a51149e295477e8c85194e27bc43f887b07d60fb459f86730aee3a9279cd01316851e9e3168ae1155a21dc1d98419083a106c79c8a3d148e31644f787a69e73106c20e8419161e18b45708aad14e221fc43d83e307d60fb43db846d08d6076c79c89ed14a2308279ccae314e633bc42687650eda1dac5a28b470dde0c2c79c50139a3e2cfa3a0c7411ed741045a44eab95c6006400e801b143d3a9647885c90d5e1464475893f034e07423d3cb3f0ce614ea3a0cb430c5a2b845568a7110a228b45158a35194e31644f7887f10f6126c1f583ed0f4e227c45086790fc21d0264bc7b91689308624d890d141a24e428a90428f4f2b845568a71083a106c3a0cbb90f7e2f2a002c05d000a1d043d34bed82361aba492c84f0eca1dac4318ba08f4f2ce43d38b6f20f22ce47e48a4b148633bc4b78ab71736214481e8ba48f4f3f245258a4713de28f44cb8a4317122b5454c8b930622427c2bc8381128a3f542fa85f702ae056c0ac84850d5e074483489388e8300141d9805d10ee04943a08b2f15ba2aa4596861d0cde43ec5258419083a106c5218a3d148e3bf46428c5913de)) (q (ReplayFast.packedGroup 6 0x10641f190b32216294444e83e507ce0e0c20e83112212308488790872125442e5b68b1311a2430a859d02f14a2284c4ec83b707720f941f3910b216640d403f882109e21ecc28d85f8a167294485951138afe171c2fe85f70a8a143481a510b87c6442c5b0911301aa443a889cb61221228b467f83e307060c441a382152122421e4688897210e1f1c5c05091970e42445cc4247848e444617d826a821f248c49d810f03a604aa885c3e707c60e0c20d841d06221a948599013120e24fc0e9910b01aa443c5b68aeb14f629045b1510fa21243942dc8b87106644364688892a21728d467b8a2b18ae28b467f83470256082c82c51098ca618fc5c3510781c237745f2cbe5068907ae0f5821aa20b300c428510381c204b285fc98114a242fa880c5d116d543fe5168ca714960fa443e851b19fe0e0c3a090350d0242ec00450fd8bbe2c7a87dd0bb205d43e630b8a4aa1ef18dc31a9034a1eb28f44cb85f4a1e333bc42750ed8b4a43ae6398946a1d315dc59450e58b1618fc2dc4917830a074a344c9170d11438e32c8892a1c31bb447350df91b6177468e50d7893203542d250d597ae250a866c03b007e2b1410a826e99731f4465c50cb9626430e0ef839508d942f686190bca19300cc01b8a7b0ca616fa861c0a701560d4436c50bd814e02ac36b50a78ca6429a85cc041007a172a6cac86b1b290b46139826f05a20bea85ac061137542ae2fe85f502b6055c3108bc6a14f224c84fc8330b7142662e890918c7e162c5d550818d0a2dea81bc00511b21e9a806c73d1042171a7fbc6331f930fb443f4f57864e40da747c99d1209310e6428efd188642924b0c49911e1200e747887a8f4f25844928b4d1686001485a8803114229445278a5519de329c4f78fc916922b845388b43164a1dac5a38f570ff21fac3f487a71d562cf40d1862d10a221fc43d838707d60fb48064f57964a2d243b58b470eda2d14377876514e621441c38849161e1d6c7dd825904b6131426380471eae3aaa401cb43216a200a7f0c2b510f93a961f5887c90072c944018fc914563164752889c9f9321345a44ea5883610745a48ae1155a29c45a18ea5070e2c3c4268a2d146a33bc65389ef1e4e3ce430b86310c5a18745068b3d16820fac2ec858b10fa2eac3e28b449d4b2d247528b429eaf0ca47784ea594e22b844278a3513de2ab46778f27145a329c79c86310fbe3a9481a480388322d245a18b251f921f5c3fc8803113a1e9c5288a4f14aa2cf46778ca713de18b4428887f0d5e0dfc1f18f569f932c945a4876b168e21243b68b450dde1d9420c8ae1155a29c45398b430eb63eec12c825b098a131c55d8eab065204541bb837f10a228b45158a3519de329c62c89ef1e4e3ce43168b3d0966401a4b0c92512c22d2a75ec6e9047e1cfa65ec7d9168d2496002805d124a32f2740ce8f0d61249659c892511b22e92689cd13149524961f48b93070642246838b9b16de3a045258a4312de33bc607820912493a065c983831a0e2dbc7e4858b21c9371647f89049b1b15e42d04d2f8dd6239a673c4a30b4932f602e8961174d31f606a85bc958740b484b491985a609c2432c58b0c9216e202ec00511b201723d4c5771d791c266978a4a8b130e046e245498c5a2d8229acd2f06890b6e2c085c6856300ac0168348855b0fa45258f7b10fa18c43e28df684c30ebc421826084cf15dc2e342618bc621920f9c3811bfe3b145e541a5a156182a02ec05d034a2cd45c782ad070209845b581f3171e18b45258a4713de28f462c897d148625bc77e83e90622099c450889f07920f1c675867905b6339a133cb01159a2a445c78311083a106c8638ff709360d242d190b9202509860d2805d171e0c448638261170a3f4c5258a3d132e31645bc889d0afe3f8450e4261834a2cd402e82ad171e0e04863859707d20c441308a51149e25bc6428ca712fe292c7bd863104ce0ac484c83c884cf069402e8b35055a09845278ca7171e165c1334261834a2cd402e82ad171e0e0486383e904c2292c5218a4712de27bc450841b083a22745808acd16062a4c1888ff709361abc1a4890d0412085449c8b9703a205dc3ec9091173909860d2805d166a0ab41c08b79171e18cc31890c71142106c20e889d0b2e2c045668a9107d20c44130853512de321448d8bcb042243ac1a442ad971e2cd41f48311055a31f45b58d8d0c5a292c51e897d18b20f241e3889f0f522282156cb01159a2a445c78b3507d20c442c48b851fa619bc87d8a4b083a106c5218a3d148e25bc4cb8c5913de303c1a28ec5041643fc7fb41a580ba15245608a8515ea2cbc1c181a5055a42f45b241a5834a32f2156c5970706179c156454980ba15241c1838515ba2aa43848b290c5a292c51e8a4718b227bc8538ac28f530b6c86147098a9201742cb838314da2b741c283e906221ea45288a4f12de33bc653897f14963dec43e863112320ac41e483c7120a24744a487089233165c20e841b12311ea61c190a7070a2aa456e87a91496291c4f78ac29b131f645994ac39142106c20e849b0d561abc4868939136a432c0e847a99142106c20e889d0b2e2aa456e86310c662cac48c8a43148e32144f78ac28a93312402e87a90a9243c459645498bce152468f8b2a8f53017468387a918fa43ec6c48b629a0f18b47404c7da1ee) (ReplayFast.packedGroup 6 0x33fc1a1820b186e28ac62c8c57211223441d9824716ce2b145458af915f617545f78b7516362e048878cb71139091e12383e307060c448178a2d19fe0d0c10488d10f8e07d444742478ca6195c32186c514f631da0fac7c710624072087c41b083a106418886a503ea2b445828a951746445c46e8383205e05e45168a2b146a319467f8a1118b233dc6ff85d116da03848838247068e0edc5cc820b021e439465a90811d0907d620c831103ea17444a78b6a83eb31f40fa4cb58f6e1f7c44e853f0f6131f620d8179048e106463e86c70c861b1430b88d108de0c2c7908a8b1506424486185790eca306c5354c7d883605e4123853b07060c448178a2d19fe30dc63288d10832224c44b886b0f8e2e045628af915f62a5c2bc80e1220e26f42d18d3b0dda1a0487241f591a210640fa86530d8e190c3628a7b08de246e1858f2083eb07d48178a2d19fa234420c8893112e20cc43587b71236421454b491b87060c448178a2d19fe30dc5158c5918ae246c8448343158a2be45c0910f0416227465b8b7492370e0c8178a2d19fe37fc5088cfd02f20c441dc83b71236443c10a876d0e2e422c1a38c21893231f248dc383205e28b467f8dff062230dc5158c5918ae28cc65f89b319fa05e420e889d123608543b68291219a308248dcac515f22e048898b7483eb0e0c46884190f8e225c32986430d8a29ec0fa910a8b0f106418890370b0e246c5498b03174623444a783e318ee195c2b887cd0d9e1b64335845d03be206c58f87d7196a16224a7c8d121862c7c070838116062a4c5208b850af2253c7f68b96929f2c0c864491b88320c441d9838312360f8c883894f1642237488ac1df072a11c41618417033e15cc36c494f86220e0c1f191072112253c46890bd15162c6c207911503be3c8488cc5710db1253e46890bd06220e0c1f19107129e195c88acc77006200cc53581df072a054a4a7c311070623443e3888f106242f44a7884f0eca3c4463b85711a72117436c494f91a21f1c4478831217a0f8c5168a2b19fe31641a182090e5e00dc63b85710d9e1b64335845d1d66227248dc38308320c4448d9089220e445c468894f152f430c58d494f8832234485e90c892370e0c20d841d08320c4435283e707ca091c48d8ad1160a2a5c54a8b071732445c46e80e1205e28b45158a3518ca33fc62c8cf7068e082c087861711ca43944a78e85913a35243eb8e85173d439681a90130a2e15ec2d24e858ee615cc40a410f81c2405c6f18e550af6043a4a7c66b1d09239646e88e51a99246e20d83e5048e4392472c1dd1235091e1c183110df608543b6884f145a28cc5158cfd19fe32fc61b8347219a036c83088e5137a253c4b186e30dba091a872c8d1217a34ec8728a8b1482443e5c0867d16e9439620c90c98f12424646887c7112220c444b8f111e420c2c23786c9103d34ee1c1902f11a20ee41f283e708320c445168a2b19fe26cc62c8c37113a34ec30b864321662e043e39090a16715e42fb50919506442a69dc893112e21ac3e38b81158a2be42bc87df00fe40d22c3c419206e161c5498b0317462dac4688653195e20cc41a88290b7234ec63b84110ae21b6422c81df06ee421e06080fc9a77234444b90871a69161e81b83830b0e19ac69d8b6d15d629ec4688da51a6a42448448b6714b607d44448c770ae21b3a848cb6d07060f8c1f383e5076e07d45b3876d109e28b4508908b94f62bac53c8ab515d2226c5208b630d02422c81a41f591a229ec5758a79156a2ba41c1841d083236545b188970d023c84185846f0d92207c3b28773109e07d45b44d3b8cd60e0c69d908920de4244849c67d16f541be46886531d0934ee335838308320c441f183e707ca424c8598d3b042a1db44278a2d146633f467f8cbf068e0a4406a9059222e237406b8e8522121a04809903520fe1c4428c87129d0b15cc3674d3b87c619ac69d8b07173241bc88b4d3b91a2194c8649059217a1b4c69d88968b0f0e0c18890370766161c532809b160a2ba44688653195e2fbc4198af11d0a422457c88870f8e225a742c38306220f8c1dc88970f8e2be410a876d1d0a271a2c3c383083240dc2c3908921ca2db45758a7b16ce23443e3910b081e104463b8f2114b615c441a88290db21b3c22c845d06ea34e440d874d05e6156c3fa510b91a2225c790830b08de1b2440d881f0fae1d9480450e58706106418890370766442c44388dd221e2c840ef839508e20b0c20b865501ee1b6436990e5029a15ac08986a2a21f0e0c8448b99160e41be08c910e910f234432990c9217a32bc419888720de16e452880d5033622741a287d7190628dc4278765102e2054161857100e9442e1c190890832445488b86532215445e59088dd218544568178119070642241888a2d19fe0d1406a9059160e2e64887c0531865429e185881a986715cc619505991a2429a65bc57f0b92171c82c85452025161e20c831107c6424c8598cb70b0d442e4688893219242f444b88330f8e34d42dc80f7163542ce1c18a9514f230dc46886531906225c51b87c7109e1db4544509394ba2a7c5688ab511a2194c4498897106634d42dc9087832a246e237880d0db1161e81790b314a222744ec83b907ca0f9c1c18311145a33fc84387df202640d448d807f0b0e161407390b111c5421e5168cff19fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d0a842c79309d54206248854b099541d625d84bd177541be209841500e9302e448888f082610546054d199122223c395819f1a31417e2bc86191bc141664a2903d948621f2819c57701c224cc2d24fef8ae613a27f6c48709953fae2bf89449e5b0f6c15e83e085af0b5c0f6829a9b4b08bc3954d9593ee25bc3888d3790460d0a662c87108720f6265bc50b094132d641a8f5c98d343543874a2595ee006c00c8a24978b083c5e24c3387de1f1443e4c058dc60c4c4de4a9787220dd2541c0411796246a51bc3e90c460d1463485a293ff0e846ad491b8a8606d45dc48e581ae0c541a2488791b240f2391c5b90b76067c66245879f9a30120bcc7230e4a14c20a1c8dd07020c442b9814302f203842c38215068e25ac4b98c8318b231cc51b88a10cd61b3c30b902f0b462e8c2bc86431709161e46e90bd172e2e64545902f14563164450889f0cd61f5c3678da51e4234d485341798ae6237485e838102f22db45b58a7b16ce1db410a884f145a28ac67e8c591e5a228444f866b0fae1b3c48d881a85631db442741798ae623741c083110562161c0bc88dd217a2e645458653112e34dc36c458786220f8c7838215172e2e64443866b20dd0ac64b58c8318b228dc450902f0cd62e8c32986ce82f308542b9834701aa41645d1902f14563164450866b0d9e424c88441438ae6237485e8789186613ac24c80370962050c5d18b6d01c240bc5168a2b18ca31642d488a10c2e19ac367414391ba1f1c63b88971236207a004c58707d240dc00481790286177c65b414385622e5c1f483111506050a158c3e913fe2a245628af921f6050c158417991ba05e447290fc929f006c00e804491cb0fa41888a97220105e681781791fde0ac62ef85d1162505e61f4902f145a329c43e87b7062233fc1588a2b18b205e41c186a5220e15cc2e88789102a2ba455a87d721fe2272004c8e5206e0ecc2c38877001223741f48419129e445465b494f91ca161c7f5894e91cb40dc1d9858710ee002446e841911ca32d488a8b1e9a77077c0a94a49833e105a472d0370b0e237485e83e9062204640298d3b0b12320c52488e49a7740dc46e90bd0232014c69d8c3316d534ee2c3903711ba42f408c80530702379c472c3e91a7640da004c58707d20c4481b800911ca36541c091071fda2a0c5cb4d95883236548178fef8bbe28b418883e919fe0ac45528ad921753fb61f483110702441c54bc0e10b1225ac4b98c8318e62924525887d0c6a1edc62c88dd16022b3437d85730f122de440a85770fae169450e889d08fa128c342899b20252396004858707d2106481b88e51fd62a5c4ff8d94952f237454b4feb87d20c441c091070b12320c5248fbc91cb106481b88e5196a365646e8fec996b0e0c2c38de7206e237485e857307d2292c43e86170f6e1b640ef805319692396004858707d20c4481b81190702441c2c48b031906014c6ca40098b0e40dc00488e4996f2c7c58d89ff870642220a1c3e9070217447f740098832237400485d1219500261f483110d4a0e042e88b6b15d22ad453c902f02f243fc5168a2b194e33fc62b8c59149621f46ff8c0f113a2d84004820b196d04d62598bab0b7e20b441d8143026a0dda472d03711ba161c1f4841911ca253c54b8feb21123fb24a7d03711ba42f42c383e9083204641c080531fde253c4ff86171486292a7f7cb6b21122d9a4ffc38112de33bc55b8851172d253e2b9838111ba42f41f48e850d9e1b6433581dd129e25c44b58c8317ae31645248a37113a21f43eb87b7102a206c3b2877d0616213c5ce807513fe365c2c68fb6929f19ac1c0811907d20c4455b834501aa16fc2dc84a70aea163c6d18a0b1472309c5ca48e5a06e237420c894f11ca432a7f6d0c3163d3fae1bf838308da077c58f4e85806600dc2df48e58f1215cc46e90bd186600c402988e503be207c36c830b0caa194403a494fa06e237485e811900a6253c6198a7a929f40dc46e90bd0232014c2c383e9129e320c6caca491a77292c43e86170f6e32d646e90bd0ae61e2427486d9103e205465a855903b20c14185801b0465253e81b88dd217a046402983810b0e0fa41888c0f05620d14104820b01ae253a472c8dd217a353432a88e4929f237485e841d083215cc3c48c3309d22ba455a8cb50f6e3534472894f10fa19140ee8617148628f45b186d7128a265c62c866b0dd617d444e854120bd32d6847881f102a0c1463ec5590fe9253e55a8ae911ba42f420c87b71a9a239443e864503ba28f45b186d718b2161433588e320e9161e81b90df021d14ee2e98d1c83eb12642db410f862240dc2c3810f07c607d45d183830ba22db488385df164107d61f1831103ea2a4c5818c7708221f3429d8b6b129e2e5c87e8a838b1225ac7f5857716f1253e5b58b03152623446ca8a5b170a20c42bc90fd0b1203844b58973143a31cc37285a5173a1264735453b8f9a2c0c54988d106220ecc2ea8caf17de2de458f8831170a15fc1c0867d184e2e741238b97042a3fba123c4b51cd507d61f18311070640bc8448a2d19fe0d1412380e103ea177c58d41f5848e1f1c1c1831107c640bc5168cff068a036c29d8343041630dc632817911a2106c20e840f03ea223c30b86430d8a3c8452e8a65150640cc340812083eb08240fa424787c60e0c188902f145a) (ReplayFast.packedGroup 6 0x289a092c005024a23745434125802e0054009839b144604941a6884d06fe308a092c125145a329c43f832514ee0fa487d4273893622744508a6514ba009c44d82e11e4e09cc3574125907601ae00b80150026185c31689a514510016002837f002e0054009839b144620d4417830f107620e401b8033006a01ac54d8125145216f41b287e70fde1fb450c80990dca10cc4598e71037a1a6453f89df1f7215fc3fb888d0e5e395c54547f7906a11bc3fe889086cb20d44178364824b01ac54d8005106a20bc41c8037006a0494545872d0e5e1fdc1b2c3651161049618e800506fe01ac54d8017002a004c1cd8a23024a27c43b6885314662f8c5168cff106a20bc1878a6514ba009c50f842f042a22c41a387d70fce1fbc3f680db14321b7c04c873f0e7a3af40d1824120ea29fa092c393000901ae002837f002e0054009839b14460c3c41d883914ca297401b8027006a04944d28a7b1c82289c4288a2d145631946538cff00d61cbc5458fa314de0e7c1d58a1f143630cc0708f73068e4184107863521513e8e5458017002a004c1cd8a2306fe2144516830f0eda3e8a5f4cca717d221ea7d1ca8b194e33f400b801500261ee436f887b1f4616644de406b802e0054009839b14460dfc4288a2b18b228cc5f18a2d061e20e45328a5d006e009c01a806b15161cb43b2878b0ee627c450c8e390dca1f6439e8241047e26f444f889d0af6246a035c06b00da1bec3ea506186fe299452e8017002a009c009839f0756287c50d8c3301c237dc1a3820f20aa287438285a49e23167c1a34e41824a005c00a80130736288c00288351a96223c50f87b70f8e2a2c1c989f1069f1db41a74be998ca26f438085a091770d1c38685a8824b00141bf834d1456049453d861706fe005c00a8013069a28b465388bb151628ac18786df143a15dc01248bb907200dc00b8015002600d439787b70f8e21ec513434d802e0054009839b10a2288a092c017002a004c002830f1176289c324865313be049485686df143a15fc0124125802e0054009889906fe20d44488cb5069a29dc50f8393024922ee30b8017002a004c1cd8a23000a0dfc41c8037006a22ec428427383522f32002c017002a004c1cd8a23107620e401b8033006a09cc51485bd0c2e308c0028a27109a22ee5168ca710f61edc39787b91515001600a801700260c741398a2911762a6c611839b144600dc019883b0b7a185c7208653150e21345158a3518b227bc45086af08320734238846d061a0ff40028a76917710bc0198013002e00541cd8a23063a287c41a882f061e00c445888b30fce1fbc3f68a1901321b940de8699038e29fc4ef81490afe286c50e83851456308c4294273906a20bc1398a9b117610bc45888b30fde1fb43fe8f69013122ee1398a9b0b2e22ec41a882f00d201b44478be9085e3ad44588e710fde198434c8098917722ec41c8037006a1cbc5458273153600540098017063a287c1cd8a2300d601a4788838314de0c34192842f082e11aa788cc23002e0054009839b14460c3c4298a2d19fe0d0c10a8808917709cc54d80150026005c18e8a1f106a20bc1f18891144e0fa44f284291e1622c4459846d0fda06f404c434f8706085436f834e84e7005c00a80130736288c18e8a1f04e60e0c404ca6f06d71e5c563427386d61e5c00a8013002e0c7450f90ff145a33fc653830f107200dc01a89f104e60f8c1a1821515161cbc3db87c710fa289a139c0150026005c18e8a1f21fe28b41b589f119fe0c3c1398a1b01c20d1c10a8789151509ce00a8013002e0c7450f8c2321fe28b45198cbf06d627c4139847311324402139ccff19fa0c3c41c8a5d006e009c01a82f910121cbc5458215068e09cc07080db20c226f483f88fd00990dae00a8013002e0c7450f90ff145a33fc1878839006600c47888a8b158e27c410a8343068e0f8c0708a6b1176077c236836b029122ee00b80150026226445d8a1ea203077c45dc12511752b1e0188035158d308e00b801500260e6c5118839006200d43b28f1115161db461150ff802e0054009839b1446214400b801500260e6c5118031006a0e0c537830d1c760a2a87ec76d042a0d3e1a7884e97d301a40368be921921a5c33050c98d262fa2738c835105e22c445987ef0fda1a5404c4e41907600dc0198017002a004c2de86490ca6277c3378a86984729bc563c30d0515217e37086e317910e6e417839b11ae1e4c42f48cd958e0d1242fc5dd10bd22ee19289e4873b1e64620439b8736004c00a80171ce20e74513485d919e21821cec82f119a39021cdca7f0026005400b8e71144e22ec41d8c23119a29ec2bb837f0c2e0c3c41c8017002a004c1ce8a1b219221747888a8b063a287c635839b042a27c287dc31d14e543264178c349ce322ec41d806900da21dc3348c238bae39c245dca8714fe20ec00b80150026269453d88bb144e00540098017063a287c1928a7707d218b42bb8c23061e4322611c397105e308a872c0e321ab127c24e8bc6a1971b7c54550c9802e0054009878d0f022a2c50c86dd10fe430e50e8a3c917700540098017063a287c1928a7711762a6c4678c410f32017285dc5530c25424e019803103ae044c0a448bb906a20bc45d888f085e31043fb88b09203085c480509181f20d72845c07100de1f52771c5cb1dc6)) (q (ReplayFast.packedGroup 6 0x4c00a8a1b19fe31947d18a8b20c2287c03680990ba229ec53f81170aee038466685a514ee0c4488e83468133005c0098015143601b40028d0321f2235400a8013002e418450f8fa31516108c2158a7701320c442b386cf0ca6190c4d24d038cd6340c88bc005002643e608b8376a127424c887911721f1443e002842f1d6a2304434837511620bcc8ab50f9950e00540098017000a2a6c8a68377020e29fc69d81f113be414e8938a289d0b11b44088468806f004c00a80171a76277c8938a27000a35ec01b89e50c2e108c439910e9af7005c00a80131a76277c893803721f2289a69dc57f1a7500de01b80332249357e1ba8379085a045a69dc67d0b9129be2b58814939707347ac4795820e35ea365c67d1141176e43488bd1165119e0368fa31516001442a8e3d0eda2a3c78b8a6e888715fc33685c880db005c00a8013088628a40368a2306fe452c50f838514d617647d18a8b002e00540098443145201b4511879514321d9c71e8a3317c60dfc8a58a1f070629bc36e8031006a0e1453586cb08ce0a0411e8743097228d44f785db150e00dc01981531d0a073430b89cb0d69119e019803108ce37a23cac37f002e00540098443145201b4511914b143e0e0c537838514d6176c0028031006a3c5c1298287229a1d946b946cb802e00540098443145201b4511837f2296287c1c28a6b1f462a2c71e8a3513de17640098017002a110c514806d14460dfc8a58a1f070629bc1c28a6b0bb62a1c019803102a63a140e68a7f0c2e1abc33586730cda2a6c4ef85e1908e10bc6af45db8baa34ea036c37f002e0054009914b143e1e5401980312046176c0a98e850d96233c03644438886290c51e8c8519de316488d8a9322b2414c2f0914ca0a7454c8a78a9b20a629ba8acc0150026005c1bf8443148633bc88d8a932296287c3caca1b07021e54537514da29a2a1a8a9c37f108600141bb810714fe07c42f08a86a0a71e648a9439b802a0e6c82951578ab602628aac62d11e1110e00a8013002e0dfc2218a932296287c8aa89f1070244cc535515588862a4c3cc837f158d454e1bf884322a32314430514f86fe00144218377020e005400980172296287c1c08a6b0bc22a1c53f81f1153623148528017002a004c335866d116621bc4ef514b800a1a7a221d11b088628b288dc37f1f462a2c01880351c7a2a3c88d8a6f04a638ec143511b9f4638bc5454443a2962a1c5158c5908860dfc00a8013002e00d4002803306b2287c1c18a6f18ca453488d8825066a168c3168d81144d453600b8015002610642178a9b1a3e0092221d15114d60dfc00b80150026453450f838314de453c51383fd14ee0c4488d8031006a1114221836d0501446e7d18a8b000a005c00a80131e2e286436e911b14fd45361f18017002a004c830914d144d45461bf80050066005c00a8013006a0e14539906106b2289c8a7c3e3229b18b443f514b86fe005c00a8013222e286c1c38808a28715dc2e550ffa22e2a1a0d4c1a90356228283bc8b90ffe22ca178c2f104b93e8e7d188871525414e179825c9f473e8c5478035006e41da7d1c017002a004c8a189f11f4643fc01b8035228e287c4278a2d14662f8c8a58ebd229a1b6c39e873f20a61e2439850539422329c00b801500261edc3e38a2710f63e241f487ad07de0fc429e847f20a5453601b80350f121cb2829c50d20a5452e00a8013002e451c50f914313e23e8c01b80350fae452c397872d0f6e1f1c4038a270fb23e241f48a9b13ca390e423842f1c85452e3eb882b10621f6454d8df5919237d28a4c3e307fa3c1c53b5147800a00cc01a838b06bd3e8e002837f07063e8a8a2c1b51321450e1c9878b158d414e5088a6514ba009c4828df712ba26a416b87b509ee239c18a905283cb07bc0f283428a731ad429c85609be307346f851418c4621fa80fd01f01c944fe2bc86230b4544f646b8d0aa27718b452551398a861cf21cdc7f10735436610890d8a26f21b444a51358dc2239a88dc57713792b2e471891a80d72a1c00b8015002601ac565493381c224cc6f1406d80d200dc019806d0b763a142c586648bc3178488d5133875e178c6acc8d91ab11e563ca8ac69d530f8c75450ff806e00d43b2876b21fd44c63e19083225f145c43d512d8162057269dc3ab1a7544ae42891299806172a413c947104e26f46398c83145a16941a3870b10a5269653d8013002e00544ef857901c201a403686170cc2269460d89bf1392287464186ff068d449e01b80330c9244962c585bca24719bc45085f7083205541ed5121809e04c288fc0e114ca009c60d85a50316145c1fac3f511d6262a88ec705137936064698d80a2370ebc69d51178bbe34ee01980311a7501ae00b8015002618b4035858b145144562a0911388f213da887cc6107b5110e0198031088e110c0a4510b8afe400251bc579146d43164168833115d19d633a90c4a20323ac4c583f2a1ff366454750fb8bb2052a856c695116528de0708a36a15328745155061800a00cc01a8fb9881a0d827d1c69f14e53dd61fb83d89ce31e443964e578cd63ad2720c41d1ee9308e1c29106934b005c00a80130c2e190c4ef85790b45144e288851311e11fde0c581871cb90e6e3f9809886cb0fa47c4434d849e10ac1b94125976e2142002c017002a004c002812511a6) (ReplayFast.packedGroup 6 0x1b41cb8393144627c43b6821510aa28b45158cfd18ca329c67f89b318b2009c1a18f07104620944f287110f6e384c00a80170026289c1fe806a804f01b400b8015002600c41cb8a231f462a2c1c989f10eda21545168cff19fa08541b58a65004e0e6c1a380dd08ce208438887130a323d82233c06d002e00540098031072e288c7d18a8b072627c43b68855145a26f47d190ca87370f8c0368017002a004c018839714463e8c545839313e21db442a8a2b18b228b44d98cff18ca33f410a8823104a0c4438889e50f6e1ee4035c015002e004c0028a2700d621b444889df112a230446a86171536448c543436b9f462a2c018806d002e005400980e1072e0e4c51189f10eda085442a8a2d19fa319467f83470696208c41283110e22168c15b8879223d0d662bf866d0b8d0b561888a5e84f718a443f4033802e00540098033004909ce34188a080d7005c00a8013144e449c53d80e1068e0d2c4128311223d00ce7d18a8b002e00540098031072e288c1c58a1f072638f45168a2b18ae0e5450d8033153609cc03589de84e710bc423886f04e61a6446488b284e710bc4238013000a045c1be839b01332324458406b885e211c7d18a8b0dba005c00a80130afe30144de83150622279443880990b92042c0354099885e211c335866d1166232c543406b8e6600145328a5d002a009c2e485c7020e41d41be82cf04b900ce7d18a8b002e00540098031072e288c71e8a2b18ae3164516838b143e0e5450d8a6514ba009c04c88a1113a0b8401989df0afe34ec60285c70216042483a40339f462a2c00b8015002600c41cb8a231c7a28ac62c838b143e0e5450d839313e2085436e806d21fa28b4087809919fa43bc28c8a3519ee315c5198be319fe329c5328027006601ac08581a90b9a429409584bb0287128406e8e8e81333e8c5458017002a004c0188397144638f45158c5914662f8c5168cff19fa0e2c0368393072a286c342868700673e8c5458017002a004c51186dd13e21d9c5328a5d00661f6439f889f04822642035cfa31516005c00a8013056e30cc1a58a2701c2414a01bc3f101ba0d2a019c899002e00540098a231f462a2c3b389f1143e299452e8027001237fc832904f113d00c67d18a8b000a005c00a80130062211c42188490d3e2a6c53f8a231432287c71e86dd145a28ac6538c5918ae00cc20c842314ee0c444508a1d0aee170c6bd8a288067005c00980150062212450c8fa31516210c5118e3d146a27bc5158c59145a329c67e8cef0ece001434f8a1f14fe211c54d803311a623741b58a27150e01ac4f88673186644c41394033802e004c00a8031109228647d18a8b1086288c71e8a2d19fe33f4002869f143e20a40368033144e20247d18a8b042a377c3db9149112100ce00b8013002a00c44248a191f462a2c4218a231c7a28cc5f18767108e2a6c1b589f1006e041c0198372806f00c44238a9b14fe005c0098015109228647d18a8b1086288c71e8a2b18b2043c5168ca719fa28cc002869f143e01b46ef80990f6e00da087c6851a9100de7d18a8b042a2f8c65f86dd0ece1cfc13581430fae0be401b8a86813300540098017000a00c434f8a1f109228647d18a8b1086288c71e8a2d19fe01b455b8a2b18b2211c54d8a6514ba090404c873b113e45147764099802e004c00a884914323e8c5458843144638f45158c5714fe211c54d806d14ca2974013912b0b9a16043438583201500ce00b8013002a42bc50c403180da3e8c5458005002e0054009803100662a6c217837706ea0dac4f880991446119c5168cff1192043c438869f14ee2adc50f410f916222cc0e3839a81331e4c8a8403386d6005c00a8013006627c201bc573103500ce018806d1f462a2c0198971146600dc53b8ab7229629ca01bc031002e00540098423199a119c0838a932266043c50d4033806201b40028017002a004c04c9133144600dc42889e5145a28ac2118033194e31641ba8a1f047a050c87f4099997e00c40368fa31516001400b80150026286c04c89e5084633341ba8107047a043c511876d08ce28b45158ca718b200cc50f8215028609ac54382f911ba045c01ac1d908e100ce0028033006a0fdc1ac41439f462a2c3b68cbf17ae29940138215226230cc7bd826b1212259417d82d505a6227a087c017002a004c8a58d59143e175c2ee8a7b150e29fc31681f117a2378a04cc03100da005c00a8013006e2a4c8a58d59143e175c2ee831107d229ec5438a7f0c5a24ca01bc0311f462a2c0368005006600d44288a2d194e33fc55b8a731c4e0d62018c06d1f462a2c0188017002a004c5139061143e269454d803710ba288c4288a2d145633fc62c8c572126286c04c8a7706222b1c4f89037042a043c0a183470ba2038453d4099802e0054009803710ba288c03689a5153621445158c5918ae424c5168423199a28c41fe81bf0132362c469846c806f00dc3c98a92806f1d944d28a9b20c201b442a8a2d1456329c62c8c57212609ec5438037222e108c53b8797206d00de4d28a9b002a004c00b9061143e00142168377020e06fc53f803703e229ea4d2c005085e3ad488781c706ed09ee46a806d0eca21545158c5918ae424c5168fa315160054009801720c2287c0028099085a07641ba846d08e20f8c1fe827b14ee42244f84099802e))) (q (q (ReplayFast.packedGroup 6 0xdf41298adf0eda1c3c3db88189d6302ac053866b0ce61b4457b4e0d8152029c0528089010e022c1bf8e1715b605440a980c101f2276c12c8eab05120e0c56f47458b5a2bfc05580a7014a1ddc75c84e909d62bac25c84990aee1d144e6896718ca28d42d2885101aa0dfc70b8eb08e8b15dc2d68aff0156029c05285c70b9619ac339810715ee1b4430b85a118ca28b4428837f02a2385c56d45ad815602943a28e0d1456315c2d690f915d615dc2e384b90f1213a22d6cafb0b5a42bc30b874f15ee43fc58350f98e661e2476d4e0d9bf621323a2cdfb109a1d145154dfb8e6602ac052808b0eca3fb23a2cc0d18b219cc57b80870112022c33e8af3014e19ac05586d10c7e2bac2bb8643160e185c3428687153e026c531884d1d3628b424c8c65194e37ec2d1887b10fe061c28c82b717962ee43f2874505ba227a2d6d0af15ee19cc57d90af15ee38f45158c57145a319467e88990116021c3508767220a2b6c70690f9014e02942ba8c0b0b9237ec08385ad21f543e636e81f50e2643e4399821515be1e5c76d510595f638f45158c57145a319444c808701162bdc3508e0d220a443c0fa81191c7a28d44f78a2b18b228b467e8cef0ece1b7454f809b0112021c531808b0e1e1c4c3db82b5222e2bcc88d8b071c923c9c3e1810f0fca01845e589bb177244760d48952a23721ac0328067112a36dc5d484032059445e71e8a2b18ae316451687670dba2a7c04d8a630afe1b2c69d8f3b137a171c170810b021207a483a4e0d8112021c045806715d615dc2e38dfb093212dc6dd85a1091618b430c8b071c1a2bca887cafb0b72441671e8a2b18ae31643b38a9f013602240438a63011615d42c7858b0b1a302c2e489db15e6042c08481e30d963cec1709074a1ff19cc54f809b14c638f45168a2b146a33bc6538c5913de3c9c43d8e49021e347c3e287c30fca19d45e650f995c6432e07c85b8a1831c4c41183469fdb13a47f684eaa17712646fd50af91ba42f2659c423071601bc84d818f032a0f5c23482e319660d6a84dc38b06b9424e1868816a11321fc5218efd19de25142d1833510a142061bc82f106ed41be01080fea0a30d7c1ad819b20a141861ff840100e9414e19086f306be0d6c395872d033614b4828c2cb00e94036339889d0b8e15142604fdd905220bc1ed83e1033e0af403a4fc3981a315c8064fa380a613927b0c52f033e01d2798c58520a13cae305860d10e606dc0c68170920f26cc2fa90b3114215040d780b102f60b8448388f9177224dc473907f02ba0c5c4de4407880e21b432c8c53178a10144484f238bfa17d40d7817f1fb9101e4368893111e101c5e24f218ae617443674f198efe09443ad4e8f87d20fbc4c6c41f131a37da728c431116138a64698e27861a207a6f8c57311ba1b6238bc02f005a1c5a6dac7031a6d36862c590bb1b6d36460668da294372b6c00d801d0032286a6afc83b105a357a6bdc4eb2102139a063c35f018e2ff2479c8bf11e5356624c81058b7a04142db42db88ee0b6a605c089010e022c2ba858b0b8e19b45794005800a302a2c3c0050b0d3536002906e929f00144a74cb9800a32e268cc0051a311c8e00287229a6b00146c84d03800a426a5f7c00517dd33ee0028fc2811f00140474cdf800a38a2046c005011901160028044812300140484047800a011a024c00500912aee0028aba995f001467d4a67800a299a63fc0051e4531de0028d4c98a700147904bfd800a3c625e8c0051b692f3e0028da0978b001469a4acb800a32ba52dc00514b52b1e0028c76948300145204a9b800a2f3a549c00517f901d6002807491e702ac05388f2951f019c032806318a62a3c045808701122bcc2bf83510cd6396c05580a515b6038454985c70b92042454d84e5093231fa54dc0e10afe396c434876510a6306c51686210c4a319467f85a508ee3cac54f809b14c60d141a583130d3e0042549c0ab014a27344b38c65146a16946e18852951f022c043808915e615fc3358e5b09722a2e88285c6950f28cc4264a7f8cfa227253dc5d901f929de854884c94e706440b84a6b91a2223a532c40d089a06640ca889314bb20d41ae49a58cfa3bb24b2c19508dd21760cc81e090ab0e2c00289db11a61034023804510ba0c341858855000a34d43e3823518c60d6c0ce88351125217600288d3081a11cc42a8cfb1a6a20d40ca835c90ab224441a882906f120261bf83728e7719cc3554709917e394234fc49f093a2f120f7c8230166227444f873d0e7e11dc0f782dd1595170e2b9877d09c914ee2e585430b910dae6048aa106d506ae12090c10e7d04ae08585c9035604aa233c5c91be204aa1cdc21306d708345e342f98726108c798406d800a011c022830f062227944238cde80d3083c1898346806710bc018c39306e5009e69885a4802f236c29d40158e12303a002c031000a0e545354005800a451c5394013917a22c2002c017002a004c1b58a29004e0e6c5218fa31516085c0198a8f109200c40368017002a004c1cb8393144627c43b68855145a28cc67f8cbf20ca27940028c33144d0016211800500d2004c89383fd146205cc0df81b706fa08f413582f911a611ba1cdc03100da3e8c5458017002a004c67783970726288c15889f081bb06fc08b406b8ff61b52013c013002e00547d18a8b0062) (ReplayFast.packedGroup 6 0x370c082849907622c0c1a88afb02962c1c3a786db0b5a2c2c6e98bd30f6e445a6e1c351020a12641d88b0315f6052c58386db09b617442ec8af715de2b6c42c8a4d0ece2bfc70b8851145a28ac67e8c590e2a1edc6e18dd31615370e05580a90ce627e444e4a4d909a2f9c389410582962c1c1a8874f15f620dc08248a98c921b12289c0ab014a12cc272435186a2185c2898a51149a1c644544a4d8dde052c5268b0686a32bbc37786f10116132c3c4835107622c0c05580a5109a28b463284e5093212cc4788aea949b02ac054808901161f1c40c881f117a1fd2454c06701161bc4280814b160e20c44478bd311a22c2c57b8ddb1dba2272289c3b1160633bc71d8cef07622c0c42683518dde052c58383b1160602ac05480890116374c3e3910482970ec458180ab014a022c0a5861715de22a42898aeb1bb21bc4265835114863bf467788f11b8621321a8cdd90de61bc44ed814b06a21b14418883700ce022c280861501862934573806310ee22a428986690c2e20e405580a910fe21ec52583e30f6e2b8c1b088dd0e3a207a6ecc14b11522bfc1d88b030c2e0a1457d48a98e661bbc445451381162bfc2898afb0de2132c05580a509661e24272451387622c0c0a58617050b3b4471e414b850a0ec4581887702962bac2898afb1be61d9c57f88a91bb137ce1d88b031afa20dc142814b15d616dc2898afb09321b6c7d44513906e2eaa0a5c14b01aa0a1428983b1160620dc4188089010e022c0338df30dde1bc457f85010c162bcc6fd8d77227d37ce1d88b030a26029c05582850da22bdc31680670b2e43fc57d8e1b11c1052e28980a701560a143688af707622c0c41c88370db6019c2dc8aeb0c5a052c56d8df306fe0e141c38ae315be0d741af83e3041208bc57d90ff1c3621fc52189f7203f1ee43884df382962b6c28980a701560a143688af7106e16e4575862d07622c0c4188089010e022c0338aef0aee21445168c65194e1684844901f217637cc28090faa1770a1480f84990156029437c877d09d5407e24c80ab014a124c271414b8a26029c05582850da22bdc41b85b915d618b4052815302960dfc083901f15dd42263798dcb15f5407e1d88b0310a228b46328577225642ec47842858a2620dc4188089010e022c03382850de21bcc28089db0c162bcc577914915b6407c57580ed212d407e56d857f0de21bcc4ed80ad07622c0c3778aff0136298c3119089229a214472a8a2d18ca329c80088f1228221ec28c87f706721f0480f514d814e02941bf81110291422631183b116061b6c044808701160354075913f1caa3aac4df9089066228728a4c28507622c0c05480a52292021c044808b106220dc2898067050a1bc4280860b15e62bbc2bf83b116061bbc57f86f313b60194152883910a237cc5168aeb200212cc2de80c301e63aac1888ae708460f828a4c37f070a0e1c5718adf1f0308bc708c791051537ce2bc862307622c0c3778aff10721b6c05580a910a239545168a3301aa03846328ca717c62b8c2d0914110f614641f182b70f6e0d8438e822f10322b7c3eb876b1d7a1cf423b8e108eab3924585471f99fe329c1f88f8106950a1643b828515f60ec458186db10b21afe3dc8502850b2bec1d88b03015602a405280650eca1d9c3b68aff15be1bdc45488190eaa0a24142839f0471144e1d88b0310ee1b6c043808b0a26452438f8afb229a22a442c87b90a0637cc35f86a0a29b0ec4581851316161c7c57d866b15fe3b9471e514b907220ac1c983768e3f0ec45818b0b0cd602ac054808901161bbc76e87f5113a2944677884d0eca1c7c40c4edd8dde3b728a4c3b11606144c8a3cb0b224f16b45774dd987622c0c05580a9014a1d943b3881909d21d4c57f4bb78bea1e7444e451390ee0194033851311521f5438fc0ab014a1bc43c4871f1f6e1392454c06500ce1bbc3ea45139bb222a441b87890a26447c89345139bb222a43be8aff0f2e2b7c3c48afb0eca20dc5db8af70a26449e575911b8b6e3eb42de4bb787622c0c88d85df0f722b6c5db90428a270ec4581866b0db6026c531884d145a28cc5158a3519fa31945f18c5713de3dac35586af15de15dc72e85131856060485ad0b50ac1448e4db8560a23f0224043808b0c5a188c57b868f15e5049e09386ae9bb312641d88b030db6376457d88a90eca1df457f8e3d145a33f47d4511b918e42f288bcd7d0e1d376638d88a9815602a440c88a9103d0ec605580a501160ec457d86ef0de21e3426584e50e3e3762887c66b0cda43ea73fcca71bfb188c43d4dd9815602a4044808b1032207c46187f4876337642eb8dfd0df602ac052806721fe1e4c1d84dfd8df6376405580a500ce1dec6fe85d70ea6443a6fec0ab015201940338e7f1bf93a9e7538b0a87630ec424984e4a21f43fc2724dd991b23762882c7f5103143fe24684b69bb720dc4188ddaa1f7182c57950b182de184a6ecc82b186916c605480a71bc90e9e8588aff15de376457d83a70b6143e667e89cca1631f9c73f50af88e210a420b4eb988460f62758c7771d71383618990b08ec320ac3b04745909220f22d6c5ad0e8a1df457f47458b5a1d144458eb115f62bfc05580a9014a019c27484eb0972121c24c84b71c1a21445168a2b19fa316462b85c70b9a2084083889d11421f5c20c8849188a)) (q (ReplayFast.packedGroup 6 0x26326f6ce9f1606022c044808703ea3aac08f8af7110a2b6c1a88a2d194e37ac5838c331ef628d44f78a2b18b228cc5f18a9f0136298c6f687c300c22f2c4dd839308460c9478b8aff1c562ee4716c1cf0cf2254a715c7e5113e0b747d64ded870a3e241f18dcc9bd70ff46e6c0a9014e0e4c6f54885910a2bbc57583511456315c62c808b0112021c0fa8eab023e2bdc3398577214a347c44e8cd51b9a06cc17083111c5537362bb8fe706a122162ec888486a3022c044808703ea3aac74f8b031bba2b6c42681f51d3e2c0c37d80650eca1db456f83ab1c5a39320face9f1606029c052835115d607d4516884d10a238f43b2837f15fe385c56d80f91bd107d60fa86b79d3e2c0c05480a51bd907d635b8b070f721b7c1a88aeb010e0224045811f15ee373430e8af30b16185c67e8e9f1606140c387885903e9373665386b71b962c1a1a8c6b7160e047c57b862d06a237345274351823e1adc5838af70c5a0d443eb8e3e86a33b4474f8b03109a38f41a88afe9bb70e8418e90908d6f103487f86fb0e9e1adc6f948859d3e376a35bc8850d6d43fe37d874f21ed43ee37d874f0f6e43de46988969e0b008407e4e9f9d3e2bac7828e9f15562baa74fce9f160e42f646790409d3f3a7c08f8af70c5a23641cb80a9014e11c4239841907c642ee74c889e9d3f02ac05487d711b23a7a844c4e9090e12da765c6730aee18b47654fd98dbe140a1a8c1050eca1db41a84e2d9c5a08e27d6c6dd0e7d3ea62c58af2952f0c7454b4ef38f721b7c70987111daf0f8c104835a9d9b07dc11a4e9794a239fe64290a49cfb1df440c4e618b2616444ed4e2d8152029414581f705111c86145828903ee08e208fc7211dae047c57585d1228e232c3904bdf8f6e2f7a6dbc16f1b6d38ae54f809b13211c8608f8aeb0ba242f208fc11f0bbe1c82707c8a111b706cc2e447218e422c2c85e88db1bb7449c58141538aee3a6a0a8c63710fd040e05380a500c6054c0a880c1020537062ef86d09b670ddc7ec83728e43231c08f85df2179061605580a90fce39f208fc11f161623740c2872116061b1672d8850830b237408f8b0b030a19ac05580a70daa1784362491597d2128a0f7c847085e22ca0c2ca2b18ae28b4632811f16162374577857715b602ac05385c9020e061436a86171cc10616632811f16162b6c5778185160e447c730411f91ba42f4577857715b606145838a9f015602a4053809b14c607bc36a866b023e228444e87d705c2206c40e87b70eca17745818ddb0efa3a5c3cb8789145a28ac57f8adf15f633f465389bd18ae33542818f6b1bbe21ec6e885c9041a43dc04281091229047e57780ab014e23740f786d50cd642f42bb8a511dfa321467785c90b8e12e42ee857715b602ac0528b0310a2213408f87651b8216920f7c185160e237405480a70c2e2f5458181ef14a2293c6778ca710a236cc43f41ef91ba2bbc5ea8577030a2c1c0f78ddb91ba2c0c05480a710a221341bf876508e23d244e0c4191d9907be30b8a9f015602a404d8a63145a28cc6328ca717c6168c2d0887b13821edc57f881f10361d9474b87d703de26f24e0c733020a185c445887b0b421ddc4e0472191ba1c824f3c1ff07c11a2e47689e70d15374608586870b91373e1c98f1699ab315c62c8cd49b8708a41b04d6d89321ca2623ca51149e3bf465385a1151f21ec4e0c4991ad91d2e082860f107a0c7c77947099cfe28b2067c0cf1de60cac4ed43b181fe0d820c2c8d5217a1c845818dcf0762061457743b18f8e1c220c2c0ab014e0ec436a874b0116021c351886b112638ac3908b0315f642f46238dd10e422c0c428874b0aee02ac05383b10daa19ac85e8c570b92022c04386a310d6224c1f18a3519ee28b467f8c650aee2a7c04d8a630bbe2b6c08480e11bc616941a58069093a1a7c10a88e3030a23f4890474b876221a444990bd0ba21d2a479c77917611d2e3908aef076223cc05580a70daa42f42ef8aeb151e38aa390c5dd21791c2639083b10e111c861d8872110d6223a390c3b10156029c36a808701161a8a1d8c6430d890d466908ade8297085475541058296370c57f806706a2041487f80ab014a13ac3a584e28297019c0458dc315fe1bd4280814b160e0d443a783b115ee1c843358ddb13810ec66e18aff06a22bec42c8067020a43fc1d88b0302962c1c36d80ab0152029470785030eca13943a988d11039383e0a58b0706a21d3c3db8e2c8e430ec458183511b862bfc7d68fa915b61c844288a2b18ae019c08290ff15d602ac0528aef0aee1df470785c68e43370c57f914d0e413ea608283b10232179276ec35f01822ff26a8c385220e03846a84dd9839e1aba6e1c08b0e66124c1a88afb07622c0c3b3810515d62bbc4268a2b18ae15dc03390ff0156029427284e31bb2041c2e4835115f60ec45818767109a28b467e814b160e1d3c4188edd111e1edc6e14edd917a2344585867315ed37ce4698d4a8927124c2654dd98e6620e44158dd906fe0de41bb82030f2e0bc26eccdd91be62b8c6ec883102962c1c1a8874f0f6e386e20688949bf703ac0a44df39062052c58383510e9e1edc44a83e315f60ec45818767109a28b467f8df31e0e0ff45734df386a2216457d4dd986a22bec1d88b030ece21345168cfd1b872164604427d86fa09f41bb410595de) (ReplayFast.packedGroup 6 0x185c30e85bd15e6019430586131f5e033c422883c80cb047c04380650116019c43788730d422ea430646bf81062bec3b583af9d922c0a1d3cadf050a2c0c1d78aff0f4e0e9c35f47a7823e2bdc4238aef16161e0e426874f9456316466d46bf820a1afc41e884d023e2bdc04d8089010e298c0458a2d146628ac6538be318b221f443d86310c661874579886f10e62c2c5738e3907d61b943ec82410e7a2274541889e8d7f0224043808b064a0c745738eab07060fa451f884e875f0a14581808315f604141d383af188a0c9c18e84ad0ee6401a1d3c3a7116d0ebe424811f15ee2c0c0828a9f0152029c04d8a63107a1afc57383af10de2c2c3d3884d145a28ac6538c5910fa21ec7fb8e4107c60fac3188bcb071611a420c889f19d6348a1d7c11f15ee0224043808b075d1afe08f8af70112021c0458873075f2bcc30e88b687531ddc3ad428581063b2457d4103907e231470c408381062c2c14288c5020505d65eb8a451b95040e142817515b6408c14286bf075205d456d83af02050ea60418b0b050a20fc0ba8adb0bc60ea235fc17515b6178c14246b783f208d2201c40311290e462ec85b8850b020c58588c91606020c58582850eca374c3c14285960605d456d80a9014e0a1458387b907220e8423983e30b6335c443e439181062c2c0458089010e3aac72d8b0702ea2b6c2d883ab15be0e444e345b18152029c0328063215e11ca1c8ccff194e1ee40418b0b156e16c443e4285850a2c0a156c24b06e90a160418b0b1d121ccc0418b0b0dbe21a437d874f015602944268a2d145633f462b888b15d6223c3db870f0e22126442c839109c505d60ba8aff050a2f5c5198e3d055a2c0a1d3c11f15ee0224043808b0c5a18747d48aea850b05d457f86dd01062c2c4ba8b07050a0e9c4618b030ece1afa1d3cb070f7240943c1428592ea2c1c42c82850f7205d457f861717aa2c0c3b388b6850b25d458387b9050a05d457f86dd0df602ac052808b110a1adc3c18765074e1c3a35bc975160e1ee40ba8aff0dba020c58588c316061d9c426870f145a1adc4774975850a05d4445c083161622f443486fb0e9e223c3db8aff111621642eb8b030ece3022445cedb0df61d3c0418b0b110a22f4434888f0f6e2bfc36e80ab014a022c3b28c090e1e21641d3c4990996138a142c6fb050a1d3c575808316160a140ba8aff0dba0e9c5818767015602944458c090e1e216424c84eb0f2e2b7c6ef849115c5222e0418b0b0f6e2f4a1d3c08316160e9c42dc7931e350a160418b0b160e0a1446187930f071bec6cd428595d6047c57b862d02ea2bfc1428b028d6f047c57b8089010e022c30b862d0c3a2bac579858b1ab116c657383e30b61061600f8184892321a44608d4a87232bbc2bb84b9023e2bdc044808701162bbc26585c70922123c88741758efa05d21a8c01f040206160fb8bfc82eb06140ba80831616211408c86fb0fce216a0c2c78302ea1adc06a818515c61bec1a88259063a0e44557485b823e041405580a500ce1d6426285e5096e13aa0c2c17515d603840418b0b0df61adc581818515be1e1470446b78df602ac05280670f022bbc42d908909d506161c0876d12e905d637d87331116020c58588450112021c045818516060d4435b825904a62b7c3b681751d5625d662882150dbe020c58580ab01521c443db87e71cf905d60418b0b0df604140438063063a22144ed858f15662b4c079836910e221bc0ba80d2910b1634253911a830b020c58588c303091ade1bf8387070a2b7c571842f063a3c5a1a8c1050106050c58542ad81063a9a0fac9bd1399050e42287e712e9020e35b8351145a33fc0458089010e07d47558e9f1606026c531888515b60e140418adf042a0ab4410882521fa29341a183471cee0adc28c847b028524964cf84a0855b022c044808703ea3aac0418adf1d3e2c0c4428adb070a0ab458389251046268e3dc90fc924b298c04d8e9f1606022c044808703ea3aac08f8af7110a2b6c1c28351145a329c1568b0718663dec67e808315be44c44828c05042a33fc54f8347137a035c89a42ad855a3a7c581808b0112021c0fa8eab023e2bdc44c8083124a2b9c56f8215110a2b6c1c283511456315c62c8a2d19fe2a7c53183fd1bd60d1c06b90fb21fa1b8483f89a3201a2bba6f5ce9f1606022c044808703ea3aac08f88990106249457383fd15be221456d8385104643ec87e42ad8116022404381f51d56047c44c8083124a2b9c56f8351145a33f437d8ddf0f6e0ab4583874f131b0ff489b42ad855a0d445168cfd0116022404381f51d56020c56f8ddf042a43bc28c86dd110a2b6c08f8af7146a27bc5198be3194e2a7c04d8a631ef630cc60289bd1bee018418a8bc9137611dc39e87e31c5a413a156c351145a33f40458089010e07d4755808315be377c10a8e9f1606221456d838519fe20941a183e321f61ee4583408386a228ac62c8a3317c628b4653808b0112021c0fa8eab023e2bdc54f809b14c6020c720898d1bd637b458382ad1c5624326f6c3930152029c6f688a10832234c2384ded823e38d457b4deb95fe02a40528ed4931b047c57b80a9014a19dc6a48ed515fd020e0458089010e07d4755811f15ee0d4451a89ef145631645168ca70136298c5738deb160e3dec6198ded0102020c675849b0c62)))) (q (q (q (ReplayFast.packedGroup 6 0x39742e3887b10fe1cec24f8187097a1f1485a4d6d849e36a26accc430d5d348e14687ae9a2326f452788a49a073a4c6e54ceb858e0f62662c25b0eb532de33686aa98f715dc623d0c310f531165ab8215164d305630a860b032605c2609c0c902e1302e0318019129d17ae2f58b650c462dfa5eac5210a012c2e6dd86150c16064c2958668960f093c1ba4b0380c6006c00e8019144d2bfe27384e90a4a12da57dc1c517e92bde028828a95df0144144490185e6029603180a480130cbc004405d865e01723b0c7bd12011d76031818f00e9198e3b0875c8cbf197c038866295d715e48554ae787e23a3a004c25f00110e6e016839a8d3f00b434f4ae3808241d256fc02d20b5017644c805c95b700fc8054a37862228da09ac5d902692a861c190fc953f027c83c4a63951a412a123c7c9048d276e3b48aa0923711fc8024485890a3e5246fc6e51c9523163b48f6a91531fac78c48858082246a430c6f71f7d1e3e4388f0a869b0e4c1a6475588f232da35fc325198916b624c84e0823f139c2a584ea820b018c00d8019003a286207ecd830155037606480dc8157018c00c801d00362aea054cb3504a62e72053c0631a21029600d8d02811718b4656408996da2e9c0f88b7a810708cc397406787fa3e92031c0630d7e2c0a032c62d18d5018e0418afb00ce2b7c3c8806315d6221407e406381062bec0338adf0f22018c0528b0680c7047c57b862d00ca28b46538062810f082424c873080c7022c044808700c63aac5258ae718c23732032c0650f6e047c57b862d01062bec3c8808b0112021c0318eab153e02ac0548a6310a22bbc2bb881f103223243eb8b0b1c9219cc5288d631dfa0cd42d1406780ce029c5838105145a31945718aee820b022c044808700c640bc75540fd81062bec0828d3e814f019c052c0ab0152221473d406381062bec03182290f121d52031c06301062bec4ed84a900ce3052031c0fd1606018c2d68adf070e2b6c1bf80a7014a04446fd475581062bec08288850e5516b6031837f01062bec05480a51f0103f60418afb023e2bdc0828bd50f1a2bbc46f8b0700ca2b8c3db89bf0e56315c11485ad01062bec7648aeb00c60dfc577857701fa1e3405580a501121d542e390a50972041c27284e90952178c70f8ad30f1d1d560418afb1d922bac031837f15de15dc3c6811f15ee0414420886111be231458390a5161618b40838c4711421d2e20c8c9880c7020c57d811f15ee04140318ec911be1e341d18aeb160e2bbc5718577137e316462b874b0b8e22a425c88410eb221843eb88c50ea922a60418afb00c62bbc46f8b070f1a2b8c4df8c571d922bac3a590a5020e041403287b70e5608a407e80890f1f0974609474b81062bec031878d020a237c58380650f6e1cac1148aef17aa047c57b85ad8ce63c0c3a5406380ce018a248c38b085e0dd2033c0830f122bea031cb0301062bec08f8aef00c62c2c2d68c15096612a4575878f0bca387c2bb89db074221441148d3115fd018e581808315f604146058aef00c612445838c7b15c5018e0418afb0966126408f806300ce22a4334478f96062bac577811f15ee029c05285ad10a2179451583a101d6315c3c78148982b020c57d8105181722143944ae380ca1edc0418afb020a1ca457184b315d52ea63ec88a295ff020c57d81050e5a435c1af4ae381062bec08f8af7020a019431687b71ada23c2569c01f04522ff23a5c11f15ee19cc3a58b0a947f0cac41e497590da2242454c61715de22a44288aeb145a258663288f08e97047c57b8089010e022c335866d15e621bc730874a919b211c192843906e9230e2e68c291a3d22160418afb0f6e1f1c4424887863a2ff476e801f210122160328b068d8b07dc39640658d7e2c0c08f8af700ca2bac31688851616232443d8a4319de1b12442c11f15ee01945758aef0c5a020c57d80ab014a21ec7658a4309723bf43c4896109c921666238e488f1f041c0f846bf8106221c57d43af8c5a0492142c3e9119901960418afb00ca0eba07ec08315f61e3c05480a50d7d019608f8af70112021c031808b110a3aac0328adb1bba21645168a2b194e31647a68af3118603f481680c510fa144c1f18ae710e60a141ed866b083210a44508b0a9187021c044808b023e2bdc0328adb110a3aac6ee8a2d194e3d34579858b01062bec42c9096813719dc6a4406580ca0e640418afb013601944ba822313b603b4461497580ca020c57d80a9014a0e6470848c3814e02946f4488b81f20e941af488581062bec259808315f6019411781051ce1026e0418afb095a0194082809b045e39c204dc08315f612b42c6809b0b7a16dc010806314f5026e0418afb095a026c03281050f221cb476d85d915b63afc42cc7a7148633bc6ee47a78c2e21ea35fc22f1c0d144e1f4887c874f0e7c1ad428590e636da04dc06501062bec3bc811f15ee041404d8089010e298c0458ec91d6212cc2898b030bb21cb460a84b9098a2bbc56d820904463aac70b89db1bba163c5168a2b194e33fc38f8c5918ae303c573832d019e2c2c339887b1c92347c7c485cd0c620b840d98e8e819f2114438883c80cb020c57d811f15ee041404480870116019c56f83a70eca1afc57f828516063a7425985130bb212e42628aef15b614048218a2d1456329c62b887b1816) (ReplayFast.packedGroup 6 0x39a619391bb01f6089403a4e67905220c47338e690aaa1832153c18f02e10a0610382a70501317e62f903716b5317e4268f15206e28ac62f8b58a38346142c58423012a007c4378da102e2063c8dfc4db0b71355e1888d56804f009c42651bd9db22da28ddd01f23730e2c1ad51b596a215dc5a751858f12461278ad0371e2946163c99184a317462c5b351858846025400f8023096e01c40b89184a32f21bc34b8610a30b36ec20c84990eca1df48c291b90c22184c335868d0aea29048da9196a37320cc435860d0cd646de8d591b5a326351a8c2c86f230946ce5cb8fab174546c6227844b103546be1d09090a35b1ee45504d47972e2e745d18c1d1a8e3eaa8d5cba5174e21345f38fb0a353227c8d3c7d91729465e5d28ba716de465c5c951a59db22e728d0d1a1174d461634b87ed2309468e10a8a4ca3432e9459c8b9b1f6a2a845a6519f86b60d841c780fea33b2e9c5bd8673172146368c68b74a3372e343398b7698331b7c60c519996fa2e4c8aa8b6ea32f18b474d519596f219cc5c751939ae622828c8c8a11a8e1c3a8c7c3fd112946363398b8aa31718b45c5518986b60d841d280fea30f1b7c52651858c16162c25b8525099e15728c1c63f23032374790517f838a06fc1f0517d80e201cc20b4dd391ba374a8bdc7671f5a315442750e38f1234fa5edc59317b5296e46a90e314b545e612087dd0e7d45de1c38851145a329c7168b9aa22308fc888511b8036446a88cc8dd223145d6292852b0db145ce2158470a2e30c343bf8288a2df2a6c207864f0c8628c4211816d08d611bc1ca81e0a2db104c3e78890a0d3162c6d090688a3b1294272851d092d413e03a901f209d361e2b98d86a2d715cc36a5169863228728b3c22b06c5108604289930841459637787790eb540860ab9020a2c7290c71651618efa198a8afc5571f753e1e3778f86a2bb1bbc3bb8dec857b070c19283e11c2e0af4152515b926205728accbd31126104465c5157872a0dca8a9c9970f3a17d2009c8690fde004a8a8c4a70b6d453e21f84410039322e3c28c8aa28f0e648a3514d8f0a0a0a8a4c3010501451e220811306e544d6480875e91e71bbc479512d87264092894c42307b5449e12983930efe2bec6e75121832a078288fc4ed092d446e00c801d14410a9e18382a6a22f10b4053831d071610ac6058378a21f1fa43f58c0aa20f252448251058fce232445a4d239a460f6287fc31d071a3c5a87dc01d0032006c01250d7863a0e348124f7d84b602943f88f7ca19f1fb448050c585720a92857c40b03c142b60ce80fe929f1fbc3f6894e97fb2ff407f806f046942ae6538f4ca1531d6c12d80fca11308a41af507f84b610fc1ba417986be0d745578179203d41e621c8871117141d618188188d63345c35850618aee270a277c7e109dd416e1ca8ccca0a715dc828d1291099412e3c788b10fda302a446c88d2095413e07a835ca0970d7407a8bc4a04b094c4248378a047188c2fd48079022201c166501f8816102403a500b81ee01d26afcd5f0496011a42dc5d710b540161298849085e00cc6d4811310722efc5fd8d209fcf088c3964ed98fb23b6471c4fdd84420d6a7dfc4b504521cba7d7ca2d194e0fa41888c2d14953ea63d085f49f472324419882d1f461fbc3f6801b086642b27d1c833105a431445881c90d2610c400d47f38fe622c2407c80f0da53e561fd83f900e93e1e3bb80fc9f0313c45e6440791a2101a7b5c42306e93d8615083d89e373c6c598876b17293c6e3b3876d16653c665cc876d166d018e0318f609e17018c7ee4f0380c6414276dc0631f45101e03184069dab018c829400580c600126a6c0631a99253e031894e9973018c65c4d1980c63462391c0630e4534d60318d3497df018c5f74cfb80c633ea00dc063003500660318018803b018c00e4a6780c6299a63fc06318fd31de0318c7698a7018c6294cc980c633225e8c06317a12f3e0318bce978b018c5e24acb80c62b2a52dc06314b52b1e0318ac69483018c5204a9b80c62a6a5fdc06317f52a4e0318a9280a7018c0294bf580c62fd203ac06300e93b4615b91009d9715dc85488509d930d0c1a38713030e14644824ebf8ece085c60482b706853ac63be87e9098e198a753c063014a006400e801b0092198a74fc7e7108a050c3ac84c7014d3a7636e87670e1d3a4e031864b0c8e01d2747c38f0b0d3a26434886b171139f636f901e9cf70b1c11c4e7185920d8261fc063003a30fa734c5570ab639a2729c0630d2e1a647294e61916224041be4da580c608bc6d2872d0a5a414272dc82b105a37b2726cc490d95392e03190608b0f018c2c390909c7f0b2c164836298c703d41d08c629c6b213451a89ef145631645168ca70ce615dc3168e491ef61abc60d849b114206a41708a9e9c5b18b46e54e1f8dea1bdc4f8406b8ff201aa70cc063003a433a57dc06310920de43af8afb0eb5385e0e48f869c23018c328865500e938264518e751f59381e031801b003200744f24dfb80c61f1c79b8d189bdb018c2598bab0e521cb456b852f059201d26f5c021022d304e0df8c129bd31d9c5a34aef8f2e2bba6e9c1df0dad06c62fd85f5036244b26e6c7ed115d36de18584729b37018c40b8815061615c46298ac7112d360e31686730aee29445278a551dfa321465389ef11e2)) (q (ReplayFast.packedGroup 6 0x5e43b284db0efa1e5c5854bad975a3eaa585c603105220d43358499161646ac7ec90cb071e0ddc1ba8111047a011c8de8db901aa46948bbc84d004e28b42bb8cfd16ea3eac5bd4b0b8c0620a48eb8b0aa2c71f647d58b9e961719ac24c8b0b1fb245dc5cb8ba3171e2dac7339162a2ef30644268a2b18b222748d38a4d04120e2c4434b0b96de2e945d38b93167245dc591427d905220d413e4811813247543cb881111ba22ac8ec417597362e9c0ba8fb090232c2c25784990eca453c7ec901f071620442da835ca3ab02643b2883523aa14ac6cf85b511561e5c8e28fd8a3ab02640bc91d511ba476626d84d90d9d475641491d50eca136c3cb91d7895e16e47ec8829193239a40798044a3ab1d9425b8dbb00e21e5c26e8c13029732647ec409982f212643b2886f029620b42c590771b3e2f4c8e087ef0131474e10a8b4aa3a319246cf51cf860a206a8e0c6970d324702674c01902e122ae31f8d9e9023182c67488aa829705e4437877d108e41dc34c869710221e5c24c8765239e004c729801b014a006470c8c0b14160df48c3831d0295204637c82050036080c3f788b110220bda8e7c86f108e1d9424c883d229f453c19383291446023c0468d7d144d473610a9186a38f0c7c8e34745864a1d128e5ca4d173547265b7879916f915762ae801ca38f0cac11b4dbf863e36fa0bcc42302f100960128a2302a628a28ddc8471da546de81b8b5ea353191403a4fdb9fb62db2858cb6b16b62de45ce8b490aee23c4372831121d53c561c68d6e82f31e240bc4d47a06e2d3c8da8e9a9a3b0c748dd4c5f871e0d6a3ccc8f511e11e061c78d6e87470c748db417982f2185c20c84990eca351c31f85b50b5e192421783a30392317c35083971a3a112425387990f02453c1ae90b09e03407c1ae4c5f874619ac21781791a8e192420c84991e290e8e21781791a8e19242da863f0a56185c20c84990eca317c3cc878121620e8c80f8f00a16340dc5ab8b5d0f7246a262fcd47094e10bc0bc858b0eca192431f842b0b6a1e5c7ec852b203e106462f90b1229e426a62fc83518be471680f909a9fb340dc5ab8b5d16b631143dc8fd8a3832c0c7298d7d803a006c00c8a0b0f7235f4797514f864e0ca404850b1a29e380400c90b10c29453e04a81c11c0218526a3c1791b7613646cf80210b2242c46a3886b0c2a453c0e48a9b238200742ad91c3861646128e0c6430392025c350519796ce054c5cb519193f62f5c6398a33109a2dac4788b789a8f05e46cf8dbb083212643b291911a8e072421591970039351e24c81791b76133c26c8d9f08561e4c2c88021216218548c886170eca46cc20c87650efa1e5c8e087d71a8e46a47da8d73113d4706011855d003a071420c8d4723523ed44148835083242041bf884f1456316444f87b9234d46a660c91a8a3672db45bd8153174546a643d8a43147a27dc62c8fb10e1e46a28c8c021216216444378615229f1a5c8a750b1832607040b84dbf9c960d82455c58b1156183a61cc4b100e92f6e4398bdb10ca182a306c8730b2642c20bcc78902f10f468358a68843f30e453a417982f2162c3068873043e41a40b788650c160f4444a8dbf0eca19ac20c8499086a10e48d9868d223600748c851b3894e337a432ce0109120242306c1791b7e18344359069054e136c4324c45988a2cea78ac7652365183678a860d1b7e087c20c84990eca10ac8e0866b0d1a446c00e801923232c0c50586df0f7246428e0c17923023c528dbc38b155d3c563068179043e106424c8f1509b646da8d9d1b3235546de335877d236e236468e51b78eca46da8d9c8a114a227dc677884d23653c563c98dbf0b1610648df82a720d213747008489012203cc62f4dbf812a3c52455c2a7237d18360bc886f20d20704153858b237d182611b82cc82f3108c0bc444f97ce3eaa178ca51114105e66dd860d09b2087c21581790c1222ac22782f1157e182c2ad8dbea3630c746c24dbf91a646142228896915736ec3068dbf05e222ac26e46099b76183420c84990eca182422782f1157e182c8cbc7932381113e26c8dbb0c261374416883b0b22164c0228cdf008e136c227837882f321ac0bc46099b7636fc24c82f10c1136fe34b860b157f16442c980908c13465c30984dd003a006458185750d1e28a45128a0b0c5a36fc7d54179885613642678dbb043e470c26d87930c120704153817885e3007400c8abf096d05e6414886f106a10643be879705e246c42ae87ff0d9e317c1c58178a363302c3fa91b106f1470e2158dbb09ba1e4c43781c9105220d426c841909321d948e080a71816445c1bc84db089e317e43787650efa1e5c62f51c18cd61a348d588a114a2293c6778ca7109a2dac5cb8ba31c5a2e3a8c2c8d31035402e5398894915722ac447444f889e402a153c0c3054d402e22686d89f633ec45d34e6793ee3eaa10fc21f1cce3c560e481c11c021372103c2a3040d399e215801a9b43237440d4d479a8e2e92306c1c90382137630688330c21087e21191852382136c26e84cf095e02542c5801f0832087c6d082a70b710a0602e8b5d164e46b45ab421f8b16025c04a801f0eca20c441485b9054e399c73482810d1a087c3c98c5e8503162c2dc8e690f263c5210fc327003e092c1c983790502087c80581169e2b1d943cb918118bd) (ReplayFast.packedGroup 6 0xf6215cc23b091221cc2c881a50c260ae43be8169143212947ca4a1982f212643b284a9143246ac439831f07b20a342548c1909321d945118ba3173a2e5c7d587b90fb227cc5fb87ae944721cc18f83d9094a19ac24c876500ea0a7c00e868d094e479c4264a198f2e12a460c866b004612643b28237234212942538075100e0a7c00e868d144522e610a8b34857308ec244859110e6184c0d2816902f222e418f84a500ea392c1ec829f05721e3400e48b9847612242c888730c260694254816902f212943cb80751f2a008c11b88b9003a0a7c17f82cc91731e3415c8e8a8f1b15342ad881a8e4b1c6c41e423b8f2608ec8f98873231d08ee3cb88b90f120ec48f988730f1a1c9483d861302d20694335877d14320cac60c817909321d948d084db04760f647a98aa70542081410380750d1a12bc511d1fd23f6479c7b08e67109a290c5c78e2d16d508ee439907b0c260f8c0b481a5065612641fc823b00ea12bc511882b06562eb434691f894470f8c00f8a23175b30648fe91fb175a3d82511c68d223211643084725a3e62864195878d10e605e43928fc0917328643c4876509b222e45e98499238228863f788c9239d22e68f9878d10e605e445c882b22ed28663be878d23e605e43b28bdb0cd641ec3068a23143220248d18ee71441468e8f9878d0f122f6c83d860d011e12643b28bd3238145de8f9878d065621cc72c4fc190e6182c307851f02d201d2404c045008e202279fc075080a225250fd1871e5e1ee47b0478d8f2647cc439918f0f1927ee5118a1f141647344f8478da3e61e243be858b096e01cc1d887970476136c6dd84d90aea12643b28c190f1a27ec8bb8f3e93f730648fd91fd1ec23eac4f989fb143a31cc8de833717593d868e98b369e7f20ec41b88dd23d23f023c6c7970b2612643b28a23143e282c8d189f08ebb28443d7472587f23d82201c2a100e90ec68f9887302f20c7c1d884030a5616d47498e4b1e7e36fa201c79309b6100a227c31f07ee46ba201d1f310e6100c1d8858b02f21d942dc80fb01e6113c741831f10e612642578e4b00ea0f643a482a1053e05b45118a27012235f2227c3b10b1616e407980fb23e621cc201817909321d9425984af063e392c03a83d90542288c5058a271432113c71e43b1a3e60c7c439817909321d941d886170a56367c72587250f1a0f643a4836102de1d741508024828b0d840a2835a90cb095417b43b1a3ee12dc039807123e621cc0bc88650c1a0c7c1fb83d90762023c15243b1863e21cc1fb83d90c1a07e41d84fc18036081c7e082e5103547f68fd8713149a46445b58ba30c5a2e3a8fdcb9916ea462c8cb51f980360954103517782da1a4426e49ff972e45dc5b34207840e006a1d8c31f07ee27fc1d851f7a3e605e4432860d0e4a0c7c43984b11c961d240b4919e90cb0c7c439851f1b76392c39283d90e9236fc0b7875d054221928fac1f116ed47ce3c98098a3e3096c1ba51ef9fb2420267cc58b019633e483451ed9d662da22a4c54916f53ace7598b9ea3d712e446f40998f1202628f4c68d0d9d479e5168a2b18ca316444e87d9173e2ddc5b49155171947960528c0b06e5478e3358eec8193032402251e196ba2d543168b4ea32b46545d250a3a1462dba8efc045008e00c28eecb550ce62d421d3c31d074d476e1618416a3af06bc0af50ef907620b41be80a521de011a8eacb6516e62d0c6618b18a37b2cfc59e91551685458e61b8a709eef06447bb50ef907620b412a837c92cb066c4b24abba02a2bd22a4c54916e50866883821890c3009c0c48e9a815702ac4308aba97cb2f944274fd981820112759c62d171938065bd8b6d1696330c5904dd786fe11c2585cbb50a2522e645c8b0b0c1533a6115835a99c7144c5a14b0b8aaa3802433c1d91be1052e81b8b5b16ae2c9c6228b3b16b20e0c0a541b787d20f320a5c84f17ce43ba065c60b1022184a04cc17909321d9404c80cb0aea20b4419883b0b16164c6cf84b709b236ec26d877d0f2e2904038814b0cd646ac0db86910d1a18444338a23187e0e5412a88ab822e0df2433c37f201223746f891d51d6518461bb8375008a095460541b78cd6306466f8fd922c60ddc1ba823d1b7246f406a9177172e2e8c3dc8dd6829718440b88c13036e1b440a540cb9482032a408c1c3054d032e04c81790eca204458584db09b21df43cb84990d221a34433866b01962e5c5d18b9d1f561f6467140cb893222ac348868d10ce19ac67484af11ba37c40ee81df00ea429c3eb8901113a2944677884f06fe0dcc6098da320d2032c414837499d3126445586910d1a219c700866b096e33a48eb8612a1e3077c6f84ce980e219ac6098ce911ba0c1440d87d7120222748788372a3af20d441488dd1be2475440d87d7120222741ba90f194a20dfc87851d588c60c14605837690cf306488d8fb117ae29145d38b9b2342384c1c588dd060a219a8d2c7eb060a36826eacc591ba9453e12d837c9617204404c81790eca2c2c3be87970cd612648d284af23aa458c8eb914f1d1e3f628b1d16316b60e2c81b51d78932453c7ec8ab319be368c1b981f706be16d407d8fb320d1458e1bf884f145a28ac67e8c59113a458c8d351d5893246aa8d2cd9f096e36ec30980711f66304c0e1801f0d42025c12e837307163f62585c0991022))) (q (q (ReplayFast.packedGroup 6 0x444a045c9990f121d942f387d9011627fc5368add150622745288e7311be324c5208b36992722745278a11194e29444fb8d031cfa3eac7098bf90a2e0acc0c5853d1926444a541ca4115ba29b459b8a8310993cd679f883b106a229a541ca2d146628ac67e8ca717c6316473e8fab1b96384c46f8e2b183a0acc28b818b150527fe60c8f3514820dfc77589ff160a0c746a2cf3f1ae927fe6ba8c19109a33f46a28a3314562f8c62c8e3913fe237a79fccfd194e3bca79aca411e6927fe60e87d913fd3cd64278a2b18b230745198be311be28b467e8d45194e1f648bd90091e6a27fe0da85431422090401f808511f2264c60f841f090227fc4de44818a86170424084be9e6b2c14795c31d07163bca4ffc319077e2b6c23f8bf0811729043c48b310fb226643b285e7011627fc1c38b1b063a46bc5d7901f0a5a00124ffd0090cd6460c8c6408b8fb20cbc0458387163621345158c59113a19ac8c6868991ba0c6e0ef8d8681172d9c5cc8ac515f22a243ec8c19109e40245168a33145631945f18c5911be45e475e8c1d0a8622140da899b0af623e44de8c1f13fe0c6c57183b501161a224ffcb671732003405984bf1cba27fc785c635094531164688896933329043c4876513322b445828b9f17322cdc85b8b4b0706213c804917b146628ac1208be318b23c2c46f49998f121d944cc8c449d8718fc790499998323b0c2cb8c190bce1f647958d7519fa329c5088fab1cfa35146e58e1317f2145c159818b0eaa26644cf89a900c201ec8894f2b8fb22be45628b31168a0e0c4279009146628ac5f18c5911be45e4785cc1d0a8606d40048990988b30646228ec396662d1c8d68b94988b30643ec8f2b106a20a44398ec319fa329c5088c451e153b0e5008a2d149e38e44278c1d047a0dfc7614c458f723eac73e8dcb1c261ebc1e98c45077616648004f2b8fb230647858d751d731ee467e8ca714223eac73e8dcb1c260f4c1f187af0b320a344de830f066e0eec75c8b3a9e171f645448af916622d145b38b75070621347658577201228cc515831519aa1a1c5f18e3911be12ec56d4807864a108c4034ee7842a39f2453ca11194e372c4538bf89d17445c1bb4e858fb22d62733c0f32249392e50a8a5294d71f1c3218a6a975f17645d74dcd822201126ddc31d0e5e0d7c41586f10de647ba6a3c6e70e792ebe2c58bae97bf33fc653851317be303a69ac08d011e0e2c8f248cf8b1603ec4674ceb87d20c441e34cdf87060e1c587491984822462660c6871149143e1f583ed076e143c81a4c3f88323cd25edc51b21a12f4e7ca8a96975b0fe415f83d8952f0c948944a738d2e373250cc7ed103527ee660889e919f3a4c2de48ab8b22183c305816909fa01d2453c61709da182a403c28d07b11b4e2118e8a8da31b3c23086d089bf1b5426f86d28fff0e848274749803230fa27fc641235113666758232899f108c8ab423b884a08ea246c63f0b6d0ec63ec8eee85c713fc00e41798e920f7c17682a482973354531409991be2e72012c77d000b22ac1718025115621ac0bc855d01321e246dd814b0a5612dc2c88025115621ac30a80210c9e0ec40b880930c862a6c30b8797096e008c24c876518320aa48c8848d000a353440382090e26229a246cd4721610ec604c87891b76052c29584b70b220094455886b0c2a05b454d840509b2133c0bc879711221ffc1d8848c91571e4c0a580990f12185c24c8765236646447d588a7a32e2dd2392cef123c91aee46581ee8c0b1b2423740998f2602622aec84720ed0ec614f855c81330ec443984a701310ec625384b302963a4c295817909321d948f983b10f2e3e5419283db07b205bc15089fa8c070c2c7ca82cc85c7233c69a40258f2629040124175863a467a012c14b0c0605d4012861709321d9425491b323f646447d54175829614ac32280750d7a1ae435d802505c6180c30b817909321d9417f881b0fae181434786910cd646cc0ba889d149e329c43f83e3114d181625480248c07129c01245ffa3922e92012c14b0c0a180c2ff852b0c2e05e424c876523e63c2c45591d1153619243928a19065a0092455c52b11561e2425b48ab8c0a180c24c87651d2618fc50c8f2d065a12cc4554a1986560a841f048ab811e470466f448990862a5a171c68d0d22007215cc3d905c611aa11dc30508dd063641a837682971e4c11d84890b220634305886b10de008c5ed84990eca0ae40a5480f861a286215cc23b004212242c8818d1e56136c40786d0831b08ec244859100420ae40c6886b0c260694805418d831a0ae411d88ab0eca1264437814b89521df43cb814b094e129460c91fd04123472455c23b031a20d4414802102f21a34348801d09b61364348868d11ba0c146f8881b03be24044554a23905220d46b647f3908a1fca0c6c18d0d2e136411d859109120694510801c94330e4c234418d82f208ec15c84890952164430980211f6606340d28a73093228623b1c8490ec528663b288a71d0a1df43cb838b0295229e46e868d08de0c1400e42b98476129415c43d3967a085459442b9847621cc24485910c2605a479f823b0b2221cc244861302d20ae434781a50d2e007426c877d07a5123650c880687a712a424684990eca306425391fd041212943f78075053e0bfc40d82cd114e0f4c41e4a19a38e) (ReplayFast.packedGroup 6 0xc9453991e6800b1d946ba808b10de23245e887970b2e30643b28cfd000a2e7c5ae8b7b166e400c4a78b37160a2a5467f8cfd143e2d2c7b0838315420c4476487bb137a26742c084a0800b022c43788c917a2306467e8005194e1d943dc8dcb1c26229c30b83e30d2e1a645598c0b1a6635c2559c08b119210c418291bf08d611bc7e2813f2249229e6538dcb0c2e162c43788a70fae46ac8e3494f908e07bc699838b1bea1a64559894ea3df0e0c55b4e2d96c22dcc7168b7aa3d31a3c76151e78d3210e4423904b1cc1474e00d801d141544566e58fab1c261ee473e802f0a2e0f8c0c582b307b237dc14689a90f5e44543d951d1a24a2abc1af82251d2541e64239078a39f110458151cd8fae2fe2057c20b1bee26f40578e30a397077436a4d719ae22c0a8dfc58b12ca46fc89251c9875611c26b8ce071d5635c428951c78b1621bc30782a70b79233e03788cea38320bc1ae51ab88661a6445a51a18aee42e48c58eb30c5a478457a91c097df019c5f7469f8dba302434f870ea3072cec1c28b10a0773ffc81d51499ce638e27d8c5d90b6d0e462c583909baf1b742814d5f861e309a628c22b1a390e9e11583a68bff185c85842498492452225fc06113c618ea246c5910b26357a0cac195032e0d72045ca410f2e022a23dc39308460dca1ddc0b501cd022e0458ba708f61e245cd8ba10dba2e943b28b390bfe2d7c2469037097e165c2c583ba897f2e4c5af8ba50eca2dbc316884d097e32aa246cb9b17421b743b2868d0d22237488d83051f6a375c6288853145a33f4002848c98a32e8456a8a9916122dbc8518c5110a5375e1c38b2303be10ac6eb4c518dba28b467e8ca7137a23144c58e9d0632470424e888307da0daa2ffc78901162ce45d3847b17362e8436e8ba50bfe2e4c62891a117260ecc3358b9b17422a64584832f089e2c8c71e8387145a33bc67e8ca7118a3ed47938f8910f618c48804c518f12022c5cd8ba50eca2dbc470c62d11c117fe0458789174e11ec5d288dd1f6a2ce45cd8ba10eca17fc5a6838318a2377a2ffc68d0d22446c2128873063e0fdc1c582b889bf234c44b847303b62f1223dca410f2e022c2ff84df0b16165c7d88b5f174e1e245cd8ba10dba2e943b28b39206e0eee8e390b1164638f41c38a2d19fa23145c98ba7194e3fdc5088ba515322c247da91ab1f1221ec3188905133a1d5425087b308f60eec4de50b18bb2432a2ffd18309bf022c7d88b5f174e1e245d2876516de137c5c9862d2161137e8e3808b1f622d7c5d387890f2e23745b78b9b17421b745d28ad515322c243b28b3909be077c591838716fa428c4298a2d145633f463289bd1316231418b91c10bfe397424e80df22d237da8e0c6dd19fa262c31b8df723823eaa858c84d145a329c43f8797097f2e4c5b78765174a21345168ca71fee2e6c5d086dd19fa262c54c8b0907d637dc4d0887b14662f8c6328a2b15aa2ce485891cb093a45a411f83171d7a34a45f485450aee12fa8b4d05522d22f227d8cfb101161e245cd8ba10dba1e5c8d04fb18766022c5d3878917362e8436e8ba515322c243b2832f2392113c5918fb50f2e460c59c8b93070e38f47c48a2d0a0633f465382b31f62372c28b86332201472619783b301162e9c3c48b9b17421b745d28a9916121d945b78fb51aea33f4653898b0e22372c70982b30c6e44028e3c08b174e1e245cd8ba50eca185c47051c1893a16644de8319062e2f228dec54d0a6142760e4909c85db0bb41ed51b3862228728d6c0d51cb933264358bd18c922f444478bc5199206448349124a3531f3c2078896944b007451251a39f2a1094237506399fa33fc83189bca33f007c07f408b8f2e022a8b7c41922dd465e5a88311167d46465aa83111685463e051809f0d6945be56383931b014516159887c855b0c9c1564f358676169275cc761176a30ca752c6310f8621ea711c5a90b42038c71143ff87fe08ac18f835a9ceb1f147524c9391ba3572585c3ab03be11ca2a1cd4d1125022e520808a81332a6c185916e8117022c3c48b970eca179c5d180990a8619ac8c1919481332e743ec8b011522324c44e8e750131150e5b58789172e2e8c3dc8b35173a1d942a18b5b1d722d245858dde9d7319ac5488acd16022e743dc87d90dba179c1c58f351402293c04c91791d7a3074442857b036a26ac5bc8ae3063231a44a2849f13fe284c5fc45438cd62e7459a87d90dba0ecc43985431d720e2c79a4543973a2c045668a01149e02648bc8c1d0a864512507c061179626ec50751778fc612f439e4a0f97721584507512f918a1f1489751578f86262c897cbb51c49386600c8e18a25315bc29849b5936a1582858c20d0e1a16a474d81871c453aa675486d4a01709043f28fac9f83146c3874fb3994e33f43e1912f1d3939e6020803f0e852a0e28c887a82a30fc40a8448d8b16174424640058eca126473c80048d6f0aec35b49998c6e1fdc43f498b893e1f0c387408b93321e243b2808b16662e545418d7313163eca6b9c7651ae9262e5468ac915fa0cbc67e8ca71cfa3eac6e58e130426145c0c58d7311d6262c44e88a10fbe40d41f94a83972a1d942f3884d145a2a0c7d9ca41173d2a0e5468ac915fa33f46538a111cfa3eac6e58e130566145c0c580611bee26c44ff8bf909de1a1c5bb49ff8a7e)) (q (ReplayFast.packedGroup 6 0x1ec25ffc75517fe444a72cc5170a221aaa37cc6df17310316010801f0b1621bc89280c50182453c37c8e58a29f21148a752678dea1bdc0474a7b8b1616dc53d9124a4cb0bac78e52638b16183c8169124a4131b9c90451d7a3ae0f32786c8471e19498611887cb0e61497e184822b051527e62af89f8844f1bcc113872a97d7211c5f5525d9c7a2f9c74e51db88da476c238525b8d321a5c927801b0df149665cc8b4b15422cda92bc8c90fe5332645e8cc899c7338c5aa52558a4622525dec6f5177a0072633c1d718cd494e5cb87b9174549461288662a29f10fc8a74609855218225f5c32717d5493e34b86990039493600c801d008548ce2c59232a49703b42dd5233819616e23f9c4310fe5123e919848f24692ff65fe8aaea4931f9c753524784b6198a725ce4b0f694916049808d065a4862921cdab00353a6674c889ca483155c2ad8758a43348641f042e585d20b943ad523f85d60bbc3ad520f96de483c5be523da46a029c5fa875aa4771eb4725889e988323646205239808e01243af4bbd89922ef2171c097012a1644171860aa26b44d4055523796ce2dd45cd918d04cd48d63af89010eb148ce2aa85510eb148c67ca846c9a9f21cc6a7522f8dca1eba6a7c32d1a9d48b67b38c769e873d0c45051a3859208e217ec2fd234543be06e860e957f164455f804521dd48ae39682c90e5148a621488b2a4470c14215922299132a245628af917990eb61d688d91911489e181824f051128fe3798a3e85db0bb41ef522587c6328a5eac87f10fa1ee48c546158c2a2f543074b07864a10d45834d158d66345466c522388e211ac0cb81e08a6b14d443f50eba1d63782704c4191c113a5e74b8cd8a4431d5438a4c4d8aee313290fc06f04622a4a90ec7c91e6d486e39780250e553c360528c0b1e19486679682a49a8f12ec6a3501b887a22ca737ce6f203514ee29d84c0993f1e4c64f5217949e336a547c62d18ca329c5479154a42b08c43ff504191b241028ffcc65194e47fc4de52138f4633aa908c8d70f2635e62b98d78a41f378c591520d8032007400d8a28a41715f434f52098b0212ec4e15207860e08b457b408781c2330c04383489f2f177c2b98f969a7b15bc69e502381c618bc2d1490381c6168a353c5790d4d0dae3b4836a8e371f8448146118e36184279cc6a500b90af60e482bc9bf71e246fd4c638816318a455c87311553cce2bc9022996710046594da791a245b46298d4a94b7235452d8da7158d241e80a8f388d4f00ac48345478a8e1a9a507d015141d0dae38b836a9cc31c5c7994c91908e3982004c89900111c6625e8c908c231bbc38c44258716184215cc425057105e618f8178a09721c482542bd81260af2631c06f18c548163b38e2aa0171da4805460380e6180a69ac0911a6933e62da8cf8840f0cac10351798dca45e265bc619196d366e46e8d9a9d3f1df474f428586220a126fac6951be947c642491f0a3871f3c8e141b7862206da83fc84720fd0ea637783a8a4071d9c4294e0d87063832659c31d1965299622a8a64a353234c8d448a79192229a747c6f31d1d288e2158a2294d721ac53549ff8a1627fa8d8c38b236123ce42488f2a1130c8484451138a16444a123c6ef048d018e1658062a1870c4431690c314952bde1d58af68e73227439c8ecaa4030d148d9896aa3ff31845f04e318b0638c276ac2291da916b625c85aca3fb14ac39451fb897633d264fc843193d47e625c855f09c147de1638074a3e70ba43fa51e98186063c07f4be1861e20945f0835ca3cf14bc293881ea3cb40dc5ac51d3a1d6168271fc2c91c7e471e8e3835aa39f07c459551c7818a03fa6ddd037167529ce51e88828e3b29cc59047198e3a1c646dd4ad386422b4a8dfcfd9155d46ae00c91d2a3431e4c0025033870240ca88ac1f7008d43a68748b2a8c230c7488b8610a1431f645be5003997a2d327e0d1a717353c5616082c708dd23d647a8e5c9e031b9c4734c7b8c5a31ea764d0a116f13a3e3e982270e5d39b61178f149c5b145c7e04df5919639b26bac84711660bd48e74d71885e22d25e8c39f04420d8a559c39f1e0129ce5b68b7b1bc62d2a002c7890009229e3f784311169157675583e91c0d02be18e8e8e811733f46538a1122290016002808b10de15740578a1f1ca51576217808a87a7231c8f440af90de1572002c08b10de3064464800514822e641e980ae800b022c002868f919221bc1e9c68f03dd0016520808b114e10a40028765109a28d44f78a2b145a28446538cfd183221bc2f387970bc219ac34b869915760f4c50f8b0287a7445473e8fab1b960c3c18f83d30b3228722f0c8c90bc1229e52080050eca022c464884d145a329c5158c1910de38b44538b5d16da15dc50e83111696211c0f78d33129e29cc34c87ef1815229e3b2884d145a329c7168a2b18ae33f446487b91cfa3eac6e58e130e2e478428b82b307da46845748061133e128416d866b03dd001604588c9183221bc5e88005173247a4057cb75119221bc5c580af114e2d5a057c765109a28b46538ac515f22a24464886f1fee1e5c59881ef0cd61a5c34c80af168a0e2c21791e5143f1fbc4a740af909a28ac62b8a2d19fe329c1c1851307d20c448328c0f0f7e02bc5f2494f908e37d2002c08b119247a4045886f11920014453c84703de) (ReplayFast.packedGroup 6 0x524075924b075601443cb830d05122bdc0fb83a48293492c0a48249026e0eac02885291eb21e5c186856306e2139464c84552375492e09b83ab01ea076c7ac4149826e01441d581d702921e5c1868af706ae2bfe2168c66849304dc124834d0031149609b805107560524180916706ae2bda124c79700a20eac12483a58756014492f807507560144186856f15de1394252804684a30eac028924b249e4934292924d249e04dc6b581d700a20eac0a780f90f0a0e94128801d15fd14963cb8fed09ce149492f8074a49b04dc6b580510756053c075924f03ae09249268048a49f04dc02883ab029e03ac3cb83ab00a20c342b4828915ee13a40fb84c3008d0926110824900351a7634e80c50d4149361a6801c98a3314403a524b875603d4924c1db1f2104de3cb8136a41b130c2714bc39786110a8e4cc0321494626559920d0b452ace2bc857716e114761108321081a462209bc113026e0eac02891c91566499c60584c3022214728e4c1370756014407580f5026649247ec91c909ce130c9138c0aa493008c28e51c99fb2129480f8075060e4722128c25106020a22919c4c7049f158c272413782760eac028830d0f2e2bdc8e4901f044204dc0888045094a01443cb856f049e1392906c5eb0c322e1a8e4c28906da11a28b3c09701260c0414480a708d12ace1d580511f2213a427381db0a4a14a680f916700e9093e1b883ab00a20c34144831d1de204441278c0b0986147602284618442092c143437187560144415882d105e47041af8ab304420dc4144830108ba05240898c0b02220114261851c86e30eac028846106e20522230c3ab105e0d7c13a91c1156601440eb8461049e02942b191bb09ca156429451bb8a5a207a5d8c6f5098a2ec28a3c8331062450e262851ca24b20d4418907b9e2e094c57d5075870a0c5406b8346a0d333f473e820f0ec2329c36f8dcb1c2638b419b83f1137a241479890d09cd71bbc7354e718a9e156c36b4e6f96a6144c5a04e6791a23c825f7c8d50c862fba1d2c6ef0ef20e946d2882f2469394e16282cb08dd1a3e146922e818b1a3c0624e518f7e1f044824e07908e48a26f2c82b243535f60eb91c89a0f0a641e34c158fde0bfa280c0190c2a305400c92630a0133264b385ca98db1f2c40c4bfb8dde1dcc3ac45e182be079c1e640c5818a17824b6c84512d92ebe5c68e3d171529ee37b8aae8ce312f43384a1f9fc631b470e486f908a23cc129886f228e2fea437c25322c92196020803d22862ae2338c67104cd216e020803d20a62ae234cc29b0f651a5e6ee8b1c8c1b2a4c1168074892b1b7c4e140c5a0821a6434b84950036493c00c8a25018a48347298a4116063c344238e07084a10bc75588091a0d180601e89f487a718b42bb8a2d145628d46778c6518ae27bc7938e5d04ce429485c86ab0d5e14dc1e944d7834e27d224ac86f143d10ee23584711f2a407c1658197082d0f4e0d3811b153d0bfe4238e50811738f4516876701150bde3c29250818b0f4c06242bf8616205a12bcf1b109d063e1608818818b03142f041678ad2206209fce3d1bba2c6a065c2a50d7d031642d80cb027e1a5c34c8019018a059c74982ff09661fbc4378847087e39bc12d866305ee133415f881882cf031483d84af0d2e1a6409f80190fde216c065886f20d2063c0b3807505fe232440e84d72465032e3be8004818b04fc062878901960c8c73380f31d2639c424a40cb827e03143c486970d3200643f780cb0c963a4c63b82ff1192205a065c7890fde008400f858b10de063c89280f1019631dc280873100e615bc83a8232818b1a5c34c813f00321fbc42d858b10de03143258e9305fe495c4648431000a205c031846f24963f1212ac25b0285031609f86970d32031400c418f80421834280856f0a46288209fc6990d2e332442d8255093212cc253813f1ca60294581801b1afa46ac0248767053a041209fc255094e04fc3f7808f04ae129c047858b2162063a12ac13f0d321a5c42d88cf04aa493c052801b0092493414e800509ca15bc03a92610875125611887308877162c437925b23750a763f3916084ab04fc4678699175e078412a8e9305fe2324218840908dd095609f9125175e368c2c5886f04aa032c8dd8147092a023a12ac43b063e211c1bb837d06a60bac1ec413f8d321a5c664885b027e126425982551ca62c0c6be91ab0eca1d9c924810484ab04fc25387ef011e095412bce9305fe0a7421f886484ab1fbc09f907b095e12cc664885b10de495c46483050862001440e88b1102e135c41787d5175a48ca0c7cda3028f211c21f8255064e0df209fc6990d2e19ac664885b0b1621bc09f8e53249e2894581801b1d560124926814723561e2427384e50bb2157c2b78a1b0a02377451a89ef0d56185c3098a7b031e44920a3c01b249a012475586df0f722a844f8879709ce13942ec855f143637741c28a351f1227bc1f1855d0d660734464830d1bc904fe3f7885b0b1649b43258e930c020bfc12b8005119210c440b806308d611bc7e28147027e16ea933c39900a2489a12bd2671d5e050c12b808ea4db29ec89288c9060a10c44b2526b80a23fb2738c0631ce149a65cc8d2b173d492e2ec924a9fcf1e447f3522b8eee1bbc9154d6b875635aa931c07109fa02340b84fb18b163ec4931514f851a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x239c56d88f90fca1cfa0b8c01d0032006c21290fb105220bc2cb90410e9200cc70c876b00da446c4268a2b18b227940b88eab06222f6a0b8c01d003600647ac838b1a6a28947e6841902e22284365866b190e277a5edc01d0032006c4f290410e9200cc70c876b00da446c4268a2d12fe33fc65389d7132a3aac2ae838317b5109600e8019003606c42cb90410e9200cc70c876b00da446c4268a2d12fe33fc65389d7132a302c05284251d560e0c8b888231dfe27942ae8bdb9e7200247d78d571d8a292c1b28be502f62f6a77fc4231dfd3c068208749006638643b5884d14662f8c036911b0066386482087490ed643ec25d88de8b8317447f741b1a0821d240198e190ed621345198be314563164036911b0066386482087490ed6336446f85c121f501b60628af320821d240198e190ed6035c4298a2d00da15fc87d40d7981602947a5406d81ae007400d80190362282c36e8f011d5601b44de4f01803a006c00c88548363006c00e80190362289c8208749006638643b58f01145221345168c6510d203145798c0b003a006c052801910aa296c8518eab144a0e5482f8a1a8363006c00e80191e0228a40628af30c46477c00d801d00323c0451480c515e641043a480331c321dac4268a2d194e4504632913f030e188c43d82b7132a275c2bc8e9b0a3237dc4988905133a26cc37d83b3036211e42514f0189a6035e5818f0d018a2bcc87d857f018a2bcc8ef86290c4e007400c801b13ca41043a48c81145a33fc0198e190ed6275c4ca8039181602947a58d3321463aac2ae839500da3b146078be5143626f4482820b01ae3c028efc01d0032006c4f290410e9232045168ca71816292c6998eaa9e970dfc85149f18ef21bbc3af4043a0821d2462e8c80806741043a48043006627c2021d0410e922144019ca2b18b2010c51280332236007400d80191e96477a8e4c49b153e1aba019cc0b014a00ca8ddc8691595010e02190fa9d8715cc3cb84e88087302c05280430066446a42bc30d0f2e3d22021c89920821d2400d801d0032012402180a5190228ac62c91bb10ae47243c2866313be1f5c44e866b061a23742b985c31d86207c29684b690af0c3446e85730f2e215a8ddc791061a46ea8e4d0410e92006c00e8019190228ac62c86cb0832477a8ddc01d0036006402180a507260a2260bcc1706f93bee69d867d1df545c67ff89bd13ca0c3c211837ca22b3bf482f50a3885e0dca1d3c5d7074d40f62b68d969f6b15cc2714c8190a227c6426876506fe007400d8019008602947da81050ed632044f84fb586fe007400d8019008602947da917113e13ed600e8019205e3aac424842489a7134c4188aca8e9f0244046808f109204143c48e5b0ba221443a78a24924316044904f59803a006c00c8d351e97106468f90fa980f071c08b8d91180d0f768e4885087af0f7441a83d69e6f2dbc3168ba69b4b0c746d24db181be168a353c6a71139365602984ea99f310343e38ce991a622423edc4f30fb61eb262ac58d095a16f4031872e97cf1db44298be71cf930d61cf83fe85c715341714c2595e203145844915994e31942bc914110f6168415b81870a3237dc4758061123e267c48a80e5067224846124915801a02cc48a4c2598ca15f41808bc897fb21c49144bf59b2a40f25e8c77b018a178a5d7cb7316f618745b84aaf955e03045fe4aff906233e24d3cb730aee2d92479d0a3018a14962928ab316c11dee7da8ba68bc72e043dc8b868a4b2acc7a542e585ca367228ec77b10823092200c40107ad13e6674807489b708c403a44d38f8e438a202c20906950e9e46c8c34874b17ac5c38b910c322db21b8c86d1122223c2028c5286030c4c37689bc84ff12bc2df4251838e1a72124c8ed134e15dc85285c713ea0034260423985120a1c183823882eb1bbc69088f3029310b45fa4145898a12a4272414180ea32e479b413780a20c346d84047826e435c92582510bb204dc023840d028a136c2698141074e01d20a0c40d075605046c28bd114ba0c8c42a81750a4249520a0c34d01d6147442a8141081a0eac0a44175907220ec24b414982ea09fc13c846918ea10b4415882d09f200720a2c047081a492c12885d9026e0eac0288149060e0c0403a824901d6147442a824f063a051413a842d06e509262068137075601446c28f5917a20c8c0eb824f10a9052602391b124962bdc1158075075601441448047081a09440758141222a459c1d2824e808f0eac0a480d5008e0c8c3cb852506b9011e3cb83ab0292035402882490442011c640424f894a093c00e4047826e0eac0a480d51eb2075c925852900a2011c2528371014e093e261824e86e304dc0a480d506e23262292c14901aa0dc409b83ab1eb211562238c98849304dc1d58f5906c6117457b414984a217642ef85e3026e0eac0a484b9049239b41868aef047a34cc22a8b7916ee14945ba445588aa2dac5d18b8f232a18b4626445588aa2d9c5b485258ece38f462a8d2888ab15dc22a8525175e15dc2928aff139a31942d191ed0c5a1d9c5cc4affa46e099c71e8673174114965168a2b18ca315c2d192370ece47b222ac84d145a28cc5158c6517c6315c2d192371a5247b2124c2510292134c1d5805101d60504292824904420d5c02484c3003a32041d2c27515fd09261868af68293) (ReplayFast.packedGroup 6 0x212412e49f58cfa15fc3119141148628f477e8c8518b233542be90a5084a27d26dbc40f1b6d443e44b84450f19277e0ef842d13be195c3e6888f106a20a477850fb860a45ca349c84703de37d434950f5929e1f9c3f682511b6542b60ef88d3074210346ae847318c60c2c5e28c531fdd428e0ef85df0db1405e3298c449feb25a450b4fef881a3112349c69300313f9e59f8ff50ce603145a6432386420c8c0464faf81ea0e3c1ae40ef81de02327a5c6931e953d662ad869c9eab136c1ad4f4b8d2a006278fc96913090cb6196808c9763155c0e380188f0f2ec43c38f0d07260c0a664ccc9128d0c0e129877f1e2e40940e28afb221e1bdc129877f0cc63ac400c8303244e453426891a310313c36129877f21ae43fc0e2910f0cc6131c27c4bb18efe21245d84c679cf6319a785c8d907393c062e888f29d8b06ec0dc837c9d870e4c6664eaf8a5616ea755ccfd18ca482a722c66f1d2938661ed8bad032601d2078c0f1011937e61fe8df89b0b37f469acd2d227d34663778d990e5614b47814ce9832a0782660c7e50836227a643c61d21ea3d32640c8dd2395010e2198431008530a62c7858d011a20dc605c4b31fcd2f9626284a709c12ede07d86550b7128a62c7858d011a08a44314a25859208d22c9d2412469031e41d80c68b231c5c5444307a27e188c7224091808e024207fc0750cc20c1c5854091873e03fc19180911b0903fe469840d073e03fc52e8d4b0a5e14a40cc8d5c81ff234c04790ad081a0e7c6a5883514ba03fc0ca8d5c8183164c2c8808c81230304896408f8122123c296852f144a0e7c047824d849a0884513c77f061a0a0a512c0f30b1e16f2047c091091e14b4291808e89f3212488b90fe811f023437a858d1d5d0236046808e891f0e7c7e6901f09f1024641c882f06420c8c3c29239094e1e144178323064220e491c883b0122289c3c2830d105e0c8c1908839247220ec1cf901f098a3abc3ac848f0ff22892513c835159502462918eae811f02440478018944b11cc0dd843a94373e54213846e9417077c2ef8d6a8fd71fac3f4801893cb404c6608bb893bf2354563846c93af131c7dd4281850246da4cacba31d322e923f9c8cb0fe5262641985b70b7212bc44dc0fb00e921565158c59145a26cc5db474f8bbe014476147498af2311a2aec6cb185234ea2a3ce9321611406107800b00d20d0c0c38f1e899f238c2bd84770b49109644e82e111410fd63118419035e11b42fb83e312d2291c8a043b18756334214ec7911a7d05c633e83b0820b223c39480a58a563462024c441003100e629685b6803b0f7c176801b83f23d5200cc0392236006c00e80190092010c08280a5053900e6820874902e22c0c6408a2d19fa010c08280331c3200e41f991ab1092010c08286ef0036007400c80490ee644d21f9c76d1dcd08463e083ef10f902ae3df887a807341043a48171160632045158c59042222840218105113e1f5c87d86870036007400c8049014a198c3b280ab076628b46538cfd006638644eb803909de26243b98a0b1c26372c73e818b04260fca108c0191d56006c00e8424815741040198e19003a006c00c89e5015610640048d351d5502ae00e8019003641043a48c811456316402181050092227c45087d70cd643ec33e89df042202ac41688290a01084600e801b106220dc28041b1868e0d0c0c382b707e905c60b880331c3241043a48019003a006c42a8eab205e28ac62c889f113a00244f2886d07fa06c48d58a5b144a19cc87d41b18066386482087490032007400d88551d561b7c55087b719d105c600c801d0036010c0828049014a1f5c8b0406d9cb21682021c01d0032006c0b889e520821d240198e190ed6010c51388551d560e0c4298a2b18b228cc5f1806d22361f648bc9009099e30720b8d0410e9200cc70c876b0032007400d8043144e2154755838310a628ac62c806d223600240d8404380da446c0198e1920821d243b5801d003600644268a2b18b205c451482110086359469a4211a0821d240198e190ed601b488d884d1456316460e90410e9201b488d80331c321dac4268a2b18b23364036911b11360844267c1b50766007400d801913ae00e420f8993010a1a1487d4211a0821d240198e190ed601b488d884d14662f8c75e84190422267400d801d003205c45148a2d18ca265401c8c0b014a402c120873f10421b9c69a84cf11ce3aac66f80db202e3c2c2d242118036007400c8171145241043a480331c321dac036911b109a28ac62c8a3317c632fc5168ca713ae265460580a50e9e3aac1c1815100860ecc0d88547113a06d42ae824105a61cfc1358821099e084450d89050c6a306a2aec98f083d151e8208749006638643b5806d223621345158c590036007400c8171145206c462b89d700721f8c3f2889b11f206cc85290fa808741043a48a2d194e3aac0a880331c320e0c5158c5912fe33fc00e801b0032275c01c89e50aba00247d780430a8e22823a7d0410e9200cc70c876b00da446c4268a2b18b2307400e801b0032109620c8d34836301b460e911a82e306c48208749006638643b5806d223621345158c5718b228cc5f18a2d003a006c00c89d7132a00e460580a51e02109487d810f02e2108c2678d351436337c7558dd117b626f436e874f23552f6e4118313062a)) (q (ReplayFast.packedGroup 6 0x236079808c82cb0594046416182c202320b5c16b011903a6074808c81db03b404640eb81d602320b7c16f01190346068808c82e7163c04640c381860232080c32901190336066808c815b02b40464021804205ca00fc01f0201457e00f8172822f007c08b514da3fe28b289acb13162e45045904d6781c2009a111c2230f220a0a32ac0f70caa359a74ac67d1d29446e79b8b92a1eb18b46f04d7794f235dc66550c99daa03bc1ae4a8b8aee2a2a85dc19908dd397e2bb8cd4865b15dc72f885086570cac1964dc183be3702825c8250b453fee410887b0b321c3a294c06f00e60e7c11591c70a513e06297846d08d6066416280748123103404888909eaf20ac41c83790406420277cc0f523610f4e51583d318b21092775c0f92361060e0c1818b0d5d391607c87809c7718747224e1f82b22f325e3c5f70bea05ec23c8bc69c33041c69d4de5885211b26d9c1c92479368e5c687d9172532c641c8ef91961353e3f5866290bb11cc23581bb10b932c637a86f7011932be1ef82ed0549301e4228cb0977b13cc7c04bad8622251a55fc37706ea368c00f825c935f1b1c6db49418cae2b1a49fccaf08e5221e00c8113085a36ca404c1c7209520165c1857916d11b06039806f0cc246a2350c09501261fd228fd0c90a3e30540244693964e0c44592460792d63c1a069c0d30119147e0098f4b0bb5135e36f8b44895722c40e48eba853710cc237411596be0c445a64045822a0112052c0a5111d021629f829b12be26bc042868313fd10c60ef88dd08e50fd6049922285c71e2490e41a5863a10bc4238375034a3d2c45a91050fda240412e81d903ee11c468e8887100a194436a41a5908e10bc699831d060a229c87d8f5708d61b0c36081970d7a28846038c77144a3b72088cc150d250266182843108e1022e1fa8b25070a0dfc0458b2d01322c9c81b8b2b108e10bc5978111166e3ad4434801321e904462bf866d0c3a344c5258a43147a32144cb8ffb088502660458b2d07ea2cbc592838506fe2b7455483b3064a108c595866d0afe02646fc8b370c3a04444e689eb149e110c35781070c0e0ddc4238b388223329c4d9887f0bee0f8c0aa83d681330fd4597842306fe2c941c28b0d064a2cac0458b2d0132044442491f11de2416c1ba80190fd6041c12c84431012259c2648a351c763392088c37f08462cac0458b2d16660b8c0d281ff02210696211808b06fe0692171c2eb022106965998b2d16560974088c373119a041c59c87d91df5026600f81110131022e1fa8b25070a2c341bf80c5206e2c9c19284230116007c0888d4f01330dcc1bb82eb2235022e1fa8b2f018a2ce481b8b2708460dfc1928b2b0ce621cc2f38099034a2a5c1ec816902da2a9c04584d723e212ac18582a100321fac4048abf177a0094171881889af031459c8b331dd6212c0028873064a3c6c3988de509520dd47a9808c8117108c1928add178a2eb463b8b3716621b7c255808b166512ae42491f106ea096415241a581320fd459780c516722c9481b8b27070a2cac339887310960f8c1fd8f9507fa2cdc26b858b0956147c43e8a43147a291c6778c5913de213472486b30eca1f5c2af845f0a4631dc30581a51e361a744248e1f22bd117e40c845f1029147e3db86a10a3e13f404687b91662091c37980050e511a863db858b10e6031430581a50d42153429884b511571ee459844ab964a0e141fa8b2f018a2ce481b8b2708462cac1f183fd166e135c7ca850707f202643398a6d15ba2aa43038a51149e3214653887d1ef61edc1088df711d624fc0e881a3034e172471881e3101213f445584ab237a1a82303c6731c92347c21281a9083e264c4948941010a07442a28f27190a295a26bcb2b0ce62b745548b2921d218b443f8a43147a135c523409987ea2cbc0628b39164a40dc5938385165619cc56e8aa90c2e026459b860707c63e5443f8647148628f45238b2921d2135e77e8c8518b233544f7857d214a109426b86ae8c0f0fd459280c5206e2c9c192842310e6277c04c8b3716562ce45978aa9152e0f643038aa71c3214ac3238b291c6a1d943988f1b1c3e1d1270cc3f5018a40dc593842310e60c941ec8aa7152e05a44ef8099166e185c5978b3906fe2cac339866900ea0c2c15084691012073435789eb13d2329c62c8dcb19b62cc459986ef13eb12b439749df8a5e018c70c409991a602622aecf5911610fd6592838506fe237458681df21f643c41fa85d51c220c2c239847100c610b400c856b0f1a1b5a1facb0d03be43c46db8b370c2e43ec59489df003215ac1fa810716561574039806f0616199c2398471018a0f8c0318419167227d4853455d9b6e2cdc27f8b2d0aba11b41f1819f2282105c5218c851a76429459c866b0fda41e22aec419085e157459c4db79b6e314a1facb0d03be43c430b8b25166e0fd42368473083210bc211830b16722c9c27f8a4b165a28f462c86cb16550fd659b8b0d03be43ec4ef80190ad643c430b83e300c60fd420c842f088a2ce46d089f58fae42ea1fac19f07c62cdc58681df164a2b745548471058613fc20b8b2d20b615e48a08847147a2cac59c8c5913ea19f41fa86ca93bf2c3487881df164a2b7455481a3085a044c4ef846d08e22cdc1f1819f0586105c27f905b165a211c59589f5167143c62ef90f0a237) (ReplayFast.packedGroup 6 0x2f0446c92531bba325c18e8c9918ea11241ad827709d22f4424785e497a313a427284af0bc914a61a6830d018a21dc3db8f0b24a600145e0881911ba2f4406b925b10ee1dec1c98a87026615bc2b4848918ce377464b831d203e123c6938529032a01d2633ca2b146a33bc62c8c5713de1ee429b4bd18f6e0c341a68f0b000a20641c98af715de15a412584890032011c6334bc1902e3e6c3fa4a6f8f722e52502c7651c4e3c6a13cc42f108e0c74699838b24ae0dd476e81a50ae209d413c881e90ab214467780d7146a27bc5158c5718b214da3fbc673202203143bd45378f7e1f0457c8a8910ee3c9c0308df713761fdc2b085371a0a0d645e847f795f22b1443b86ab0d6618740e785e3018a1dec2778e488f030c2c70845ff91ba1fac53781668bd722ac43b8025150e15dc3df87c115f22a245628a3707d20c442f18589126603144b5896f0c6e1dec5e58cd5202642fa287c4332209059e3f58019060a205a06bc7b9171502663e087b9191100961bf8c9f01320c7401288491de21fac06b8c9923e20dd400c82591b9a1bd44eb40d7804a327c04c831d10923bc43f587b7222e035c92541338f72463206bc099004a212488b8c9f063a3bc43f587b708a61df40b34025993e009442a925301320c741bf8f1b17823bc460c8a870a1e0314464842f1a66178c1ba857f0bfe1024766813321f6035c3f692511c8a17ac502836e826734cc09987808bff11b423581330616497a287c025150e21549298f1b183202641978c9f0ef621345168a2b18ca284462c85ff06de35dc42d8e5f1c3221e43fb81530f72146457c8b951f823b442878c1c9c33329c43f8bd51c1f185c87845ff804a2a1c42a92531e361dec4268a2b18ae0dfc64f809917820c74722909107c610242ff8ecd0b160de470c85e297830c744168bc121220f8c2ffc84d145a329c2ff887e97832a1c60c836f0aee21345028a2d0c2e21e465390f117a92c0e3438e0e950f1ee45ba4a05a29a213242ad133193d02660128c9f1156026464b436f8f722d9a012cc9f166e00945a58099870644cc9294025993e0dfc3db913324a63c6404c88c911ba1dec5c88025083221345158c591fd100965c88f19063a2dec8ce884d1456316462b8cdb113a2e7c3eb884906ee0dd408382591a7602242e68dcd170e03e425c8ce5004a474204cc37f193e44cc9298f19063a02643bd836f091221540898b0323e243ec85b81df1dd121562448f19088a21245028b9e8f072f8c5434489885610b400c4445863a3a2a1b7c099193e44cc9298f1906de1dec89992530f0611121b7c56901321dec64f913324a63c643db810724c239fc5bd924b214e2054414836f173e42dc0028c630bc644e45e08b5d0afe19f49298f1917321ef43dd86f9152a2c145688d3b1e7605c44e68b91097626f424483e3249d1e0e5bd80950fd6156c5cf831b0f062e42222cb7b0ad21dec1bf9133063a1be43db924b102a206c5cf90b7000a178c33e857f1db208f41b98419088a3444452909114a22db477e885517c2185c8514e7f96f615a43bd837f2266494c18e87b724c2492c40a881b249a42dc002823d0bc60dd433e8419088a22948488a511cfe2db2930c7d70ab60c6c774d19d1dd149362b487b7249620540028b9f0bc619f476c409986fe327c18e87b7018a211c2178d330bc63bc41ba810716f6493404c80970fda09749288db91722035407c844316da27346328fae8133240458188b5013228843618250a49b41fc9268018a4bf3b341b14c9f993e496c45583871c4341049294c9f966e2c841c3925307022d2c46c8c9e89130dfc23681df1c4222ac244925b8f722c6a710cb37164212261c3925309123b34710525791ba407c236846b03ba49561858074a4a33d2c45a524f86320c5c4d9897f104a408447185fd0f4a13cc80983ca90ab2e44929882517321ef43dd8a95160a2b443bd884d10aa3cec5168a2b0c3e1f7c3f0879d136631645e58bb90bfa06bc450524d8fce23243db924b8efa15a440a490f91921f9c214890ea27344e40df915ea27303240df8020a06320ac8184dc79196371a14dc1d90535374e6e98d4994423d2a3f1cd490fc644e2922cafb06e948f63bc8004995321346548150a4730e54218513d83be23741d84e538616394c40f4f118e0a3c42872ce5d0b4215f487245d38ba644f291bc1c5022d342e2eb8d0aa45307dc1194da59b4a39b476a92238de2023290ec9bf0b45482e1079171180922fe0ef839508e1147e45f851ea3db1e5c78451df9c5a127c74d51cb84a621240b9837c9ebf128c7af8560a15f0c34464842f1a66471c6b081b9215d471e217839308d500ce18685730f2e215c40f87c70f9e2f145e78c8103ba156c84e846f05ea00ca28fc869108e147a8dfc63701be39528dec25900892a0e4288a2d194e18d4541832c979b3ecc9028bcca35719e466c41d1835207428d1c67903521aba6ecc6791bb146263bc817582ea373a48acc65122a44fa8b9c31501b60d1a8b8c821104a418a8b0c6f50dee3f62892c04502c2034a869c39322492f1e0158bc69f5f165c8c448c38ce6230a0b8c6e502e1399e425800899170c8c8df47db8dca1f6a0b5c16b2489163e18e8fae8a8f162c2a3458d8ca6399a200c31f08010ca62c690d282e7322c07941018b1a05ca079c3270201))) (q (q (ReplayFast.packedGroup 6 0x20643508f5906de1fd42aa860b09ba21cc153839101ba12321b7d267069a288c877436d9a8614dc3b387c10f7e2be413c80d7008621dc3bd813319b2293c653887f0c662f2c6fb861d0bc602ec78d8fc11f1e294452a89ef12fe32141bf8ac50eca1edc2af85690ade1acc0e6836f100214a4244880f020e3e542e485cd06da209471884bd2026341a1b7c30d21262f0417a8470808709e406b8537017630646a187bf0f6e21dc06288c90bc61874543866d034e21344288f1b140a0dfc186855f0ad21aac02189eb244a11aa0d3c66d0c3a28b45158a35194e315c4f7887f056e26cc2bf85c903061abc8c789bd0bee069c05c8df7077a456a13cc7b704f215cc6a487b7017623742b98a0510ee1704012884f1456316427f805304f219ac425877b113a1f5c6d08815214e0c1400285e3072e0dbc70885d10db2219c0ee801900ea155c6cb427990ee143c06285e309fe496c46e80bb0f6e15cc50285c1004a213c5168ca70bd60c2c2ee836f0c4615e460d8279192d17ae45388dd09a200640ec8ea90535170646e830d0b81143e46e884b0a6e02ec60c87b710ee1dec28788ab004a3c6c4278a2d146628ac6538be318b239e43f185730bd60c2c853881f0fae0014804889f0e7e178c3ab82410c2a01543148fc9132117ae287857301763c6c43b8025109e28cc5f18c190ef614dc5158c590fc622ac27f925b11ba212c3db85dd06de17ac30a875720120e5c331475790961edc0da8683113e198e2f187d7000a205230ac5370f7e45e404c45eb8bba0dbc8df8577150d17767088f208ba70e2c92b45c18ae6380a287c5730a1d153e3148f788a6f02ec537450f861a237470244ff91ba0c6c3db850f09fe3d2a287c7b7017623740ef85370cd6143c1b785d510ee1dec2a7802520121f5c2b986d9214e38422a7c7b711ba077c18683b10f1a1222287c1df11ba02ec3db86890a1e14de3b28f1b140a0ec4849854f05ea22b43fa450f8d1219ac0ef88dd0f6e21dc28785e30ae6177c6e9877b072e28f45159141109e0f8c1bf8c8d00490e5e2bc86230f7e21dc62c8997113a228421290b30bea1f5c0d7854110ae026401283968a1f19ac46e884b01761edc43b80c5000a1a44346877b00320c1442688171baa28aa27fc573144113462b58842896f0e7c186842f0222288c423831d1b8e49441ba81d9219d119646388710f1e3d2c45744418d2a143a1cbc629195a05f43ce85f886db1ee45ab42818c4631320e0c43702d5059e1738018817721243db877d09a22a1c0b380bb012a1fa492589d70ad220640e085ff10ee494c01280d710a228ac62c828111921dea140cd1f0832119481841c181761fa43db88d9249502ee05d904110ee1314424877d19ca1f9c3bd87d70dea48d454384d1004a494c0e0925b1f1e035c43b84c50efa2a1c26880250ae6177c2708be509320dbc196861710cd070643b84c510921df467287e70ef6494c54387d702ce1344012811910a2014c5168a2b18ca3164724889f01ae10642e185c109320dbc6618c99192d02ee3be80bb03821fac923801883831344140805324b62a1c43b802511561df40e08c9706da410492983970b86170424c836f0aee03842d28c65145a214c3b685eb16ad0e5e43b84d1004a1ee406b8a8710ee1fdc42a436d8efa398c0798167150e21dc2688025109210dc0b58377106221cc43887590bc61dec3eb82c3072e494a161c9a510a107061c588770a3a494c3be8e6301e6059c54384d1004a21241bb8419039211040e0877b10a2393451585e318b2030444f86150fae20c47dd40bb81760a061ca80f302ce21242448376817712e4543887709a20094455925b0502035c820925310a228ac51a8cef18b2315c67b89ef06b20f442f180c50ef604cc5458f270b9a171c29b8abb007a02ec41085810f8a1f0c3b6839b00c22494526428189a2014c07987b710ee15cc14082c324a648442ee88d70ba6006484281bd22ea12da161c66b0ae612e40b38a8710ee1344012877d10921edc1618815118e21443bd8a2b18b2315c45085c7083215fc1be85e304b61a4400c42818ae6134402980f310ee1df43db828124a60b0c46e88148587059c43b84d1004a21243eb87e70eae1dec1be841918ba2142140c5730bba235c2e99085038b367c3674167838a131426384b9020e2a1c43b84d1004a1df43db848902ce494c14085ff0ae623740ec81c7102a1b5440f91050fae0c2c3bd84ff1df6178a140c107150e21dc12891050ef604cc7944167891203cc42488d9072e059c8de8374838b21dc26880250efa21243db8e630502044c0dc81c5038e011402986f519ca1d7c3eb87e706d21dec16181331dda214471042c38efa15cc2e188dd094a11b48b5881f24ae0b0c7ca8a4885031df473184d110921edc43b87eb1f76198c67286db106220e48b0825b06d20db40648a7b0032486464b924b11ba31044a7828124a513463db839305ef094c75881730efa3c5c81281c500321fac173922705ee134440c484391922862246c393091a496c06b8877018a1dec1a685290fae1fd4299855b0aaa2a1c0998e4914a2295467789ef202a2f4441488430c16494c30b8ddd10a23a6439d8c97125e0adc0c1851521692f4629487d710ee03143bd80d707260d345438e4914a233bc92d87f50a9e156418687b72342) (ReplayFast.packedGroup 6 0xc441a4802b0312005c57f8bcb12f202d478383891777329c289904112fe0c444de800924252bfe65387c10a252a7646e88be816b292c67f831107d20d24653887f0a263c1c82080170f8202d42cd85750312185c28d80d5005623ac48f80e7070a425c5b5483fa282039a1d6c6a521a106de65383e910fe18a4289851b002e25fc18881b703d626f2180c017194e0fa4289887f0c520eb47284035873a031400b8cff194e0fa4188851310fe1edc099883f006a30dc60783450e82394454e830115fe2af48a08ab495ff0c441d68b630b36036c579cd2f13790c060038301075a166c5b14a9d873a329c28987b7026620fc01a8a9d03e500d6463832f06fe0e0c045830d0f16134440b87ef003210cc01a41f3994e144c2cb87c107d2384c43f86170a361a9400b8cff062230dc60783450e82434406a8e51208e16e44a485d5075a001c01d8aa503e6086a1d6c51b002e25fc1f48311075a06dc4de483f994e144c099839d20820c444638847085e04444188af3018a20fa579c7e70ee60e5a1d6c6ed0f820eb2567c46b22fa10ea54ecfa3020120fe5c2883f16f129865668a91177524d642382fe925f11042ff48b3905620c445948b5a0022e72437d04115222b3400b897f19d6355c14b81571c3d20fe8858b9c8e4b1e2c87945bb872a211c21788a703de22d441a87ed0e490e761ce80c5208233fc65383e910ee0c44289887f0f6e185c1d28acf1fa6232441f886f181e08242dd486f818a0cbc1c1838501162c5c3c5830d085e424c7cd8d7d0fde2bca41fc0c52082329c1f4887f1fa60e745678877074a0c441978c4f107e0e0c1c2808b163221bc5c6910b175d20fe1f48ca7189e2a14560887f0c52144c28d801712fe33fc1888c0f056a24140db89bd0db624d21d6c97f208e1e8c1d641b78bde3cc40f381b68b77423c5c190010aea439a1d6d02107990e7637d8a4a83d70ad488381ea820749046d940178b762ba44978b0119fe236400b8c0f1e162b7410a8c2f15f1005e46c81031612005c1ce805c820720fc08183ad15b20e0456e492f925e292e65381330a2524ee3398aec925f212c2dd8ae919fe329c1f48311076624bc5788c250b16144c43f87b70c2e24ec02e923d212e03541a4820924362bfc398493b8b762ba4497909915e124be497857f15d924be6538513062226f436d85bb15d21edc49785bb15d224d62598bde925f0e0c14e8adc90c70e0c1c28add15b20c3421788be8b77329c52585bb0e07410458045bb8b7615dc57645bb8b762b7418883e90c46329c28987b710962bc467f8c65137a218c06d834904121c0c57c923d20da1cc2431c311137a329c289807700aa25fc431893502be1e8c0db4863862226f456e8a9d14c2438423a86e10dce03cc57c918915f907ae38181ea8b77329c3118c250a26212c4bf8cff07d20c441c18009068a33ac2cd90dc8a1712cc2e885bb0b7e20dc30b892f0e5d07ce1c083e90622303c104858911ca2adc6ff825f065e07cc86d893b156a2b142858c5510a61d943b588631591315603e803d070228d467b81d3025d142e3529037189e13060628abc890b01cc037866688fb11f42fa82670a16121429e84a31a821302620cecf10f51de611690f282eb1de40ba4723a0822ce41c18ba48b5f16d42d7872297db1dcc0024be58672412a5eec77f00092f56206853b863a46e210cc2b3043237dc1c3839b1342042429d912a82eb05cc0ba4bd18dc62a1e18b8a1c94df21248f88724949303b42dd4a198c463a52502c56d134b12c4275499b91e2126435591f904cd258607c8722925f1edc441492583b2286a48ac3d9086b10dc21a801891af042c0848bba9083266c25145d79082175c1d448ad84ce25844e645d78bae4574259810103ee3662455c8390dee1bd40468a7a90ab15e48004843957e0ddc04b82508fef1fdc176860f0c26154c00c47f782da2f723e8c3ef1fc234da3abc7851b5d1d0e3b59001138d1cb64388cae8e471cb411887230b760d7425683228e5b0d7c39683628e7b32ac426472d90723154191466398fe104c331467f8de6488a331c65d18fe32e4118866306c220e44fa83228cc731fc118865d197216d43978e8f244518563368bed0885020e03987d1010517ae43883e08ac33d2c80d80188abf1cb439888310de61bc463b87cb07f6059465745378c522412294c0d11c8d0bfe45782ff1e95143e0ec801889ff1efc441448d968e2e0c5b48a37163911865928b2d165228dc5864397998a49421c8cb1701c22d8a1b7ccfd1dcd0db62bf867f0216172216fc62312290a9e02884610ae6177c7cb84eb090e03ac6e6814e84f321e42d041838e860b7c39e413390ee010c71040d790ee010c929813321be035a099c87702661dec3398a86826721dc06285e3030604cc06b418390ee010c86f9252826719b454340bb81da053a021ca87008621dc3bd827901ae14dc05d8c191a861efc0998183109a28cc5158a3519de2f8c62c89ef1e4e45dc2128e49202a02648d381a90f8a42d4359418384f221dc021877b0266035c29b80bb1a861efc78d8767061a2be47e087c119b23e3c52a837f13de0a9c1f1887903061cec3578bcb039a26dc23485610a661222153c877017609e478d853700861dec06b813319b2293c653830d0eca1edc43f8bd50c2e18742f1858b06da)) (q (ReplayFast.packedGroup 6 0x315c13485cb047a041c1d481430fae305c584430186022b842858b010a722c142f0859b15f117861c182150eda0fcc68d82908b37142c580830115c20e0c29c8b050dde1dcc549908f1b321edc2598ae910a228b4653801715ca21f443d83e30c2e188c3168af115ea21cc0b4857319020f6c3fb868d105a36ca29cc30115c2142c58085138706015c03d805900f2015403b8f71191208543b6820a8a170eb485e8b04875b0eb486f8af507630ec45558ae8876318b4401918e875b01ec03c807700b201543db80990dde1dd4395430186021474580430180ae016403b807900f601541d88c890eda0eb458283011c5e0d1451a83e319ee0d6c06a809d013e0dfc098838f15b10ec618080d5013a027c37787731a320dfc4288a3519ee2a4c09880f515b10eb61d8830101aa015c03d805900f2015403b809d013e0eb46448e2f146a33dc0988ad9081a317a1d8c37f081a0d6a1d6c6ef01aa027404f8851146a33dc0988ad901ea32e4846430186020d7c56c838706c20f8c7c487b7211e04ca1afc3a106bd0d167e7884c86033ee4582420b8416213a10dc3830561082e625829083e72e9c85b926883d7002c1c189c683cf0c7484d417f8646123a0afc5390d5d02fe1d0843081630e7c6ad407d8ba220b4679403580ea3844678400b87d20c441978ca719fe410401a80b1041201f45d2800b16721c8c81b91ef068a2e6c06a80bf20fa142c5b740bfa0820cbc01a807d174a002c81b86a519fe0fa41888723068a02c459c820b20ca2b540168017194e144c43f851b11d62784180863901b62b3a005c1eb02fe097c01a807d016200b400b897f194e0fa41888b93189e144c43f82b50a3623ac49b815f017e002c0f391d683d700d403e830d20822e9446e81eb06fe0e14591913d09121e5c45a41eb806a01f48208ba50162082467f8ca719fa0fa4188834501aa0c342e0879710ae1edc57b88831646185c0708b6f0a1617445cd85bf10ce12643f58e9d174106de2e08063031317446f8417f806a01f48208ba512fe33fc65383e9062221fc7fb817f0e822e4c1e48385083244f4591415f816225fc67581e7017d01f68208007159a0624058897f194e0fa4289887f00fa057c67581e7017e097c3d180b1005a329c28983e910fe146c15a80171bee00d4188832f060226f481b90550759057e058802d194e144c1f4887f0a360ad400b8189000e01f4475897b123e410408c8cff062200240f58389068a26f42cd83ba80fb41044bf8cff07d221dc188832f076605dc319817f0e822e3c1e4837f11ba077c20c91da800f06240588209208225fc67f8ca707d20c44197887f000e18cc314817f0e8214dc1e4808b08320c3454e8b7f17ba2bda003cca70a260fa443f851b01620ad4016801712fe0c444758905126e252403e805d04be001c0db80bf0016079c1e383cd083a057a05fc0b1194e144c15a83e910fe146c00b802d1f05001e003876e80fb02c40168ca70a260fa443f851b056a005c47589371bee06244bf8311065e1a9446e81df0a6e07ac0f989bd01160ec420c8ceb1aae079c05f85ef21a2057c03e90548313329c1f48189107e017412f85e10436313c56081b68437329c1f4887f00ba097c289851b01620ad4016801712fe33fc1888b1716fe0e147b988e51bba23ac4828a2b126e2524709821a8bc30624820883f00ba329c1f4887f0a261edc058820918ca179c5ee8a4b0df61cc424c886f0e4a017412f8ca70a260fa443f851b01620ad4016801712fe33fc1888b6516263dec1c288e51bba39444758a2b129224dc10dcc59043639042f0486f8c5a354458c483f994e410443b81890a260fa443f80b10f6e08247e98b8f117244ec5b590f324a50626820883f163e062482083e9194e02c41048215172e33fc188858916d60e041a280d50a150626820883f10de21dc19783b3166a23741c9818895e71f5c7a4483f90de1a9467f8ca707d221dc1d9887f0a6e20fc3a081f2907f2374197837f0312022a0f9c311002e02c40168ca707d221fc289851b03d626f42ba82b50d4a33fc1a2859b21a206dc0f98ab48a6f02c46538513056a0fa443f851b005a005c4bf8cff0622399c1c18d57068a1d045dd859b107d06de0588ca70a260ad41f4887f0a3600b400b81b70a6d22e65f68bdd11722e5a437caf30d4a2f7c8208acd0a6602c40168017194e0fa4289887f0a360ad457f8b850c5240d44374bdf8eca14cc058802d2082329c2898aff17be165c6118aa506022c5a611c0b1194e144c15a83e910fe146c3b2802d2082005c67f8311070a3dcc42790d1146630b45f1841d001240d420d81eb1cf22aa43bf8a6297bf02c46538513056a0fa443f851b005a005c67f8877062244d41c28c231ee6213c55a8b63206a30b257fcbed02652bce2b588dd0162082465383e90a2621fc3db86171f362054185855b0266320461c8730959f00ac31a859b15e624120a6c5df029922d60ef80b5086120fe2f790d083130c342448acf0b8102d62b58f9b103a3e74031806a816333fc18883e9069200ac783801712fe329c289887f0a36062405a8aff11d624dc48f88b5070a26f43d183c7079a06bc058883f02bd22d61889041016a329c1f4851319fe0d2452588b50f6e2f7c58f80e120562daa5efc119006a41045d28ca707d221fc289851b19fe) (ReplayFast.packedGroup 6 0x144e336867318490c06032885084e3005c56e838d04e10a9e1c687911b4901960328af5054e2b841c28ad906022c1446983b1002e2b74186837f00f601e403b8059013e015405180570d6627b4677884d0eca0144933875714c638f457c87c7103e2f042b78ac7238d0ec63358eb512762c22180c2a715c20e1456c806515ea0c04584893b00ca2bd41538ae1070a2b641808b09013e028c3598385002e2b7403d807900ee016402a805713da27ac4f48c8519de001c62c8ae51142227417c841f14c62bb44c98929109a1cdc52b4301802e2b74186809f0146226446485bb238e309433583e30c3a3a0443f42a7802e2b741538f0d15f90a9e00b8add06fe01941538301160a0c7457a884b00f601e403b805900aa015c1d8861d0c5a2bc45748bdd1b4a3224285c7671c7a124679f8a2c8763019457a837f002e2b748c789ed13d633bc6538e3d10fe2be41f18c8e86030c348d8840d11a63604239842d22410a9e00b804715b901961bf806515b20e145708271854e005c56e807b00f201dc02c805500ae0c3446e84b704e22c24582830101ae21343b283ad14c61d9c57c822f1a7234721d6c7e909f1035e46e830d145a28ac6538c59113e227420c925708d60f8c43e80d7074f1e2c69c4301802e215c56e42a7802e2b74148c7d710ad09c646e830d17aa10341158e3704c3314c0ee8bc51fdd01961bf806515c2212c00b8add00f601e403b805900aa015c18688dd227a10c44318419084612241f18b0915ca22d418887650f161dfc5ee884d1912298c5788a2d14561b744bf8c591ffe0f242f988a082c3222c110810080cb005c56e8797002e0a9c56e401795da019403b807900ae01ec02a8059002e298c04f80a302c22bd43398d14846f36dc6f8416180ee01e402b807b00aa016400b8a6320822c043b5884d20822c040b0838715b2019403b807900ae01ec02a8059002e298c5158c5919b2082e335868882c3019403b807900ae01ec02a8059002e298c3ec816083f70c947b5416180ee01e402b807b00aa016400b8a6320822c043b58065201219ac5768f8f15ea05843448ad882c301dc03c805700f6015402c801714c64104580876b00ca213c5198be315da402404e8a3519ee027c09785c511bd01965848065160a22f44349041160207ec1bf816107060e1c5708ad91a961034446889083f701945828b0923762ba461281fb15ea18648208b0100ee01e402b807b00aa016400b8a630ed6027c0518853146a27bc72b86ac83f70194582851f161106961c581a5014302842dd4065a0822c0403b807900ae01ec02a8059002e298c3b58065109902867a581df21f50196584807700f2015c03d805500b2005c531904116021dac050809d146628ac65f8c5700ca2b840fd838715b234cc46480990b76041c11e8aed0cd609b485282091c8a2ba20fdc06515c228cc65f8b0900ee01e402b807b00aa016400b8a6320822c043b580a1013a09c411e8099908e0c742484065946632fc584807700f2015c03d805500b2005c531904116021dac050809d070607ac1388ae5047a10e4192884706fa23244048bfc802f082c570809900ae01ec02c807900aa01dc12f80651602005c64485e1160a144c0fd8236802f082c0328b01013220e412f8773002e07ec0c7d007095203ca00bc20b15c202642898d99160a12a41958ae5205e005c5164065831e082c57090bd160a437c57a826115b20264417830f074e2bb41d68ae90aee0824032420b863a02620c7c09902c22c0446c809902c2333c580416187060c74570409980ae016403b807900f601540b08c8901322c043b683010412063c57083830415063e0c78b0502c2026458083010412015c02c807700f201ec02a8c890eda082c1c38ad92362290485680d501f22bc457a8ae904d3213430c85791b91063e02b805900ee01e403d805502c2322404c8b010eda0c0410480a1013a39f44fe895b04da08f44248eb1031d026602c807700f201ec02a816121be42f457a8b0501320ec20b0c849060205841488b010dde3eec3f38b0915da142c0b0830105221bbc3bb875f1f761f5c0fb87e716122bb411e87e916020b8c134451d9e2a08ca134c51d0d4a2ba410482690cfa2bc453580c1160a20f44398ae50a6e227c20c8e670ba62b8229bca51149e33bc29b904315c2485456c42698142027444e8a5112ae32146778269214a40bc1bf8107088a2b8228ecaf50ce6345c55d42918eee437c85e85391e9e2bd45828ae90b362bb20c7c0a1013a0a44136837f047a12241ba416190922bb43bb83010dde097c0b08b0121be42f428e8af5160a14e4574859b0eb63ff40fb8727099a063c119459b8c5a15dc37787d70fce216458445398eee342c2eb87f9205505860b0902b18ee1bbc2598aed098a12e43bb830104be142c5848c25028615fc0fb900701de04042de8539032644ac08380d28a17142c2e885d915ea2b643399015070e343c428450ba2ba162c0808af1045207dc57083a907061f5c161416195d22bb42bb86ef06020b8c26284b90412028404e850b15c208c4114807501de14e44288a33145632fc62c8c5704d2172c11e810702c114e61bf8fca82c32bb426286ef0752050c3eb87eb1612058453f80d301822bc2285caed0aee12e437783010412028404e8383205e28cc5158cbf18b2)))) (q (q (q (ReplayFast.packedGroup 6 0x1a8a0dbc5df1db5063e1bc923706e9060670885d11311059e8cf906f1fb104de1918136825b232406283a107ee0c7c64e8429025a3ddc0eb802122be04de075835c825b0fdc6f240a18076109479391c8807b177c01e40438af2186472a403f9196028201ec1df0742235411b403b826e00fc01d837f20822b340b38ac9007a2a941c38aa90083023c17b403d807e0c7409b85e115a200f402085d901f239148d78ab907c60b1c80f8547095e2af42df857f0ca2172c5608ca5139900fe01d837f20822b340b38ac9155a0e0c1c28aa9154a1e14028817302ea094c6e7818f047100ee55c803b15821dbc5158c57098100ee3b78a2b18ae04dc0b38ac9007a01042e8803b157245742ba85ca807706dc554876f146632fc09b9041159a00fc01d8ac50e4a1db4556826f0412010c0c0812d10762a9407c835e80871784568904100862b320c0c76f146632fc0db8aa90e4a2ab45168ca70bc22b4409b812d154a1e9c858412d836e2aa4562876f146632fc01d803f20822b343b6826f04261a9455c80070ede28d467b8a2d19fa410456685e115a204dc2cb803b007a29642e9812f025a20842bf8181188238b486841b7826e17440b38ac9061a23742b988570fd607640db8775a13a1b5a3b7d04117e51ab60998f4c8bdf0c8c86445e1826e059c56485e120561f1c2f0403391aa00ca2f0c13720822b342f785e115520e1c1c18aa51dd62ab22f7cac50bde1ab45564725958a4104566876d21991ab68208acd007e00ec2f08aa90eda085461845e1826e059c56485e121a62b2a2f7d041159a00ec01e85ef154a46c406a8d01025917be7758136831f1bdc57d4137a0822b3409b8aa5031e2aa40b38ac90bde37747868aac8bdf2ad45158c5710c904de0b38ac9031e2aa43bf8136831f1ab43b29041159a1db45628725156a063c55285ef10a11d5e1858c528bdf059c56486ef05c600ec01e8a3519ee04b42f780d5155a0c748e2418f82ce2b2412f86ad0eca4104566876d158a1c0c3778741064e063a3a0c8491de21c9e3f590a88e071bbc381472582ce2b243779041159a0e1c1c18aa5155a1c0e18e82e3243e1ffa356cab52082216c56645ef807600f488145e182ce1e1456445cf91960692260c03d00821734221867309822b520b3c167157101661cf80590f1608bc80f87c91f15059e82085ef157a15fc85c86ad159a1d9c56285ef157a173c56a876b1552059c56888c90bc21b943e4857f139a259c8008a35061e1c0c556800b156221c442387248e072b341178e331e0517860b38ad10d5a1d9c562876b1552173c56a85ef157a17843818ab51a7e43cc36d882b045e2ab439388310e491c9e2bf90b88e4b059c56885cf15aa00fc02089cd13a2002c5f18ab10e8e1f5c751470390ca188c4e68c6511e21264398822f155a378c0058aa51562424c186842900ae1fb46be890082cf1ab43b38ac50ed62aa42e78ad50bc200fc02088bd10d21f1c4478dfb0db620ac2f98ab510ca27445f187470fae3aec7f988b1102e12ac2a681668be743cc1168c7e8b9f17bc55e857f007e00f4020867d0be6173a356c6ad20822b32356c5ef157a15fc01e804120a117be2f780c515aa00fc02086ad156a17cc43246ad818a2b543ec9041159a010484c8ac50ece1e0c69545ef818a2b5401f80410bde17ce4e88be319e917be0628ad5158219cc01e80410b9917862f0879315991786399884b000a2af42bf8765007e00f402086e51dc5175e41b86f30de229222e9c853180642e22cdc77d108a0b946ce883105ce301a2b0c5c716e1144e18e825321fe0e3486b8afb22c20d72232cfe716850dc618890ea86031e5c84942818cfa0a0214dc6351ad100a600380291b8a013a003c0070e0509f64228066814707740c4406b8fae01ac335809d9892227203dc56b1f3a1b3a03cc651223101de3cb85731e123d2c42b85c1061a1fb400c81d90536018c36a406790e2231c232878f0fda1582032cc291755015e186805680b31e44117835b107235fc19140338b8200cc3e68ac680af0eac577405587fa20a4417806713be224200bc829105e23541fe837113be224a003caed000e2bd428980651dbd001e03b807900ae01ec02a8059002e2b7404e817514c61e441c980a3160a0c3446e8d390b82001c21d427183be0e4c2ef8791141601447c892070226281403a819b033a459c00c85671fa23702003c27115c21064211842f15ca2c240038a4f1839028e04e801715ba1f1c2e0409d84e22b84032807b00f201dc02c805500ae322404e832515ca09f44298a2d1456002c58280a315ea1b7c8d98aed0afe15dc5788bef15d1028e04e832515ca09c4570806500ae016403b807900f60154644827d10a628b400580a284fb005c56e876702e62bf204ec05700b201dc03c807b00aa3224032801715ba02749018afd04a6373c04fceb1091102761808af5145a02741388ae108462b940058b0511aa005c56e8393061a027c3e68bc5158e3e8204fc0170b822b7204eca3519ee005c56e8393013a2c1446e859a813b09c45708065002e2b741c9809d013e44f46c08ad9158e04c409785710f9a03840838e2915d209f4565459b80ca005c56e830d08d614de1f181331f110ec6516920281472c1451a89ef013e028c1d886b284e309c457a8301860228d44f78aed202a) (ReplayFast.packedGroup 6 0xe2c2b8856b0912495a002c7d7000a077c2ef880a800b137c0cc88d30fae0c0485e84df15361f5c0cc800511a620144ba88d318220e8441a87ff235e1b02402d0bd212a226426f8a9b0fae0664002861711a6196c2938f63102a1d944268a2d18ca25d460883a114ba03542d187d9100925d644c903712ea3a1254dc1990fae22642068ac707fa32f429386571d0a46146d1830d1e71137e3ec91a9217a4254469889909be362454d8ac700ea225c3db87c71f8230645508c63168d2a6e46988990f9a225c20683fd197a3a1479c8da303be177c88c44df91a61f5c18683ab09be2b1c3e68300901715cc6f88485a386314a1b8c30d16150afe234880b08d906663ec82bf03322c7215fcbc50c9e12143e387d916d220140ce8c190c2e0afc74291b106e232f215fc193146106665e286590326066403182bf14623a1215fc89911a63be41ca8c8d206d00164698005057e2a6a5edc8dd0f160c349169092979b336459940ab8c6202aa5e5c42513112f26557844492e71e8c4d640eb8dee1bd40758a7a8e030d1c4b58973143a31cc38085a69007055c0728803123d2f1e4cb90b2977b139c2514bbb997a22725dcc0e105bd2c265278b05994e2a923cdc79b11392c061f6885a8d071eb43d784f309ea13c414b829905262bfc50e89bf0d0616fc3128db08d0721943c786831a212bfe18c83bf0fee2294341878e95fb2fdc50e87ad0f5e0c5c27a84f10526279257dc7f710ca2292353c9cd190a319452888f10b4612743534a0f94a2283c52a417b949e26cc5288efd0c4a168c0bd85f6936b34144da485f90be1c4a4dac76f13692be6736908095b707dc12e443d90e2024c21e921886430c846e147c98f9247f23ffc075203e067452e465d832244e22ebc0db01c627922b4c8711c0d10ce2198d7c898f0e4c0b9907a890b19745e243998966175c871436fa13e2b2a07bc0f707564922144c4c70ad213a2143c2b1038b0dbc5164139822635aa05dc051073204e403a811f094e07141258dcd0175071614382c1051104e6257856309d500f646e857321462d8c86f8b8516e207145c08271165a1e242b9861702720dfc1c18b410e060c7401e8ed5090a2b6c17187fe8273041c2ef83dd065a19ac24c86d7027213aa0e2c6fb15f22cb42b985df00a21e5c7cb926709d62ec424381c495f314945b8810721be2e147178a2b18ae082c2e44af5970e2cb48208b850eda2e245788a2d1456315c62c8ca703be2d8c6c385df1be22dc4292866b0c2e397c5818be91142109443f83b513112bc6820884d170924966d0856b0ae2249400c4a0f9dfa321450748c38972230a577c6f30dde2b6a26ccaa709b12bb63c98a5895d70c7c7ba4ae9812e024c34e4415833a10541ae4ae78f0625441224ae5958e3112571c1810f9e405a570c2970526264256fc1b908d1152e0fb818e89cf01844cf418f864e063a249c4b309ce13ac2a584931af637b256ec9a90ae917ce3c8865d197217ca56dc6f11b9a3d5a56cc08d0b71258607c89612112040256ac40d22192b4614c88e8959f196c3e684af2251058641d8160959b2f1444b8c7f061621721b4c0f306d2034a564c06f18da0b0454944db90921d6a21fc4db1a39012621f8048958b018c2de4ac18f1243ca55ec6f10de603aa55dcc29212d2ab61928aad00312ae611080b0956b062c42c4ab19e362132556c43724312aae4178839098a3eea554cf1b18812a96099887a953f3ef45d14a9d86f20ddc11e8e0894d7151c4504a61919235c252cc7c10f7e15d252bcb8f16f2465433680c51709292e31e8990949317f42fc88a30c3e174a520c8c108520152507c9ef133502864f680a08b0f20bc41690cb01f23abc2c34a0d8f461e0a1a9c35706a60a2a505cf6516d11f4e32d8c7f158e1f4c44849e58f2615d24f0c76f0ae927463358f2084333e542354007800e298201dc03b000e08624e3c007201d0b7e01d800705bd235e01d800711ad264e003803b21c92646003803b1779262601d8007132125ee003803b1799256e01d8007178d021601d80070109133e01d84ce92af00ec0038eaa8a03001c2804949800e00ec4f2493b800e00ec86c46a78076001c3534937800e00ec5ed42498076001c12449298076001c86a490d800e00ec83441b1800e06c2345c03b000e1a2a484c0071ca118060038600920f00ec718401180760042482c03b22d112fe00384be8d3f001c01d869e91f3001c88048ed8076283a210c00700761082475c0070076388a474c03b000e408242fc03b10bd13be01d800709dd239e0038d8291cb001c76848e3807638d246cc03b000e3c8a45cc03b000e4062451c03b1e61224e0038ae6873700ec003839a86d7001c01d836a910b001c442488d8076001c575488b800e2b8a2bdc03b0af521be01d905490cb00ec003901290c700ec0038ade90b7001c01d903490b3001c868484b8076001c506483f80762a7a090c03b000e0482404c03b120d200e01d88e88fef00ec47147a7800e00ec82247a38076239a3c9c03b17911e3e01d800717711e0e01d800711f11dbe003803b12191c9601d800711d91c6e00388ea8bc3001c4844061800e01822e9c007120916fe0038bca8aeb001c6fb45478076358a260c00715b50d7e003803b0e350b1e01d80071b7909be3eb88a284733a8433a42378ab6)) (q (ReplayFast.packedGroup 6 0xe9440442b5a0822e1401e804110a228b46538525056a31848208b85007a01045b18851145a319415a85a301aa079a15ac04110ee185c87883a480830e2c02082b5162e141442542b5a0822e1401e8851145a329c1c5831d0a960d6c6b78d1d07c612bc43e87b7177a0ad22a5d041170a00f44288a2d194e04641c586d103ce0f8c80f887f095e185c2de882d0a960402368c38b063a3f34368867f0ea30b8c21f46d1841241045c28b2d007a2f9c5c0414987160c74244846919d206e4049844506e6212456d404187160c747e68b2d008242440f3835b00a61b44734843f00ea023451282c10ba2129c0cc8da11f6a052492b46d18ba219441c5831d007a41045c2885504522e043b6827f8922213a020c04100a6407c2048e110ba22154011838b095e15b403e903d09d61b440c787511f6d01062048e11203e03e42ea827e807b03dc020803d16c60dfc8208b85015e2c5c1c38b2d0ba21c0e18e848f0ca2066405788dd22321b3c0ec8703088e2154125811706e521560808cbb15b11c0e18e848f061a11ac1ad848904421e340808038815f077c2ea8079015d00f607b9041170a21545c0803d070e09c602c8b2c807b2c5c07b804110aa2e041bf82710e062dc45788a2d18ca077c2cb90f1007a185c8d6814c90ab010407b9041170a21541c38b2d11ba0c340cc81a5171222a43b28767103a0eb45c148a9965a010407b837f20822e14426885701af1f5c06b485590ee165c02080f7162e21542e788dd15e9215658b804701ed010642a8b8101ee01048208b85165a0e1c4258877074a1db409988b690972cb48208b8517021db418e8b1716fe2a0422780f9235e39141d18b53203e07dc283809917123f544268a2d145628d46778ca718b227bc7938e751c8210944254855a0822e140208b2d070e2c5c5bf80f706fe21541f18703115214145b148a98c5a1cf2381cb2d20821c0c5c2485581ee41045c28041165a0c741c38b1716fe0dfc43b835d235e03545b18faf1a621fe2020c0f7008201645c0404181ee41045c280410ece3c345c14041a0822e145bf804111c22d8a09cc9bb02bd010607b904106fe2e141538b8100822e0c3b3813883af362c407413981ee0c74820837f1a8a2e1207bd041170a2d041c18385165a2c5c42a80bb8bb203dc09c85d90f2e02ea09cc1d702710cf6388833d10f921565b19041170a0e1458b8383165a2dc429288a916fe21545c182f916a6002c8618a2d149e1b6c4268765200a348470a8b88915341045c28385162e0e0c596837f20822e1489e830d11ba108c2448b53116a002c6b94431861a10c242ac52516e22d8c8208b8507062cb443b8b7f074a1b9442a8a4314a221fc66d83e317120c3446491c690ab3bf44a283351cb91fe68208b85165a410c58b85e307062d0442687038eca1dac3818b828bc741044288b8485d341045c28789103e205417487e7170621343b5830d16590ba63c4881f102a0ba42ad8019037a072433587d717123a641f19041170a38cc2364187830e23e2231c65d07b110de4388439108e0c943f68f5904a2070c42a42b590ee178a10ec45d08c60d8a0f4d041170a3e2454087b9056a17844a5821d03d21bb476544018ece2e0213cc70d04f103962d2886101c90dee4288a2b19aa2a0c4f0436787ae0f6c414853881f721241b386ef01f60dec0b9883c86cf1ddc3778d3f01f631dc1bd8bdf106a20a4454832706ce1314078912486cf03ec3bb84b31b321bbc69f8bfb13e21fec7c943278fd63e1a0eac66b1faa21cc7498fb081f71ddc3778d3f18ee0dec2598849064e0d9c0ea87e704aa401c5fd89d7003203ec2629124864f0c74193900686cf21243bb86ef1a7e31dc3e3837b096648ac5f7883d03aa401c07d88cf0b7a21d40c9853908020d9c21b87eb075114e691f82a483ab21243bb86ef1a7e31dc1bd84b304b236ac1d48eb1003212240ea87f90ffa2594562846e86f720b461484b324561ddc6cc8a2924520ea41bd8aa70b16040441d883304121bbc69f87b717de1f1c12385390286490c3fc87fb0ffa3b1455184eb072a014a551c37f0ba240dc2448a1b16ba2a8c7e98b49002a2d6a551c8511f1228b41f18ca707b22a8a5f7c7770dde212492284b324561ddc6cc86ef1a7e094c12c922902023a0c6f685d900a62fbc07d808d228601d25f7cac514b92fb64248419085a10ac44f87d71f0d2f7e3798c0a95b3040456c4bdd946a27bc26f849b1311028667784df01412ef633f872e83770c342358d5d212606ec3f54b0b945a26cc653861d1e9a3ea40d34acf8f6e0a720c1c6dd1a52060c5734a9b908a0ea2510cc77073120264f68a4314a23c9c355887b10fe202428a88e4873317641cc49e78dca3a345fd8b9c8abb211c2ae81ee8f4f25143d34855857a279c1be400d90aa2daa000c00d00022ef24b0c0dd07ad17761c280e11cee41d41a583130f260fbc2ba458d83be0e3c1fb842311ba11b2282c5d912c112de46383050ffa49420d2c4b703490dbe2b985d111a2194c36c858d23520dbc0ee8f0500ea141456744d18ae617445108f4b0bba1b5c18581d909a200624bac84f121a28b2405c789096617442b9806509d608b402940658f1212cc2e885731c2201946ca40bb8176499c00c462189e218842fa480587563e7a26fca3513de28ac62c91a28333) (ReplayFast.packedGroup 6 0x2b1c32c81dd08de1b5417a81c90ab60062092c03d02821edc8208125170907ae0a080d720822e140ee81d918ee1fac425414191ba00ec5a09041170a1704596838303d6185c11b87f316c614940a0831b072239520a0d041170a05045c380d70b822cb411b876b17061f9c5c4876d170207ac30b857311ba1f5c335889d18b60ba211bc1eb0c2e05045c3857311ba00ec5a08237145a329c13c82611c220c2c43d881f0f1204ca13cd041170a00ec5a085c1165a0e0c2b980d70fae1a242ef8dd30cd640245c4426196c641045c28b170a4a306a11bd041170a00ec5a085c11d8e2cb20f5d041170a00ec5a085c1165a0e0c0f5884f04c22e0c0f5857311ba428c0a08b870b822cb406b827909a2062479081d9046d09e658b803b16820e448208b8516c628d467b8a2b18ae28cc5f18a2d19fe00ec5a0838301ae1f5c5408b710a4a351c47a84670c6a18dc084893b0bb909860f59041170a00ec5a085c1165a0e0c2b988dd01ae1f5c3f387eb1712076436a866b201107ae2b988dd21462c5c2e08b2d01ae1f5c01d8b4120822e143b58b830fce1fac5c481d90daa478c6ee4141a0822e1401d8b410b822cb41c1857311ba07ac8d4889721460f8c1fe8411162e0dbc5a98b630622162467f8a2d10a60ac43b28b81028220c452d41eba0822e1401d8b410b822cb41c1857311ba185c3298c5316c6103c185881f0eca1e245c0885300762d0410a9041170a0e0c5169171183648e458b41c5861a0e9a06bc1c511ba035c0f4c5730f122052097c76b22f21b943f18c1d19b206d44c440d781ae07ac0e28bdb165a04bc5c3803d11ba41045c2803b16822a043db8c7702ee077423784b7171207a43f98b6315662dc43fc8a831f1228b451583ef194e284462c8c571cbe15d42df887b160613bc3c7889d041b227c07fc2d901fd07a68208b85025e2e1c06b88dd03d6071463b81dd08de12dc5c4880d0f6e00f401d8b41109e31045168a2b0c2e31946538c5918ae1b54108866b084a33645c180fb214607a458b41c5970208340978b8700762d0442b8b2d038a00ec5a0904104362e12106d041170a1db413041eb8ae60f8c0978b87007a41045c2803b168207ac3db820d170231dc1fd836516a50836106826190ae2cb2106c12f170e00f48208b8500762d043b6821517e907ae1f1812f170e00f446e9041170a00ec5a086a51502205440d8765061a2cb44278cad03d628b45a98ca719fe3e5443e85070f122e0410a8c331b6a393c38f8a4d0b3e2162097c12f17021f1c3c48d9a825f035c0e988dd041a098409786c3101a11ba130c20d11ba035c8208b8500762d0424288970f6e2f140ee86df08da11bc1bf830d21fa2cb2106c8dd20822e1401d8b4107c60ff45638b530ae21f3422f881b0eca0c345968383042a23da0e9c8dd03a62b1c32b85710f9a1b5422e881a83a7237408e812f178a20347b3412f8ae223746cd8ae51026181208ec8dd090a225c6408bc481ff1ebc3d886eb0a1a14fc56e84f681ef00f42f140d7a0822e1401d8b4101ae03dc1c18385170e2cb458b88d5091203fc2b390a281ff2354329865918a6195c20780fe81af15cc46e9041170a04745c380d70076368440e87b70eca04bc427411d885e2e2406b841920822e1446a81d31b42207424287c7178a1d945c08c810cd604744298b2d14561dfc62c8ba91705074e2b3848881af15cc06b412f945a329c2118e6e823b41045c2803b025e2d0206bc0d705ce3d2c5c4866b061a2cb420c803b168241045c2811d170204be66b821a823b2e244508c5b0ff1035e1868b2d08a2112c2299041170a00ec5a086d70daa26bc5c3902f145a002c2118b528077237401d81a5171100ee46e8261007a41045c28199064e213c5168a2b194e316401d830d01ae20743a6877f0fe235945c1403ba0822e14130803d064e213c51a8cf71456315c62c8a3317c632fc5168ca718ca06643528b2d00820ad45b18b1700a600ec5c1820d17022dc42928dd11cbe26643c4812f023a009c24c91eb09c9047606a811d03ce414c80f84b9140a12c40db412f871609e43b7893903a604bc098810701aa3d5c0f383ad85c6407a13cc7e51232227a106c03b1706098402082b5162e2cb48208b85007a0c9c4278a2b18ae28cc5f18a2d194e319467e88c5201607a65b1803d20822e145408b710a4a37444cc837a807709840208b63056a2c5c5969041170a00f4193884f1456315c5168ca718ca33f41978733075a2e045b8852513322a0c73e803d20822e1454081e9041a09e401d86e117b10eb61309041170a00f4193884f14563164377838b17da0b8c92b432783320e2c46e9041170a1d941d68b2d0ed61db45c18b810dde212417182e5064e10062169256875b41045c2830d0a960eb45c180590801212e5c0876717051fce8208b850ed61db45c180fb17011fc6186839f08d5035e1cf80d68e9b0f8c80f887d0ae21edc6d0454b8eca3d22282d1e9152d0bfe42288cb0fe637d417f87f1003109865c38bd5170e141446a840d0a9620d44148261112e442462982c104560894856838b03322abc8e1881f06f21d348404261859214142a58829215a0984368ca251d9a0e2c0c7454b91aa304456a82c9179d09862068c9304560982282cbd50462314c3e38fee874b41045c2803d10a233bc43b8a8116fe))) (q (q (ReplayFast.packedGroup 6 0x10e404b9265028117ae0b58439064a21c4421884b10ba486417785ea90bb031489c806f03223c9435f484b88720c9442390cf06f9210e0b58439064a21c442380c5064e07fc421837c864f0f6419383e090870c9406284390bb623340b58841872a045a3fcc31509e105ae21c832510e2211c0628095012605ac0e381bf20f235d455683db0bb63c720b5c439064a21c4423837d02d641e415e81c303fe17aa0b5d041108e0c9421c837706fe0df411e8ba310e21f5c3fc816b049628e459b8b9f0ed6331a3fdc45b07b11fe604a8871064a008c18d88c91ae91fce1be8ec304b91f4e2218b7a8f63231c36a47798fde00623a6c7e70efe348441889348e3f16842d180df12511c168208a9116b6056c0ab84f08d8715bc30644938bb2124a360c85d112d1a6e47485e28cbb22e44f9410b8afe07d44a2810b1426177230dc0c50075178e524861b0bf117763d78ae10f5903ae41c80ea879705641e540398a5e00e20fac57f03ea1722065d219227201bc0c880ca8bb721c40ff8f530cba17aa2c7cb8d23ea2da22b3d04116b515868208ba489e313d427889e4848b0c241664185863a0de40c2908083db16fc89140d791160c5406b400f848a07b40078e0a8a970e3c18e8d4d0b1e3d5229fc6f30dde20ac55e8dcd071e2be225bc8410f1d0e9e4108705004d03962e98929123a0392173cbd1093a241207bce590941027e24c8e6a80831bc44fa403d862a1e8a01dd041170a01045a080f71706027c5c3803d05ce2144516800b00762e24789896c8077027c5c3904100762e1401e88511456316444c83a71faa10921d3c03b16fe410404f8b87170a00f44288a2d194e01045a08f7b150202ac1088061137616fc51a89ef145631641d380810cf244721d3c3910cee1e3a1c8ca2d1456329c62c835f1139027e04f82e781ee2e0c01d82e70d35027e25b80f7170641045c28041168200ec5bf8e8717122dc41d38383165a094c29f8a5119de21343b28391013e094c6e78031177e041c4614391a0822e1429f8a5119de21343b28c8501ee2e0c129884908320e446e781071eb62efa29fc0f7170600ec5bf8d1f083205cc6e743a796e203dc5c18e87171212dc8208b8500822d0401d8b7f10a228ac62c8c57074e20941888d1f0a4b10945818cd513110e9e07b8b831d0e010401d852516c62b2c418883510da449c1d34525a0822e1407b8b8310a228ac62c884916e23a1c5c484b7151612e4765889d0dbe1f5c5fd8b80896f03dc5c1803b0cd63a1c7ea43a7a06e2d4a07bc3a701ee2e1c469852500aa12da292c423074d12de292803b01ee2e1c1d384291faa2dc425b8b6320822e1401d8b7f1712336c74b8a51020e33bc71983768a4b00ec07b8b87074e10a45c48fd5096e14946af442991a60ff443684291482176c4588f591c2e42743fe8cb4896f03dc5c383a710da2b2a1d3d041170a0e9c5c08041168212dc5b8853f07060e1459680bb162d14fe8208b850ece03dc5c3803b16fe214c5158c5919b646ec5c444b7874e2e0436e9041170a1d9c0208b4116a60c442a543a7896e0e9c5a99041170a14fc0208b4106221b942a5c52514ed14fe07b8b87118241045c287650ed62cb43e3830d187634f456344b7874e03dc5c3804116a61ccc01d90370f22234c3e3830d0d820c045e08d3d05ea2b1c03a90bb112d119e43488c10fa609c21d3c0f709a62e1a138c8691182456207bc041168209c45a9800b145a03da138c27101ee28ac62c83a6886f0b744c443a7971200ec7ea8cd8856b10945ee427190e2232401d894f086e15a2020c2b5008209c4469840d0eca00ec8208b850716144c59687f30eda1b045c086ef19f21f1c1d2c2e30ffe225a020c2b504e241045c2803b16e20cbc5bf8b87007a21445158c5905ce2e247ea8d1f074a106487f8040856b41045c282b5170221345168cfd194e0e9c7958b86874f41045c282b5170200ec4268a3513de28ac62c86df16e22dfc2068bd50412140c46987b71876225c5c48fd50c2e347c3578419039a334a15ac467056a2e1c7448cf8856b119c5c48099047a0b9c5c18847085e0c741c5803b074e28cc5f18d250fae016453082b51085119e01d832f16fe3f5c2338b87074a0a9c020446780762dfc7eb8b7115e228ac62c8c5719b622745c187d70ee61bbc81c88490eb2149425c856088a71f041598f88889718c43df8c40881f1f041f58f88874f41045c2803d109d09c68208b8517061d9c3b5827117010e761c5831d06e90e4620c9041170a0df40188c99064a2cb45a08e6716a50dbe901876706fe338469240ff85c203fa193c19122bd0c6e0e1843c85cf0b9c4878b5285cf00ec18d8b8720822e1401e8851145a0e745a0831d20820c6c5c3803d108a0b9c5b8866b170a10bc64c8dcf020e01041ee8b62863721a421782e99182301a173c7e714c109e63f3907884c306cc0da90a4846f1e443bc41eb8202454456c4141864a2454092c65d07c1035e2c189bc80d70e541928a6e8077035c8208b8500762d043528a8111ba05043db87fb046e2e1c01e81250c2e01ac36a8c8103b207ac63b87eb109e2e0460c8f890a062e0c5168fb31d72497455a83370b3229da035c0d70cd601ac5c487ef1e9501ae06b8141046e2e1c0928617007a1f5c8208b8500d607ac80442378ff61ff446e87cd178a) (ReplayFast.packedGroup 6 0x233e2bf8a2d16161efc85548cd8fda2982294c32f070a1b5c0058b2084df096c151857f0cfa20a4193861911e222b48e989bf097231641378528916b0c4490040eb8dde03aa43ac8490dee0964922439f8cfa0e7a001c313000506ee3bf81ba87a719cc1e9484b90463c42037c06f11691a8e41c884a8a7f1bc429f45e78bce1a8a332c5e70cc921ce2f388748ccf179c33346618bce198232fc5e722bd00862f380208c27179c32f45958bce165201dc6130075182e305803a8c1f183c01d416f82de00ea323c6470075192e325803a8c9f193c01d416982d200ea0b6c16d00751926324803a89fb13f401d464d8c9a00ea348c69100751a36346803a8c8b191401d46438c8600ea320c641007518fe31f803a89f713ec01d40c1818200ea2c5c58b007521ae435803a8d4f21cc01d45019462019a0a3c631028d0e7e2bf86a68007000c28041bb873e06ea1cbc849072d05ee2bc817a91870fac580455d885e1572381c39f0e051d063be8740910f0e5444348b791a6443a181c0f3060505c62bf8170916b0b2c71f48aba4b20af20a9c153063500d62e880348c1b1e2c30645118a223d7a310c5790c41161e3b38dd687430e842c345d78056175a0dbc1b709c1016e02d88d68d2f1a5c10148a9834a42ba43bc02d127521c646a8db690bb00bc494484b8dde29ea008c02f00211e1642682bc8b7710ac6b6453f864614fa214c407085101ae244806a85131df414444c78f0a131a2d7c8c90b7516ae2d585ae80ef232403b41a5918e0692222c38b0889210e3f4924a8ff71bbc45547f380c63e0232ac5d90ca91f4e4248cc48f231fa44eb44ab90d212aa088c8c902211dde3c89206828b1ddc0a247b18ba240f23d0c79724cd0bf603982fc8e5b1f9c54d46d7a306159a35fcf1905791aee7e385608d5b28ec18d408b81160ca22f5c7eb0bd5137626e803a8bd71dfc129884922ca34842f4c839060517961cc84b30bb230a456b8c768bb70dd41c58393206d15b682090948a5341044f3400da0820032284d04114ad12368208a9e800f4104003448ba0823a32231d041132911868208ec8815341040544009a082002222dd041218d0f568208d8e8653410459a4327a0822e3a18dd04115210bae82085e4857b41045d142a3a0822de213cd0411f4d096e8208b6a840f41045a44205a0822c7a101d041173907de8208b96837f10943004153805e2a245468a7914fa1d9c0a94191969618745a141478f8642ac64389eb0a121aaa05bcfdf0afe02e405b894712d217da0a0c79724d504f63e98b90818b4104062803b16f215fc52b8ba31fa617d2065c8990ae61ec436b86170ba23c04062803b019629c45a38b3b161e2cfc59e86e500ee2c941c3876b0e86214c47a8319062e28cc51580df17c62bf46a38aec819701dc0658b2716b22c445a780cf8ed6306a065c0cf0622032a067c38300ee022a065c0c5091a01dc3a18460817b031401d866b1fbe2dea033c0bd08720c944388847018a019c04980cb06fa051c175825b07b20f8429481910041032e03380c510e2025c21c814105de41e406588cb15d1032e049809708720c9443880c51c863244177814080cf019c0658e430ad2071c7a58f5881970c94062843900ce21c406785db119a337419280c50872019c43880cf0bb6233442380cb040a20f40fc81bf040e1fb483c83951b21049660c8f8d04ad033e90c813d08c5019e0928847064a10e41be887100ce20f4101890f04b9019e8208847064a10e41bb837f06fa08f405e8871018a00ec067825d183207fc7a9832707c20f8c0e1806720f21f5c0fb8b97173a2cd454f87691406290a0fbcc1904ae3c6c5168a33194e2f8c39f8b9f0d5a2e32067c847064a10e41bb8871018a28e490c80d1019e0a941ec819100420c6c22d856882d715b427240cf887228e419280c500de008418d8278817b10e41928871108e02f41be816b1ea61afc67682eb1efe006c0fb825d0dde033c397848b01a107de05e812482d70c9421c8847017a0df4438816b03fe0bac1ea921882d70c9421c887107c2064405e8c77024a211c033832508720df40fb816b05e62ba483c41f7908e0c9421c887107c20df406286f303ee0c9c0e190770e5505ae438884704ba1f9c5fd877320f2155c15e8ea6824b211c76140bd88720c9443880c5017a04941ec40bd818a21c41928439017a04f4177907915d202f40628871064a10e409e82ef1196390a09ed219054a01bc89c40bd88720c9443880c501960a8c05e40cba2fe0c9a05ec871051a02f47a586ba817b032c09e9079064a031421c85db119a0dfc0f18107017a21445168a2b194e284462b8329175e05aa194c7d7020e031401d8fdf088605ac2f487b50dca1f9c5c6416b90fe0f8c67687ed037e006205ed041018a00ec5488b791fa6295c5c7857f1fbe273464289b3215617dc2fa87c10f4226f479380bd09e104f619280c50872176c46681c71081032e21c832510e2211c062816b01960c9c0ff837d10822332065c3250872211c065837d06ee17ac7218871027a0bac3fd413d8bd605ac42383250872032c7c387f2819710e41928871018a032c82081070bd641e4335816b174610e41928871018a025c0a082eb053e23341bf88430e5a032489c819316f637ac1ee813d06522db2421c847064a17ac72180c510e2)) (q (ReplayFast.packedGroup 6 0x2f54118822f045246c41c58663082a1ffc837852b1fb21ca43b9818487930bc42b3831104c6081a1dccbc7137d01263db86fb1c4201242b382f190da0ae64698f5c83c7108c1ec81fb057211ac7a990c4833b193403a40b389de227a024c6fb0092158471083270f6e02cc33783cc81671edc3dd87bd0df6388402480b3033a1b7c1dc884903c6081c2b082a30aee251c4b390a5020e1d2c4a282f083c715843de87bb0dbe0c9c18d81e307921f7c3f082a30aee25145d6898118e6259c81190a50b7e216c3c781ad079d0f260f187bd0f760f221e6c8d3078d0f262b086df064e0c6c1518577092a25145d68d11142631cc5f890230a7a216a0f1c5610f7a1b7c193831b0f6e1e7c46981e3078f21ac448888f0c9a2b1a1dcc6fb1c420c6c19386df0f7a01242b080b30f6e1eec0ce856d03c621ac1018263040e0ba45d68d1118e6259c1dc43c3870208121dcc32706360a8c338902310b50ba62bb82a284c7234c60841e38af218644a28d1113b2106c20e8a4b0be9067637d85970ac21b7c18d88250622081c0f1856d11a610340f3838b17aa304444b882907aa21ac30b819d0cc218540398a4f114a10641ce8d811d9907963178db083c71bec2b086df10920c441038825061e165c193831b11a610340f3838b17aa304444b81bb07aa21ac30b819d0c2a19844e680731d9a0de40e4c10703e20a8a059c0490df638843db825b11a62b2c41a886d0ace02cc44b8c7f0616072418881e283931bec12d8e2111a61edc02480b3112e31fc1858acb106a07240f1c207235e0e2c36041c98df6388446987b7009202cc44b861704b62b2c436856710d60f542b087bd0f760c6c0f283e70aea078c3ef879f039213bc42d89dd02b2261c1e741e391a6225c32d8acb10d60f542b086df03c645bc32a41e386362b2c436856707ce174c19788d3112e31fc185861710d60f542b086df04c6078c4c1897f142a293c3da84f310b62292131cacb10d60a641db88a31a21078e2b381e309e62fc450b8a1512d2294c2fc83b91149078e18d85d30aea159c37d885b079e056c0ac876f059e18240f188a309e22fc47fa85f483cb234c3db889718fe0c2c32d8617159621b42b3886b07aa15843de87bb0dbe0c9c18d826307860ca410a83c7068625c44b58a1512fa265c17484f30f4a07921e3c37f08d610641e443c38ac20c6c8b783c884c71f7c3cf81c91e3e0792059c25b159621b42b3886b07aa20cc46985610f7a1eec193831b0f6e0f8c444840d040e0c441e187d70fbe1e7c0f2898512d202cc180832883cb0f341e3815710b502ce10a879d0f3e1f843ef83110f7a1eec36f81c90c3e16fc2ba885b0f1e02cc0ac89810bc625bc2c2890b04c607921e1c54d0ac21ef43dd831b078516164fb896f0e2630841a443c386221b7c1e48bad128a106c20e8969142618f44c887b5078617f21e4c8a51a22293c2c2897f07922b441e346559a2215362bf82a28957182c408803a887b08142ec8cf088730c9419382a319b6080c3a286f70dea05bc1e5d21915d2183a174c7b50bea0a642c2869a83931f7c3f0879d0bf205640ab89e081671e7c1e584ee80931bec71080492376096a024c6fb1c4202cc02482a28167142415183270c3618642bc88bd10d21ef43dd86df06361edc42388b1115e12ac57480190a9a20543b281c904061e5c19482e90c2a10e42b34049864e186c30c87bd0f761b7c284831b0fae1fbc3f387ed040600640d180b3139a28040248f6d016e19ec19484bb0ed2130439f40b38c3615fc18d8c65136626f430a8e5d0b4242cc18785670166256c0aa81e30879012637d83270c3618642bf8e210f7a1b7c28480490e0e23c48e989bf132e17d485984290ace0c5c38240498fce080c30d8509139a15fc2e4810714021fb43eb86df0e7e08f4024803085d3186c28489cd1eda12ec33d86df064e186405b8a010636253c3eb8f590e7e068c26041c9917a21a474382e915d2072442180188c2b26cc1e284f50be917ee25d849d11590f164d989bd21660c5c47440d981b221720a1c38f1062050a12ac8c724a1050e3f388470efa050c7dd825501fa096426283c4871f232460380490f6e210a075c6f70dea0c741c78dcd204a03aa1e2c0451a650aa65bd82bd15162db2100ca111366209441187b3078a17ea088c2ef0551019603286551441019640580650f962b02065c7091099024e049820701962144470837f11ae2324423842f040e07bc2d788a7106a337c00c8377164a06e466840cb8c36024c0658b4b168629c459f8465119d032e51a89ef1456315c5168c6501262d0c30d91bb1d6a2cf459f82010c3239741ca8615161d024e465842f0ec6024c92887d70222081c42388351de211040ec86950a3e2d2c03380ca8ec723dc465842f0222235c2878b250a3e019c59d8831040e29c430d8019167e0b3c45387ef060a15fc33588bf161e337c4298a2d1456315c1b685c90b8e042425c8763168e400418b888a91ef232c217811111ae143c5928831040e1dac5a3814308823df2287c393061a288c287847091c30dfc100c8c915d210bc42388d70d3a09440de837306ee11c441a8201061a301c12e48d7908e10bc464820714e2186c04b87ed119a22c4928866b0a9a155c59f883110d22d0c5a588cf109a21443b2881d061a1d64045876b168d) (ReplayFast.packedGroup 6 0x1bac07742d38476006215cc573122105f63c588dd061a076469c8a1a82871f5c0f440ef8dda175a04fc8dd0616204c7088cfb03ba1b62024c773125d0106020856102fa0124077809f0c36080c3728142853b0b8c90f904e848f18642bc90ea844f28dc103410d908e232441888390de21bcc2ae8c1504ba04320bec5090082158430d854d0082158402481f708ce0af43df87c101de027c30d8327057a187410186e5063628744a38a3d13d225a443f80c50bee05f427981ed0d55050e193825b0c3215e410182a30a1211848e9920913da270c65b84bd0a21027e02481f70dde01042b088450f6e027c3b9908f0e5a1f9c3948bfb099a2b2440c827524510436022837c813f01040a1856080830124077804104b6089c0868207048e07dc28487b7013e0a8c2bb88f1079a26fa123c3270f6e185c3168619057a21ac70d410d809203bc02082d30ace096c193831b054614242bb810d079a27a4123829d0a8e1aac33a82b8848f1edc12343cd98b21e6c50e42d380ba0124113817503ed0a76193831b0546142453542958f161a9c40f8bc1102e0bd417783d707b205a441c86c2848f185c316898d0579089e077804104b6080c372846114a20f32020c04903ee1edc14e80410ace03ec8718203057a089c02c82070016117a113c899206e20e441b853f048e0b4a020c04903ee03ec02041f9a11e1dcc11381f9248601d40b183d680830a7415e804903ee03bc19387b7040615b421e858b0546142414a8041063e0b4a14accdb149e28446538a511ce61efc3e081f706361edc1038f7b1242309c52c8909129a26a448389d5052a1dc4121c6e51c7245dc121800e852b160c66d8a5513de29447398a4f0dca0c6c43b823f122633d41cc8295097a23b410244498de63c3a21ec52704050f2637884ad0e510a7602481f701de0c9c3db829d07fa44dc324866f01f6132c101429d809207dc1e484950ace01240fb88990f6e152c2c583c710d622542068ac70822112481b84b50b7a10f408c908722960a722a5c0ef0a4f0c9c33784cb8a9a309a24ac567009207dc33188990be640da1e4c0fb04050676327819c875b05bc1f042f180ce159a15cc4251369043628a851b0a321cec6a988f081df2094411804903ee0c9c18d80ef02320eb412d82b90ace0c641888207021a0af43e087bf0c5a0bc415185090c2a27344f58a4f0886041c69983c90ac10bc615e825b0c361584193862d0622081c1ca83190232209441191ff092a27344f58e41093606fe41282a30a1206fc2e4410d8ace0c441038395062e0c6412d8119064e0c6c20691b117aa152c06a8229026e11d43fb89230546142408680c109fa193443584aa821b209430c8e5d137e315c4cb90a50bee06b408642b9875a096c077804903ee0c9c3db82f10c36158415c82bd0c5a0a8c1ca849519b6080c03588490dde1e4224ac825104629445278efd194e47fc2d1887f0672081a15cc6a705710bc63db82f1064e0eb412d861901de14241518119104a208c18d82bd00ce158416f89cd13d6293c05b90a50793109424d8b030c010eb6077804903ee1edc1cc40418c8e192c03a82310c060a846df804101190e3e33788088327467c19040ef904a208c187804903ee1edc1e482bd075a064c1c580ef0c2e091c309825b071e186c7418561040647fc22fca4f079b142466c424787163f342d5843f0a4e091c87182a7854e014c1c586f10cfe18440f3845f09ca156426540ef87160af418787b7079a03bc41b838f1f9a04047df843e871f20dc19782bd040a0c9c18d825b054614241758495071e1dcc2b08a8f101227ac6ac449595a61edc41b8c9500a620b40c280cd09521e246bd40ef8f6e0c3c1e6838b10460c6c02c805305a6096c5698495087e407c0bb8cb303ce2f8452c856701de26fc18b847512091256175878908c715bc4d242d387160b4a1e6c38b064e1874316825b0b160b4e7e6843f096a09ae2de867f21c5064e1d683c9057a208c187804903ee0c9c10383110ace019c2118561032609ac30e862d04b6162c15d8bd300760f84307824709da0a3433582030ada392c66c426b83260f2410383110ace019c2b083ad057a0814412804903ee0c9c1e6826b1bc2096c2c582bb152e2f4c30783e3048e19ac2b68e988577162c561426b864e0c6c4df8c651dfa31644f58a431bb20d7c284889c83270f2410383110ace019c2b08423075a0af41028825061e01240fb832706361edc30b82bb04b643d44df89c518ca3bf462c8cbf13d6290c24d8dd910fe05441af83e306620cdc52c889f152e0f643b781931b160b3c16e82d30cd2203c00d852b06521cc43b2826a8577185c10383110ace081418783270f6e0f3421186470c963e545e9807507b20aec150804102dd0f362b0831506260c4415e87c1104a0c6c337846309e217d44d989eb149e376424d8bcb11410eb641883c9009207dc24a8207075a0f3224ac831057a1f041028825009207dc193831b0f6e0c4418983150ace019c35385610c3a19bc23184f10bea276477e8de121c6096a231c2bd104a153c1f88a3d22a6118a1e6c04903ee0c3c1c5835b0452079c1e482bd06360f342b38319062e12540bb80ef14b211d43c9449590621d421e6c83119661d421e4c30f009207dc3db82f10ace0c44103840d079243dc117c8291062))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb24145433d92e6444a15fccfd194e0cf20edcc7703b60fec15f42f388222012150c8c9061a424c7cd8778814328ac62c866f0c3a028214fc86905fd071619783830115067e653852910f62d2a0c0c2a3070a2c520aec06716b9055e31281570772168208ec3811fde081a081c6a702de183a064c7730dde021e42487268093104c0c040419d9a063c11a401f880e159a00dca871209005e081801f0082237400b916b010e1edc02088dd002e225c71081d903be006c2b384cb009210bc21584510f122f02024c1df03ba165c024820707160c741ad843f0452079c8378fd920620b8a024c2030dca077c10288dd112e0af41f485c106520a8c2bb819e802f021c00f804111ba1edc30b80490c86314c32b86590af20c2c0ae81c503b2077c3648205023a1fac150846b06fe0e4c1c58329040e03843c481f7042a1c0418783110ace28c46fc80170cbe008414f825d01923bfa150c1d90fd6080c372851f0fae077c2b085970832108c215844d0ace0a84103831d23622f546d3822b087e467c56d8829155e0de2150c5790622344433e82a2838b01040248c530616190c2bc8617010e23742378e3708e6108c2448207072a159c17982050406038437291b32439057646e881f1f361b240e240498c2e021c02088dd0f6e388415e815d05e61bbc3b980490bfe12242b081d908de11b4185837f072a0e2c1138205040e0384151867d1bc628dc62689bf0ace12e44cb83251cc642cc0aa8366844f1904322807482bb080c15e8e21010e007c02088dd0f6e15cc3c485c103d21a2440f820500a60c1415181d30d8e057424487f508da186c2b481a506fe089c2b3415d8d1208143eb87b70b8215cc37282bd0f7e1f0430b831b0a6623342ac8561036e0f6c24c81770c8a23c452c85bf0cfa26fc4988c5918ae265c452836d016e42cc432815c83a713a42ac8fec833f03841c088b4810f007c02088dd0f6e021c2b5819f05421b54710844708ba2b1c69e81d323b21554298419f8f6e0104043819f07b61e244a08e2087b715ac46e8f9b102a0c34185855900ea14ac0db42f3808215ac46e87b70fd2121440a87731c41021e00f80410f6e021c36d848b0dca080c179819f0ee6423c3e491f685e71dcc46e845f0bfd021e15181030aee021a081c25b00820bcc329810285e7096c020801f230106860ec87ea820701040328e20810f007c02088dd020615a40d28567010e081a081c01f00821edc0818207081a066480f8e2103420a8646e86d508ba24420d0c8dd0a5639ac3c48d3923e62052081c2a307c6007c02087b7010e159c7ca83fd1c42027c1948689040a006c07083810c2e14ac6f189c90f12320c2028730810f0cbc15183e30912007c02088dd0f6e0ecc18891b3137e25ac0818e21010e08140ef8395117e43ec1858019082e044c7bb81ca810f021c2c4878b0651040e1f188dd158e15c432b86d503be170410285890651007e02088dd0f6e007c710848b0206068446e889718a61af435c84850616156c0e2c48908dd06865638657111d040e28f8103040a21b42b3886b105220d40fb88dd054615fc0d084890a1e179c19481d9038e334c1bb820706fe0c448d9821512d60d0c73b83e3202e096a0d0c20510da159c46e856b0f1a156c186848506523fbc44b820707c646cc10a83810c0d040e436856710d620a441a866b11ba42b40ef83951de2081c43890fb0622006415188b706ee041c0fa409794b620c446e85730f120b8c40f875715c9007e3c487b700822374061801f012e35e400c40c38ad6156c40a409791ba1a5435081e8803f237437785ff1092040c0ec81c7193228e48e5851d0e55006e02088dd0f6e0c94211898d1c42006c35380c307b62a5c1ec8169003e01d4185829f0542249400c80c10ab61554305401f88460c9435380c307b22a5c46e80730ae2025c15285271ea6007a061c6a7131a019c21183251f2a149c06183e101ba15c446e837706fa115c22c82f303421b5204fc8dd0389006e3db898d1c42010400d8f95013e149e41582e2813f2634033832511ba027c8c4878b061a16ec5e042f3860a0bcc40d409f9f2a237404f83050f1234e204fcf950ae2263403388dd0a4e1b540ec845d013d149e7ca8423064a23740d08457199a2afc0e384cb8ee617fa0d0c5711a72206c3c687730fe9030e7ca857107f2108c19288dd012e0a940ff818f06fa116408b81c70da9025e18282ef1035006e02087b7131a38840618423064a006c54b83d9012e0c341858305154e3ab480e409788462374237846b03ba07641c9865f154e025c415901c803701043db898d1c42108c46e8829003611bc0ee81d9012e197c1eb82a10995025e21188dd08de07640ee809f1ff2025c192890105de0df41eb80210191027e46e80190f123e6a00dc82900821edc4c68e210186108c192830d06160c1400d8233054a423c1eb825d003f03741be401b8a4e077418288310186108c2a5801902c60f5c0d0801b003e1cac39785b3013d152e46e856b1902156c0f445278616132e41884ad85c601d2061c423064a23741c583f71966356c236846b06ba08c411481d9060a0a9457583d70d4e008406144958c82191492a88dd1f36207c21a860488cf2374348845f83b245aa21ec56b0d1a1b521edc6a702da1a441ed883b0c1d0f36878820481df) (ReplayFast.packedGroup 6 0x18641ca8d55040a44544ec4091833a0a8c2bf83270cde00141948215002e0c447ff91b3175a27344f989bf12d2377c388863d04061d940548acb04b604740488619048e07c43f087df01b635540ac860081532124151831b106220d43a082051eda3d440854091854615fc193903f04b500ce30d857f0aba46cc0e185010acd001600287c70f1638a4469830d1f360e4c244830308d620c46d68ac6800b00cc002830d072606545be8005061a0e4c0ca8561173602445d08767033a2e4c22888d3183202a42068e370fe229942448bc50f2e3e6a054c0a90afe02442b0830d11a604545a689bd03ea28b40838853069a0e143cb8b2305922f020cac8d310d23ad42178f690ab900863398a8b10a212e45158dd50eb100160198091000a0e4c44c830d11a606740108b95171a2da45bb919b0c320e7c2c787971a7a041c563834d1b022f0420c82c919360bac507409187260c343bf90d3060500860ce87970e6602a41c9802111320c344698091081a0c7471b819506062f145118bc081230c0c399883510520242181c8d306062b1c3e691e7111d0c0e469893e833b21ac469819c81530e4c1fe84231b0100160198acb106220d48938c1910d620a41c9830d14ce00843248091168e2ddc5ac919b0afe46cc81d8a2b000a1a5a048c89901222dcc5ba90a10c75024660c88990afe02447e08e8520061d9c29340918cfa15fc0488b4520762d5a048c57f0ece3cec542857116a90086321825b09160c34469825f0726008410180a90efe289c8698091060617ac011842d1cf611aa010c393054615dc18688d30e661f6401085090f2e34f45638d8108e6106421184891a22159c7cd8311178a29941034643959621b42b388351062122c1c991270042192410383110c8519265658835061a234c20691af091e1f3436046438ada0a8c435867d0afe0c344698d1122de1e5c69e463b8ece3cea315c86d07fa078a1e3c1d9085a11c20cec3c70f9e2f140ce8d928c3f10d42374105918221a4082461397162d9c3098b1a8c2b2e345b48b1d0c27186460d400180020042308c49b0d561abc4da805f107d182658983851679181e2538f050b79181666f808a89e719f469d879511490f3e188867d18ca33fc4bf89b31ffe24841e090650c421bb444685bf11d213cc3d58865079d138e4e98851145a33f4411831923be1fdc24e84e30f31180e59e8577167d17f62bc8f84867715fc83840278676009a1d3c5d7068e1bfc1d345f99c7a2da22fac6dd0ece21445158c59145a026c9058a770af61e3a036c62b00d9178e67f8c651cee03846f7455599fa15543b08c650dbe482c2f145f3807a26f22f1c86f137a0c5442e85a50676461a14bc4bb11161e8c14b87dd135a382a109c6df0f7a084a2eeccd91719133e62c842518ae31942bb8b0303e2099c4de8fe30f1e262418c83170c02133c4da811b0d65084e10987108aab38742aa45bb90d6352c8b6819c805b00bc015802d218229c22d9cccb14f916ae67e8c65137a3cd438a4589862a217479a87128b0b08542bc86df10a641c45168313062a33f463287610e260f0442e45718ece1f6433e8171097a12ec23f920306fe2a740838d3b03ea321418b831914a22bea23fca2d145628444de8c5917a2229420d841d08fd15665ba8fc114fd15563b08574878315e4312890287372cfc8018a7e80ff107420d876d0dbe15e41589071145a0c5c18c83c1136628442fe90b300fe11fc3ce84f50c4a0e6c281454b89721f5c7dd45439bd22d120e0c6df16cd03f642487d30eb203f426281c08a7b1a0429e85f4886f06d421b45338aee227c58184368a4f0c4453b44f78cd61ea2274c6910031138e430863a82070304081403d862600f2265c6ef0e8911fe18c83bf17e213d42798a0c88bf1d543d944599892115e53f889d0cde2dca228c66d0cde2df2187cc9b0d962dca0c7c85500e901266d3804915c6369a0b0c82d02020584125818e85eb13f4046407983be175403c42efa1e21e0445f42d5836a236a167c259031d0b363379008840320941e085f6823b096c2bc80170636250c4a28d11142a276420e87af0bba189416340418082080c3be857318a61f3c46886a880831ccc010c203089a081400b8573004204745e281dd19020624335825b054615dc6138017089a081408e8bc508221f1c3e691a9006623447d285670622081c2a1838b1a3a20a4020411d80660ca44688fef112e263404b811d040e0f8c2b382d503ed0086101844d0066014c194857311a21f6444c80170dca0c6c30b86430ca6314c4a084850cb2096c155830b0f9e1a842bc881f012e1d940fb82010d8e00843fa82cf05ea0bbc1668209181227cc62c8c0d17ee287446f8ebd0f5a48bc3ed830f08fe2bfc6fc8566804307dc12d85790fb2005c372831b0a66156427184991b3e3cbc6348475004227cc62c8c0d17ee402c75e922f15fe28c42b3420184b615e400b831b08de106415184230cfa159c4528d1106320c5c527817b09e20802226d0f103be0e54438442b99b60a8a1bac4231bf10cae011832b0846212412c837510820df2209c2bd04d22e42202c7b30f5e1f7c27b42838f2e0a0a191c3231fba02321f0c83b1fba04021edc6230e910ee63e282170e210de644e89f90d550bce311843c85930c345e288d305e50a2e02887970e42)) (q (ReplayFast.packedGroup 6 0x4cc302811d16360d3c586411d8c4615e451b8c1b16ae1db4593410d800a2e6437c8b2116ba0e140708311104d04160518328814b00145b6813316ce07045508b2906ca012c5a7405580aa15d2034c3fb0c3d01564288a2d19fe3194070806910de16944258054812f18dc42e40138026081c2b08097014723741868393078e17aa04bc0050916096c1518577040a03840fb82bd06362374029832907021df42b98097103a20541858305179e1f54082852d02d6159c91984b9064a108c00c82810081025e46e87330fae1fac21681d9012e1a448b58e53044d025e0708381042a19f489f8623137e1bf46268bf706260c5448d8bf880831a9c0b684671e5a089a009c005003e1814009809700822d9c59481c113462db204bc005174e2e6c59c821517cd010600f8605000a007c020809715122e645988b1b16ea2a0c81780e10aee3e248df8365145a28ac6c283e307de2d5c6328a1118ae33542ba832508461a9c1ec8cc31ba23004277914e812f001436f90fd166e43a44288f89145a0fbc2d58b0d00ab0424024d1bf06260c5442e4041800a15cc3be88dd0f6e04cc42191a5103e2e6435f8b3700320c2c2c2869103b2089c8b54013800a2d2c5a284d7167a2cfc30181330025007e3be88dd061a094c263839310ae0f1c3a98d4e802700145a58b0f14e2181459282b1237e2a0c7c48be70eda28b4515845319fa15d447c82e71e5d001600980050f8e025a002c013003e01240208fef2352369c41490ad000a1b445ea40418cb2369c4148835215a001405291b107160664244919f20de322c24287e92101007e00f80130ca6010456588330ca646a446a8897082200d2020c0a31789007e02a81f70916067412d8207000a0ca4009810d0ac2010400f83810799043628f8012803f15e400283290026010400f8105842a0c448d9896b1cee0f3202ac19d00260014082810d038a04dc08e8b39165210a414f85790d26015209bc1050026147c5cd411d820a001408681c50026047428f8b6e823b1db42c2810d81262d32084c0e1104d0416082844d0025041600980050c0a04145988b2516522c3436f857901c2209c2038692820b004c20380050c0a04145898b0f163641cc58841058026101c002860500a604145448b4516ce2d5c2bc80e1062201545ba867d079e27347b78fdf097204242e184990b4a055c4df89c9132e46cc64186210dd621dc1a34105800a18143b682b1145a28ac67e8c6519fe084c0168105167a2cec2bc8e1d20e22f4418c871f0c4a15d459f8a2b18ae1b7c33e836d09de11fa03fc67d00fe3932082c76d056228b467e821319fe1b7c10a85850e261c445a787bb062237fc82390490ba502a62be885c812319dc3ef90088107408c2aa40559e3630645d940218cde21445158c59084a326c30c8bdc8027234c00985bb081a0c748d88bd5071603540108055106220cc414886910da020c12d83d50ac20c9c2b386190af202443e382290462225c11787ff026e148429587c90b46125c7358765137e12e4101856d1f860a8a048c8d30b7615e430c8017000a0ca418d8bd50412122c05281f709121e44101856d0ed21974604408380260c741c5805510622f5420688d301061f1c11883a48107234c00985bb063a0e2c010805510da21a44148831236203540028091010502961c58bd5081a234c002839d08d60c2c766409187160c74002877d0e821e4443a8bc8810717f460c8f1b010611440488b9b16fa2a6459c8b5f16de2e8430c8a1f1cba17ec4df89c5132e2f444828bd70c7a084c2ba40919e7609a47b1408398322e2c5428b7316aa2e342b88b9280ab008446985bb1be6098c20a852f0cc1008620688d3235e3f3456640138026134c009819d00420a8c2bf8509040e234c3e38f990ace0c44193825b0c3201543b986ef1cd6041424c80a50ac209bc8e988f1115a107420d86eb0dda26fc4cb90b30a7a056c003405580420c9c009819d04b61864151857f040e234c3e38f990ace0c4400282030dca091c8e98789040a12641ca8aef0e5100ce101856d0dca0472010c01311a61f1c7cc80050042024c6dd40218026134c00281c50026015446987c71f3206742fe803310923dc43b986ef1cd6082408280a5106a008408a8b6f0c3231ac3a08b228043071479c8b5100422d3a019c05511a61f1c7cc819d000a00cc434842f04e23adc0868ac70a56020c2ca8bea80ab234c3e38f99033a00145978b73168646441c1857f0e862e3481c8f710ee61bbc7358b650412126405288350e82475458c89c9190639da019c1c500662ce408a8b6f174215e43a140339e722c9c7428b590ed63cea009c8d300260ff42118a31064a0dd402a862b072a03746c5837d047611bc0ff90c48027067401988d3000a0244434842f108e004c8dd894f0126157460385fd0fae1fb40e281a318323c6c44388530c2618545168a3314561ab44de8be318ae465c34983151a8e3eb461584c081230014054809117362df45a687231672045419d40a997162cbc5b98b43232240a2048c00508a240dc5ab8b3b164e2d440e282b10eda15fc22c8a2b23261f843ef8c5705aa2622019c8d3000a0ca410381f7002e122c048856110d210bc75a82a3180e00cc10189f31bbd02460ce832711a60a8c048856710da108c5188325159601540aa825b0c56) (ReplayFast.packedGroup 6 0x158410186dd04b60af418d882506220c4c18a8333066a0cc40c18769012e1f14637849d007a1e4c4c789ad11f625dc183804f000a0aac11383290ace0dfc15e88dd0846170442b830d08ce0e2421d84710a4607343eb86a7010224b409481071d8611ec41689010ab6182a040c7c5142629445fc922f222627fc1478081083e229204bc00504061b7415e8017012e290c441863710ba31ba04bc9f71dfa1c5404b85a283070014198833506660c5418988250dba096c15e8c71030621743e289270d3d060e002882506660cd415e86370b4627145eb8e7c80530014009800103ee080c36e825b040e0af40c180290f8a0fbc10b834312e225ac4b78bd7143a290c38a8599110500a60c18001002607dc12d802903e9067618683ab051500a6101876904b6081c00282bd03a6158410186dd06360a8c23085770e3229444de8a1d1256273450089bf16060a6c2df80290f1e1f94212889f0cd60b743448747040a17148814183800a0004009820303ee096c0fa876906521d942b986dd040e0af40c187c507de085c6198a4313ee25bc38a834b0932038410285df1e89060e00082070026080c0fb825b03ea1da4002831b057a07dc12d81ff00bf0c4c412805f02a218dc0718183033907fe0fb82030dba096c0028313062a21741888567104a0ca446e85c1061a108c1c987b7117e10ec23885ab040a141c0e6892b01c200a409841f5840e001e00381f683a70fc431b80e30a69060e1f886370306168a0e0c3ef042e2fd20cecd2d11d5060e4e48efd1906290c1a5870d1105001e00282a30aee158410186dd057a0c6c38c8157139a28045278b031c561dbc0038461143a290c4f98c3302a2262c2ba40078aee1b7418d8313062a222c00385cb0306127430082151dc2330a0c0c8df1c72307416e888a82af33f46328ca7241626f461981510b1100060008b3d002601245b38b69000a1d9c5b68a790d4a25d209bc88b0305012659e81810c1100de3b3884d14662f8c5158c59240a1f8c5168ca71866315c67f8a77180a2c0c18a888b12f6172c0c18601042a0e0c01b4001800a004c000861b183201245cc813307b6042600280930622019c5ab404980260004024810380ee3c6a024c001009204cc00980930c3615e43118c1b020604240c08853145a31941e089568213024c30d80770c0a161458641038126186c58e818100ee16145994049800a004c5cf8767000a000402485730026306430d8579118e024c3528b7b10a604dc51591ed23663d2c2b48b5c8093024c03b81c48003004c0ce80491736042478d87650ae62e5400085df038100060028b750aee2e6458d813f070a46fc5168a2b150631946538cff18ae330c08186e70dd20002081c0051732002c5ab8b1b16ea319466183850aee038472a86230c2e2a0c4de8313062a004423a847705b6172c33581070206092c23d410996ea00145cc8b95151215dc4268ca9145a31946538cff02121b9c37481571636060454187d100c2175c4cf8ce682af21345168cff194e32a42bb83851ace2a0c000c7d1000104260028577173221345158c5718b22c0c5198be3145a002c5ca8719151204240ab87e50a661cfa0abc57714ee0c54189884d145a035c3009052821300142bb8b9914ee0c54189884d14662f8c5ca83851ace2a0c00891a71a8d01260ce80490302177c2b980130212055c3b281c11e35009e516920b004d055e4278a2d19fa482c4ac815703a61b7401341d38bbe15cc5998797038301440e98856821301240ce810903030dfc0e2843121e2018c2e04109800a004c5cf86dd0ece2dec7ed8049033a480c5198be3000a1a940f984b90e9e04da024c19d00261a9402440558dba1f8c4bd4049800a01245d38a9917422c8c3b3838500a9012608481810ece2c745bb838510a215dc5168c65194e178c6618c3300910606654884d145a28cc5158cfd194e2f8c62c8c5712b230cc02a838503022c742bb8719160625ea02ac84d145a329c6198c651952482c013882110461b7414d8be900aa2c72013c84d145a329c6198cfd1952262c2ba886f14ee0c5442e8027149904260028a9516423f6c5cf8b7b070a03843b386dd2406042447a8a2d146628ac51a8313062a31945f18c5719ee38048bb8dd1093a24dc01e87f7127a23f40278917026106765a28b4d0026150c0ce8b4682ab0554426419d800a2d2c5388b3f0c06213438c8a2d146628ac6328ca717c6316462b8999160625ec3e291450b0d056e30b82f2821b15dc83085ad23a5004e086825b054615dc1038013002e122c00282bd21e2056c30b856707d206568d98a7282b72374878839500d6108c3f98842821b043459e800516da2d9c0e081331542007c59441578eda085410d8a2d19fa329c67f920b1866054489891730aea217442f411d90a228ac62b8c5916060dea086c11d02ae04320aac2df145904360aa8013021a21420aac005023a2dec37c8fdb02aa055e05181c482ab1a9400f8137800a2e6454a86bf166e3d84429858521fa41c451687bb0f7a0c4c67e8c6519fe264c38984bf0b3e062c61e411d802604745a28e2f003e2c9208ec005169604365168ca71c1e2a92009c0050026186c049827d021a0af412d8205002e159c31180e107d234d4441410d8026024c08686090149043630d88c704fa024c3a68579021a))) (q (q (ReplayFast.packedGroup 6 0xc2c51e8f4918b21f5c53f8b74818b00145cc8c410c2e187401b8b8a80bf00140998b98800f020400386bb000a2e9c1438b38800f0204000805f000e03143b2876d01c62cbc094cde71e99038e01b86171c2221ec1858a3d1e9231643eb8a7f165503162cb884f188228b430e8cfd0e2e2432003c005000e017e02f800502661afa02fc081000204cc002884f1456316402f80c5206e2e4433780db856a326a062c7b7015323743be80370ae61aa4708405f800a3d844278a2d19fa33fc0168a2b18b226cc28d805f206e2e440d8866f059a326c4128315084a19bc048879d11b1025e20c8f66811306240d0885681032d140218b250eda00144278a2d194e33f45a28a7116962c94040903716863a9404b8c4110fa18cc10988f8810300145a58001012e310402fc617006d01360c587111c5a0acc42c40378efa1744878886700a61fac1448f49060a0062013c00500cd001e37c88aa8003001401382bd04b60004193862d040e0c6c00388990c36019c2bc80170916159c1f48883147a25f44cb8509018a0b1c45c85f70a8233ac0ac82e10841001e0038027040600042b0825b040e07dc00286dd057a0c9c316831b0a120a8c2bb88e70e32430c4508425131208e45814007800a001c4248001004e15841bf82bd04b60c9c31682070086017455285671486333464281c8800f009c12d8001000a0af4193862d040e07dc01b82030dba001c002804f002e020415e4007800a0c6c15e81f7040e0c9c01b82030ac2013419486dd0c5a001c02f82a30aee31ec38391d280bf00141c9830d0f2e0af4316820703ee2094189831500be43d42d09023040a217402882ab0e41017e77e8a431549013636e862d225e08543b4915700be074c83185d30b7e25544f58a01149e23fc4b189b70356126c168815f0f1e073c026405f904a0c4c18a805f10ba3bd201bc005057a0c9c316820703ee00dc48780170ace0fa44418a43008625bc55b8328806f081c01b805b8652010e1c9805a806f07dc10a80050ac20af4193862d03ee0c6c00b848b154a290c51e8a4713ee3bf44b78c5913de1c5424e849f0c5a00dc1a3859d188d00de412803d1bc2408c49e89b903a2057a013c005004e0dfc01b8b3d16ce2db40e2804b00b62d3c5b4800b145a38f201bc005004e00041bf80371732462c5c58b45014a07141c28797061a016c58d8b95033a010c5cd88c908660a82021c00516ea2e2c5cc8a89231a238c2a3889d0e6e1cd48304037800a0004013837f008607141c28797061a016c01b88c9085e211c8e382ad07c639ec57b8b1d16421d9c1a240378002009c1bf8043038a016c044803717262e8405287670dba23cc53b4037804e000402181c5070a0dfc02d8037014a18b40a980a90ece38f46548a2d146628ac26f895717c631643e2809b12f502a6316830d0f2e2c745bb919b033a15dc5f489eb149e0de2052c62d066a0cc4686904a806f2a145c686dd134e00dc5b94089800a2e9c5cf87670dba38f45168a33145646747ed8b7b17c6316462b8e5f23263ffc71580839606262202dc5e9098d010e0028b4b168618b40218543109a28b404b88ee8087024c5a68043064a05cc6dd4043800a2d0c5a5862d14e2119459f880907a6321471781f1164a041c8964027804e029459e4027800a00040138b99231621445828a2c804f000406d8043004e186c60c805b02660f6c30d808300b700142bc8b9f17221d9c9018619145a33f46328c050ec20f0405485a0804f00144288a2d145628d46328ca719fe31644f7805b1866054404191630252009c3b38b8d1d662e841d78ea509be126c45d81ed01c2271c35a4027804e2142041c00510a228b4653815118663194411882506260c540ab885d0ece3acc2d0405b800a214451a89ef145631645198be3145a33fc67e8a95174e2e7c5c887670dba482c715805b0bea26f475f86790352137c43790670c5e15d202dc7670105010e00080db00b6186c4878579204e0014188919116ba010c09983391f11016e00080db10a228b46328ca719fe038c02d8c33011204a641086e3025102260028ca71d961524552405b81c6000439980db000a2e445d388511456315c62c8a2d233a3f6c5bd80890552109460289bd1cbe2c0c241805b049104a6370829b074d038e0008851145a329c06d8823104a0c44189831501c604a4619815110ba04cc2d54129800a0be45ae40e3800a036c04186bf0eda04cc1d78b2e81070014412882310a228b467f8c6519fa00b40ab80831721036e0028b4b168604cc1d74097800a325c5a5402980ee0ca2009c8dd0846170442b830d072636a43f983c700f62402000c005000207dc00982030dba096c10382bd0052186c3118017009e0206033856707d2220c2308a42809f001418882f08053004c000820304b6081c0fb85610052013c174800506fe1b7412d8207057a28744f980970772020204bc0050dba28744b582bd0ed20ca404b90ed0e160d241f183e911ba0c3423584230acd025e06a80e1040a177c028874f029e12e415181071991020600282bd04b61b7450e89bf053627cc4de8a0112aa081c04085a30c2e0dfc36e90f1040a0e0419487970b82215c18687b70fae1c447a38fac81031b7418d80e301c2036c1a085bf0e2623f44b1897910ba01341c4900b047e0bec136404f800a) (ReplayFast.packedGroup 6 0x1435f4189800a422a0c1c005152905ce00282bc82bf00145a5415d800a2c820acc00516d9054e0028b9e829700145c84129800a2e9a08dc005082d04260028b988207001459b40ff800a2d72071ce3b1d721b747528dcb1ef6185c2f085bf12be019c33586770cf2182c3c784ed24762fe416e91491425019e66c8ed9149e0b5c3ae40078dba0c4400583e914be28045278bf50fc638e47158e41041e2b9a001c00500062e640338133000e3064084861b16ea15fc4a28a4301c6040c30d8b750afe2eca071c00517323d345c54067800a000c5cc8b9b168a2a2400380671f8230642ac8a4f0266329c508854f154a08443d686270ba613d42f685f280cf019c46e80031736001c5ca80010c7e3c8433580c59dca2142048c9d1201102168d38f8e80cf00140018b8b17322e6c00380670eca3c6c1868851010a017e337805e810b000c0038b8b10a22d140028b9b17322e545158c59013628b46538f7b14222a247e08aa50266227444f80ab042219e407f8c8880cf000c5cd8007172a213c5158c591e7a000c0038b45000a2e645cd8fc10266402433c80908007001400380670006186c0428b9f018a2e32042c0050002165c001861b01261d9c4278a2d000e33f44ac80850dba038a042cca702663d344864003800a019c003808500061d9c36e884f145a33f4653895901ce046c0948b931ef6052c2ba8b7d0ef61c4443e814f841e054a0a5c7c30c623102094c767109e28b436e8cfd194e039c0038959145631645198be3000204a47bd91ab00a904a63b3884f145a165c48641258ece1b743f18fb3168633f465380e708ca3c9c02a8061035226ec4a9411b80ce2d0c0018767000e213c5168cfd12b2329c042811b0c662a9208dcb43169a1d9c36e884f145a33f465380e7145631645198be300aa19e480190088007021403380070002165c5a38ba1151a2e348cd8b7710a228b45158a3519de33f46538cff18b227bc7938ea5186610942e98575133a046c41088250b02241c1078003068623b4250849b10f21c5208dcc5718b22c0c0a54085800a019c0038085173d003e0028b9f0fc61e0c4a88725136242dc79e800f1c7102160028ba70ece213c5158c591722336c5bd4067810a001c049812500ee04cc08d8067076100fe1ca803e80cf001467e800b1bbe019c5934125810a01dc0428001000e024c0928a2d04ad04960028b37118e046c67e8ddf0f6e134208dc077000a2e7c59983f313fa320c8f7806716b103de25d803c81cf1f1443e82b30e21035e6538e750ece1b743f18fb312f6216c139408581ae04cc0038c190d4a00042cb80850ece31044278a2d145633f46538c5912b23024716887d05662ad4073890d1699039e3b3890d07350216042830d01ae001c0008597151a2d1c5d08b7710a228b451580f718b219f421280e681ef04cc3528ca7142224346198aa510fa1d9455a8f490a1a4732073cc190afe039c5168a4f109e29fc3b28af281cf04cc6538a11001630144de8c33154a153c18a86270235035e0028007173e1b743b38ba71696021412f884f146628ac5f18c591c5600145cf8ba7109e28ac62c8a3317c628b454a90b703e6402444f81b5110a26ac5bd87e30f0625445088a7f0486035a042c0e7000e1a94000859701ee021208dc57509e2257434c40f78266306478d8257154228b4536890c810b04cc0038f1b169a2d1c5928cbd109e45ec8048125145a28ac120823f19fa329c5088c591d3a276c43e8bf9113e0edc04240e7800a001c59b8b4b1e36095c5198a2b17c631640028b9f0dba2e9c3f18e2b216e402444f81b51cce262201bc5d10efa15cc01b80a91c220b2c162881d0fd607643ba40e3811215fc5bd4089800a0222062c1330251001e062800701c6379c30d81331e9a243c67140e3800e1f9c46385730b360bfc220825510623a7a062c005000e024c30d86f916f615fc4288089945646cc0ae4081800a2dea016c6a51219001e0168787000a00b40038b9315322e6c5d380810002165c59c86bb042a0ac45168cfd194e30cc7bd91310ba626740998e60800f0004003863f0112038a016c043000a000400380810b2e00b45cc8b31018a04cc0028b8b17322a245ba918d1f1e21447c48a2d145628d41f783f1194e33fc62c8c5713de21ec212863101ee15d438d89070b06247c70680e711da34242a2811b0b9902460028b99109e28b4653887d07de28ac62c8a11188218cc3188a8901220e441af820d191103de62b8c5916063354644402d81c6001c04087330002165c0a7813310a228b4653887d10f6062c6198a3513de28ac62b8c5919fa00b43b68a6d16562cbc07b8ea50aea26840ab871510421b848064157841e1bfc0a9c337120e26f2016c851145a329c43e887b031630cc67f8cfd005a054c59582152262139c730415390a228b4653887d10f630cc51a89ef1456315c62c8cfd01ee420c3878b2f10423a9468f8f8f16060b8444940f78316145c55a85d30ce6267416d80f6829f001407188511456315c62c8a2d19fe40dc0408f6116f6467444e84251142053c36f88aa829f001454a87bb0fbe06c4412808281c7000400380c58c7e00da02fca3513de28ac62c8a2d194e3d3430e87b706f1001e0218001000e2e6c02f8005173203143b280e302522e2a071c005173200dc30b8e1110f6)) (q (ReplayFast.packedGroup 6 0x213c5198a2b17c631640cf40db802a40dc4288a3314562f8c62c80db02a6040c04d876b000d036e0148015206e03f44288003075e036c0d741fd825e2c9206dc3d316ee28b4653862d10fe0f8c5158c59146a27bc24d8c6514662f8c06d86a70da62a9c0fe85a1025e43a20fec7b7145631645198be309321cc43b2800683ab28ac62c8a3317c603840e0c12f161906be4288a2b18b228cc5f19037164e04bc8f240fd96d200f607e8b28802b00a401e856104b60c9c0b9862d040600541d981a7802e15b43728e2513f6291451e8a1518b21ebc04d8cd905b219e44c44139a0be0b7a00ac30d064e05cc316820700061e2c2b3831107d2005429a820901c22bdc102403d805200f45d08b6f02522e4c1068b4d10a228b46328ca710fe2f94479900081a705640058b4e807b00a406983b3009621445168a33145631946538be318b2315c2d98139171a2d0c0a58b73134e05445418e5f1b46084480085330ba647ec01e415798ca188c6f182de827300a4069804b10a228b463285b3146a27bc5158c59194e108c062862d075e0f4c43f82b7167e0f8c1f880ab101e01840e6813881a700a40698851022e055c59e815f03470f4c59f415790a228ac62b8c590622016c0a9808103da056439c8266822f2d3c07f83d316a1034e5a1814b00b62d52033c85b183900a60148003040e019c81b8567064e15840b980170ada38ec0ab406784be080c1938561063605cc37d811707660a8c28480170ada336c3728a4f194e3dec055821101a616fc4ae8a090ee2019a069cf7b0156034a08bc203064e05cc2b3800b149e10aa014c0290006214408b8ba102522e4c54c8b7d167246dc3b586e50896055c0b2ca2d194e069c7a641578f1203b44158164822f21445158c59018a000c014903710a2045c5158c5914662f8c0ab819f971a04bc59741658f1212cc2c586a7147e401c41c86f10abe05bc553823307f20f7a0abc78909660c9421180db0abe1a9c07681fd09b1045e5158c5923ba3a1444e40db94563164337861d01b503f63b5884f146628ac5f18c59025d03160a981ed19b100a60148b4d16862cfc65e8f8e805300a4094815303da0312069c2110ae900a618680030f160e4c02d802908460c9406984b318522f7c428855f146a08b467b81d507a203f45c98b7d119e041635380ed10561bc4583816f243103b63538d3f05c631dc0b48bd281a70c9421183930f16076c22483c902023734076914b01a61ca40b284b50c1903f65158c59064a228421285dd17ba017c30b86a705760f2a014c02900b7002c63c402996aa2d7c7428f8f16a1001e60e8cd9086e38e2001c00300b6001c46380010052080c3a680fc8053000c02d81f30916081c00381f70052013c30d82150ed215347f2405b80b6001c000804301fb237401b407d920203f202dc0070002000c02d81f7040617443b483290eca158410381050ace004e19285d111ba170418683930846004c03e81fe820b15cc0b9800b149e237442b85c107261f5c44e889f0cd610643f986ce80f3108c0ef8079072a48c207ec30d0726122445f828306e611ac1e381171cf5016e0018561054600042cb8003040e0c6c00386a503ee05cc4868a4f002e070424580fd0cfa15fc3658a7f084a15b43ef805b00860ca410a8ee717ea3f944f983f106260c544cb84f111b103f600388dd0002165c001820706361a940fb8173121a293c00b81c1091618fc07e81050ace1a9c0218329042a3b9c5fa89f317ae0f8c5fb8a451b962ad428688070f65041646e89d100b503f610189d119b1016e103817307d23d0c0048104800f000c1938173000e186c30e8207002e122c027854d188d001e003800305460c9c10381f702e60c6c000805b01c6159c00b848b01fa294452789f7194e2844855821b18663a947bd86a707c601842ba899f02ae1c54000859708460c941ec828d08bd03f60018001064e15842848207000e016c07180171142109444e87d70fbe067c5218a45147a27dc50a89970832122c2b387650546081c0fb81730002165c02189890652068c0d7821506561c5407e861d1aa903f619286a717fe03f43d986f5051a0eb20cfc5610a1200040b9832701c6159c00b88a1083207dc6e58f4d0c2e162c353843880b70a8c2848561064e07dc0b9831b0b2e080c36e80170ada336c6818a51149e18c431989f7194e284410d8c3317f215d40308157133e4882003c003054614242b08327040e07dc0b98001000e038c2b3805b029f07dc103817305463ae4245831b04363a947bd8575033e294452789f7029e39f20cfc17303ee3a9410380171d720c6c7bd857513523d34353821b07c6122c450889d08320d7c0d18043064a2a5c195832907b205bc773828d08ea27cc5fb840481c7010c81b4007840e05cc18d8203000e0ecc00b856d19b638ec527858b0d4e329c0714007840e05cc2b387b9000d016e52189f71dce016a002c005033d08fe0028412847700144394239800a1992117c0050ccd08a60028528832300140c840bd800a02f209ec0050279086e002848c804b00140124217800a446a107c0051fb508360028f3683ff001421d41f5800a1be20f9c0051c4107c6002871c83db00148ce41d3800a42da0e8c0050f09073e0028548839300148f041b5800a3aca0d8c0051c0106ae002917c833b) (ReplayFast.packedGroup 6 0x4a42b9878900ca2dbc31187991836214c24c8b23145606dc3448c5709ed020e5d08b7d0afe04a446e806516de188c0418b2318361dac04b8b38810704a40328b6f0c461e242b98b7d0d1204ac2f38557167206dc3b584990f3100f60048061002a000c041815f007a2d1a06dcc65177244fa041c015001201840418003010219f403281590af2054c0c181d301b6040c3b5874310a605c45198a2b097a12ec5f18c5918ae24dc13088a481b7237404bc09f0b820c347ca81af18ed020e00a800300120184032803d151a2da406d8b76807b019446e83b3007a188c0418851145a28cc5158ca717c631646fe87b7028629fc0978b2a8107237404f85c1061a215c7ca87b718ee1f5c04b89fa807b0ecc025803c8013067c0048061002a000c0418129169a2d7c08a800b07d228b40948ba1012a15cc0328b6f16fa188c499885316461dac2ef81411671020e0308015021a29c40af8b471676020c59e8b3f0af2188c54188511c9a1c6451688c31945043600a80610006069c032805b0ae61e240b48617021905a68788168834f03fc53a8083169e2d4406dc0db10a10026004819f8ace000c00a8061040e05cc1f4831104061584032825b0c46005c2b680330dca17c2004c19f0c2e018400a80030ae61e24032800902be043607f83110252020433e815902a605a42ef86e5021900260308015000601942fe819f0c2e1bec0048b4d168e2cec59f8b3d0cfa2a0c726832d1516106c20e8719097612da004c1a7002a000c0cf861700c201943c488dd02d21a2433585e70186156c3db885710f628f462c8cd911422f340048b58835f077477b41a78252016c5af419f802a000c032806121e205a45a68b3f20060b0a0b4c16902522d7c5918a3716dd05a62fe81690622016c0c18153010205740ac81d30cfa03843729061116a251468884bd07ce0f944ec862110b505a65a88e85058504c646e864507f610f4169412b91ba027c7ca837080d318d427f406180c2005400188dd0ee61bbc2b988490f220b9400c81d90d221b54322822718ee1aa2030c13900c2080c2b08207033e0054001856d00d2096c19482a30aee1b9400b86fb0ae61e240d1820500a60384095892b139a28040b484e50972171c335813111bd05a635384b109523e545e986d302d2100c0b7413188460c943c488dd0d4e172c3a38107047a09941be813110560734171916b1f2a277c24a412b8aee1b946328a112002330c6f187ad06260c5428b8479002101860cf8139002a000c0308b4d17421bec03486e516721dac5be88f310a628b45198a2b146a31948008be318ae33dc189831522f230ac4798b7d02522dbc35281a31646483c0708cc30c6a04ac008868b05b501860cf8015000601844288a3314562f8c62c8b47076601a40fe4061833e04e400a80030df6069c546815316d22ddc2bb8a8310a228b45158c65194e284462c8c571cbe05441088b030aea01841bd84ef133e227c16c81a3163a330c60084a30dd61ed20d3c003002a067c03481a302720ecc01e86fb18f231945088851146628ac0ea8be318b204bc4288a2b18b200f45e68d89165643a43438685113e1694372898918020b643da41a391ba1a240ef90f10d1a1a4411382fd003101a604f878b00d23e543228c770929067e09c8003033e2e845a68b5f022a2dbc2b08129001628b43c483e911e61b944298a1d116a1dac4b580e11672303c591830d04122bda0cfc139002a067c103825b0ace05cc1f4831104060a8c00b85770dca118445a8a4301c222047078204833f04e400a86a50006067c0c1815f02a6056410780ff0622074c37291b3128626fc4b58a2b142a41f4429876b020617043db8c770f5e1eb4322829321e207c428684be833f000c63c8c65194e067c5388b3d168e2cec59f860310a226645158c5918ae2c0c660840f06f5067e00588dd10a228ac62c8e85033e227c04f830d0b820e4c20c81fe833f28b45198a2b00162f8c62c8b5902af04bc5934139802a020e032800280d30c3404f88dd1f2a0a5463b81dd087a01a2014c8dd087a12242384015802a05cc193802904b618b42b08207002e0a8c2848e250aee290c51e8a471dfa321462c89ef1bc62c0c2128610802b020c5a1814b150a00540148b6504f22dcc06dc15714590056041814b1686000c00a8851145a002c0cf8b548107036c0948003002a00a40ac88511456316462b8175206e02040f6820f1cbe347c212808281df03ec00140db8052036c4288a2d014231945b78a9902722d3206dc01501b600a44288a2d194e068c5b7820d169a23cc72a887f10f61efc19c82b701de26f20d1c851034e068c59e41a7800621445158c5718b228b465386a70ee61bbc42483250846069c43f83e3152e0f640b6923f0fd60cac00c8bfb099205ba0d3c62d039e29e47c786731a3e1f5c1af8bfb03663d6a0cfc423064a1a9c3b986ef0996030443a8a39072a03741718bd281b700a406d9037236e045c42840a18c3a28d467b8cef0cde028426f906b0722202206dc01502ea000a014c00301f600560148015206e036c2b0825b064e05cc31681a70405036e00a802901b62e845b7812917262a641068b4d167221443b58ca9145a28cc6208cad18ca32fc5f182b717ca112c800917914b216fc437886312c6444206dc015206e036c5c68b2f0ed6)))) (q (q (q (ReplayFast.packedGroup 6 0x316401e8cd8802300545a3800900060044045876b109a28ac62c820b002a2eec5a640158012000c1c281c500222c745918003038a004446e830d06fe005404f802d0452293c028cc1d083207fc2e0402d8846086200ac003070a07140088b1511ba000458d85970ece00b400a803d8cd619f431f8f20805b0e14534802d02b9005652782911139004646e830d227a0dc40ef8489016a15ac3c580010baa39c436c80631b4100260048207064e080c2b081730022329c508800b0ace005c2b6887d215648bc1f186a7100d00461518327242e1582004c00306fe00245a38015169a00445a28605061a00f43c58b0f167e2d0c7f3815f14e201448018cdb14a2295464289ef00ae0c94211806908860412034c00308461e2c5a181070246452c357819101d9015e001860519b6293c5088a511ce61b5c02b857f00d2192c3238c77046e01d2034c6e51852000c1bf830d007a1e2c5d58abb205a01b403484b909aa28bc3a3406d90621bc4255860f1fb2154c244914a80d312cc87187b718ee1eb488f80f080af336c52a89ef149e28445288c850dca1c6461385c90b8e374405c831702460a5c30e86ae80a32cfc5a18fe702be29c430182eb0c120f4c316884d1012283c6428e490e6e171a00acb4d00222d145a1800306fe1e2400a85e50966176472d8aef200e36ec36281fa802b2cfc7f3815f14e2000c1bf8603167a1c641e9862d109a20243b58efd190a2c948aa8e5d0b92171c16d851101aa041c39b89cb0d6100460af8a711c7a28b45198a2b146a33bc5f18c5913de0492004c003070a02240048b1516322c8c58e867300060dfc0e2830d007a0e14534815d0f16336c5288a4f12de321465382291ef60844055871b0ba6247c008857f002a15dc30440158d4e209419285970966157c10483bb01da0d2437883e302de2a5a008cc2701ee171a004c003038a02242f2800902522e845c98b6f042e23cc05286e5128a287452189bf10fe0cfc2d14009800602240e28057047a179437d800903da02040a5815302b203140e9820f14a229543728c271dfa39cc4f7874706260cd418a806d097600442d24009800607143d08057049602243bb82a5047a01442f2878b061a0dfc00483250846012c0ed8015015a27ac52780971b46115a00ac6a707b248647ca816d049e05ba004c0890df6000c1c28015151a2e345bb8b6923362d640da80a50a8e10940044015800600545008a4f01862a145b98b55134e2d9438c83e90dca30748d98a3d02a20844034885a8187026c0618cc11c821e0c60f8cdb16c21b9467a8cd90902430a061ccdb16a1005600a800b16aa47748da80a5184d02b663285b301b5025e228861d06f1022600181c5070a000405d815d163a2c6c09f86dd0ece28b409982be8107035c030c3ed04f500f612582228013002c52789eb1a2606a430840038012024c30d8027007a17f4001817306360a8c02780170ace096c00583e90c4627344998881040a290c51e85af1dfa25144cb866b11e21b942be847c800700f4004842f108e009c46480930c36000c03087e70dde1dcc3969105180e434c5fd839724820964335869d04a220cc41a90071de206f40e183770932133424380830a3a0da440a80ad152603543db8177050a030a030c0090c3600f42fe842f004e2324049800300c2054c07f83110dca26f43a189cd02060c341c9807708d611c409e81ab032e041c818860c80c3186c2fe802700c201dc01f80890622025c51b8b690e862ca204bcb1d0e862c32044cb59169e2c445938623019d020e0e48b4f162215e4732403d8012009c049861b01de00f40b982030546013c00b85670afe1b941f49058807b000c004809301de009c30d808302a603fc04083110afe1b9404480650c3602042bf81530dca25144ec89bd139a009c07f8183085e23240a5874310a619b41ac84430c7a00f40818737020e05741c9810b20622b3a041c00300ca00240498061804e186c4288a2d19fe002c10f8b5516a219b4467403d872a1e241cc84930fe604d200ac0d31679002600180150012237402d80c903b2028c0298573028a03cc01e842d012a21243b986ef05c6286c7ca830b00ea058c1b3825903f21ff41d4403d802a15cc00180090146016c029814501e604e4064842d03b22124030823b012e05dc2b9800300a605143b986ef107a165406680d1015a401c0e584990cd6030c01e80830acd030e2fe818302be03fc0408159020605740d88311206626fc50e83e5132e1bac37684f1111900f601e8b3d167e188c19640978006005400488dd0dde31dc15c830b0959020e1038205146e096a02dc8dd03be0e5487d805b012a10b408983c708da0534185819b00d6046a02dc8490ee61bbc3f5801909b62fec2b58259099220546e68c7701d2053201ec05b10a229d40418b4e801300f40048061002a000c09c800d84b61584103800d040a038404b400d8f1215cc46e820721e2003421386a1021a2052006c68921e2177c3c48573054615fc2b0867d11ba080c2f380170ada030c2ab84e10932003452788a5083204361ca87f2801b05cc12d862318ca329c00685a70672220204bc173227e26fc5fb857904060c6c00b856d0dca0c1c50e87ad07de0fc418987f88107036c516403d8012018400a8003007a2e845a68b7d010605f459c876b0afe) (ReplayFast.packedGroup 6 0xc74075874081270264699800101f236e41d1403d808e000201cc001007a069401c803d00f2024a03bc07700b5024e0a9809302121d9c9018a3317c6025c042c00111920e2c04c83f504ba2b6c0428350812f22a400040938002011c0818d330b5e1dac0838ec1017902460d280008073000401e81a50071022e0aa8b128073022c01c803d0002232402c838b01320fd412e87891da9022e0338039800200f401c8f1b008e22a201cc001007a069401c803d0266186c4298005945a329c002408987da2202042c00111920c741c58847085e0264722823d07ea34943eb8abf14c100e601c803c80fb039c47c4039800204cc30d831d071606940058f1b04ae2aa4516861d19fa329c7798b8a80170004699842f034a0e2c18e88c911523584005848f02c204ec01c407b859a052a01ec03d00f201c60008199071601643c4806700a601ec038840b0bde495c25484890986139203dc00100b2019c02987890332237463b843f03d20ae4258830518fa139203cc0770002016402d407780020c741c58fcd087e12d463b806721c615bc153406d80da01ce00088dd071601c40ee864524ae10f4244406d8002016403380530f12066446e8c77087e0ae40f4864109620c140b585310aa21fd2035c53105ea16f2034c06300b71e2403382eb00a6118c000806700a61e241c5901f087e34742f786f1095213ac08f805b0e51019e000838b0f120c7429f829c80c700041c5831d0b163f3463b843f096a191c135405b901a052200ac00d002900f601e810902a61d9c36e8081025203fc0c1805b041e214c5168a33145626f462c8c5717a21d9c5f183191606060202dc03d0212054c3b380810252213c5158c5900b6074c53f405b807a04240a98767109e28ac094805b0c7e054c3b388dd03a6024202dc12918b20312028c0010ba207aa01ec03d172a2e6c5ab8b75151201445b388510aee28b45158ca718b2015c660840f02390146000803d1736014402d85d100c61c0c78d406397362dd433e91a72011016e0068b750cfa2a245c5861d10a233bc4044051800200f45ba8b5717362e540288851145a28ac6538c591982043c001872513c6359402d8f1b00bb1744381405b80021a942cb838b0266495c620887d0a0e0fb431c405196ea2e6c0428b8a807b014402d8a8d17422ddc01e8b6910a22a0c2bb8a2d1456329c62c8cd51cea015c42d905d023900f6000838b063a3f3402e803d1e36123c0b08073006a21440508b8c80bb00041c5831d1f9a2ddc2c5803d1e36123c0398507006a21445c6919b145a28ac6778f8f1e4e329c62c8e75000610943ef8a62807b00f4000405b80021d9c01ec03d109d015e31b8fc880a300041c5831d16b21d9c13f404f801a45040c3913e800f1f8c0034049800208ac1108e11031d010e20c85da802728b45158c5914662f8c009403d87160c74248402d801a2e6c5c580158c3a0e3a009c01300023c6c67e8959194e0c741c5813318322a94008887d172a2e6c5c583ed07d61f8c318806680272d640ab8b5e80233cfc000400d865e0002004c41913f500167a68dfd16c9000e343904c8003002400280030146022c0008cdf0786081a000c0050012028c46e805b006e0002004c003000a21241bf8009011600340b98207064e0e0410280110c36009c3f3842f0b5e187400b8567129e0fa44188835110229bc521924113ee1d943b98ee703ed00460068003000a0024045820707020814424837f00221dcc0098567064a01ac82d88750fd237342648bfa802700340028009040e01742b04011801a158400180050012022c1038381040a0c9c0b9884906fe07dc22d821501c6159c03581fb20b61fa412c8dcd0dea13243ac87651cfa2ed40a7400d800a000c00481c50126000c0028009038a1814424837f206e2cec19281fb20b609646e686f50e8100260ba8042800b00240028093000601dc01f808b038a0f0a004c0090006001401380930c3600340e28173009e080c19380170ace187437283e911020a8c7f58a42801b000c1bf88c9085e009c18691c708e206ac0cb81ff0c1a002c7e288b28013000c0028847004e024c30d837f119210bc004817304060c9c00b856703ee18741f48881148627dc6ef8329061a471c23881ab032e07fc0058fc503c207bc0dc818c80170c3446485af08661e3434e4009800600140138093038a232418691c70356186c1bf842f08e2065c11c81ff0002211c1568101070a02ec3038301163a2c6c11481e101e61f5c5008a2d03720dba002c00306fe00240028207001608141c08329061a003404f878b0b82237463b81ff03ba122405a8472801b0024002800b040615840fb86dd0002081c001820511ba0e04194830d05460c6c0b9837f10ae17042e8879700261b5c18883e9001a01ec30b863f0fe615fc33e84190f4d0036001837f11ba0c341e3807c8017002400580050546080c103817300ca43c412d86170aee00342b383e9002e1b940ca400d8012002c0328005001a068a005c00911ba00142b0820702e6000403c85670016293c46e82ef0d121064335856d11490016004800306fe00545a68b470022181418688dd007a027c028800306fe181418688dd013e00b40af8a4f00ca170402487b718ee07fc00281dd02b6122201ec00911ba005459f8b4d168e00045a28e3d1456)) (q (ReplayFast.packedGroup 6 0x27bc04d808103da133c68f40098002011c78d831d025217646ed8e4503da0e842048ecd0086464a001c01f0012004c02f8053009a000c1bf80711e36006c5588a2d146628ac67e8ca717c631644ac808b070e2ccc5988083164d006e00081990ba2006c70886510812495c68e81e7091208942da920d0119006e00088dd1e4201440118fb70f62407c73481e6802700040268003015e17f40ef800911ba007c1bf8d8700ce43c43358f1b0c2e004c5d08a9916be2ce45be8b9b16de1b742fd80690146141c05c83ed07d60f142ba89cd003602dc4f9836a81731b744408307148628f44fb8c85132e2f444628e9d016e256a051c00103be407c11780f5029a0d8c08382091fbe43e43884069803e019c0124013800202bc0338f1b003e0094009404d803e00241bf800300ba017c038806100d20134039cb31070e2c6a034c00100ba01cc18e88dd060a0c2c02b822700ea45ac233845d003213ec26e91e906b90136000800d1e3601844268a2d19fa25645158c59194e319418e88dd0d4a007c1bf813310f621f40c583e3009a11ac7fd86350832227c60c80b91b12039c4de8bd1070e0c640724061800218fc2c585d100a216dc2dc84af1cd10176000819911ba077c87d80570daa1904113901f061602fa02bc68d09d100260008059000604cc004805717422e6c3b3802901962dba02bc00100b20c34099819911ba007c1bf802900261d947a480570fae017471e8b6714322dd202ecb6914322dda014c05d0001002600080030012016418e801f06fe00045d0850b17350026000801f06fe0164099806911ba215c2e087d70052185c00487f28053000442b87d70b82018406388dd0072148c01487f109121a3402ac0551052182a014c30d0052018406388dd07c6111c43e8a3d18b22274335860b105201542874057945a28ac6538c5910fa0f8c02b403980e600e2034c01f06fe02d2030c001061a077c21880290c82407a02fcb39070e2c8a02bc81d138211aa026c9591416013202ac00100e60c34014803909f613748f48c1308aa079a01ccc510001004e4268a2d146628ac67e8ca717c631644ac887b1bfa18a45a78b6701ae2da2001c003002601dc78d884d145a28cc5158a3519de33f45f18c5913de256401c84510c3a42ac00a86ab17422df45cd85150dba059201ccca717162d5403080a280270004001805900262e8454c8b9316fa2e6c36e84510afe38f40a3816480270004001805904be004c5c68b8b16aa2a145b986dd1c7a1d9c2bf867d14ee28cc51591930e322f4418c8be3083a106c09b40138002000c02c830d08a2187400980d10afe30640998aa5188e38ec8558a3d1d0a293c4cb8201061d004e5168cef00be33f400a876512b1000e001806900063c6c009884c8007000400f837f00b200e45c68b8b17262d545428b731c7a1d9c5168a331456329c5f18c591cea000c02a8057016a2d9201cc00100b2007c1bf803917422e6c5af8b7d0dba38f43b38a2d145633f46328ca71fee039c01e80b5164623cc10b8b6f23322f4406c8e5c8073000402c803d003e0dfc05a82eb0f2e00e40688673019a290c51e8a471dfa321462c89ef1c923d8c316899a81a32ddc71e8b74819b04cc5528e250bf2462a01cc00100b2007c1bf80b5019a28ac62c8a2d194e04cc01c8e2501362da2066cb59022e38f45ab40b580020c74247864702c20c343cb84af0b7a16dc05a835706a60a0c26a824b011a13f424b8831095502d60008161063a123c32384af0b7a0c8c27e84ab106220a45118497098611142448adf003102ce3c48ca081532cbc1c38b1881472e3406b8b92807304cc7fb8aa510fa0834316863107d6390453c80b2803f00e405a801f007205d407d80bd00b501fe0ba80fb00b5007e05180a902b2042409480ff0072033406881590306007c040807f020503462bc8109029619bc30c8851189228b464d86df136608044de40cd82b204240948183019a1a940fa8081041e21447658a2b062e316472f8003003e0674271886520ba1e3a066c15910a228b45158a3513de31640a581090252060c0fa808103da347c72f84ce816715d442d80b28153000401c80a9011e00dc1c580a5813e021e04380c9020100de46e8036810f00043be88490716027c05087fb0192014c80f808701a21e448a380a4815300e405480cd00020e2c04f823b05ee1fec064810101a102a62e080a8819b00042c5877d0716027c06680a10ff6032402983a3203e03448a3808c811318a404440d18002212476940cf83260002066c001063a13e424784fb095e158c3238530818f00040608221018d032642482ce818b0004377921e81871df43f585ff1e920624182830b00ea006429692328177000442b81a1192500de0008037011e1702051c0a3007202ec05ec00107161bbc06482e3080102ee46e801f006e04cc7c483e300021df418e838b10ea027c4248aaf06b611145128842817300045938b570eda3cfa05ac77d015b000418e87e7108a253c1c58d3314c220c483f81c71762164a051c0390146000418e8851145a329c055918900b502ae000809f05d61df418e838b10ea2124099887d07c602ac0298289179102ae2898000814b011422240a3807203ec29b80a18002027c3be831d071621d442480fb0a2632c429d8791046a0b040a4409f8002) (ReplayFast.packedGroup 6 0x6000804d0059000600180270096002409481d300d60094000801b80a6027400d400180060204041806901d202dc000803480d7002479d814a8097000c353804900061a9c018400982220022020c4270081011e353808305da015c307402f804a000c54b86d3013a47a435b808c805b21240128003002b020404e80f10846333435b89608013000c1d98015109a28b467e8ca702662a942d88591031600b4004802f0c4e2d9c0358b288013009400a802d00a600244268a2d194e2a9430b804708ce030a023c015001221345168ca7015500b60128009026616c44268a2d194e2a940c58cfd0b22000c04083b30efe01a40258047005e18d435380db055603448f4816d02de03643f586f519ca14e43ad84c9014e03da00ac009006e0024026813300060ecc42685b1145a33bc67e8ca70b222a940c580150012013400186a7009100563138015005a01ae10980da809b000c040802501061dfc03480f901d603a4186808f01da0134082843511ba075c1b340098222002201fc9ff17f100260048c190266000c1d9884d0b6228b467e8ca71422256455286270c5200fa02cc02500060ecc02c80fd16dd002600186a70012012200acb39002a2cba024c0810da61adc07840098006009c0048003009630640998003076621342d88a2d19fa329c5088959154a18dc31a803e805f21345168ca70c4600bc43d403f81b6039c1578b951736469c917402f8af2188c00183b3109a1cf474d8a2d056e00bc28c803e80130444099800300d2034c0048c190006020c426806b14562e545cd8c59231a3362018c003010601a405b80b1010200942118a9701ba00c413a846b08d2362c36680488223009c00140099c220022000c3e10001043e0c28000821b0874000410b8fe20002082c1bb00010036006880881ff163400040af815e000207ccab9000103de575800081eb079c00040f38642000204cc099000102c6058800081e314ec00040ef8cfe0002076ccb10001023e047800081d7123c00040e9986a0002072ca5d0001038e557800080df01bc00040e18d46000206dc00d11f103668e0800081af322c00040d387fe0002068c17900010336227800081972b4c00040bf801a239205cccb3000102de7e6800081533d0400040a59ab60002051cd33000102761c58000812b0c74000409386c20002046c3630001022e1ae800081070c7c000408187ee000203ec355000101ce118800080d30e34000406796521dac5b4405b965e1dac5c6402580ce009201fcc65194e013a012c0010006113c1d9803d025a0094094819d0b1a083c04081ed03a2464c5158c5918ae1492012c001001a000c01e805b089e0ecc04f858d1e3621345168cfd194e25640128aa5183200fc2d8405b807a016c0ce80010006113c0ac812d02520ecc04f858d041e02040f681530e320f7404e919303661f944c4405b8002000c01e844f013e163478d800d109e28b467e8959194e000c1d98133154a30647c4803fa31638b40c5807c800b188c2bc808911020f8c1f5803f06320c5c002885d20ae276201fc0011fca287410489bf235a0d8a002c3eb06320c5c1de84f11e65000e0008003034a01a4002801f80b603ec03b40058002000c0d2801f00d200140398003001e02a4000861b0c3a34cc0838aa51486321467784431c5e2caa002c067000201a4001861b000a067469985cf020e052c5e18080800b000c01f8003010601a430d801f004a022c05687650009022e001861b00d23c6c002408380d2000c03ac09300010016002884c80d700042d88ed70a0501a6001805f807a025a02ccb29070e2c4a028c001008e0c340ba877f011e04cc028901f091e05fc65881bb105e131455584a710021d7c272811104ee091444d836280a30004080856f095e20643eb8e3b0c8e01aa026c7e90aca2062023c24d0001000e0018047017a000c00f837f008e008c02880458192014c000884901860254216844524ae011425284c50b85011e001801f0046011c04f805e808f000c011804700b6000c011801f009a011c0018023003e0144054807305d6014c0008023109202ac1448a43088a321467781071c5e473c5944051813e000a023c003008e007a026c09f001d011e011837f0149008e7868000801f040c1c3815c801300040b085d103d62edc1258221006a0c2414140038002000c0a9801f001205741c3810300b2042436e8767061a04a407f818306fe003c2e088570f6e1f5c0c4802902b20204107804702e219f425d806f00ea141c02689cd1402293c0118d3a809b2844800922f0d060c6418b829302f62792023c6dd00861a143438013140234ac7d6823d050608247f28c0906320c5c4f98bf7052d004e67e8bd90025010e36e8eef097a12ec00989cd1402293c2e480239f5a30fc452401399fa28444de870f0f5a0c6418b833c801f00040018153003e00240ae83870206016408486dd0ece04a407f814b109a28b45198a2b14222f8c62c8e2b1c82003a004c00301fe007c1bf8001023204a40a98183008e019c08181090dba002405781df0d1243c402e81590102083c33586170bf6004c4e68a010cf602dc69d900b020e18040a681ad01aa3fc2009c00d18ca26cc4de8e5d21660c6418b8802801300040a981090dba011c78d81290306052c004815903a228b45158a3518b2))) (q (q (ReplayFast.packedGroup 5 0x2600080030ac20c9c004800d04b618b458486a70102000400180830406005c2b68aa5183a291420c8a150d1e0f62006c0090d4e03340408423152e075c02440098006001c0008567064e080c0fb86dd0ac2002412d862d001e0ca489782a30a1215dc473800d128a1c6472084251dfa321418c8317024207940df400f800200242b38001000e000c193825b0c5a080c0fb86dd0ac200f410282a30a1215dc473800d128a228462183b51d21002600085610406002400081f706521da404a809d064e0a8c0018011242d002604e80b4800f000418d400382e600060008007001e0132000c009001e000c00380010eca00940418849013a333443a80e2801f001c0018081006e0282004c00305f2001e001802700120004001800702a61dac0548102800f003c0008009000602a400e801f00ce188c2bc80530766214472a8a2d000e00ac06f8c65194e363443f802110f5007e001808100021d9401280830082007c63b80cf005e1254060816f008d007e0ee8130803b00240078001000602a403380530766016c428862d145a28d40038c65194e33dc835887f10f60adc3db802f003a363428c804e803b000c04080830d4e0074079809302de01cc068401d80060204012808323d2007c00e80a4805f1bc4059401f80021d94001808301aa01f42d484990abd003e00480030152019400f400980023c6c00480030102009405c84230096042c407882911ba07840dc8ec28013000478d8003010603a407c8069020202dc01a800301f203a40408025084600c44078a231b160a941eb40018006009c0048001004a000c040809d0172012c07a80cb20de20a47ec8ccc8013000407d802f0012009400080030152003c094806503a601ea017c06300010026000802f009a00bc004800100a70dfc01280cb0006020c04080a9011602e4025906f10523f64087402f80120dfc0008003010602e40408c77011603bc8714009805e0024000804d8ee6031400180810dde0094041809d084603d406591e906cd00be00480fb0001002600180090b2e00bc353804b80060204012850501e900be012884f146a33dc1e88a2d194e319400183b30c4615e48a08155188236348df80218a3202fa004c003000202a402c806500ed001e5158c5914662f8c012800307662c8c0e08b1c8003000c0138007004a0004001808300120084424809d199a032407140218006020405d4009801204a4012815d0002056400183b30296074451a89ef005e08fc33780210c32049a017c001000e000c353800301020be401740078012054c00481090dba04a400183b303a228cc5158be318b2001a016c4230215) (ReplayFast.packedGroup 4 0x204353801300220c9a00cc0010ada1582007c001001a080c2b0856d002e159c007832700da0022009c0010006020c12d862d1c4a27ec5228419142a348a007c001000e000c372825b0c5a38944fd8a45147a285462c87af01360a641df88650af6311a006c0630013003446e80090026003c07f8081013a02e400c882901ca059c66640198102027421180ff0da62a5c235846d0d6e47a40864013810223740164009800200242b08567001e004c19482a30cfa00040038003040607dc3b4825b0af2188c36e8561002e00cc2b688b906320c5c4f98a3d118a3eac044885c8027000400380030012003c12d85790c46159c006820303ee1b742b082a30cfa04cc42b87d70bf600cc45c8319062e26fc51e87a30536220404483eb0ba5003e006800f015e006a007c029001b000c000800903ee1584193861d0cde000400185610ada340a004c009001a003c008c6a70102020c46e809d152e01740f191e901b1003e00380010006159c006825b0012080c0fb86dd0ac2027400b856d001e0ca43b482a30aee010c343868500262804527900b1c72351c4a484c113560c642308c69142600fa007c09d00ba031c2e0800f0072148c0088a23069a037401d401191ba027418683c700ba031c02b80550031003e2e0809d00ba01bc113400d80c2)) (q (ReplayFast.packedGroup 3 0x290c523820513de0a8c2848d58800f001407d800b000e00143f3809714c2028c04c809d038e09646f580d68017002c0028849000e008c00a400b801600dc002400b8016001c002809d010d002e0008003000a0c9c2b0806900a1002600081f2800f027c002c009012201e40048091000207dc10180090dca002c12d800d06521da401380010006001c28482a3002e186c2b3809d0146001408389cf1485003602f80088017000410181f700160ca43b485090546002430d80a300ea02140838a0712ce3f7a005c00b0013000c000800d0012158400b856d1c7601c4193400d8002003400785610406006400b80010dca) (ReplayFast.packedGroup 2 0xc00280bd0001000e002807f00030004004800b000a1df400180ad0ac1000e0018001000e096c311887b147a31645218c85013a001442480951b0a035415180231ede13cc070854a8017001404e800b00ba008c022400b80060004003825b064e18b400280ab013e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457881 : (runProg 6 (evenMask 217) (s2457881,get4 s2457881 0) p2457881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h53 h58 h59 h61 h64 h91 h96 h100 h107 h120 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457881 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2893 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z832 65),Z3786,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1513,Z2304⟩,⟨⟨(R u7 Z296 7),(R (R Z3182 u61 61) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z3921,Z998,Z998⟩,(R u1 Z1655 1),Z2396⟩,⟨⟨Z471,Z3372,Z471,Z471⟩,⟨(R u96 Z1194 96),Z4009,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R (R Z1901 u69 69) u117 117),Z2547⟩,⟨⟨(R u6 Z644 6),Z3593,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1389,Z4133,Z1389,Z1389⟩,(R u57 Z2078 57),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2926 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z3837,Z873,Z873⟩,(R (R Z1559 u27 27) u32 32),Z2334⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z3941,Z1035,Z1035⟩,(R Z1715 u36 36),(R Z2433 u107 107)⟩,⟨⟨Z532,Z3422,Z532,Z532⟩,⟨(R u121 Z1251 121),Z4030,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1940 70),Z2579⟩,⟨⟨Z682,Z3642,Z682,Z682⟩,⟨(R u96 Z1413 96),Z4157,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R (R Z2138 u44 44) u58 58),(R u53 Z2706 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z3027 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3875,Z905,Z905⟩,(R u91 Z1579 91),Z2357⟩,⟨⟨(R u65 Z396 65),(R u96 Z3294 96),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z3963,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1769 u36 36),Z2468⟩,⟨⟨Z566,Z3473,Z566,Z566⟩,⟨Z1283,Z4054,Z1283,Z1283⟩,(R u7 Z1974 7),Z2617⟩,⟨⟨(R u71 Z726 71),Z3708,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1440,Z2181,(R u53 Z2762 53)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3100 u122 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z3899,Z954,Z954⟩,(R u96 Z1629 96),Z2377⟩,⟨⟨Z437,Z3318,Z437,Z437⟩,⟨(R u7 Z1130 7),Z3983,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1846 100),(R u57 Z2496 57)⟩,⟨⟨Z607,Z3545,Z607,Z607⟩,⟨(R Z1320 u122 122),(R Z4113 u107 107),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R (R Z2034 u36 36) u56 56),Z2645⟩,⟨⟨Z787,Z3746,Z787,Z787⟩,Z1480,Z2268,(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2898 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,Z3794,Z845,Z845⟩,(R u96 Z1518 96),Z2318⟩,⟨⟨(R u71 Z302 71),Z3194,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z3925,Z1002,Z1002⟩,(R u65 Z1673 65),Z2404⟩,⟨⟨Z478,Z3378,Z478,Z478⟩,⟨(R u120 Z1202 120),Z4013,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1909 6),Z2554⟩,⟨⟨(R u6 Z651 6),Z3598,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1400 u27 27) u32 32),Z4139,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,Z2086,(R u120 (R u100 Z2685 100) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2935 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3854,Z880,Z880⟩,(R u96 Z1564 96),Z2339⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3245,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1056 u69 69) u117 117),Z3945,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u100 Z1722 100),Z2450⟩,⟨⟨(R Z549 u44 44),Z3428,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4037,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1947 70),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z694 7),Z3661,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,(R (R Z2143 u44 44) u58 58),(R u53 Z2713 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 (R u91 Z3040 91) 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z3879,Z925,Z925⟩,(R u96 Z1617 96),Z2361⟩,⟨⟨(R u65 Z405 65),(R u120 (R u96 Z3299 96) 120),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z3967,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1784,Z2476⟩,⟨⟨Z574,Z3491,Z574,Z574⟩,⟨(R Z1294 u58 58),Z4060,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1979,Z2621⟩,⟨⟨(R u71 Z732 71),Z3715,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1451 u61 61),(R (R Z2193 u44 44) u59 59),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z3132 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z972,Z3903,Z972,Z972⟩,(R u96 Z1634 96),Z2381⟩,⟨⟨Z448,Z3323,Z448,Z448⟩,⟨(R u71 Z1146 71),Z3993,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1850 100),(R u57 Z2503 57)⟩,⟨⟨Z616,Z3560,Z616,Z616⟩,⟨(R u91 Z1356 91),Z4117,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u120 (R u100 Z2043 100) 120),Z2651⟩,⟨⟨(R u1 Z800 1),Z3758,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,Z2278,(R u120 Z2838 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2903 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3803,Z856,Z856⟩,(R u96 Z1523 96),Z2326⟩,⟨⟨(R u71 Z310 71),(R Z3206 u122 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1009,Z3933,Z1009,Z1009⟩,(R u65 Z1681 65),Z2412⟩,⟨⟨(R u91 Z503 91),Z3385,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u57 Z1223 57),Z4018,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1918 6),(R Z2563 u58 58)⟩,⟨⟨(R u70 Z667 70),Z3610,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1405 91),Z4145,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u121 Z2107 121),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z2939 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z3861,Z889,Z889⟩,(R u96 Z1569 96),Z2343⟩,⟨⟨(R u1 Z373 1),Z3259,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z3951,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1731 100),(R Z2459 u64 64)⟩,⟨⟨(R Z553 u44 44),Z3441,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1270,Z4041,Z1270,Z1270⟩,Z1952,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3670,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,Z2156,(R (R u53 Z2724 53) u61 61)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z931,Z3883,Z931,Z931⟩,(R u96 Z1621 96),Z2366⟩,⟨⟨(R u65 Z412 65),(R u120 Z3304 120),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1116 7),Z3975,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1832 100),Z2483⟩,⟨⟨Z578,Z3501,Z578,Z578⟩,⟨Z1306,(R Z4080 u107 107),Z1306,Z1306⟩,(R u71 Z1997 71),Z2630⟩,⟨⟨(R Z760 u32 32),Z3721,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1457,(R u100 Z2260 100),Z2796⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z3144 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z976,Z3907,Z976,Z976⟩,(R u96 Z1638 96),Z2387⟩,⟨⟨Z454,Z3333,Z454,Z454⟩,⟨(R u71 Z1153 71),Z3997,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u53 Z1860 53),(R u121 Z2522 121)⟩,⟨⟨(R Z627 u69 69),Z3568,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1368 91),(R Z4123 u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u120 Z2051 120),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R u1 Z808 1),Z3763,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1500,Z2287,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2908 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3823,Z866,Z866⟩,Z1534,Z2330⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3211,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u53 Z1022 53),Z3937,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1693,Z2424⟩,⟨⟨Z527,Z3412,Z527,Z527⟩,⟨(R u57 Z1235 57),Z4024,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1924 6),Z2568⟩,⟨⟨(R u70 Z674 70),Z3632,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u91 Z1409 91),Z4151,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2122,(R u100 Z2693 100)⟩⟩,⟨⟨⟨Z88,(R u121 Z2943 121),Z88,Z88⟩,⟨Z896,Z3866,Z896,Z896⟩,(R u91 Z1573 91),Z2351⟩,⟨⟨(R u1 Z382 1),Z3263,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),(R Z3959 u107 107),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2463⟩,⟨⟨Z558,Z3469,Z558,Z558⟩,⟨Z1275,Z4047,Z1275,Z1275⟩,(R u7 Z1967 7),Z2606⟩,⟨⟨(R u71 Z717 71),Z3691,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1431,(R Z2166 u122 122),(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3095,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z939 91),Z3895,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1625 96),Z2371⟩,⟨⟨Z425,(R u120 (R u96 Z3308 96) 120),Z425,Z425⟩,⟨(R u7 Z1124 7),Z3979,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1837 100),Z2487⟩,⟨⟨Z596,Z3512,Z596,Z596⟩,⟨Z1316,Z4084,Z1316,Z1316⟩,(R u71 Z2003 71),Z2641⟩,⟨⟨(R u96 Z775 96),Z3737,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1476,(R u100 Z2264 100),(R u53 Z2817 53)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3178,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z3917,Z981,Z981⟩,(R u1 Z1647 1),Z2392⟩,⟨⟨Z463,Z3341,Z463,Z463⟩,⟨Z1163,Z4001,Z1163,Z1163⟩,Z1879,(R Z2537 u117 117)⟩,⟨⟨(R u6 Z635 6),Z3582,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1372 91),(R Z4129 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u57 Z2070 57),Z2677⟩,⟨⟨(R u65 Z824 65),Z3780,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1509 96),(R Z2300 u61 61),(R u120 Z2887 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2894 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z834 65),Z3787,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1514,Z2305⟩,⟨⟨(R u7 Z297 7),(R (R Z3183 u58 58) u61 61),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z3922,Z999,Z999⟩,(R u1 Z1656 1),Z2398⟩,⟨⟨Z472,Z3373,Z472,Z472⟩,⟨(R u120 Z1196 120),Z4010,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R (R Z1902 u69 69) u117 117),Z2548⟩,⟨⟨(R u6 Z647 6),Z3594,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1390,Z4134,Z1390,Z1390⟩,(R u57 Z2080 57),Z2682⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2927 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3839,Z875,Z875⟩,(R u96 (R u91 Z1561 91) 96),Z2335⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z3942,Z1041,Z1041⟩,(R Z1716 u36 36),(R Z2434 u107 107)⟩,⟨⟨Z533,Z3424,Z533,Z533⟩,⟨(R u121 Z1252 121),Z4031,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1941 70),Z2580⟩,⟨⟨Z686,Z3644,Z686,Z686⟩,⟨(R u96 Z1414 96),Z4165,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R (R Z2140 u44 44) u58 58),(R u53 Z2707 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 (R u91 Z3029 91) 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z3876,Z911,Z911⟩,(R u96 Z1614 96),Z2358⟩,⟨⟨(R u65 Z399 65),(R u120 Z3295 120),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z3964,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1773 100),Z2470⟩,⟨⟨Z567,Z3479,Z567,Z567⟩,⟨(R Z1291 u58 58),Z4055,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1976 7),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z727 71),Z3710,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1442,Z2183,Z2770⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3101 u122 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z960,Z3900,Z960,Z960⟩,(R u96 Z1630 96),Z2378⟩,⟨⟨Z440,Z3319,Z440,Z440⟩,⟨(R u71 Z1139 71),Z3984,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1847 100),(R u57 Z2497 57)⟩,⟨⟨Z609,Z3546,Z609,Z609⟩,⟨(R Z1321 u122 122),Z4114,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u100 Z2038 100),Z2646⟩,⟨⟨Z792,Z3749,Z792,Z792⟩,Z1481,(R u100 Z2269 100),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2900 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3795,Z847,Z847⟩,(R u96 Z1519 96),Z2323⟩,⟨⟨(R u71 Z303 71),Z3198,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z3926,Z1003,Z1003⟩,(R u65 Z1675 65),Z2406⟩,⟨⟨Z481,Z3380,Z481,Z481⟩,⟨(R u120 (R u96 Z1204 96) 120),Z4014,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R u6 Z1912 6),Z2557⟩,⟨⟨(R u6 Z653 6),Z3602,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u96 (R u91 Z1402 91) 96),Z4140,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,(R u121 Z2096 121),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2936 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3858,Z882,Z882⟩,(R u96 (R u91 Z1565 91) 96),Z2340⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3247,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z3946,Z1057,Z1057⟩,Z1724,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3433,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1260 121),(R Z4038 u107 107),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1949 70),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z695 7),Z3663,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1418 96),Z2148,(R u53 Z2719 53)⟩⟩,⟨⟨⟨Z141,Z3052,Z141,Z141⟩,⟨(R u91 Z926 91),Z3880,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1618 96),Z2362⟩,⟨⟨(R u65 Z408 65),(R u96 Z3300 96),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1103 70),Z3968,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1798 u107 107),Z2477⟩,⟨⟨Z575,Z3495,Z575,Z575⟩,⟨(R Z1295 u58 58),Z4061,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1991 71),Z2623⟩,⟨⟨Z735,Z3716,Z735,Z735⟩,(R Z1452 u61 61),(R (R Z2194 u44 44) u59 59),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z3137 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z973,Z3904,Z973,Z973⟩,(R u96 Z1635 96),Z2382⟩,⟨⟨Z450,Z3327,Z450,Z450⟩,⟨(R u71 Z1148 71),Z3994,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1851 100),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z618,Z3563,Z618,Z618⟩,⟨(R u91 Z1360 91),Z4120,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u120 Z2045 120),Z2656⟩,⟨⟨(R u1 Z802 1),Z3759,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,Z2280,(R u120 Z2839 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2904 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3805,Z858,Z858⟩,Z1525,Z2327⟩,⟨⟨(R u71 Z311 71),(R Z3207 u122 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u53 Z1013 53),Z3934,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u65 Z1682 65),Z2416⟩,⟨⟨(R u91 Z506 91),Z3386,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u57 Z1225 57),Z4021,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1920 6),(R Z2565 u58 58)⟩,⟨⟨(R u70 Z668 70),Z3611,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u96 (R u91 Z1406 91) 96),Z4146,(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,(R u121 Z2109 121),(R u120 (R u100 Z2690 100) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z2940 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z3862,Z892,Z892⟩,(R u96 Z1570 96),Z2345⟩,⟨⟨(R u1 Z376 1),Z3260,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),Z3952,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1733 100),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z554,Z3443,Z554,Z554⟩,⟨Z1271,Z4042,Z1271,Z1271⟩,Z1958,Z2594⟩,⟨⟨(R u7 Z703 7),Z3684,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,Z2158,(R (R u53 Z2725 53) u61 61)⟩⟩,⟨⟨⟨Z188,(R (R (R Z3076 u44 44) u58 58) u59 59),Z188,Z188⟩,⟨(R u91 Z933 91),Z3884,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1622 96),Z2367⟩,⟨⟨Z417,(R u120 (R u96 Z3305 96) 120),Z417,Z417⟩,⟨(R u7 Z1118 7),Z3976,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1833 100),Z2484⟩,⟨⟨Z579,Z3505,Z579,Z579⟩,⟨Z1307,Z4081,Z1307,Z1307⟩,(R u71 Z1999 71),Z2632⟩,⟨⟨(R Z763 u32 32),Z3722,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1460,Z2261,Z2797⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z3150 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z977,Z3908,Z977,Z977⟩,(R u96 Z1639 96),Z2388⟩,⟨⟨Z457,Z3335,Z457,Z457⟩,⟨(R u71 Z1155 71),Z3998,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u53 Z1866 53),(R u121 Z2523 121)⟩,⟨⟨(R Z628 u69 69),Z3569,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1369 91),(R Z4124 u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u120 (R u100 Z2054 100) 120),(R u120 Z2674 120)⟩,⟨⟨(R u1 Z811 1),Z3775,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1502 u32 32),Z2289,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2909 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3830,Z868,Z868⟩,Z1549,Z2331⟩,⟨⟨Z315,Z3231,Z315,Z315⟩,⟨(R Z1025 u5 5),Z3938,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1698,(R Z2429 u107 107)⟩,⟨⟨Z528,Z3413,Z528,Z528⟩,⟨(R Z1237 u27 27),Z4025,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u6 Z1925 6),Z2570⟩,⟨⟨(R u70 Z676 70),Z3633,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u91 Z1410 91),Z4152,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2124,(R u53 Z2701 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z3868,Z897,Z897⟩,Z1575,Z2353⟩,⟨⟨(R u1 Z383 1),Z3291,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),(R Z3960 u107 107),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,Z2464⟩,⟨⟨Z560,Z3470,Z560,Z560⟩,⟨Z1277,Z4049,Z1277,Z1277⟩,(R u7 Z1968 7),Z2613⟩,⟨⟨(R u71 Z720 71),Z3696,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1433,(R Z2167 u122 122),(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3097,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u91 Z942 91),Z3896,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1626 96),Z2372⟩,⟨⟨Z431,(R u96 Z3309 96),Z431,Z431⟩,⟨(R u7 Z1126 7),Z3980,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1839 100),Z2488⟩,⟨⟨Z599,Z3515,Z599,Z599⟩,⟨(R Z1317 u122 122),Z4087,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2004 71),Z2642⟩,⟨⟨(R u96 Z777 96),Z3739,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1477,Z2265,(R u53 Z2818 53)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z3918,Z984,Z984⟩,(R u1 Z1649 1),Z2393⟩,⟨⟨Z466,Z3351,Z466,Z466⟩,⟨(R (R Z1187 u32 32) u56 56),Z4002,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1880,Z2541⟩,⟨⟨(R u6 Z638 6),Z3585,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1373 91),(R Z4130 u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u57 Z2072 57),(R u120 Z2678 120)⟩,⟨⟨(R u65 Z826 65),Z3782,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1510 96),(R Z2301 u61 61),(R u120 Z2888 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2895 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z837 65),Z3789,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1516,Z2306⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3186,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z3923,Z1000,Z1000⟩,(R u1 Z1659 1),Z2399⟩,⟨⟨Z473,Z3375,Z473,Z473⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4011,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R (R Z1904 u69 69) u117 117),Z2551⟩,⟨⟨(R u6 Z648 6),Z3595,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1391,Z4137,Z1391,Z1391⟩,(R u57 Z2081 57),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2928 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3840,Z876,Z876⟩,(R u96 Z1562 96),Z2336⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3943,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u100 Z1720 100),Z2435⟩,⟨⟨Z538,Z3425,Z538,Z538⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4032,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1944 70),Z2583⟩,⟨⟨(R u7 Z688 7),Z3645,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1415,Z4166,Z1415,Z1415⟩,(R (R Z2141 u44 44) u58 58),(R u53 Z2710 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z3036 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z919 u27 27),Z3877,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1615 96),Z2359⟩,⟨⟨(R u65 Z402 65),(R u96 Z3297 96),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1099 70),Z3965,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1775 100),Z2473⟩,⟨⟨Z569,Z3481,Z569,Z569⟩,⟨(R Z1292 u58 58),Z4056,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1977 7),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3712,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1445,Z2188,Z2771⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3102 u122 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z961,Z3901,Z961,Z961⟩,(R u96 Z1631 96),Z2379⟩,⟨⟨Z442,Z3320,Z442,Z442⟩,⟨(R u71 Z1142 71),Z3987,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1848 100),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z612,Z3550,Z612,Z612⟩,⟨(R u91 Z1349 91),Z4115,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u120 Z2040 120),Z2647⟩,⟨⟨(R u1 Z795 1),Z3756,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,(R Z2272 u107 107),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2901 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3799,Z849,Z849⟩,(R u96 Z1520 96),Z2324⟩,⟨⟨(R u71 Z308 71),Z3204,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z3927,Z1004,Z1004⟩,(R u65 Z1676 65),Z2410⟩,⟨⟨(R Z495 u27 27),Z3382,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4015,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,(R u6 Z1914 6),Z2560⟩,⟨⟨(R u70 Z661 70),Z3606,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1403 91),Z4141,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u121 Z2098 121),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2937 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3859,Z884,Z884⟩,(R u96 (R u91 Z1566 91) 96),Z2341⟩,⟨⟨Z368,Z3257,Z368,Z368⟩,⟨(R u6 Z1063 6),Z3947,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1727,(R Z2457 u44 44)⟩,⟨⟨(R Z551 u44 44),Z3434,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1261 121),Z4039,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1950 70),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3665,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1419 96),Z2152,(R (R u53 Z2721 53) u61 61)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z928,Z3881,Z928,Z928⟩,(R u96 Z1619 96),Z2363⟩,⟨⟨(R u65 Z409 65),(R u120 Z3301 120),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1105,Z3973,Z1105,Z1105⟩,(R u100 Z1826 100),Z2480⟩,⟨⟨Z576,Z3498,Z576,Z576⟩,⟨Z1296,Z4062,Z1296,Z1296⟩,(R u71 Z1993 71),Z2627⟩,⟨⟨Z739,Z3718,Z739,Z739⟩,(R Z1453 u61 61),(R (R Z2195 u44 44) u59 59),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z3138 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z974,Z3905,Z974,Z974⟩,(R u96 Z1636 96),Z2383⟩,⟨⟨Z451,Z3328,Z451,Z451⟩,⟨(R u71 Z1150 71),(R Z3995 u107 107),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z622,Z3564,Z622,Z622⟩,⟨(R u91 Z1365 91),Z4121,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u100 Z2048 100),Z2662⟩,⟨⟨(R u1 Z804 1),Z3760,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,Z2281,(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2906 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3806,Z860,Z860⟩,Z1526,Z2328⟩,⟨⟨(R u71 Z312 71),(R Z3209 u122 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u53 Z1017 53),Z3935,(R u53 Z1017 53),(R u53 Z1017 53)⟩,(R u65 Z1685 65),Z2418⟩,⟨⟨(R u91 Z512 91),Z3388,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u57 Z1226 57),(R Z4022 u107 107),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1921 6),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z670 70),Z3613,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u96 (R u91 Z1407 91) 96),Z4147,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,(R Z2112 u107 107),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z2941 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z3863,Z894,Z894⟩,(R u91 Z1571 91),Z2346⟩,⟨⟨(R u1 Z377 1),Z3261,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z3957,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z555,Z3445,Z555,Z555⟩,⟨Z1272,Z4045,Z1272,Z1272⟩,(R u7 Z1962 7),Z2595⟩,⟨⟨(R u7 Z706 7),Z3689,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1429,Z2161,(R (R u53 Z2726 53) u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z935 91),Z3885,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1623 96),Z2368⟩,⟨⟨Z421,(R u96 Z3306 96),Z421,Z421⟩,⟨(R u7 Z1120 7),Z3977,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1834 100),Z2485⟩,⟨⟨Z580,Z3509,Z580,Z580⟩,⟨Z1309,Z4082,Z1309,Z1309⟩,(R u71 Z2000 71),Z2633⟩,⟨⟨(R u96 Z768 96),Z3733,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1462,Z2262,(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3155 u117 117),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z3911,Z978,Z978⟩,Z1640,Z2389⟩,⟨⟨Z459,Z3337,Z459,Z459⟩,⟨(R u71 Z1156 71),Z3999,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u53 Z1869 53),(R u121 Z2528 121)⟩,⟨⟨(R Z630 u69 69),Z3570,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u91 Z1370 91),(R Z4125 u107 107),(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2064,Z2675⟩,⟨⟨Z814,Z3776,Z814,Z814⟩,(R Z1505 u32 32),(R Z2297 u61 61),(R Z2858 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2910 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z870,Z3833,Z870,Z870⟩,Z1550,Z2332⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1031,Z3939,Z1031,Z1031⟩,Z1701,(R Z2430 u107 107)⟩,⟨⟨Z529,Z3415,Z529,Z529⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4026,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u70 Z1935 70),Z2571⟩,⟨⟨(R u70 Z677 70),Z3635,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u91 Z1411 91),Z4155,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2126,(R u53 Z2703 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u121 Z2945 121) u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3873,Z898,Z898⟩,Z1576,Z2354⟩,⟨⟨(R u1 Z385 1),(R u120 Z3292 120),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1091 70),Z3961,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,Z2465⟩,⟨⟨Z563,Z3471,Z563,Z563⟩,⟨Z1280,Z4052,Z1280,Z1280⟩,(R u7 Z1971 7),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z721 71),Z3701,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1434,(R Z2168 u122 122),(R u53 Z2760 53)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3098,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z947,Z3897,Z947,Z947⟩,(R u96 Z1627 96),Z2374⟩,⟨⟨Z433,(R u120 (R u96 Z3310 96) 120),Z433,Z433⟩,⟨(R u7 Z1127 7),Z3981,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1841 100),(R u57 Z2490 57)⟩,⟨⟨(R Z601 u5 5),Z3517,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1318 u122 122),Z4088,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2005,Z2643⟩,⟨⟨(R u96 Z781 96),Z3741,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1478,(R u100 Z2266 100),(R u53 Z2819 53)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z986,(R Z3919 u107 107),Z986,Z986⟩,(R u1 Z1650 1),Z2394⟩,⟨⟨Z468,Z3352,Z468,Z468⟩,⟨(R u96 Z1191 96),Z4003,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1883,Z2544⟩,⟨⟨(R u6 Z641 6),Z3589,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u91 Z1374 91),(R Z4131 u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u57 Z2074 57),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u65 Z828 65),Z3783,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1511 96),(R Z2302 u61 61),(R u120 Z2889 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2896 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z840,Z3791,Z840,Z840⟩,Z1517,Z2309⟩,⟨⟨(R u71 Z301 71),Z3193,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z3924,Z1001,Z1001⟩,(R u65 Z1670 65),Z2401⟩,⟨⟨Z474,Z3376,Z474,Z474⟩,⟨(R u96 Z1200 96),Z4012,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1905,Z2553⟩,⟨⟨(R u6 Z650 6),Z3596,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1395,Z4138,Z1395,Z1395⟩,(R u57 Z2083 57),(R u120 Z2684 120)⟩⟩,⟨⟨⟨Z35,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z35,Z35⟩,⟨Z878,Z3841,Z878,Z878⟩,(R u96 Z1563 96),Z2337⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3243,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1054 u69 69) u117 117),Z3944,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u100 Z1721 100),Z2439⟩,⟨⟨Z539,Z3427,Z539,Z539⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4034,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1946 70),Z2586⟩,⟨⟨(R u7 Z691 7),Z3651,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1416,Z4167,Z1416,Z1416⟩,(R Z2142 u58 58),(R u53 Z2712 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 (R u91 Z3038 91) 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z924 u27 27),Z3878,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 Z1616 96),Z2360⟩,⟨⟨(R u65 Z403 65),(R u120 Z3298 120),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1100 70),Z3966,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1778 100),Z2474⟩,⟨⟨Z572,Z3483,Z572,Z572⟩,⟨(R Z1293 u58 58),Z4057,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1978 7),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3713,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1450 u61 61),(R (R Z2191 u44 44) u59 59),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3103,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z967,Z3902,Z967,Z967⟩,(R u96 Z1633 96),Z2380⟩,⟨⟨Z443,Z3321,Z443,Z443⟩,⟨(R u71 Z1144 71),Z3988,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1849 100),(R u57 Z2502 57)⟩,⟨⟨Z613,Z3555,Z613,Z613⟩,⟨(R u91 Z1353 91),Z4116,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u100 Z2042 100),Z2649⟩,⟨⟨(R u1 Z798 1),Z3757,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,Z2276,(R u120 Z2837 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2902 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3801,Z854,Z854⟩,(R u96 Z1522 96),Z2325⟩,⟨⟨(R u71 Z309 71),(R Z3205 u122 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u53 Z1008 53),Z3928,(R u53 Z1008 53),(R u53 Z1008 53)⟩,(R u65 Z1679 65),Z2411⟩,⟨⟨(R Z500 u27 27),Z3384,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1216,Z4016,Z1216,Z1216⟩,(R u6 Z1915 6),(R Z2562 u58 58)⟩,⟨⟨(R u70 Z664 70),Z3609,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1404 91),Z4144,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u121 Z2100 121),Z2688⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z2938 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z3860,Z886,Z886⟩,(R u96 (R u91 Z1567 91) 96),Z2342⟩,⟨⟨(R u1 Z370 1),Z3258,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z3948,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1730 100),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3437,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1269,Z4040,Z1269,Z1269⟩,(R u70 Z1951 70),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z700 7),Z3668,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1420 96),Z2154,(R (R u53 Z2722 53) u61 61)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z3074 u58 58) u59 59) u64 64),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u91 Z929 91),Z3882,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1620 96),Z2365⟩,⟨⟨(R u65 Z411 65),(R u96 Z3303 96),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1110,Z3974,Z1110,Z1110⟩,(R u100 Z1828 100),Z2482⟩,⟨⟨Z577,Z3500,Z577,Z577⟩,⟨Z1301,Z4079,Z1301,Z1301⟩,(R u71 Z1994 71),Z2628⟩,⟨⟨Z746,Z3719,Z746,Z746⟩,(R Z1454 u61 61),(R Z2196 u59 59),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z3143 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z975,Z3906,Z975,Z975⟩,(R u96 Z1637 96),Z2385⟩,⟨⟨Z453,Z3331,Z453,Z453⟩,⟨(R u71 Z1152 71),(R Z3996 u107 107),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u53 Z1858 53),(R u121 Z2516 121)⟩,⟨⟨Z625,Z3566,Z625,Z625⟩,⟨(R u91 Z1367 91),Z4122,(R u91 Z1367 91),(R u91 Z1367 91)⟩,(R u120 (R u100 Z2049 100) 120),(R (R Z2668 u36 36) u56 56)⟩,⟨⟨(R u1 Z806 1),Z3762,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,Z2283,(R u120 Z2841 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2907 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3808,Z863,Z863⟩,Z1532,Z2329⟩,⟨⟨(R u71 Z313 71),(R Z3210 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u53 Z1019 53),Z3936,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1687,Z2422⟩,⟨⟨(R Z522 u107 107),Z3390,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u57 Z1234 57),Z4023,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1923 6),(R Z2567 u58 58)⟩,⟨⟨(R u70 Z673 70),Z3620,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u96 (R u91 Z1408 91) 96),Z4150,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,Z2117,(R u120 (R u100 Z2692 100) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2942 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,Z3864,Z895,Z895⟩,(R u91 Z1572 91),Z2348⟩,⟨⟨(R u1 Z379 1),Z3262,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z3958,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1744,Z2462⟩,⟨⟨Z557,Z3446,Z557,Z557⟩,⟨Z1274,Z4046,Z1274,Z1274⟩,(R u7 Z1965 7),Z2600⟩,⟨⟨(R u71 Z714 71),Z3690,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1430,(R Z2164 u122 122),Z2753⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3086,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3886,Z937,Z937⟩,(R u96 Z1624 96),Z2369⟩,⟨⟨Z424,(R u120 Z3307 120),Z424,Z424⟩,⟨(R u7 Z1122 7),Z3978,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1836 100),Z2486⟩,⟨⟨Z590,Z3510,Z590,Z590⟩,⟨Z1312,Z4083,Z1312,Z1312⟩,(R u71 Z2002 71),Z2639⟩,⟨⟨(R u96 Z771 96),Z3735,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1475,(R u100 Z2263 100),Z2806⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3158,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z980,Z3912,Z980,Z980⟩,(R u1 Z1644 1),Z2390⟩,⟨⟨Z460,Z3339,Z460,Z460⟩,⟨Z1158,Z4000,Z1158,Z1158⟩,(R Z1874 u5 5),(R u121 Z2529 121)⟩,⟨⟨Z633,Z3581,Z633,Z633⟩,⟨(R u91 Z1371 91),(R Z4126 u107 107),(R u91 Z1371 91),(R u91 Z1371 91)⟩,(R u57 Z2067 57),(R u100 Z2676 100)⟩,⟨⟨(R u65 Z821 65),Z3778,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1508 96),(R Z2299 u61 61),(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2911 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z3835,Z872,Z872⟩,(R (R Z1555 u27 27) u32 32),Z2333⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z3940,Z1032,Z1032⟩,Z1710,(R Z2431 u107 107)⟩,⟨⟨Z530,Z3417,Z530,Z530⟩,⟨(R u121 Z1249 121),Z4029,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1938 70),Z2573⟩,⟨⟨(R u70 Z679 70),Z3641,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u96 Z1412 96),Z4156,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2135,(R u53 Z2704 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z3026 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z3874,Z902,Z902⟩,(R u91 Z1578 91),Z2356⟩,⟨⟨(R u1 Z386 1),Z3293,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1093 70),Z3962,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1768 u36 36),Z2467⟩,⟨⟨Z565,Z3472,Z565,Z565⟩,⟨Z1281,(R Z4053 u107 107),Z1281,Z1281⟩,(R u7 Z1973 7),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z723 71),Z3707,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1439,(R Z2169 u122 122),(R u53 Z2761 53)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3099 u122 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z3898,Z951,Z951⟩,(R u96 Z1628 96),Z2376⟩,⟨⟨Z434,Z3317,Z434,Z434⟩,⟨(R u7 Z1129 7),Z3982,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1842 100),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R Z602 u5 5),Z3524,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1319 u122 122),Z4089,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2011,Z2644⟩,⟨⟨(R u96 Z784 96),Z3743,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1479,(R u100 Z2267 100),(R u53 Z2820 53)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z990,(R Z3920 u107 107),Z990,Z990⟩,(R u1 Z1653 1),Z2395⟩,⟨⟨Z469,Z3353,Z469,Z469⟩,⟨(R u120 Z1193 120),Z4004,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1889,Z2545⟩,⟨⟨(R u6 Z642 6),Z3591,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1375,Z4132,Z1375,Z1375⟩,(R u57 Z2076 57),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z830 65),Z3784,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,Z2303,(R u120 Z2890 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457881 ok2457881)
