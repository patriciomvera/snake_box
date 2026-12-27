import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2366449 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178813) (lf 286725) (lf 286725)) (lf 8412526040113556504708) (lf 35738154827808) (lf 15638241449)) (node (node (lf 1302663) (lf 1105937) (lf 1302663) (lf 1302663)) (lf 12684992677) (lf 1053955576194228418) (lf 9298240007367613317292)) (node (node (lf 12282159251) (lf 116559507521576) (lf 12282159251) (lf 12282159251)) (lf 29140480991253) (lf 990910679573102740) (lf 974903)) (node (lf 6375596055) (lf 549473242755448858) (lf 1135028616763703500) (lf 1148555359906676926))) (node (node (node (lf 873787397950718084) (lf 3342675) (lf 873787397950718084) (lf 873787397950718084)) (lf 6715398561535624495238) (lf 9445602264933327044768) (lf 4501501008774590709802)) (node (node (lf 1204243) (lf 15301640199) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 14027432133) (lf 140203907735759)) (node (node (lf 88520954912905) (lf 105565330604086) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163571348) (lf 14564368537) (lf 17114816747)) (node (lf 35736342732825) (lf 68723570810909) (lf 14967070879) (lf 3326211))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (lf 8560118009301034123428) (lf 13758931139) (lf 68726792478797)) (node (node (lf 801725406134829203) (lf 12214255633) (lf 801725406134829203) (lf 801725406134829203)) (lf 62126769446957) (lf 14966972619) (lf 62129789829168)) (node (node (lf 119857371906203) (lf 125358553464916) (lf 119857371906203) (lf 119857371906203)) (lf 105015642841239) (lf 138003676356763) (lf 141304224653533)) (node (lf 2886000675) (lf 8523358271) (lf 50583441113120) (lf 3326223))) (node (node (node (lf 1417349) (lf 12885991488) (lf 1417349) (lf 1417349)) (lf 3020251173) (lf 127557846040712) (lf 130307900350669)) (node (node (lf 99516339658901) (lf 17046683665) (lf 99516339658901) (lf 99516339658901)) (lf 434227) (lf 6107586579) (lf 9445818464106941382832)) (node (node (lf 14832345243) (lf 139653681234026) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 68725718605853) (lf 572024230804963390)) (node (lf 29140078370853) (lf 140200686117039) (lf 130307766132933) (lf 3178789)))) (node (node (node (node (lf 548883) (lf 3195205) (lf 548883) (lf 548883)) (lf 30239724216359) (lf 106115691389089) (lf 16175145189)) (node (node (lf 1695903) (lf 11274616839) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 5167996997) (lf 62129856929839)) (node (node (lf 18143619768341) (lf 131952670539816) (lf 18143619768341) (lf 18143619768341)) (lf 29140413874196) (lf 14967054487) (lf 8389615723)) (node (lf 12819112095) (lf 4362575901) (lf 1135028616360984732) (lf 141304224686273))) (node (node (node (lf 303109) (lf 3277151) (lf 303109) (lf 303109)) (lf 26940786663433) (lf 5570601027) (lf 1126030764565946570)) (node (node (lf 5570207763) (lf 16107044871) (lf 5570207763) (lf 5570207763)) (lf 12819226795) (lf 15906480325) (lf 16040943791)) (node (node (lf 7969822190145161576596) (lf 128655075131446) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1499191) (lf 52233044189267) (lf 2072701)) (node (lf 87045020344130017658339344) (lf 139101174472885) (lf 1144036915530023070) (lf 3227913))) (node (node (node (lf 11342651529) (lf 1187845) (lf 11342651529) (lf 11342651529)) (lf 8560118009301034107016) (lf 125908377182403) (lf 62129722662957)) (node (node (lf 46731190509587) (lf 14227767313) (lf 46731190509587) (lf 46731190509587)) (lf 91882494649641645491191824) (lf 5436465229) (lf 141303419363565)) (node (node (lf 1946378261) (lf 139652204838996) (lf 1946378261) (lf 1946378261)) (lf 855785096552530070) (lf 9224371956933029609626) (lf 1153060609606910172)) (node (lf 11208532131) (lf 69823350956079) (lf 7181459523) (lf 3326229))) (node (node (node (lf 1679533) (lf 14630821978) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 58829979639883) (lf 139104396091621)) (node (node (lf 7822122132367603810436) (lf 100065759117336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405347) (lf 51132995624981) (lf 974931)) (node (lf 12684861589) (lf 864792845361676440) (lf 8389369933) (lf 141304358985919)) (node (lf 88253503491431971867082756) (lf 864796144030826654) (lf 129757943210148) (lf 3227943)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (lf 10846928735012479320070) (lf 106115557171377) (lf 61030211084331)) (node (node (lf 139273) (lf 12214255623) (lf 139273) (lf 139273)) (lf 7449485359) (lf 7315529805) (lf 69826438324271)) (node (node (lf 396330512580509704) (lf 105565196386356) (lf 396330512580509704) (lf 396330512580509704)) (lf 101716973740181) (lf 14899937430) (lf 8523833435)) (node (lf 14966579355) (lf 8389107765) (lf 6376087583) (lf 141304157569216))) (node (node (node (lf 1351813) (lf 3309933) (lf 1351813) (lf 1351813)) (lf 22542538801160) (lf 13557596355) (lf 1941613)) (node (node (lf 5570256915) (lf 17046683655) (lf 5570256915) (lf 5570256915)) (lf 16040583343) (lf 6376005711) (lf 17114718383)) (node (node (lf 1269787) (lf 116561118134336) (lf 1269787) (lf 1269787)) (lf 531454995955236886) (lf 4501428942933745877066) (lf 68727664771132)) (node (lf 725166411895472272) (lf 139100905971869) (lf 6376071201) (lf 3260685))) (node (node (node (lf 630801) (lf 10201636888) (lf 630801) (lf 630801)) (lf 7181000739) (lf 125908377247941) (lf 68726792429613)) (node (node (lf 46732801155093) (lf 15301640209) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766697) (lf 12396716465226540220432) (lf 141303419347177)) (node (node (lf 4093911069) (lf 138553095848026) (lf 4093911069) (lf 4093911069)) (lf 106115288719541) (lf 6241869909) (lf 1139548160517701820)) (node (lf 12013854883) (lf 8523341879) (lf 59930162520133) (lf 3277079))) (node (node (node (lf 647185) (lf 15704563818) (lf 647185) (lf 647185)) (lf 3984766962290204688420) (lf 120410416455883) (lf 139104396091565)) (node (node (lf 30238650343447) (lf 125354526933016) (lf 30238650343447) (lf 30238650343447)) (lf 12282405043) (lf 414379549934632980) (lf 1007667)) (node (lf 1302559) (lf 8254890027) (lf 105181121517887267174711324) (lf 140204578824415)) (node (lf 125906229436579) (lf 1144019320927797406) (lf 16040927399) (lf 3244331)))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (lf 12282306727) (lf 7121298999747529801888) (lf 4501501009324950700074)) (node (node (lf 1187977) (lf 14227767303) (lf 1187977) (lf 1187977)) (lf 4228243495) (lf 14027432139) (lf 140203907735787)) (node (node (lf 84122774184073) (lf 128654940913716) (lf 84122774184073) (lf 84122774184073)) (lf 103916265447573) (lf 5973385241) (lf 1007707)) (node (lf 1318945) (lf 35738221977629) (lf 69825364451359) (lf 3219847))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (lf 92919941079177) (lf 55531042021443) (lf 62129722712109)) (node (node (lf 12013707411) (lf 11274616849) (lf 12013707411) (lf 12013707411)) (lf 62125695688745) (lf 7449862223) (lf 62129856946225)) (node (node (lf 10404368998033204142098) (lf 131954281152576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107957911) (lf 4501428942383386017818) (lf 141304224768221)) (node (lf 2617548835) (lf 1564735) (lf 423388948413939744) (lf 3211535))) (node (node (node (lf 1286289) (lf 12080685108) (lf 1286289) (lf 1286289)) (lf 129204361715875) (lf 127557846040772) (lf 139104396091627)) (node (node (lf 99516071190675) (lf 16107044881) (lf 99516071190675) (lf 99516071190675)) (lf 8855234388183685070992) (lf 6107603027) (lf 9445818464107210014928)) (node (node (lf 6241624093) (lf 138553766936676) (lf 6241624093) (lf 6241624093)) (lf 106115288719513) (lf 51133398294605) (lf 69827243663423)) (node (lf 29139809902627) (lf 69823216672799) (lf 59380406698052) (lf 3277083))) (node (node (node (lf 9961593105864873607174) (lf 16912523388) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218155) (lf 129206509461699) (lf 9298240007368016167084)) (node (node (lf 100615985504407) (lf 139648178307096) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 121510599237781) (lf 549504032302579762)) (node (lf 6375612447) (lf 549473243426603050) (lf 139103053766861) (lf 1153061709118554334)) (node (lf 125906229502117) (lf 35738221944865) (lf 15973810342) (lf 3211569))))) (node (node (node (node (node (lf 286727) (lf 3309885) (lf 286727) (lf 286727)) (lf 1368103) (lf 106115691421881) (lf 1974505)) (node (node (lf 1433735) (lf 1187975) (lf 1433735) (lf 1433735)) (lf 15906218149) (lf 1053962173398221003) (lf 1957999)) (node (node (lf 12282224791) (lf 119858042454056) (lf 12282224791) (lf 12282224791)) (lf 33538661720085) (lf 120960776315028) (lf 8523800631)) (node (lf 6375858207) (lf 1548349) (lf 995415378645057692) (lf 141304359002353))) (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 9445602263833815416992) (lf 138004750246123)) (node (node (lf 1543675923) (lf 15301927012) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 14832771277) (lf 140203907735727)) (node (node (lf 119307817394325) (lf 116560447045686) (lf 119307817394325) (lf 119307817394325)) (lf 828761849185206420) (lf 1777817) (lf 17114816731)) (node (lf 2214830105) (lf 95509714830349899516968988) (lf 140202699612367) (lf 3350935))) (node (node (node (lf 1122313) (lf 1105925) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 14295802051) (lf 68726792478765)) (node (node (lf 1220629) (lf 12215001142) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 16040714443) (lf 508967238280806448)) (node (node (lf 119857371898002) (lf 128657088397396) (lf 119857371898002) (lf 119857371898002)) (lf 100617327796375) (lf 1126021967399051466) (lf 141304224653501)) (node (lf 6644097059) (lf 35738356211759) (lf 7181475939) (lf 3178773))) (node (node (node (lf 1679493) (lf 14227767301) (lf 1679493) (lf 1679493)) (lf 4094009387) (lf 1044953874766004360) (lf 130307900350637)) (node (node (lf 117110136316053) (lf 17046839422) (lf 117110136316053) (lf 117110136316053)) (lf 3557187619) (lf 12470404363979179180050) (lf 9445818463007429755056)) (node (node (lf 10805813397) (lf 138554572243056) (lf 10805813397) (lf 10805813397)) (lf 106115288604825) (lf 6241820749) (lf 572024230268092478)) (node (lf 55528357437477) (lf 140200686117023) (lf 128108474179749) (lf 3227941)))) (node (node (node (node (lf 548899) (lf 3227973) (lf 548899) (lf 548899)) (lf 30239724199971) (lf 141300197744825) (lf 132506789388457)) (node (node (lf 1695919) (lf 11275395112) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 7315497035) (lf 69826572574799)) (node (node (lf 18143619751945) (lf 138549740404776) (lf 18143619751945) (lf 18143619751945)) (lf 270245118056103956) (lf 1818840) (lf 8389615707)) (node (lf 14966595743) (lf 8389140541) (lf 1826911) (lf 141304291885296))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (lf 26940786647049) (lf 6644342851) (lf 1126030764565946538)) (node (node (lf 1812127763) (lf 16107233392) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 15906611405) (lf 140203773485263)) (node (node (lf 7969822186296669536392) (lf 131953610063926) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307680295) (lf 52233044189211) (lf 68726792364093)) (node (lf 106113677910173) (lf 139101174472877) (lf 6376104025) (lf 3178765))) (node (node (node (lf 6198790635083801870468) (lf 1089553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1400875) (lf 14295867589) (lf 68727060930637)) (node (node (lf 46732801122323) (lf 14228267092) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783085) (lf 62127843434573) (lf 132507192107185)) (node (node (lf 4093878299) (lf 125358956118106) (lf 4093878299) (lf 4093878299)) (lf 828762948696850582) (lf 1126020867820175514) (lf 1153060609606910140)) (node (lf 11476967587) (lf 69823350956063) (lf 7181459491) (lf 3162391))) (node (node (node (lf 918828892453732484) (lf 15301640197) (lf 918828892453732484) (lf 918828892453732484)) (lf 4094009381) (lf 58829979607107) (lf 132507057823949)) (node (node (lf 7822230220957683957892) (lf 105563317338136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691405331) (lf 46734814781461) (lf 974899)) (node (lf 14832345237) (lf 4228358187) (lf 8389369885) (lf 141304358887647)) (node (lf 88255274378863047984037892) (lf 1144019871287656622) (lf 127558718357668) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (lf 11342766243) (lf 141300197728441) (lf 61030076801099)) (node (node (lf 270353) (lf 12214919222) (lf 270353) (lf 270353)) (lf 3154468903) (lf 6241755205) (lf 13503521126143666798638)) (node (node (lf 396334361072549896) (lf 116560312827956) (lf 396334361072549896) (lf 396334361072549896)) (lf 103915996995749) (lf 1818774) (lf 1040507)) (node (lf 12819095703) (lf 8389107757) (lf 8523604047) (lf 3162371))) (node (node (node (lf 1613957) (lf 3342701) (lf 1613957) (lf 1613957)) (lf 26391030841352) (lf 1613893) (lf 62129722712165)) (node (node (lf 3025491222364862709779) (lf 17046757502) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8781505959783715651750) (lf 7449747535) (lf 9372026984762365821102)) (node (node (lf 6107144219) (lf 119859653066816) (lf 6107144219) (lf 6107144219)) (lf 4353710854812276670486) (lf 4501428942933745877018) (lf 563017030879117372)) (node (lf 864779649745649808) (lf 864795044384964764) (lf 6376005665) (lf 3293453))) (node (node (node (lf 368669) (lf 11274616837) (lf 368669) (lf 368669)) (lf 10994736874783114616866) (lf 8412670172895966150788) (lf 110016382146554406048989228)) (node (node (lf 46732801187861) (lf 15302008932) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607917) (lf 16174948559) (lf 132507057856689)) (node (node (lf 6241394717) (lf 139652607492186) (lf 6241394717) (lf 6241394717)) (lf 101717107974313) (lf 6241869901) (lf 1153060608667254972)) (node (lf 12013887651) (lf 8523341871) (lf 59930162520101) (lf 3162395))) (node (node (node (lf 385031) (lf 16107044869) (lf 385031) (lf 385031)) (lf 11879686315) (lf 120410282221763) (lf 139104127590605)) (node (node (lf 10256524826167014998022) (lf 128653061865496) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12148170915) (lf 396363501956268052) (lf 811091)) (node (lf 2214846491) (lf 4228276267) (lf 121510733455565) (lf 140204578824383)) (node (lf 99517413531813) (lf 1581121) (lf 1949928) (lf 3260715)))) (node (node (node (node (lf 1335443) (lf 3244369) (lf 1335443) (lf 1335443)) (lf 11745419427) (lf 9445602264933595545776) (lf 4058770143806306730026)) (node (node (lf 1319057) (lf 14228185172) (lf 1319057) (lf 1319057)) (lf 7449468967) (lf 13758980293) (lf 17114734831)) (node (node (lf 88520954929289) (lf 131953475846196) (lf 88520954929289) (lf 88520954929289)) (lf 101716973625493) (lf 5973385241) (lf 17114833147)) (node (lf 2214846493) (lf 68723839311925) (lf 12913288357382577569822) (lf 3227907))) (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (lf 128104984289445) (lf 55531042086981) (lf 68726792478821)) (node (node (lf 10403111059) (lf 11275477032) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 14027448523) (lf 62129856716849)) (node (node (lf 120407060603027) (lf 138551351017536) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091751) (lf 122610379350219) (lf 141304224768189)) (node (lf 2885984291) (lf 4362592311) (lf 51683221241888) (lf 3244303))) (node (node (node (lf 1417361) (lf 12214255621) (lf 1417361) (lf 1417361)) (lf 95669055742114) (lf 118761216049288) (lf 132507057873101)) (node (node (lf 99516339626131) (lf 16107315312) (lf 99516339626131) (lf 99516339626131)) (lf 8855301943827497320592) (lf 5704933443) (lf 9445818464107210014896)) (node (node (lf 10805813403) (lf 139653278580836) (lf 10805813403) (lf 10805813403)) (lf 101717107875993) (lf 68725718605909) (lf 69826438225983)) (node (lf 55528088969251) (lf 106115691372719) (lf 59380406698020) (lf 3178785))) (node (node (node (lf 1302673) (lf 17046683653) (lf 1302673) (lf 1302673)) (lf 11879686309) (lf 129207314800843) (lf 8855504637150434525356)) (node (node (lf 10671562903) (lf 98967321215016) (lf 10671562903) (lf 10671562903)) (lf 819754100241744018) (lf 119311307415701) (lf 2056371)) (node (lf 2080595991) (lf 549473243426603034) (lf 139103053766813) (lf 1153061709118554302)) (node (lf 6641602578041397330052) (lf 35738289143856) (lf 1949862) (lf 3244337))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 548871) (lf 548871)) (lf 25841275035683) (lf 141300197744829) (lf 16175145129)) (node (node (lf 1695879) (lf 10200743943) (lf 1695879) (lf 1695879)) (lf 15906349229) (lf 1679437) (lf 69826572574827)) (node (node (lf 6715326495144419672198) (lf 125355600674856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 32988906012708) (lf 118761551593620) (lf 2056315)) (node (lf 10805829787) (lf 4362575925) (lf 1135028616763703452) (lf 141304359002305))) (node (node (node (lf 73733) (lf 3342685) (lf 73733) (lf 73733)) (lf 26940786663461) (lf 1597507) (lf 131407546245323)) (node (node (lf 1812111379) (lf 15704342535) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 15906513101) (lf 17114718443)) (node (node (lf 6789122479188201341064) (lf 119858981978166) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846776247694688404) (lf 14564368537) (lf 16846250203)) (node (lf 4362346525) (lf 106115557138605) (lf 17114587343) (lf 3178761))) (node (node (node (lf 9739988966106397196292) (lf 1089543) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8560118005452542083208) (lf 15369543875) (lf 68727060930661)) (node (node (lf 29138736029715) (lf 12885426193) (lf 29138736029715) (lf 29138736029715)) (lf 91880723694654925561987088) (lf 16040845519) (lf 62129789599792)) (node (node (lf 1286173) (lf 131955623329876) (lf 1286173) (lf 1286173)) (lf 105015642742935) (lf 999920078253801626) (lf 141304224522429)) (node (lf 6644129827) (lf 35738356211743) (lf 6778806339) (lf 3227925))) (node (node (node (lf 1417373) (lf 14228168788) (lf 1417373) (lf 1417373)) (lf 7315234859) (lf 1663051) (lf 139104127639757)) (node (node (lf 117110136348821) (lf 92369177608216) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 1744981) (lf 1007735)) (node (node (lf 12684894365) (lf 139654083887216) (lf 12684894365) (lf 12684894365)) (lf 864792845495992472) (lf 8389369941) (lf 141304358985967)) (node (lf 55528894308389) (lf 140200551833775) (lf 130307497435301) (lf 3162407)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342661) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10846892702916925472774) (lf 141300197744817) (lf 15638241449)) (node (node (lf 927837191354318982) (lf 12080021511) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 5436448837) (lf 69826572574767)) (node (node (lf 144128933447761928) (lf 139649252048936) (lf 144128933447761928) (lf 144128933447761928)) (lf 32988905898004) (lf 14899937430) (lf 1024123)) (node (lf 10671579287) (lf 4094074925) (lf 6376087631) (lf 141304291885248))) (node (node (node (lf 1122437) (lf 3195235) (lf 1122437) (lf 1122437)) (lf 216195324652584968) (lf 6644392003) (lf 1126029664986939562)) (node (node (lf 3422740499) (lf 16912449543) (lf 3422740499) (lf 3422740499)) (lf 12819226791) (lf 1695823) (lf 140203773485231)) (node (node (lf 7969822190145161576584) (lf 138550679928886) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 531458844581576742) (lf 51133398278219) (lf 68727664902236)) (node (lf 106113677910169) (lf 139101174472861) (lf 6376104017) (lf 3195149))) (node (node (node (lf 237585) (lf 1187973) (lf 237585) (lf 237585)) (lf 7181017131) (lf 15369609413) (lf 68727060930605)) (node (node (lf 29139004497941) (lf 14630469649) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783081) (lf 7583965263) (lf 141303419363561)) (node (node (lf 6241361947) (lf 128657491050586) (lf 6241361947) (lf 6241361947)) (lf 855785096552431766) (lf 1126021967331803290) (lf 1153060609606779068)) (node (lf 12013838499) (lf 4228309039) (lf 13060772240729089523746) (lf 3211543))) (node (node (node (lf 253969) (lf 15301910628) (lf 253969) (lf 253969)) (lf 7315234853) (lf 12175256455500821782594) (lf 132507057823917)) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (lf 417827) (lf 51132995510293) (lf 1007715)) (node (lf 14832607389) (lf 4228358171) (lf 68725718556749) (lf 141304358887615)) (node (lf 99517145063587) (lf 1144019871287656606) (lf 129757741613220) (lf 3162411)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 106115288670369) (lf 61030076801067)) (node (node (lf 401425) (lf 12885426183) (lf 401425) (lf 401425)) (lf 4228243499) (lf 7315497029) (lf 13503584176538449985582)) (node (node (lf 396334361072533512) (lf 119858847760436) (lf 396334361072533512) (lf 396334361072533512)) (lf 103915996995733) (lf 1777753) (lf 8255266907)) (node (lf 14966579351) (lf 8389107741) (lf 8523603999) (lf 3187075))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (lf 26391030824968) (lf 46734412128323) (lf 68727060930667)) (node (node (lf 10134659219) (lf 10200743953) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 6375989323) (lf 1974385)) (node (node (lf 6107160603) (lf 125357211287616) (lf 6107160603) (lf 6107160603)) (lf 105015777091763) (lf 4501428942933745811482) (lf 68726725247036)) (node (lf 864779649745617040) (lf 1135012671898615964) (lf 6241787937) (lf 3326221))) (node (node (node (lf 630829) (lf 11275378728) (lf 630829) (lf 630829)) (lf 129204361732267) (lf 14564335813) (lf 110016824881924623630434348)) (node (node (lf 83417800140907063963435012) (lf 15704342545) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132504104607913) (lf 16174948557) (lf 132507057660081)) (node (node (lf 4093878293) (lf 128658162139236) (lf 4093878293) (lf 4093878293)) (lf 101717107974297) (lf 8389369947) (lf 2089087)) (node (lf 801734203301724323) (lf 8523341855) (lf 55531981545509) (lf 3195163))) (node (node (node (lf 647175) (lf 16107217008) (lf 647175) (lf 647175)) (lf 11611234469) (lf 129207314784459) (lf 139104127590573)) (node (node (lf 10256632915856606773254) (lf 131951596797976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12148170899) (lf 414379549934518292) (lf 811059)) (node (lf 2214846487) (lf 4228276251) (lf 139103053766869) (lf 140204578693311)) (node (lf 125905692598437) (lf 35738356260913) (lf 15973810342) (lf 3309867)))) (node (node (node (node (lf 1597587) (lf 3342673) (lf 1597587) (lf 1597587)) (lf 12282290339) (lf 9445602264933595545760) (lf 4501501009324950503466)) (node (node (lf 1450129) (lf 14630469639) (lf 1450129) (lf 1450129)) (lf 7449600047) (lf 14832738507) (lf 16175194319)) (node (node (lf 101715094462601) (lf 138550545711156) (lf 101715094462601) (lf 101715094462601)) (lf 103915996881045) (lf 729113) (lf 16980599019)) (node (lf 2214846489) (lf 68723839311917) (lf 14967070927) (lf 3260675))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (lf 128105521225897) (lf 11953868503918561476612) (lf 59930565189709)) (node (node (lf 12013723795) (lf 12080021521) (lf 12013723795) (lf 12013723795)) (lf 35737416605737) (lf 14966989007) (lf 62129722499121)) (node (node (lf 120407194820755) (lf 139650862661696) (lf 120407194820755) (lf 120407194820755)) (lf 105015777091735) (lf 138003676373211) (lf 139105067180253)) (node (lf 3422855203) (lf 4362592303) (lf 51683221176352) (lf 3260687))) (node (node (node (lf 1679505) (lf 12214902838) (lf 1679505) (lf 1679505)) (lf 1417261) (lf 127557309071496) (lf 132507057873069)) (node (node (lf 117108525670547) (lf 16912449553) (lf 117108525670547) (lf 117108525670547)) (lf 1466419) (lf 5704933395) (lf 8892402629997261095088)) (node (node (lf 10537361557) (lf 131957099724906) (lf 10537361557) (lf 10537361557)) (lf 106115288703145) (lf 51133398294557) (lf 572024230805094494)) (node (lf 55528357404707) (lf 106115691372703) (lf 55531914428452) (lf 3211553))) (node (node (node (lf 1433745) (lf 17046741118) (lf 1433745) (lf 1433745)) (lf 12685025453) (lf 129207314768067) (lf 9298240007368015970476)) (node (node (lf 12282175639) (lf 100066832859176) (lf 12282175639) (lf 12282175639)) (lf 1482805) (lf 121510330671253) (lf 2048178)) (node (lf 4228112411) (lf 549473243426537498) (lf 139103053717709) (lf 1153061709118423230)) (node (lf 8412490009117514285188) (lf 35738289143840) (lf 16175145189) (lf 3260721))))) (node (node (node (node (node (lf 286739) (lf 3178821) (lf 286739) (lf 286739)) (lf 30239321546787) (lf 106115691389105) (lf 1908905)) (node (node (lf 1433759) (lf 10201653272) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 5436448843) (lf 62129856929871)) (node (node (lf 1253401) (lf 128654135607336) (lf 1253401) (lf 1253401)) (lf 32988906012692) (lf 120960574849172) (lf 8523849851)) (node (lf 10805829783) (lf 4362575917) (lf 1135028616763637916) (lf 141304358904001))) (node (node (node (lf 172037) (lf 3211615) (lf 172037) (lf 172037)) (lf 22542605918217) (lf 5033730115) (lf 138004616011947)) (node (node (lf 3422724115) (lf 15704580202) (lf 3422724115) (lf 3422724115)) (lf 11745452199) (lf 14832738501) (lf 16040943823)) (node (node (lf 7969714099905612644488) (lf 125356540198966) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 1794139) (lf 1144052860663447770)) (node (lf 4362346521) (lf 106115557138589) (lf 17114587295) (lf 3211529))) (node (node (node (lf 9740061023700435124228) (lf 1106053) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8560118009301034123400) (lf 125907840311491) (lf 62129722662989)) (node (node (lf 46730922074131) (lf 12886089792) (lf 46730922074131) (lf 46730922074131)) (lf 91882494582086001678942224) (lf 1712209) (lf 62129655382064)) (node (node (lf 2214830107) (lf 138552693194836) (lf 2214830107) (lf 2214830107)) (lf 855785096552530086) (lf 1126021967399051418) (lf 139104127525053)) (node (lf 3615787041520735256611) (lf 69823350956087) (lf 6778806307) (lf 3277077))) (node (node (node (lf 1679517) (lf 14630469637) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 58829979623499) (lf 139104127639725)) (node (node (lf 6641530511650192507012) (lf 98966247473176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 450611) (lf 51132995625029) (lf 974947)) (node (node (lf 14832378013) (lf 139654889193596) (lf 14832378013) (lf 14832378013)) (lf 864792845495894168) (lf 6241820701) (lf 141304358985951)) (node (lf 55528894341157) (lf 140200551833759) (lf 129757943210180) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (lf 10846928735012546469894) (lf 141300197744801) (lf 1925227)) (node (node (lf 1187857) (lf 12080701492) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 6241787981) (lf 69826438324303)) (node (node (lf 396334361072549908) (lf 100067638165556) (lf 396334361072549908) (lf 396334361072549908)) (lf 103916265447603) (lf 1769622) (lf 8523833451)) (node (lf 12819095707) (lf 4094074909) (lf 8523604059) (lf 141304291786944))) (node (node (node (lf 1220741) (lf 3309923) (lf 1220741) (lf 1220741)) (lf 26391030841380) (lf 13624713411) (lf 1126030764498567338)) (node (node (lf 5570224147) (lf 16912539772) (lf 5570224147) (lf 5570224147)) (lf 16040452263) (lf 5436465227) (lf 17114718415)) (node (node (lf 7969822190145161560200) (lf 139650191573046) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 531458844581576726) (lf 51133398278171) (lf 68727664902204)) (node (lf 106113677893785) (lf 139100905971885) (lf 6376103969) (lf 3244301))) (node (node (node (lf 368657) (lf 10200743941) (lf 368657) (lf 368657)) (lf 7181033515) (lf 15369674949) (lf 68726792429645)) (node (node (lf 46731190542357) (lf 14630920282) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607919) (lf 7583965261) (lf 141303419363505)) (node (node (lf 2214830101) (lf 131956025983066) (lf 2214830101) (lf 2214830101)) (lf 855784546461073558) (lf 1810525) (lf 9445872513899808129212)) (node (lf 11476983971) (lf 4228309023) (lf 1876069) (lf 3227927))) (node (node (node (lf 385041) (lf 15704342533) (lf 385041) (lf 385041)) (lf 7315365933) (lf 12175328513094859710530) (lf 139104396091597)) (node (node (lf 30238247673875) (lf 119856968712216) (lf 30238247673875) (lf 30238247673875)) (lf 417811) (lf 414379549934633028) (lf 1007699)) (node (lf 8117414157133615939732) (lf 8254906429) (lf 68725718556701) (lf 141304358756543)) (node (lf 99517413499043) (lf 1144019871287591070) (lf 1062977070777794724) (lf 3195179)))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (lf 11745435815) (lf 141300197695649) (lf 4501501009324950700106)) (node (node (lf 663569) (lf 12886007872) (lf 663569) (lf 663569)) (lf 7449468971) (lf 7315628109) (lf 16175194347)) (node (node (lf 88520954929301) (lf 125356405981236) (lf 88520954929301) (lf 88520954929301)) (lf 99517816152213) (lf 729173) (lf 1007723)) (node (lf 14966841503) (lf 35738221977645) (lf 69825364451407) (lf 3195139))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (lf 97318121824421) (lf 55530505150531) (lf 62129722712141)) (node (node (lf 10403094675) (lf 10201735192) (lf 10403094675) (lf 10403094675)) (lf 35737416622121) (lf 7449731147) (lf 62129856946257)) (node (node (lf 6107127827) (lf 128655746220096) (lf 6107127827) (lf 6107127827)) (lf 101717107957927) (lf 4501419935184131276826) (lf 141304224768237)) (node (lf 1335331) (lf 1135011022027194524) (lf 51683221241936) (lf 3162383))) (node (node (node (lf 9887797121271134814212) (lf 12080021509) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129204227498147) (lf 15638143173) (lf 132507057873125)) (node (node (lf 83418980732527781374738436) (lf 15704662122) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7084346957107568115856) (lf 1080978823360118928) (lf 141303419314353)) (node (node (lf 6241361941) (lf 131956697071716) (lf 6241361941) (lf 6241361941)) (lf 106115288719529) (lf 6241869853) (lf 69827243663455)) (node (lf 1351717) (lf 69823216672815) (lf 59930162274341) (lf 3244315))) (node (node (node (lf 385055) (lf 16912449541) (lf 385055) (lf 385055)) (lf 12684992683) (lf 120410416439491) (lf 9298240007368016167116)) (node (node (lf 10268893331) (lf 138548666662936) (lf 10268893331) (lf 10268893331)) (lf 12282388643) (lf 121510599237829) (lf 679987)) (node (lf 4228128799) (lf 279256165601591322) (lf 121510733455517) (lf 140203773386943)) (node (lf 125906229469349) (lf 35738356162593) (lf 1900710) (lf 3178801)))) (node (node (node (node (lf 1597603) (lf 3162451) (lf 1597603) (lf 1597603)) (lf 12282355879) (lf 9445602264933595480224) (lf 4501492001575335968810)) (node (node (lf 1712273) (lf 14630838362) (lf 1712273) (lf 1712273)) (lf 4058562945784431853606) (lf 15906480331) (lf 16175194287)) (node (node (lf 119309428007063) (lf 139650057355316) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163571364) (lf 1777877) (lf 16980599003)) (node (lf 4362346527) (lf 68723570810925) (lf 17114587355) (lf 3293443))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (lf 6789194545579406164104) (lf 11953940561512599404548) (lf 59930565189677)) (node (node (lf 12013756563) (lf 12080783412) (lf 12013756563) (lf 12013756563)) (lf 62125695672361) (lf 16040730831) (lf 62129789829200)) (node (node (lf 86871888846994) (lf 119860995244116) (lf 86871888846994) (lf 86871888846994)) (lf 101717107859607) (lf 121510733373595) (lf 139105067049149)) (node (lf 6644080675) (lf 4362592287) (lf 51682952740896) (lf 3293455))) (node (node (node (lf 1286277) (lf 12885426181) (lf 1286277) (lf 1286277)) (lf 3288703019) (lf 127557845942408) (lf 139104127639781)) (node (node (lf 117110136283283) (lf 16912621692) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 6107586627) (lf 9445818464107209818288)) (node (node (lf 12684861595) (lf 138554169589866) (lf 12684861595) (lf 12684861595)) (lf 106115288703129) (lf 68725718605901) (lf 572024230805094462)) (node (lf 55528894275619) (lf 140200686117047) (lf 59380406452260) (lf 3277089))) (node (node (node (lf 1695889) (lf 1187847) (lf 1695889) (lf 1695889)) (lf 15906250925) (lf 981897982156300482) (lf 9298226494919463764140)) (node (node (lf 10671546515) (lf 105564391079976) (lf 10671546515) (lf 10671546515)) (lf 33538661834773) (lf 120960776315076) (lf 1040503)) (node (lf 6375596059) (lf 549472143243821082) (lf 139103053717661) (lf 1153061708313116862)) (node (lf 8412526037914533249156) (lf 35738289045536) (lf 1908965) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p2366449 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x145402e884d0e7e10cc2298a99084a153c54a8a9d155d1cfe46b89f71176075c0f281e30e66147c4658a9f116e22fc2e7851510fe2124047873f155e0e0c1d48a9d118e0d9c06380cf034e0ca402b83fd08021eac1df822b0f2a044c3e580f4955f017402d83250df60bc43a6875106ce1e2433d473f8a2a27dc45d81e5117e235c4658a9f116e076c0f181d700f6220c02e80590a9e160c39f8a990a7610e454a8a9d064a0bc452d8512955b10cc2834aab8c621d42554c709154718ec397473f8a9e22dc551832507060ea439f8745118e069c1fe85bb07720f042c5877d11c52a8e441884d05e60bd421880208e6727dc45d81e5117e075c46b8aa311be1c2431d851f0a46232c54d83830aca1cca551caa3154f148c45b4aa589b613744bf4aa393ee22ec0f288bf03ae173c28a88d715462a941c183a9153a231c06181a706460bc44fc88c2954b01f4441805d00b60c7c19386fb05e60bc427c874d04421d4433d86c90da217d254ec38307522a744634aa3820e079445f81db03c6075c28a88cb15360e0c1d488c7153e2a74441884d01862a54191842515430bcc17a8020953f170c31e843b0bb12a760d384010456045254dc059109a0c7c19382f501d12a662e185d909ea13bc31e84db152b21fc424808f018e033c4bf4a9187060c7a4fbc1d711ae027404c8a91152a090c101821911ae173c54a8a9711b62a3447188c30e022a644fb88c695332a5c46d8a950b86176404f809d0c6218ec371878911bd2a5e2e186330bb12a562e186050bb22a4e31988da952310cc548479790821e5a548c09f0132181c22e4a8f85ce0cc24c9c60704851e663cc8439132526264c48078951b027c04e805d00b61a6c4d7867f0db92a2e13582670801186616f832e8917188430c848b08d92a260cf83c507fd2a1e0668306950b0e141fe4a8385c20e1418249af813e02743c189ae95030eec1964a7f8aa213ba53ec6070be529ee2c5854694f3170c37c8307060a137426d84eb01a6077c0f3800d0bb21e4c31e879514ef1eac02b4a7587221cc2539c3910e5d260e3ca898294e303442784a6f87be1082536c0d1060d29ae3af876109721654534c0790d261efc415883894cf0f043b14a658dd60344531c1e50611203e41f880e94c310bc24d845293cb1e2452f89cd0cde279252fc74d0e9615fc50a4a5d8e0e1cc252dc0bd020929661ab8219048d27361d689cc94af129425085e694ab266c23f4a5394a217cc289869f0d3a040c0464a51803e17cc2fb869f0441293e25384529497291c33986751495293652386710cde292e4c8806b14930eb43a64a478e921d2c1d58990948b15342a18513017615ec09f4a43830e064c20f49918af62642520c3df0e361df251fc3a9064128f6290850e9403059c2558a009407280c42d4a3b888a17aa51cc711137528de34e85f2945f080c2fd4a2b8b1616ea512c28100d527fe10185f493771c0c1e387608f831f0407689ff0dde00ac01389ba8f8326fc3e04a038052009c16f83088f831f0442d8a2f10be03b442b89db07be21ec37f83b914621d824dcc4b114051f0607689ff10ae28943e0885f147221ec4dc887707521c6c3a6854f0056009c4d88a2a93e70d744f949d386ba274a512c0ed145e217c51288770f0a21ec3808a36944b27fc07689b9937200ac0138a2494731c040768a37946228d61e8876094670d7416a84189463162c2894a2f93fe1f06013802514411e8e03c87a30f811aee1ff86bb0b7d28b61c8837a945713d44314a2985e61bf2513c6f709e528962b284f494471c9437e4a21834e045250fc66b00d5287607689b094370ea43a64a19889e179a50bc66f0dc528563378a0094270f7c4ed4a11843217d2507c5a5141b1abc3bc4a0b8432272a504c027004a0452503c2ad011928162c985bf140712cc3ae4a018ce201aa4ffc0ed0a3226e23e9c83f0fa527f61dc89d693f71d8425c875e93f30eec1fe49f7878e275a4fac07902721ee43eac8410fa927ce16a842093e30c742f649ef88a201aa4f6c38b0e6127ae33a806a93d30d5c1a649e78d361dea4f2c57d0e9126ce01580271365278e170830893c31c7c2a349df8b1e1d824eec58b0a19276e1788351069127661ab83df0699275e173832c93ab168428949d385aa108a4e8c6830be9273e23e854c939b0eac03549cb85e20d4c1a549c98b3e144a4e3c5550e612716421802313870be417b80208fd320f43f449c186a20d2a4dfc2e1137b00a40138308937713cc4dcc9b110c526de32f89b58e3a1d2a4d6c351135926ce26c84f29363147c28749af8d361b824d6c3a9084526ae30185f893530ea43a547f38fb220dc3f949a785c20e4418249a5894e01aa4cdc49d1335268e084832e934317ac2f484a90cda01aa4cfc5c30c6618624cec6ff0ebd266e24f874893331a843c1877892eb25d40064997818613c24cac1d70bd9264e3cb800c92fb00340f3897c932315e4035498f8c5618bc142849f00d52636291850e9317075c0ea49898f72261e02b89858f321eb24c1c7930019260623e862c92ff00344bec0570f2620fc3d546658cce1994035497b8e060f443af49798c8a25de1cd872e92eb01e43cb88410f7125ce3dc807892e304c406180c092df03f4287496d843217da4b5c13f001e01aa4b4c02f016e057409f807b00d5) (ReplayFast.packedGroup 6 0xc7c0b480e896930f7407c8348968f0e2c49b4b4585ce2a02503c041140d2d0e01780330a092d060c985128f6f20fc3db4b3f885e120259ec02f0066141a59dc2e106092ce6384863b0e592cde383872c966b18c4599c2c30d8d2a86426888315412cc63528b12965f0f441974ac1834e0b0c1ff411f965e047a535c51f0a15047e46f8ac1023e29ac02c805d0b121e342a78ac111c61c1c398838303a629d445f82f106a20c8427c850a823f2b0447188df0e0e047c46d854f0e5a027c04e86310dbe1b8c34b85fd1662235a535c8c311be2b0447186ff023e1c1c2a7872d0c621c1c46d887f013e027404783d105ce25ec196868305361b7453585fd166318ec4694af787722bda597cac111c6074c59788c30a2603b459186ff0f952cbe0e9851316021c7c08f88db0c0617dc58bc3430df92b0608f88db03a62c745604b1181da144a560c11f11b61a6c0e98b01023e236c39188df0a9e1de43c38b16823f047c28f8b108e8b1c3c3af411f96022b0438f86fd03a61d145608b111186144c076888300f6296c08f82dd0e020cbc57dc3d115f60eec4718785118d2cb603d8059017e04fa53cc0d109e91d1658885230e89270e42688831385291603d805905f204fa3a2cb0115821c7c4658b110a2a074c43f809d0136023c03d884d110621242a788b70a262cb43a286fd05ba0d0c1a082f1067229142fb88bf0832235c38b85ff118e29c446983850dd229e2596c1d316022b04289871f0d6a01ec4268883165a1bf4522c51302021c7c17b8a4508fa0082596c07d00fe1bf41a183410bf61df43594b2b803a04142894b2985e21bf2593c84d11062a8437e4b2587e21062591c3d111852c86173873e963f1a943bc4b1d8f061a6c5894b1b8e221d7258ccaf70a192c5e56b88c6962b027c04c846096271c6c3bc4b0196022c460e9850a961f07dc586c6010bd52c2e1e0875e9613235c319831913ed2c1e30085e68f771eec03c4b058bfa179a581c0c301da0492580c05900ba147c2c14aff8cd22ac257ec69b0ef129063c28a4095f7027404d83b9077610844634af98e1218d43964af781da0cba57ac70d0e612bce04e809b08321dbc2114af1916e038c1af812e95df0e0c3984a758e1a29d256bc70d13d92b1e46b86990dbd268e322872c83a7074c56b88c3158e268c46f88e30b161c1c51a4ae387720e0c20c4ad783a62b5c03f807b0b5214f45774ac783a61bfc47149a395ae01fc03d85750b51074e56b805d00b2167c2c381d30e02230c38d8aee83a7016402e859f0b0e2b5c2c5854f013a026c28f81d3158e230c57188b715c214744638785084610841c183a9077222fc16f85bb13460c1a571cad70a3e027c04d809915c52b1e04d809914de231c5708ac694df027404d878514dd2bbe28f809f0132220c42689b108b60404221802115bb0bdc37e41d395ae016402e859f0b0e1c6c0e989b106721bf20e9cad70a3e2b5c02c805d0b3e161c38d81d300f6220c4d88a5b0df9074e56e88db15ae016402e859f0b0e230c38d809f013a026c04c807f110621344d8845b01da03dc219844f08860084469847f152e235c37e82dd03a60cbc31683b907761d043a3841f118d2bb616f830495bf030c56f4aeb87721b04341877a95d3037c192414182820302573c0fd14792b9630189ae95c704bc27e845a95c3147455e4adf8866141256ec05d0b3e01642c3869b15b92b66219845a95af017402c8ad70b3e160a56bcac10b16017402c85830a7614f456b88db15be196404f809d15b21a5c36f4ad995b21964366862895b31a5c56c4adf91c61bfc46b88e30e1e1d743418add8c062b6604f809d0dc21d0436e4ad791c6017402c85830a7614f456b88c30b161bfc5538ad911ad2b6e389875c954f1c3c5534ad991c6162c03e805b0dfa0bdc12d87130c5e1a0c3ae4abf80fa016c00f8abe95af238c2c58ad50e26238a56ac70314692b4e28c8abc95a303441844acf883e0ee43b04acd81360264565c0fd06b204b2564c51b14e126b604e809b00fa01ec4d683f1083d2b1e45b8ac581fa04b24d6c09d013626b2561c3c10ec12b0602e80590b112afe12d862e957b069c2dd4abb858608ca55cc2c30d812a9e342875c952b170c31985da94572a9c54a8a2a956f08742fd4ab3843a17da54aca95020e145446b807f00ba016442686310c7618cc46f88db1562238c3878ab30f12231c37f81a7156a1d442a784f90b0616ec074858b003a02dc240854c956b1c7c46783c113bd2ace54a863111ae18ec46f805d00b21d2c3a9871f09f2160a558c71b0f061d2a54ac8d7013e02741c18a2b0c6218ec31988df11b62a541d488c7155e238c3c1869b0dbd2abe1e08a9d834e0ff254cc71b0f061d2254ac38301860c6418688be94570c6446b89f78b86176a3e5c2e7065d1eae04e8099043208fa3cac32d044a0fea3c9c46b0a71089e198822702211cfe1dd832e8633148c46b851f11960c6446f87338e1218ec2b2872c863327dc45d81e503c6076c399851f119622dc45f88d70a2a01fc02e8059109a1cfc061831901d2007405080b709022a7c43f8849011e1f2c21c800d0f261e543d580570ace068c27884d9119e1c7c515854c8f97170c2ec8a990c62153c2a887510e3e233a39fc8d713ee22ec0eb81e503c6076c399851f11962a7c45b88bf0b9e)) (q (ReplayFast.packedGroup 6 0xf4c4c44c2d81ae1e743e34c1383c60e1c15e824d182530ae09b897e98532a9c4844c278f8a1eba612c87d11c62584610893c9847025c04985be98431c74607857f0afa307e33289cd0e9530764678019002a005c4104c1b90ce22744668903183307946024c17887e00344064c158b861a944a64c138c7e09c2608c7130e32254a607c71d0e921d341d68664981b1f3c3dd4c0b933610c425484a70e9130263188748980f1e843ef4811835211bc40887de980b0b8437c8309167617142e380d301960e344c18a771807158c600c43b09dd2ffe3ed81a897fb13642a885b70b7626e43d887df0352051c2994bfb9112214c45c86ff0ec20f541e98bf98aa21be427885330a6217142e385b7014a12bc4ba4bf78b7628142b1898897eb0e1444b4bf38e262d7a5f8c5a50b4e00625f7c4bd08c12fb626784cd13112fae07283a706412fa6494863b124d2f9e2aa895297cb062c0d84be385560abc0ea421b843617ea5f0c08b09822f7e317827904b52f7630185f297b71304218458780c6017c2c38b3c97b300fc2874bd78e161c244a64bd587820f444904b5f8ec22b545af4bcd979a2f4e4b0863b12b52f4656a892b154e24a25e7c191027d2f364b08bc712b52f2e51588d2979320f44168bc78b8617625dccbb912ba18ec4ab4bc5898a16a45e1c1950a1d2f06018802f06452efe36686d10c512ef6221845a97770c8419382f303f92ee631a864512a92ede007801105f52ed628e88f0976715544a549f9806611244fc4bb18a0a05ac27f4baf85ea1bf25d6c10106912eae2aa8820913f006c17a889e949b1c3453a872d0c8a245a4fcc2fb007e01041a648b380ce04fa457c031005e0c9a455c0410bf5221e0e58886914f069c4fc48a383ca269a44fc0df11370c8c190828103f9225e17081e50609224e1dd83fa911f11f421842798c5209e4317488b834e1002443c27503f5220e38f8a4c804321d4010488190ca220a423c8611101210e42e8842908321e4420483f90fa20fa41ec871107920de42c8836905f2144417482d90da20b2415c855105520864348820811b2134046481f909a207a409c84b102500f6016803c806b211401a480580462012025c02d009501160488044808f02440234045806e0112023c037008d0236423808c803300640464017802e023200ac0150119008645580209107226c0104881912e0082421c893004121064578020907f22cc010483d914e008241bc88f004120be4438020905b228c010482b91160082410c89f0041207e441802090272204010408381060082040c081004101060208020807b00f40104035806a0082402c843004102160428020807f00fc0104057900a015a006c80500191f2640287c880f320ac03c479f90561e7a3d8c8370f611e8641b87a08f3b20dc3ce4811906e204a3fec8370ff91e6e41e879a8fc720f43f147cf907a1f3a3e2c83d0f891ea641e87a88b9b21042e647ef908220423f6c8410fdd138e41f84e28fcb20fc3f647bf907e1f922e6c82d0b991ef641785cc89c7207c27147b59042138a03cc7bf00f11ec63de807880af1ed402b47af8f5e015a3d0c7b100ad00363d0800c8f3f1e7c006479d8f3a00323cdc79b0019294e00c8a52956b1c1455a4a5180322942502c6ff1409197604d865c96371bfc58d4b2b80322caa526c78914992e5e3818b96935b0ea44d64a678e26299a5aec2f716b92d261ac8b4881e700e407942c9812a0b22163c095058d06a604981a881af009c06b497b8e2625ea162c095058907a601481e883d700a40f540f5807203d2106c03b0419083e01d820e842300ec108443f805610fa21ec02b0879266638d8998808b009402244d1812e1342023c025008d035601380d497531c8437e4ba78e0e2672527c033149d296e01f8a5a89af027c26b40e7805e039a074c02f01d103ae01780ea85b3027416c42d7813a0b5a0dac09b0369012e01e804a8363026c0d84105807e0412110c04104410b6e04e82da8367026c0d949818e4a2602229c03308a50806018820083fb00c40fe41ff806207fa0fdc03103f52cfe24d8b3e94c300cc5304ba588f6150a5d1c6590e952e8626284bd0dc12e7e36d84bf0dc52e6e23d86a70c511ee6024812e8f5b1c1c5ce868f00f21ee442087ad1736190c320805694030314087465d8e9628043a6465b8cb6197403547b78f6e01e25cec56b07421cc25cdc72f0e5a0e841cf856900ad2e6614e829b06592e5e1ec8b958b2a1d825c9c0cd07420c1a5c8c157060d1ece02b882b0f652e3e37985d8971b18c42f64b8b8e122e2631a872e970f155449f4b85831610825c1c7070e5d1e5e3cb800c930b0b1402b89850ff1202e41e880a97030a3c146832c96ff0e0c5bec0c3060d2026420880896f718cc4a14b79809204925bbc70b16eb15543964b738a9e16ea58dc58f16352dc62cf878096df11e42184b6d889a179a50fc6310d8d19e6318862a8cdb19b450f46778cee01a433c4b6b8e12267a5b4c5db0bbe171421e4b678e4a18aa5b2c219068d2d8e17383d106f52d864bd875f16bf0f044904b5d843a0d3a5adc06700ca19ea5acc5750e9a0fb62a38543050a057c4cd806a87d70fb404383ea96af15ac39881510b752d560d3810e96a71bc41824b518afe15f40354b4f8aa2163c5704b4d80ce01a41d94b4b8646) (ReplayFast.packedGroup 6 0x21e42bb84fd00d631f44af86630bd909ce242893b128e09cc29fc44f0a0d09ce34188df10f215dc0358c7d12be198c5b3827304aa095c29f872504f114fe46f853f08f611f442082f9185d31f646f8879154e258c3368c7b8bfa17a2619cad5125a1d74341887711ba22b4619895f0e4a1bf417b82f9108231e623e82790c5e096c614c21f0bf5306646e88ad078226743b084b90b2a2d624b4c71f12d221f4471890d129215d43a6874907da0e0c142889712b6292c32f8c19076525a64b48c28988f191c26786be986b170c3488c34987706a42de4c2f802a290c0604c2992022264464886511961c7c617858b0b2a164c1f6899116b224c41d58a4b0e962504318866703ca30ea5acc2e107820e14623496998521c7c2ba874d0e920a141c18b3d18f2162c5ac85470a86017403f8969112e141c469865f167d31e6614871f0aea1d341c18749167a1d841e08c79112e31ec525865f0cd2235c55388da98f715d459e88d31842220c4aa8aa712ad31e638f85750e9a1d241428631167a231c1d983ed02be05a42a58507098210cc59f865f126a31ce0f285de80170eb44e6899b0952152c0058506985315d459e88bb07da162c3b083c111fe30844418c29120d209643b88dd0b7616fc2478057104a15c24fac29713e9311e183837b07f62a741fe80a5028e0adc06b87c50f750fb638f874d07da1d2261dc9f7128530be43288cb0e3e30bc4a08a4b158624c2617c86511961c7c0f28bf51262220c4a28a951286307e60785790af6307a60dc6650e9530660af81690a96141c5fcc4c1167d002e05b8bce800b30440058005123e244c42b888d117a247448a8bf9122e244c48a855109b2163c29985310ec21d741ba86830df230ec309891897f3145c2a884d90b1e14cc3b0813507a60dd45fc480f8bfe17aa25bc4d909de14cc29887610eba04d424484b7185d188634b85f2841f1a144bd400585c2002c608800510f622c4470890d12ce25244a984d90aa2145c37c8ac909e213bc61e80d3019610ac107858d0b2230644ad862115062cec1c189b712c2172c3ce89830fbe29dc0d4848d0b81188621988e1116221ec0eb81d90bda260c3cd86310cbe19a453b87bb12c2259424686890d7d083e21585310b6e12242578a77101e260c2e5846e800b0b840058c11041e00142c785950b2624fc433889d119a254460d8517129631cc4b987bb0f6e1f6c3fb86210df230f46218ac909de13c421580d30196261c3cd848d037e170454181a89887159c2b18986987b0b8462346218f5224fc28b88cd113a219c17086f309b613743cd81d915060c2459d80d301a213a41c681a9130e17042638487099e01144a782c90c1208b461e8c4d038225343418620800b083c62185170eba001460d894b12a21a0c61d894d154e30dc4a74c1b8a2e0b840f28c1b18ef0c2463ac6f309d61772002c76107820f4c1ea8c230eba0b8426c8551184a2ff437c853109de13c42dd800500ea184c24480d31021310e107893f128e1d8456a875d0782310c63a894098871a0c61d894318822a9c2fe8c4298eb0f0449888991192218c43288cb03ca2cec619838306da250c38e8c0f0e96153c31885330de6176a639c3d30ebe1a0c3488c3b1299314e0ec81e1154930962a884d915912fee26d84dd1305083e170890b1202240c2c7875d0d06083c4828c3b120e2a9c61b8908841f163c28b84d917f5002e6298c11184a083c48b8859117e247448a858f00162464610879395862442005c58f11f6170c45e888d10ae13943b0875d07aa0f4c34787bb10161e4c00581db0bb6177431e843c8f27319c37b82ef06ea1e4c3cd4c6798b61be44dac4e10f35083e6128c531822083c63389b512b2234c436894b12aa163c6108ac3126926d65fa89b50b1e21a44678951129a308449949b583ca0b84182876106da26d44a88c6f8a3e31b618480c30a062b7c2a786f30a6526d60f283050706147c18480c30a0a140c56f84330a9e1bcc2ef85330c6226d44a64c67841e3094608890b1176215448189070b1e308456188fe841f30946298c1118ce2414481858f1112214c45c8c6f06522c6c63686910fd2083c2e182e10df2316c270879b03be09440e34c7195ce2392637ca3511f931b62c78b1b0d221a3c3dd83d50ec1319e6128c5318cd30ce0f285c30bb630cc59d4c6b859208d2634c1b1083d319e17084e51822319c2c7894b10ce23342e181e50df2176c2ee8305061202a431e863f08520e3c2718a7698cf147c1708aa718ce170c0f28ade98cf255c3018c50984b314c6088c2512a531960d38112984b247c612896695bf177456f8308984b0b844ad890d03ca238443d84e517ea0c14612838f071a170c62d85db0bba18f4631c7af101610f2630c52118bf03f42864c5d8b1629aa62dc5c909be1be262cc1a90b81315e0618c55870a0c1a629c5ff18a329ac4d885f3098a06542d44c4f8bd6179c14181fa989b19a436c4c4b86b2312607e8348988f0e340f08304988b0b0c445497589c2137c09a89749887248c49889450cd21b6c2fa85e905a608740fd4c4192862a9c4a24c3b8e3a197c31487490e96266c61d4c3f878224ca61ec71d0cbe1d243a585e7094e30ee0b6858298730b0c1fd4c378bfa17ca61ac5db12e618f44c34c338ec21d74347863d0c7e0e3c618c3d5185f))) (q (q (ReplayFast.packedGroup 6 0x32944b48c3d060e0c244ac8383070a076460c893b193a0ee41ea83d30d061d6c6488bf70d1e1a2c0cc895f12c6107c39282d3059e195c2fe862b0bea33060e7825a845b242c293822c93bb03b44ee422d8e262374456822d12760f04657cc19150508b6083887711ba22b41f98cbf167621dc46e8c3d0e260fcc4568107197e0b241e983d512d232542c987b70f4a32441e8892d06b20ee41708383195e1be420d81c3056a01141164cbf987a25a438981d9183232741ea83d30eb63252657c6f307e630f44b481070e2621dc46e88ad05c20b241dc83d507a20f4c1b58c95125a164c1ac80fd19220d3410181c6980b03741708005180a1c4c38b890d12c232bc47c80d1060e0c241c181e5136e256a65ecc830cca291a657c7130e2e258448686ef0e3e145c657893d17ea2a0c4ad81d70cbe1d242f6854f197710cc2774caf8e26243428b8c3d12d2041c47188e1116221ec43e87170dda1c7c1708a4b12b6079444b85db0bba0c241c18371087613b421c80cb14ee015c3d7898310661ea40e38655008a081c11a892f056a1af41ac85c10332108a602cc05195e243265cc93d077624ba657c8e311c222c443d887d0e3e0b842938517194a25a461e895b149624f41c28a83060e07640658cb9195e30bc09c837a99731f5c3ec879b0f42158c21a4caf85c2238c43e871f11c222c443d8ca512b6292c49e8385060e034447c83bb195224ba655c2f705f220fa654c0fd131931fe10e85130b3a09ca635c21f04e53016170852718fe0fcc6028caf0a2e26f44b48c3d0612034465c8ca919560b241ea83d3192a164c3db89730f4a1f6c3fb8a77188606a42e084cf008a31aa64ac517192a06a45fb42c985c2145c18480d1019630f44b489bd133a1d842ca8593053632443db89730f4a1f6c3fb8a770faa310c0d481390b820e0426781c1008a0b241164cb985c226f465b8ca5006e00ec1184cb78122025411a4cb58df2170c2e382110d260afc1174cb389ba03d4087429b85220a6c1174cb1852e2622657c3f305c2149c01481e503b2078428b8969195232ac64e8c190eb60f541e98bf7192a06a40688c9113721a3c2db856318a61ecc656c6f909e610ac3de4c918a2e3242655c71f108a21fc52588a09833145c3b085930b2a1d7c4b481d900520b8460c81e103b2079401482e10ac6310c62987b312e61be434882970f7a10ac1bc830309e532a638f884b011e292c4684c19993e306426d84ef183f10ac37c4c198f3a1e6c3ec87bb027232a2602c71f05c222e445d885310aa22245258517120a301445d871f10aa292c482888910a622e460f81df18323272654c297070132660ef896905c2327c65383031931329e27884f517f610ec53b4ca3870604c41bd4ca18f6e25cc53b8c43087613d264ec51712d21d743af85950b260f4c648c7b70f7625cc53b8c43086a327c3cd4c7f8e3e149c6488c7f0b1616542c98c9d118e231444a885f0a2e32843ad8ca51912328a652c51705c20794602cc771809328e4b482e10e961d241c1854f06f60de464f89f49943145c61e896910be225446282e10ebe2d841e987b70f7625cc53b8c43086a327c3cd81d90612034464688ea993f137406584f0886b136c21a84ee993b0e1459d8c9118fe16542c983c10ebe327c2c58c9c993f0b841c28794981b0cbc5cc8c0d01e5327617083c1070a2a742938969060e032c64d8c8d1122230464c4c9b916a221464cc37b13ea0de264bc5fd0db5323607e851298ff1c7c170876107aa0f4c1e088c7118a225442f851712d230f45fb8c9503520344646830718fe0e0c3a64c958fb61f743db8c43192726e42db4c9185c2149c45c888911fe0f041c2875f0ec216542c98969060e0dec1bc80cb13e9291e38f8a46965b151c59686fc991f016402d811f07661d32644cc8b191219d44c883ec9913322c1f6857b142a32223f9c1390fe6094a646c74b070629b2645c86d0cbe19a4438868510e932263328c8792ae1a144aa4c85926e1a1449c4c838e3e15ec5244c818d821afc15c8bec98ff18c42bd88611322199433a8937126a31f62e18c3383ca176a60cc85511761c7c44189090d0a3062617c385033e0ff260fc38d10aa22ec38f82e103ce0984482837914960f0447f4c19983e241a4b4c2e1071e2096069830681bb001406e87050e261c5c4868967129225842ba874d0e920e0c32f889712b50376002896901ba259a2bbc18b083d09ce00c80150081037606e858b14d6251a0a4ca2f065903764858c3312b2251c485876107a60f543ae8c3d0a4e306446e88ad05c2209406e8305060e076406181490aee257c61789730d1609cc4b14c2f8faa1fb4129837f014a04e22bbc94718fa15dc63f850682931d841e983d511ba22b40a281570292053c63e837f0b7a094c4dc87ed12e5037656a892d0ec20f4c1ea8383071e0372412c6831216237c43c81d70612030c412895f0e4a221c317862b08ea198c2f2806b0aee141a412c68311ba22b4553868f12c61edc2fe87f70bea0b24101822e81bb1d841dc875d01ba1a2c347896312be09ce32b8c7a81bb24ec4a3887711ba22b42938973130e12141398c2f01ba257c63f84ff0bda14543188657104a258c0cc84cf083e0ad43634c7f889e251a06ec68310f22a9c63e896301ba17f42fa85eb043a11240204c2f91be) (ReplayFast.packedGroup 6 0x337209ec91f0e1a1d74341876107721ca42568a050d1e1a2c0cc891912361c9409e83830e5e18c45b38277076e057c2a385a11852293209ec859083e0b3c52687250b42040c2a1854716ba11f409e808099bf1d841e983d50e621cb42db80c9072612444c4437d86f20df4177813899bb245c48d891916ce221c63d481191ce12dc489881116332b54573890e9023162c2908c61121e0b9c1e88b18896f204448a88bd111a215c66e851709b2163c2b284f1019e12dc1c9873099bb163c3b083c107a60f5428b88bd111a2ff2602c38b1539293645f80150032005c41b48118aca22f444688570a2e1cc43968ad701920e0c1c98395122220443af87610d0616545268c050d1a30dc48d4c0592e601e44c388390c9619043494a4d8d0629346024cd9954a13ba408c6310a2e159445e888d10ae0ee41ea83d312e6261c32586410922125448d89190b8213bc0cc8c9d083e06dc16982cf04b61a5c5b3453f800a10d4257c90d01ba14fa216c42d0b7616dc0d484af0fb620442e58982902313bc2dd85b7091a20425c3c565170d10d621a800519b2336e418890299b310d4002870d19ae20c4500c867119a28025ffcc23019216ec3db814f17fd335e4188c9299ab059c0974cd38a2a32d4668c8f11952249a649c8cd113a219c6494cb195ce23ba504c0dd127e20c62aa8a7482f705ec0558138886b10d44188005121a14fe53a854f0722252444b895b05c214fa418c435000a1c344188a091961333e00c8015198f005c4154cb18ec2164c2ca8b9d1112214c45c8c97872229d4397856905c22cec1bc875f04da32c2504c70d141131c605280d694132fdc308ca090a4e29d42a7861114062802504c52714ea153c308876114ea162c2d585af14022824630884e984f309c06b4bf79192218c2938a0185c20e4453a8b9d06f61d842b48595192d20c621a80050e1a2fdc48085270f5b0f4447e888910a622e41e983d505c20e44638851d14ea2e743978b3b060e15a413680c51402261c3d08a770f661d744b987d90fca20c43d6868b0272194c1bf81df04a52fde21a80050e1a000a3e0c027004a1f040884a0187a60f441ea82e10b2616bc3d8897314121f643e8898704ca0dfc09c8bf7140132d62278504938b03f4095400394ea153c001861185c20e44464889711a214fe18380c30a7d000e17089bd138a29d42b483910e5e2e741e983d50a4e0b8465a8039000600dc28e8c3d192e044c3d9837f0b5e1fd43ae861104a532d62938c9394ea15a45ce83d307aa0b841c88b3b187a325c0ec89870f660dfc4b987f50b26094c3d6875c938b29d42b4854f173a0e444e288ed110a213c44b88f113f2145452349f987820f4c1ea89f8948f113c27f49f9987a261c4b98593148d271653a854f07820f441dc8391138a324c44a88991122225c1ac852101fa22841a482f705f227e427f49c590c6217c42d88970a420d6407e886b0692271422484fe992729d42b483910e5e2e741e983d50a4e0b8464985ab0eba1eb465a837f04ca261c3d9897310621a2c4518652996b0f541c88c9785c230f418387a1014a1f6409c4c9387aa0f4c1e08b9d14ea15a46498c89148f1f74523897299270f4c1ea859312e6322661e8986948f26e40d485be8f971854129430b81a60c2a3c9c2e112d20c1c0658138886b037400243ed8b16323206ec56514e903262c98c9280171edc21a8972800b001406e891f10b222fc48e87130192244c2ba83ed0b161e4c38f85750e921d3400583ec8f332fb42db46578b86246214dc9190d0a246a13ec71f0e9a1d2c33a899081931c4c48e88bd111a215c47d8517148e09f43af87610972162c2ca865712220a6c0ed81e301920adc1ff87cb034e239a064c5170f6e25cc6218c9d09e213bc21d843914ee03243cb429b917a223442b829b12e61f2c47381a707fa0e241c38ca1018e31d43cc465791f6291c32b81db03c61c4c3b085950ebe12e434188bd111a215c52588e7197a1a34602cbdd1235292e38987610b161f2a32bc6571239200638987610b2a162c3af84b90d0622f44468857053620043e588e714960526173814894970a6c2ca84b90a2e1c4c6598cc709e2159c65a47cb8a46143407680fd0f96243a400cc750f6e25cc03c88010f321fac17780a3014a03241978c0506f509f638f88bf10b223ec48b8a4b12221d7c3b086830b1632243a58749070626441fd827d0586325c48d4a47923a1c4c1ea83d30782291c4884ccd83b6078c65ec5170f6e25cc6218cbd193a13c265ec0cf018e10d653b84350f2d291e45f88590e3e292c48b88bd111a149c5238883197a18c448d89190b861a1454b8a9f0c2e2a9c21c84b508da1fbc4b94cb592e601e465087990fd620e41778cb499970f4c1e883d50a2e1c4c45e888d10ae162c2c98cc709e216bc664cb11021d331e3dd87cf12e61f5437986f709ba176c07a810f0346328409c826506fd1e6666286f90bba0bb43cc4cc58b8e17143cb4c05980a0e8a659c5170b261edc4b980790f7620043f587cf180a0e8c621815102aa32cc2784c0584d209bc108c22f0bb6171c1084657917e216438f8a4b122e291c65e863113ee2462116c181065d037600280dd180a242c4b3822d0cae23da661cc431592327626d84dd0f2d2fde05580f48caf034428c871310ee237445682e10a4e)) (q (ReplayFast.packedGroup 6 0x1c4c3ae868b0ec20f041e983d5096e1ec43cc87df0b992e464e6875096b329ac0394a7191521e2444a49f992421e2449549f598ba01ca3ccc2e10f311e4e3c486690cb224d449b853f83ca30d2181c683059317fc2f9407585c20c1c1bd8379019605fc4fa40738e26001418180730ec20f541e983c100ea22e44448903120213642a8851714e22ff203ac7130ec20f041e983d50eba0b2403a894710c6232444c893f126214743c48c3d128a1a2c5438811130e2fb42a985b680eb01d464c42c985921c4c56a8ce7124512de389876107a60f543ae868b0f621f7c1e082e10b9a2ffc1c7830685931c4c3b08ce50aa2159c2b18867113a233428b89f880e7163c2ca859310ce2274466890312a224fc28b8073187a25a416483d3078220443d8893318861f7c3c481a9129e2fb42e043038e2600142938303096e1d843ae83d507a60f0429f890b1172214c444890111fe1e24484868b12e61f54621838d05c22cec3c9826106fd14fe389876107820f4c1ea875d0a9e14fc03a89471196219443188c9113224c438f8c3d0f122514620868b150e25cc4c38485092e124c4e687db18e625023edc65f0ea101d62b3856301a21464389876107a60f543ae82e1187a26fc1848c2303ca076467487b300ea1a3c6298cac8a7f1c4c3b083c107722b5429f88cb10ca23b44918ce312611e661c78b908b9b06a45f685be8a7f159c389876107820f4c1ea83b915aa145c61e89bf18463254422887f112222146718894896f153c38982e10b1616542c984b7121622e4429888912021c7c2a381310a7e23940688307071a310c40885cc8a7f222442988b90b261654389853f0b9b1d7c2d5c38106f6098c14b8c4312e514fe1e88ceb11f912de2d685930b2a162c2a7871305c212dc29f894710c6232444c871f187a2d642a3893102622a1c3c489450b561d7c1c086830d0a1a34125894312e61fb44c38b6704a6124c32f81d9038a17744a045ab8eb6204435f8497130d14fe2d585af01a214fc04881148a7f149c03944b78b2616542c5854f0e260b8425b894711922264476871f187a2d642a3893102621e244a28c8d12460f444bd89d717320e04342820712e61fb412944b78b16149c17084b70a7e23041e88b11065d14fe2c982e1187a26fc62187db07a2224440844b78b1612dc64688b4896f164c2c58527187a26fc62184b70a7e0b2225bc53f10210c0e3898005060612dc56a88fd1246230428b8799193512de17085950b2612dc45c88531112240447e851707a225ec64f8c0d13ae2e640688ac912e60c240dc8c9c896f164c2ca85270e260b8425b8c19128e232444c8923187a0f444bd8b5912622a1c19789d717321e24077820712e625143ea87ed0d0a04e41298380896f164c2ca871305c212dc4a388c91132248c1e8897b16b224c4606832f17321e240038009014602bc4b9894506121be434281e50b9912de25b80970126145c2e044b78a4e0b8428b8969096e1f6e164803900760ccc44842c9937e1c4c65782c8896f26fc2c985950e260f441e983c117aa24b444887890f6e27e449587db099e3162181c71305c2001425b83030ec20f541e983c10f32242c45c88531112240447f851701a21e244848969060e16dc1c68bec8f331c4c3b083c107a60f5464c894710c6232444c89310a3a30f43c48945150e1e6264cc7130ec20f4c1ea8519197e1c4c0648ce88607149c38982e10b2a164c181890b1172214c44489010a2e034427a8969060e0c242198385071a075c47f878912120ce43af86851932241c4828ced8cbe17b219cc5930b2a0f4c3ad88110f6e2fb44c387f7092a0b1436143038b261654293871305c230644a388631192226438f851d187a2d644988789128a2a1c19c875f0d061a14346894312e62fb43ea87ed0b820c0c18481d703ca250432f86fd0bda18a417b82f9085e2202181c2e1018a042c09c837b07020c0c12981c104610ce644c88c90b2616542c583b907a61d6c3db8338950f0b841c78a8686732264464886310ca232c5f68a770b821b142428199056a273420c86fd0672144a60cc5270a3232fc039cced01a2164c2ca871305c233a40398c19061133b61e985930b2a33a6068851905c230f44df830903b232f401c8037022112de38984b7117621544728ced19d21d82676c3ed11c933ae42a88bb19d30ee41e08ce311fd12de00284b719ca339e65488ec99cb145c6118c9a99c70d64670c0fd069a087c4ea8c7e99371c4c3b083c107a60f5461e8969137e32542dd85b7115a22540d487890fba22a42678986896f162c25b8c8d11d912de38980050a2e12dc3af8cbf193512de28b84b7197f025c04985c0993725a42c985950a4e1c4c17083ed109e221464f82c9070a326a164c713197e0b2225bc969187a12da66ecbed18b112de28b84b70056009c27a44b78b1612dc29fcc8d110912de1e083d30b2616542c587b70fb606a42e08bed191a04f647b88eb0f1223d2002c0050e1a14fc48f813d096e244c48a858f15aa243c2aa88bd111a215c398839519ba147466f4cdd95ce239a132c3930e5e09941bc481187aa0f4c4b942cf85ce2cba09ec53f000a1c3448f84b7122622f444688571022147462e8ad50ec21d745ab890f07aa0f4c1e086831222337c2a78569027a25cc4c383930e5e18c432886430c9a) (ReplayFast.packedGroup 6 0x3d409a894912d20b8448687950a2e0762434c7af101610fa3d6c4cf092a1afa3cac0d111f2162c39dc5230a15123e2ff85e68573172c37c41d991c222c443d848e826b000c00281350f1224f454181d710f104d648689490572145c4b48c3d11c621f4170878f12ca1e542a78551026a254c1c1873b0e860eac4e68305060e076406587ad0e2e258423a862d0c52150c2a582ab0322167400b825a8f5b2384458887b13ea258423a862d0a96092c098837e8f2b0fcc47c88e1116221ec43485bb0b6e066426785230f421f7c0d48177065e24bc1ac80fd0252030c1848c5309e104d61f9851712d222c443d82e10fb6258438b879512a6154426c85330a62327c09a86f88f2b1f6c4b0871707e623e428b8969187a238c47088b110f621f4170871f0ea218c4339867500d606bc3ca80c3019605bc09889f504a21eb41c049f593ea16dc2678a7717f6260c4fcc5c90df127d62b184e90f5e1be42e4879a8f5b23e447088b110f632a449783cd079e320434387ac8f2b145c4b488e1116221ec170848f8612075c4fc42b98b9e145c4b48c3d11c222c443d82e101a229b41848383070a27d449e878912ca2d64564854f0ac61f6c3d7896110161c5c37c85c9087d03d6001890d12ce0b8400282b90f1224f41c28a83091e162c07a88f918c224bc1dd879481eb24f41c282e1121a0c1c54181d9116221ec083851d034e2a7444580c506d20ee41dd83bf045624bc08980ed01ea0d243e68cab084a1e5a247c003121a259c00282b90f1224f424788f90a42243449e8385112e256c1708307018632d2308c1a502ae16ea247c38511c221ec170851d15c2069c54183070b7e0ff444580c5091e0eec1df822b0c22044c3e680f485733174001890d12ce1394458887b05c20ae447c8c1912b6079444b8309071e030c5568c1112a614946038adf026e17142e38c2c9833000c47c82e1000a30643a08525089e14140618995061130660018c1911f112de06185068573000c4868965187a259c458887b05c214745438c6d12b6079418484b70a9e16ec2db819d021625d415c8234896f0b840f283090186141c25b84330e3a2a5c4b04c6d800614744718107009631b2637c54f18b131b62278c6b0a9e16dc263851f08b531ae2278c598a3e13fa620c0a301e52ab638f8575096f2ab425b4c3b8a42140a60cc521148d301e0f2830901862fdc636895297ef15d42814be18a3e140a3edc71d0fb52826061812a940302543624975812e2fb2429cc9d0df11eb64b987b118861f7c4ba4611950e32222dec385187110b62de854280e71f1406b400380e6000c66d80dd1202222442988b90e26149c3d6876113f616543898b9d192d000e03980dd0e2610b4001883117ee24fa001c71314120374001442d80e61c4c216858f0c22324c500461189ca1c4c0018610885b139438987610006335a09ac13508592efe44385e8972317fc2f44b5998a6139c538c4cf0b6d27e64fa8433101d27d627a84f30ac6314a4b7c2f90df924263f2825290f317f433485e8890f155c24348698b7616dc0ba81a9099e301a41cc3c10a7f0e1454e436d8e3e15d42a1836d08ea18945c844b7912e31cc1c18aaa890f04cc299436d8e3a15d437e854305f20bdc23e88aa827b1c7425b871d0dfa0be417b8c79115501ce4fa8073027a0db447b871315aa2b9c496436d80e629ac09e890b13ea01cc24389510e261d74341876105c20b244ac81e5112e0db46374487827a242c5438c3d0e2627d456a892d000a1e2c3ae876107aa16842ce88df10ee21e446e88ad0d0614fc4af848712b217f42fa821d18d514fe39286fd05f20bdc455847d177e17ca243c68f0a7d04f64fa8073027a121a2dec1910a95121e00287130ec20f0447f878912122a9c483875d15aa23f438e8683090e1c4c3ae8ad511fa1a0c37e8513068617ea243c71d090e12de37e82f717c22ffa243c71d0dfa0be417b8c79105504f6039871313ea1d843ae8ad5000a2d64243813d0d1626fc61e8869107212dc28a89f9071e16f445a896f118116f61e083d307aa20443d887df0b7a32c449249f98e262b541708897060e030c669497597da30ea434cc3d137e1c4c56a82e10aea20e425b85150a06030c18481e5148e334225bcc23096d20e64428ae7112104f6002807313ea2d6424387130ec20f0456a813d15ce27e23c9c1a90f621f7a256c5bf091e16ea243c7130ec20f041e9851d187a26fc5438c23107229c43c98869095a20444c385530b6e121c298853506da25d40ec8b3a895b12b45ffc5a9119f06544d847938e262b543b083c113f214746118a87137e30f41e983d50eba16842ce88cf0aea1c7c28f8a470f25233e38f86830d1e233c3c489370cb21bf431482f905ee11f442348cf91b61bf417c82f7004230a400c48398a3a2a1c4df8c3d0e261d7434187610d6a2a9c345878f119e20e401b803b0462079416488a0919f0b842ba8bff006e00ec467823297ff15d46118a8707a60f54170881117da261c2db84970d8e233e28f850301860c244d8822b01da04422decbed130e06a42a985bc90d324cc3c4894e9073308c1e983d517da20442db89870a9e154c2498485092e21a4467894d18e6273438e87db12951e4e03c88390f26255c0f28c350d251e4e3c48793126a1d441c188968b9b057405b80e6896f)))) (q (q (q (ReplayFast.packedGroup 6 0x14ac008800f00262bf441b82dd060a079468b4d198022003c0098afd106e1bec1c1874b0722210268bc8550c0a345a21acd190c0a0044007801315fa10d268ccafd0a56345c0098011001e10d637f8755086a20da68bc02d0062348a295c0130022003c57e883710c20e142954d13811a0f945db4cf187ce2eda295c011001e004c57e883705ba14ac4e2ca6d105d14ae008800f00262bf441b8861052e21f437d805f005e00b4689852b024a33bc67881b28a571bec28480fb1a321de214bc0130022003c16e8a6d10a2345c421817f0a2a27120bfc71307821bfc16e884b108a008c183830512d20de41bd899d0ec227ec1fd80cb0376099c14b817f00ea14ac0054d178dfe0b74017802d078e0cbc1fe80ed0332049257ec06100be00bc01682f1115e21741c18d1715fa21f468f8861076a346c6928865028e145428d8851025e349e0cc83fc828f1c4c38082dd109621140118b6306f226744fd89d7065e0ff41fd817f052e0704055814704be25cc4c3800b0faa15640bd4d25806600bc0098011001e348628385750b1e208268fcafd10fa347c0098011001e0bc442e88af07060ea469088409a470b541244d218026004400787130df61cc45b1854f02622cf42a388650ab6208268fc71305e221742c58ad49a3b153c59e856510c9346e42e870117e52bf668b88af07061bec02f802f005a2bf42d285a7011a1a8c3bd83e110c233bc54e8851024a14246894afd8df62bf268cc6a30d42023268bc2f110ba1bec1dc83d110fa1dec3be86a30d42169c0464d1597f61f840f44d1380be00bc0168d029a2317142e389829a1f01840168031048a092415082da9a1b0b0c1174d0b8ef634262d385a507c202324e2c02f005a2712683c5c712fd341616188929a0704bc09581870365340621d843912fd33fe318864519fb17b443641858df606cc0c28cef0a8d33ee3538bde99f313042a54cf7805e00b40d680f9024933d6017802d069a049415781ad011933ce008800f07520bea678c1890ef933be0c581b299d706cc0924ce9875e1d343a986fb05060c7a331c1e713ed1986331866100d5339e071832099cb0ebc1d8806a934b1d2c3a483af07622692512c74b0e9217a40b68a2499c707dc2f44ce185861b1266ec32f19660f143db4cdb8bb6335e37a830492fb077c4be4cd3873e19443974cd18b8e0b8c37c4ccd8b4a1abc3c04ccb8a3a031c26e856509e132d60c6810499670cbc14c833099630314172830693df140c282816d13dd2f7e37d8bde995f112c62c4cad802e006401f4ca58d2e17d264dc43309fd326626c8532992f02d40734c9583ca0c24061850299270de4644c1bb04c2094a0dfc1bf03d53206068811098f3191435f4c6d8abe15846184c6185760fea60dc285076530660f28a94980f00dc01d88a117fb07941184a01812e28021e9c71307a62efe346875e93d719cc4f54b59996e07944684b198b861be258bc71d18352ab629c8531026e04cc2ac897e86170b841c7830a949710ec3238c7293eb10cc54b49e18ab213ba400cbf512951f7e2d5864d14ee15a4325872c8c9b15ac1ca87308b570e4c326872e895f04f439480f5123e00143c584af0fbe162c2ca85930e2622f4446885711f626742d5890f05ce275c5cc8a4b04ca081c4738cbd14d6244a3efc4af0f2b1c4c3b044af87a2243c257858b0b5722fc3018a531566144c0808836895f1c4c3ae83ed8c060db634185f2856f069c1ff42118a2e0b9c1978c0d09ba028c05585ab09e104f607a891d027a244c28b891f0422239c52583d1121e0fb41e0891111ce0f44487835907a60f541dc8713117a223445f885917fa338448a421181ea247409e8913123e1c4c45e888d10ae23ec00282110f1e244435a83c1169e069c557876113f626741ff8389070e165415b8cbd12e61e8c00382ed0faa20ec09c838104a21a4a108c91d0e2623ec1f98789123608441b68917095e25ec623875f0f2a0afc32486c08f2b164c45e888d10220f4c2c7859510ae32f44c381db019e32cc66544af8b1e164c2ca88bd111a215c3ad868d199a20021b8c1db19790db6108858f122a1c7c2c5836d12f6243c2ff85f7162e144a1b6c6830d0a0db448c421191f6145c38988bd111a215c56a87610eba2a9c1ea83d30d061a2c48c89730f761fa41b68917042232f462181db0b8e16dc35b85da84230afc32481e304210db638e865f0bfe2efc315413d81ea04f462e88e7123e1c4c58c413d81ea001447d8371122e12bc3c4891b09ca22f44468857123e041c28e813d0f2a162c2c789150aea0db23cac71301921d843ae85b70b76204426786b7034620243ca8986827b03d448f854f027a162c2c7891506db278428f85cd17ed04f607a800511f60dc448b84af0f12246c272891f0e2622f444688bf10ae216456a87610eba2a9c48783d507a61a0c345891912e6202409e836d122a155c2a989870c921e560f18b68895f03d448f8713122231745614371800a31ac3a082058bfe286207ac003095e03d20ecc4d90a6104d626684cf033e0ef44c440f58006259c48688e1116221ec170800501ea252428b8c3d12d204d44ad81e5112e32945fa830906e21bb449e80d10196176c2ee8789092a10e427689650f5e1e843d4879b0fbe01140e38235040a1af466e85b702f2170209ac00312ce) (ReplayFast.packedGroup 6 0xb743808d1b065e0ca426e8afd09e20eec42388af082e33cc4204afd8026004400783290df6153c2b288410e9a33cc57e4bf385ba1c041978c7310ca051c43e8c3100260044007856517e530c616e80130022003c380832f028e30c443e4c7385ba004c008800f0e020cbc0a3887d006600bc283854f186322bc5f9c841165f1e1457ec3bb10c122be2e886cf8e1a1cb22e8c0130022003c0028021006600c467f452b886a220220bc0cb018e2164428835f115d051e00287550f1e1c0416e8b2f005e00b407680ef10a2148c0938417025500160098011001e0b7402f802f005a00142e88d2b10fa14ac420878910c2346c57e8865028e31cc42e83c7065e03b45f986cf1862137405180ef09e221442a888210a46061409346cf9a5621f4002800f0022004c29588410f122184639885d078e174416e832d040600b4018820710aa181412186cf0be92fce5f9886d15fa21942e88d2b10fa0b7426d85c50e261be2618cd2b10fa00140078011002614ac420878910c231cc42e83c70ba20b74425884500461e5c6188b97133a27ec5cc897298e72bf44328005001e0044009852b1082346c3c488611a5621f4178883702ff0e140bf4c319a561c4c43e429783ce0e5c1824147806600c40078011002614ac42080050e8217b4436854f15fa21942e88d1b0f122184695887d0e2603240a3884305e231cc41b8385052d051e002800f0022004c29588410f1221842e88d1b1a5621f4585871307821d842ca8afd10ca0b7442588450046275c0a3821117320e1c1c48cbd1942171c0dc8c750df12bf62e880130022003c002852b10821e244308d2b10fa00cc0178507170a34942ba885910420bc43888b5e8a57346c68e8d2b10fa1c1c2e882dd1096211401187310e5a2bf4137886d0c9e032429585950722193442c8987186225cc178899d17322172697c3d717322672295c70701921d743b0870710962114011875b053a2d5c29585ba9a5b14144404d2b800a003c00880130f06210468e878715ae21825c9cb3d1101174637f887d066f1a6c5ee40058026004400786fb000a2e4c19b86ff0e0221f442183350ef50cde19b887d002600440078d2b10822e4c37d87790ba221840098011001e167c5d58ad69a5700145c986fb066e21f43bd83350ef2162c2e8886100be018c2cf8bb7061e1d342a7858315c234a65a18ca78a42214263ec5750a0d2fce01980311a550cde01980311a5a00142e888610026004400782dd10962114019802f066e31cc42e83c7065e1c4c5f9897b13f606045cc89730f4620ec63e88810a0e34942a78ad7108131f65cc832d0d6a211400980110046003c302882b040e1a4c64e8b1898e7004c008800f05ba0bc441b8b85070a2fd4432885514da0d6c4284337800a17444308337172617d219bc2dd04060cdc42e83c706592e4e2e888610d3621f437f868316171c4c58549c5861e0eca395cc6708d919fe37d867e8ba3174443e86fb0d3619fe68587788ba3346c00286b50026004400782dd10962114019802300621bfc38989c5167a219463e88410cfe17b443685d110aa0d741b18837105e334c0688b93061234a40ef856d194d174643686ff05ba34bc3078d310df234cc2e88c730e5d17462b7856d0b8e171416e884b108a008c39586510ba6174453b830509e6260c42c80c706be2142699cd170e5934c637f82dd109621140118d330e5a1cc4328864f1a62175c275830910b20bc442e839507a2329c10389d69a631bcc4258845004613d42ee81551a6134ce379884b108a008c2b6856f09ce17642ee86511a63076c5524d2f90da004c008800f10e218ec2e1872d1792139c37c467f8d6a00cc018867f1a5b21b4695c5fd0bd519fe0098011001e210437f86310e5e1cb40ac856d05ba018403185cf0cfe183c6948c73105534a6425884500260044011800f06ba0d8c41b882f19a6034453b830903be2fec37c8d238baa13ca639c1590ada1bfc16e884b004631cc42c82f110ba0e4c56a897b130e12e45cc88350d2531ce63981e51a3f13b41844c7d938a004c008800f000a1bec50d87490e9a20dc31886690cb233cc436887106ae31f441549c58e26271468dc033005e1454282851710c9271602f8063086a27142c44d178df217442774d13861233c62eb84f4938b004c008800f000a10d443286fb05ba33c43a58383061e33cc41b8359138933c62a786310cb2004c008800f0dfe032416e8afd10da21c42e186f909b6137435a884b108a00b401180311792176c54f84eb0c0633c442a835d06ae0d8c16a8243106e217441782030cc6077c5cb8cc3065a0f5c4b94cf19096211400980110046003c61981db03c62164653879706be206441784d10346170257ec0330026004400780310bda18c4334872d108114ae0bb8988886b147c5a14005802600440078033005e2bf441b84351102141c2a7800514ea2102002c0110026003c57e8837086a2204295887d170a211c37f8033005e141c2a78b430a2a15d469288210e221d842dd83b90332108416a8004970b1c4c0098011001e1bfc019802f0a0e153c1c283c10e621d8469288408a572bf42958cf11a261bec350c6a10b4a1de2295c6fb13cd10d657e86fb0a5610d443e8d171a321dec3be86a30d421b2c5c2808c9a330f7c5db4d179a3200cc01885ed10da)) (q (ReplayFast.packedGroup 6 0x20ac19c841f07061d1c44b8cfc86730a9416c43359a36051c2a7800f002600442958843030a04f4520858b0b76066444982f11a321e140bf800500421bec030803300620d5c20e84210e8e0ad416685ed0d82096c43686330c5a20f209ec00f002600442958843030a2bf41f9817f028e153c68d82f1106e1ca4002802105ba212c422802310fa04f4389899d04461d742c58d2510ca323441780d1150e29b427a838d067105fe34180130022003c295884305e2061439486ad02fe21345f9813c82ff346c0098011001e14ac42182f1106e0b744308385060e0cd443e8b8502fe219219ac0130022003c68d852b10860bc441b886115060e14030805f07661a0c0a3854f030a001401086fb108a00cc0118031082e214419a87810ef6162c3a086110b6e16ec2f688af033e21b443881e70d1225d219ac00f002600442958843066a0d0220bca9d082e2b82356c1470a9e346c0078013002214ac42182f1106e061437d86ff15fa21f443083850d5a20bc54e8abd082f0ee420b46ad801e004c008852b1952210a20bc58b0f01051e0078013002214ac42181850d5a21440a386ff15fa21f455580fd0d06105a0a3c6ad10a2003c00980110a56210c1788185028e21f407e84170d062aac1ac8a411a32131467a4aab801e004c008852b10860bc441b8b3d10ca25a40c2800500421bec422806100be008c43083b30ea218c435f86c105760b044ba896b877e30ba20bc00f00260044295884305e220dc59e886512d21ab442881850df6018402f884d07662aac20b484d830a1bec3c28d190ef5105e0078013002214ac42182f1106e001401088450046218420b835b10560b0c2de8c3d0d8e0ef41df8974882f1bec02f802f005a0d040928cef0f010d060078013002214ac421805f005e00b41f3834119d5051e3568851167a219468d80130022003c295884305e220dc37d884d00c2017c0318755095e1c4c0bf835b108e33dc4b581471636105c3ae4147801e004c008852b1086322c389800500420f4c17888370eaa12bc341868b028e2e4c5084c8b8e26322a356cb3d10ca004c008800f0a56210c1788837030a1bec16e80d1150e0c24183838304d60e143a8874d108e2bf43c2887d0e261ab4645c3d517291ab60078013002214ac4218713000a00841e9863105e220dc0c28845004625d435f868b028e322a295c2dd0e021ab4197852b16212ede1ff815107f52e4e300886c96e706941c483fc96870e1c1fd4b2f9a3600cc0178b430a0e153c2e081a7194d0fd60098011001e001401082dd1096211401182c107ea20945f646ad87a221f40c2852b0df60ee4597877c828f212c42289730f6e051a2e8c6c507ee17020a3c0130022003c0a3800500420b7442588450046174466286490c8e1be453b8c9d01a6077c18445d1828e0b744228023198a1be42ed81df193914ae2c587010ba221f43ca852b0ba306140098011001e001401086fb00c200cc01885d10c6217b44368633107a2dcc3a488930c5218b4356825a9127004c031889296e7004c37d80630ed618a426089c58b3e11fa457c1850df6004c031874b0ea21dac3148893898214ec23f467f8f0a1d2a2e8c0130022003c380800500420b7442280230ba2224c1dc8777065e19fc43088af18e61b1c1ff83fb02ea05441c38974915f1ddc33f886100260044007870105ba0ee41968203030a001401086fb00c2017c0168031056a0b0c42a823f115e153c4e2874c915f00b401880130022003c38082dd07720cb410182b5000a00841618855047e0ca4457885106c22eda457c58b115e2af2449c5d100260044007858b0652061400280210df61dec34186c10d7e0ad468d88931942211c6798b930e9a06645b94ca180260044007870105ba2e040028021058232825c9cb930309224e0c280130022003c4498199034a211c5c9ccf3083d224e0098011001e346c44945d180260044007858b030a1e144308d1b0ba20694449c5bb0a9e159c5c945d1802600440078005004206143c288610ba20b041c388928ba30b740098011001e00140108701030a1e144308c731a36162c65085d10b6d328668d80130022003c2c58005004221140118975033e16ec2e8c5d10b3e2082639c2bb17321b022e8c0130022003c2a78551172506160098011001e210438685d11a3a1cb20a3c0130022003c0a3884305e220dc0c28c31908229ee68e8a74830b004c008800f028e210c178883705ba29ec430838519620c1c42880cb030929ee0098011001e051c4218c3114f62902618c00f002600440a3884315fa0bc441b887d0006003c0098011028e210c1ab802d00620864303824494f7003c0098011028e210c57e82f1106e162c53d887d00061c4c3ae868317e708642fd4a7b801e004c008814710860bc437d878514f52bf617886fb0dfe21f43c28a4114f734642d385a50ef61ac404648af802600440078033005e145428d8d2c882f29ec410430f81fa04920a3c0130022003c20b80ef10a2051c0c2c8810a422d0a0a3c41701de214405180af01da051c0098011001e0ca437d82dd00be00bc0168d1b09e2153c2a88565104221043a6838319e60c1c0c28859061e04920a3c0130022003c20b80a3015e03b40a3887d1a3613c42a889c9104114ae1e8887c882f004c008800f0a56004c008800f17e6) (ReplayFast.packedGroup 6 0x211c42e886d06ae20ac0f2808d1102212c01182e10612033403086f30bb6177424a842918c501861c180130022003c0198063108e0d5c41582fd0342210409a82db0c6201840bf887d18221bfc37c417f8c6205fc33f4061801e0044009884110ba21b437385c3107a1c7403048458f121d2a16dc00f00260044420885d10da079400285db0b86161c41e41a180260044007803300c621744368357114620aa046c85d10da00cc03180130022003c068808d108e0d5c41581e513c50236068885d10da10d404683f300660bf4083822306d10236068885d10da212c011808d061214ac0ef81a10876261c3d380471441068642e886d09e60b6c5c7408d81a22174436884b00461bdc279843b087202343d28a77008e068408a4435872e079c18642bd857a078c117436d870a29ea122c103069d05fe42e886d0026004400787210e3621c431d8840806700cc30382448067004c008800f105600cc42e886d11462cf442c40338066004c008800f108205fc1b6887d086a1bfc257824580c600b40188244886b00cc1b6887d02fe1bfc30384ae86db018c00283df14820db40ca834886db018c00283df14821e1438d83470ef60abc5b54215883a106436b878a811b211401182e505c6260a030c00f0022004c42083830e961e14257403390c2004c008800f00c202340108d0f105600cc016845d098e0db4670408d90c200440078013167a20dc1c282e110ba21b421a886500c600145978b9306920d1c5fa830710aa034410a808d10a12e4e4308011001e004c59e8837070a018442e886d005a00c41dc889710aa092415a83fa965f0184019802d09a61172030c005005e00c40308b2e811b03e4046406180c2180c43a42db9096211401184f309ea1bdc5fd84970a5629da030c0130022003c42e886d10c201845fa882a80c31ad4031800500c200b401882da971b1bdc5644b858e361e0c3be4b6b898a023259ec00517812cbe191885885b708645b282db047d2c362a184c50c512bf60bb81790ec122be1a2851285b70a8c16d42458432091242ec0310066203a1a0c70d0e5d0a661c1886107722a72114c299051a0fea031c34100c6218411483fd10ba018c43080130022003c29188ae957b0bac26e86f8845308a453dc859000a00bc018838306490ed62e084b109a1017e002806100be00bc01883b50649217642e870110ba0b9c53d4aab887213ba53dc06310c221741dd8a7a950b156c385873094f7217419780ed045221640318861000a00bc01680130022003c018832507060ff40cc8127115f069c41748a78e361bf2449c4d90ab613c2429c397060a213613383fa8453018c430885d0e020eec1fa8199045120960938cef0a1908a642e82df065e08a4428802f005a03b429181268d5b1fa410645878e3a1bf2295c39910490fd61dd8a8487b31a143a2422980260044007885d0e020bf4031810706ca0b7c430802d006214740d383d910820d0419683ff04060ad411f882b058608a443a811501a2220409a8b3d1042153c570858b0b1e2c7443e43d990ba018c430839b114d0d0603188610776217219ac68516d5084634787b6830b1c0c1ec832f03021d8209ac033005e31f2031c85d00c6061409a885110fa004c008800f10820cd438983d10e06212c422802319161d7c4fd8210866b0044007801302fe20dc43e83d105ce1c0c017802d1102000c1b1832f01da14840954135802600440078841026a0cd44404135801e0044009884102fe004c008800f106e21f4381803300620d0409a84ae8683034438983d105ce1c0c425884500460c2456a875f13f60cbc19681b903022e640778973198a214a19ac87d0e2600cc01780130022003c6908ad4830b004c008800f07ea018c43e885d0e260f441738703000a212c422802f004600c419283830e6219341328379172e27ec196856914ee0a4c3db4063830a3424031413d884e11b2031c00f0022004c1a0884100c604f41fa406380c61dec1a087050e46003c008801306690d0603181850f0a1c6c685418580c6004c008800f068206145898840882f1c8c2a341858022003c009818507eb29ec41b43418022003c0098185106e1e146184185800a00bc0188323064a04f4201877e827b001401780310646104c192406380260044007818506820f8c04485a70efa1e143c3884100421a94009806310e2120409e8af88683004c008800f0e0a1c6c39183359082161c5d58865000a00bc01880dd10b22bbc19241858d621abc046417f800a00bc018814787520c9209ec0130022003c2a78543175500160198031030a21540028135961a21b2002c0130022003c295884305e220dc09e886115060e140bf80050042211401181e7026a0aec0a386bf066a0ff41df83f512ea22045438d28866b212c4228023034a067c5f641478022003c009852b10860bc441b8d1b027a218454181e7026a077c0bf80050042311c0a3854f1096211401185d70d7a2cbc2e08865034a336209ac011001e004c295884305e220dc09e8861070a05fc00280211096211401184010d8a0fec0d28134830b04f4430817f00260044007852b10860bc441b8005004200cc01882c317ea1b045c6886c827b051c2a78d1b00260044007852b10860bc441b8185000a01840198031027a1e145208d19109a162c2dd8199066a))) (q (q (ReplayFast.packedGroup 6 0x230c1708b3b0e020cb40eb81e5040608fc45d497d85822622030c1e700c122ae4d788db1612220e35285f2800b00144d2487d800a339243ac005195921c600289ea8cc30014330486d800a2c5a432c005184121860028a2490bb00144f7427d800a09f2139c00504e521660028c7e810700140414081800a020201fc005007d02160028084808300140204855800a2f62428c00516a119b6002866c8cb7001432d484b800a2d2a409c00514bd20160028a148e7b00144f24735800a2732395c00511051b5600289908cff00144d0406b800a01aa332c005131d19760028664886b03440d38011086a045466186138f4e011a0e9c6fb0a96074c2a6449b893e120220ac525024d0da624d847e8533057c09f408d800a00fc4d84035800a010401f808d0c2600d20bfc0051155050e0b5858309fa13e422d41358d0625ea031c27504b500d600280350f0a018c4214123800a010404180850d6617ea046c0350f0a20fc1a8808d108500d600281430752020c042881f006a048c1ae82d900ca09fc58b874b0e360a62091c005006a050c1d48083103e048c0bf86fb0e9604d413f84ab05b201ac33d816b03ee0c9a0bfc005010600f440f831f064209ec0b582d916a201ac11d81f7149e128c22e4123800a00d40a183a90106207c3a98c0f0e9a33a437d871b05b20c7c41f81f706d220b201ac00507520204020803f010605fc01a874d0df6270420a4035800a010401f80350246184e178834a824700141d480350846207c3098b1702fe050c0408083082a1d2c4f584ab0cf60a0c19381b102462f6201ac0050752207c3098b17107a05fc1dc8143004202040418035102620141ae835f06a220ac4178843082a1d2c31889eb105a1c5c17385c30e021be42ed85d90852275c197822503b6082407880af0d821e6c34387ba8c2700140bf83b907520204041881f006a204c402806519062084204842306ba0d7c1a8882b105e210c380841514361d2c2a78b51026a220441e851d09b21c5427880c705ce275c1978c5b0412081c07881090f3616ec2e084b10f75105638d83f088130ea4204816702c61d341cfc6fb064105fe1d4841b083e0d7c1a8884302fe059c641874d10421c1438d883f0b1e2b520bfc005010206c20a1c00507520204041878902fe050c1af8351073e0194338836d18d10e7e002817f06a20d740a1878907520204041881f073e1d4c3a68a150cd21bec38d81fd07e20c94203c163083d0e7e002817f06a2210c380835f06ba207c441882102861e241d4808101062d4444084d90342107c1b68135142a19a441e816b105a07f438a85c3064a0b7437c436d95620fc20d0c1670361050e002817f06a2210c40f88830f120ea42038415000a2084040803d103e050c1b68a150cd219bc36986d50d9606840b780e508a611720d0c73d03421dec41f436d8e321c04558883f0b1e28d20bfc005103e220c3c483a90102010401f8083010a0db416a82d3073e2ac40bf439f800a285433481fd17760c7c0b586fb0e990db600287890752106c211836d0cba285437d816306410db6558874b0df60d2c1f84369804220f4342870f0dfe18c401a8813100a170c553899d03061afc4dc85db0bb2185c4cf81bb091a109c14a87a312e61eec40a879708da0bbc63342998d6622aa0d0c005026a20f438786ff0c62207c01a8813100a06844f58a15105a00842e186850d7e2f242ed899f0c2e2a9c4ce89b9091a06ec14a842703061e8c3dd8373102a1caa0d0c54f026a20f438786ff0afe15ec440882109b2163c64c85310ec21d7430983750df104d6002881f0cbe199c33283b103420da441f81350532211c2bf899102d622044108321064a2d3c0fe8361105d0da6002804105b71a942fd4299800a010402f800505b6210c318881f0cca196401083b10e3a1d3414c8847008200fc55c89cb10550b6e046883e85331e1409a41a1800a207c33283b10cb2008438e863105e2210c0d0874d0532018e031883e8533001417888430e020b743c28847077631cc19782990d0622aa14cc005028a00fc01e8035100a1afc3608ab9058220ac4ba80f1105e0d84070852302550686002881f0cce1c7404180850e8226444108a5517be1a0c58d86a5107d05fe2d48512826b20fc0028041007e023442182f1138102360028063808225ec02fc6830bf500ce1c0803183820832017c39b0e69008e21d843912f9004e0f181db12fd00460ef82e30611001668d8004801f080c15e4005801e004c008885d10da018c019800510a20d5441b835b105607941ac8a8310c100160318033004621641a88861034e0012016c6a50ef500160198063004621641a8886106da004c008800f06a620ac1fe840107820b0c43e8875005a1c6c0118859000a00bc01883250066018c1a8869b05321e0c3bd402d8066018c011885906a2017a011c85d10da008c0f3808d10c200b443885c30c7e176a046c0630066004c008800f06ae30f4415406199a60e7c5a9402d801e004c008810700c2210400285868047008c1c2810700460fcc17e803306d2018c10c802d0062069c20082b5132501861f982fd00660184386897680c3217443680630026004400786450c7621d441e869706d218145084023801e004c008885d10da018c019884706ae20ac0f28b3b00260044007803300c6) (ReplayFast.packedGroup 6 0x2f2c28343718b8e06e42ed4319962e1a52132c03311c61c8408f807d00f601fc3c2802d14361d342018a4c8403080c09ac03311c603ac46d809f013217ec35288d716122b6454b40f58866118a075c69b135500ce03f807d00f604d452686ff0eaa03d41b888c70dfe080407588b700fe01f403d8135149a2a1c64582e10e26088c43f808f04ca230c1e88ad512f60cbc4eb858f173225cc3dd87d50fd205ec019426586e2231c11fc09d0132181c52c42018e26027404c859315aa1d74461868b14b2181446d41a9899a1a2c35f40eb8e260dc4463807f00fa01ec09a8a4d0632099417088cb020e1bfc43f808f109203ac4618b9704020d8c45d81e50612034c0658c750df233143e687dd01e606a46598a0512e5080603f807d00f604d45268371118e0b8437f809d0136026427d81d703ca22ec11f8203065a0cc41dc80ed08322dfc09240eb826a1bfc1b888c70eaa173c04d809900b601641ac80fd024a03ac00d84af04021eaa132c52104c913ee16f809d0136026457683090706030c20c8af70249099603f807d00f604d452686ff06e2231c04d8099023e099218cc07f00fa01ec09a8a4d0dfe0dc4463809b0132145428b811f1196099656588c305be09941b18c9511750c46301862084cb027404d8099025a04bc0768ce515c60cba09ac31111be01f403d807f09f6155460e813511860bc45118264826b01ec03e807f0622237c27d8555183a04d43928264826b04d4132c31111be235c31d85c304ca232c27d854f0bb6176418c8c9a826b04d403d807d00fe0c4446f84fb0aaa30742a78a930c5e33642a54a938622237c03d807d00fe13ec2aa8ca1183913ee1b888c704ca232c549831111be1c1c37f8b370e622ce432786510706235c06484fb06a2230c3838b9710fe023c424864d12f60b9c53b8b990f6d13ee1b888c704ca232c18888df0e0e1bfc3aa809d013601f403d805900fe10641dc84fb0ec20c8408f858b0b1e037c60e813f0e4a151a549c09b0132145428e8af084cb017402c831109ca162446f85650a2e1c1c37f8371118e027404d826511860d4454d86830ebe0ee45494a9b8dfe1c1c43f808f00fa01ec424807f166e2ce4326863111ae337c2c78c1d16ce1c9467a42658dfe322c383897b15aa164c1324a9395de1062132c3d105ce159438386ff10fe023c4248b370c9a09945cc864f13110c461b888c7013a026c08f83a91536107c20c878906a2236c46183110ea21c7410788d686231bfc18888cb01360dc446383a9013a2a6c20c835111860d7445d841f0f12236c54988b710fe023c4248cf703c6076c4bd8c8b07a61a2c65e4cf78c621bfc04d8371118e0ea404e8a9b08320d4446185db0dea268254dc371118e1d5427d8cff15260c441b888c70752047c3a887530e3a1e2420588d711b62a6c2e18b258c662a860eb85da95270dc446383a9023e1d5404e809b06be1064211878911b613ec18f81d7152618c43198cf70ea12a4e04f80990bbe10cc515c52308b513ee03e807b05e20fc2188c371118e0ea408f8aa106221d4467e871d086628ac283431186e2231c1d4811f0eaa26b427d8433062113ee37f8371118e047c3aa89ad15420ea454985d90bbe1bd40eb84fb0623027404d807d00f61bf428382f106222c9227dc3a909f60c9c1a889a111852a861b888c70752047c3aa84ff0866110c5508cfd19ff1bf44d6c737135933f608f8371118e1d443a9871d0f12235c54b88da9527047c31887510ea61c743c48a9311ad33e600e80e6971f2e3c2774cf78e3a235a67ac07d00f601fc2c5858f183a33642a34491892e12442e0437186e21bfc1e087130ec2162c2854cf384d20b1a1b8cc310d0621fc04788490be62f7428f85230bf6181c46d88cb116e080c45d868b0d1a0b0c15b82bd045e0f2c1b84cef8aaa2ce2675c1c903f933a63248a7699b301ec02c8cd900fa016c12d4a398b1e28e2672c0c3060e038c45f456185be0c1a2afc5610abe261a66cc01b027d330e2b7873092fb0aec4be4cb187be1df2656c68d07ae2e9a653c1f10649328623e8b2699071c341c5872e98ff12c425c86be98d31a145854c6788fa150a61ec60112d92bae57583fa98631bfc5854c2f8dfe1e52610c6ff154d303e19180b51095289e53680d1144d2c062ba8b0097e7027c04c844f08b92f6631d85da903320642684bc98aca2be2563c09f013a18c431d8ac69783038c2814b938bba1bd41844b6b85aa1b6a1d6c3ad0cb900b6390802c96a318cc30b4b4b803a03a2597c323063e05a45974b3d85e60c8c18f85e90bd605a42548b2f850a01aa58bc7a31075192e39687310c960e5453b49c58e42022c15382ad0c5e1e0424f89c4950312ac0b6806a936b137c4da4a7b816a140a52fc71d0cba0ec43a64a558e9a1d4c37d85070bca0c9251ac2170be9289638d8785141e288450a85a707c61df2510c7850e361ac41f0877a942b230c00b80150032210a508ca6b1362065408249ef8f120b5437149eb8e6227962d783fc93c71d7c4fd8afd052225ca4e6c93b150224b24e0c2f505e605fc1788bdf093e10bc2f985fb04422c3c3028680935f00ac01485de934b2af4174879a93430f444bd832d0d0628ba4c9ccf90a8d20be45b801700320054417499185be0cb24c7c1a50ace16ea201c3830772027404c840307be)) (q (ReplayFast.packedGroup 6 0x100c45b497f805e234c2278b0118b1227e44f88df12ef232c2b28ad6913f00bc46985ff11960bc404f809900fa01ec03f889f115630742a884ef0866117245fc6ff114e238a455c71f0df9227e03e807b00fe1364594871f18391b3600d81f1109516b611f88c2861f00bc46986310cbe0c3a2b5c2f101fa0d541a5439d805e234c3188669061f016446f41fb8dfe164c345875c83a7159459b41a983ae17aa02cc059119604be2b286ce80b3016401788d30c022fca096c3c71321049e1358269045d016601788d30e52016c02e80590e1a049c09689c305ee2914178844903a607ec627847d0bda17f433e412d90fe027404d808f10921bf409387230e4a238c46b86ff095e1cbc3968c830c9a322c1c183930ad2231c4c3835108320ee44ce89fb0d2225ca093c07d00f601fc5ba8c1c80b31b3c394805911c6049c01788d300b60174352869b0cfa0812093c07d00b2238c03d807f0aaa307439186fd0bf6039e0e8822080b322ec46187010e5221fc04e809b011e21243aa8707166e2e5c39785690ad60e0c02c88db0f1606a46568973130e0afc1ce86c7118e16b4567405987da25ec461403384062742017c0e7116e049c38088c30066238c01780590f0a231c03e807b00fe1b3407388b7024e1c0446180fd01360264291812c824f04bc461812701ce22dc04d8099061e00cc471802f00b21e14463807f00fa01ec44f8a4d0e36030c37e82dd18a9227e01988e3025e230c02c87dd8e362ca2097c03311c600bc02c8785118e0eec097474f839607f2097c12f1176049c07388b70136026403e807b00fe1d3c52682df03ca0cbc58183088e9f00cc471802f00b21e14463878311b604bc45d82c307f60e0c1ff8a89024e1c6c2e7811f01ce22dc43f808f00b614045dd87510186038c31888cb16662ae425985b509e21bdc26e8c0c825f0164093809d01322bec173832d0406181c12341278066238c01780590f0a231c3c188db0e36047c07388b70136026403e807b00fe1d3c46182e707760cb419780ed0fba22ec1b08a4d070a0c1c061812f024d1f7646188c710fe023c4248d05058608241c1838707122a243a88bed16691d3e07388b700fa01ec03f86cd86aa0d6c5268bf5117504be01988e300b2181c455405980fe01f403d8059149a04bc46f86450c431c345394059805e04bc35a879111be191407388b70066238c03e807b00fe0d7c38689a30e5e01642a7855507061bec60e8af31659100e2a78565119609960718506825f236c097802f11b61b345ee412f8066238c2e78621151900be07388b7013a026c09788df04ca00bc201835f08461c341c1872e8807100c46345018a2a145c08f8bc1119513ee071832488070994641405981ce22dc397872d0706159467388ca805f237c13280e7116e01f403d807f149a0164463839b12ee00bc37686f10a9e15942ec8307119610cc06185210a01016603f807d00f6293446f80e7116e01641b188a31175016604e809b00b601641db8422825f00cc471887f011e01f403d884900fe047c38d840311b613ec526812f117607943ee88cb1496227c45f88c305be2bb418483830196034c3a786310bbe176c1c684391a0d22fe07388b70066238c1ac8a6e913f01fc03e807b149a2fd446347dd80fe01f403d84fb149a04bc45d81e50066238c38d811f01ce22dc02d80590a4a1d341c18aed11862b341d9412f80fe01f403d84fb149a047c07388b7025e0d8c1ad88c711860b7c3ee889f1876232a44fc07f00fa01ec52688c7023e016c02c889f07661d4a44fc2df0a5618c462a851710fe023c42480cb113e2e3c21d843900462bb42ed83971a0d227e065887f011e21242b184ed0bbe17640f381df0b8a25fa3eec07f00fa01ec62b8a4c825f13ec09787dd0066238c537871b191d1f76061807f00fa01ec526809d0132230c16f830903ae227a097c0e7116e026c09744fb8806236c01988e30e36047c07a87490e9a231c318838309f622ec07388b706c2027404c87dd063a227e30382488fbb026c07388b706c204be04c8523025d13ee01988e305862baa201c03315ca238a132c03311c6191456388da82830ff4200828f058d04d600d87dc81eb1c6c3c28a1a81cf041c0738141117e03d43038603026a13ec46f88db0806027c04c85fb08b6099458444fb81ea181c45d860311b6039c465851910fe023c42485650c8a13ec396843b08721bb437785db199613c4067801284cb00cc471807d04ca1eac1b38221003607443eec1c910951eae1788ba889f715943228b8e8807236c01988e30b9e0174219845314c22a5c46b8721157d04d62f8813481eb00cc471809f013217cc34d86a511b6235c58480f5152d080600f8452828300cc47181410d4a039c46585f30c0e22ec0f282e115a1050601988e30b9e027c04c88d70b86100c45d8607151a236c31985d9161203d2073c11f00fa01ec03f80e711ae080409a821d043222ec0a08a4d080707942e1803311c6027c04e8c190bb6236c318869b0c061b720a0c03311c6173c03d805905e2100c40f889f175e037c19f87230281100e2218402840308044618701143a2a3a231c2df0661039e01988e30d4a1c8408f810700fa0164231801d003e110c37e85070be617ec073860705e20882231c03311c62ea4083807b1386296c4d8440389fe) (q (ReplayFast.packedGroup 6 0x96612c801694d31bfc4ce89fb14d12136135884c875b1c344e3402f805e0eb2540c02f1501297e0178a5e958f00bc59e4005805e001243ec02f10f921d6017887490e300bc4384661805e1982436c02f10d92196017886490c300bc430485d805e217213ec02f04f921660178858802f00bc00b4015805e005200cc02f00312b160178bf090a300bc428466d805e19b232dc02f0cb5294e0178a52902700bc4094805805e201239ec02f0e791cd601787348e5700bc39546d5805e1b5233fc02f0cfd012e017804a80d700bc0354665805e199232ec02f0cb92b0e18283090bba055424a87ae957f0d6c5624ab58a421412556c71b0e3e254a550c5c317b12a6e2628ab695271dec40f834e951b12a4255850694f300bc0fb8ce30bd612a45974a7392ca0f1c49c414d8e020532537c28505060c9a52cc0e106be2eea525c02f0ef61de4507819707ca333a523c02f0cba18aa522c50b0a26148c0824a27805e00646634a07898628162a689c90a8605860b088b693a302d408249c3855e0882326c6f10c9926b63a389670e16254a3a3c7070e22254212dc6ed0bb5060631686290556096a005c02f0e0a26844d28c1100161d1c43e849d0d4a18a2005c02f0e321c144d089a510da15fc49f874b0cb226b40b58145136e252c318854f1386249438c889d10ce233437886ef0dda1b9428b85db09de075c21c843b064e13c44e8890306ba0d8449988ef077631cc57081a7018e0cb41978c7f15160dc40c0800a93a31c6444e88cd18221bc4372801301460cbc1dc802c93871bb41788aa1064926b638c894e934b00bc2bc857b10fa21b24d0c02f14be1d224c8c02f089e291c2f385eb176212ac141806a92ff181c2fb497782020d3a484c6b10f0122de0c688b691c7180425748df8bfa17d246dc5ff0be91efe3df87e091af0f9c1f28a4c829b1c341c582e715ae320c0e589d706f60de424b814d0c6a29dc11481c11211234e07f808086670f4417383329197067c4ba48c7843e17d2461c2e7121d22fe24e8480917715342a18161027d16260328588916f02ec09f489f9222243c47383bb180921fe017801510e9143625d854d0a8605842518588897712ec24c84d6836b03ec28641b381a22d52095c1b3036a058c024812a909300bc00b8019002a2102124c0490491207e1578059805e01623efc719103d1e4e17387928c9b1bac32646638e1a1f7a2d5c2230b55000e17e80028b0b18fc33145818b02019c2c2481f89b22ab23c9c7031341193637a89a48b5b146c51345ab8eaa12ba009c0290025008e01480228a0300a462940038eaa000a25bc71317a1121e0498792873b1c4c5b0430f8dfe1d72139c5c316a1090e3898ac2847f1c3432641cb8e1a16aa08fc719090d027e38a8c5a813b1c4c56a409b8e262d8a04cc7251735023e1538cc080c7072c031407f817632d203ec02f002e005400c884680f71a94315405d805e005400c801702fd016e0178a0680b3005c139402f805e234c2ff807f00fa01ec02d8a4d05c201fc03e807b00b6293402c830500ba01fc03e807b00b60e145264059811e00bc46981d70bd611144e1805911be22fc01788d303ae17ac02e808f088a270c02c88df113e1bf2047cb150132232c291808e813301fc03e807b00b6293446182df00b2237c01788d3089e2c042f581d7096e0c22047c05d07e6016c1b288b700fe01f403d8a4d11862c5428a82df005e234c04e809901a22b440eb85eb049210cc04788ba80bb026c02e88ca8137231c01788d3013e22ec306850111be0e7428b807f00fa01ec02d8a4d013a026c04c811f0a9e154460e871f047e230c38082df0b5a075c12482430bd217ac1b18203061e10cc59f88b7065a289c06883b9070613cc20f86ef0f0a150c471858b17a116b603f807d00f6016c52688c305be00bc469860d073a236c18283830e9a1f6c3c288d711c61a145918744823f16b401788d30c1a145c03f807d00f6016c526809d01321c0408f81d7049217ac1b1843314f222da08fc07f00fa01ec02d8a4d05be027404d811f06120c1445b80c307060d8c5bc8af7083114062b2807f00fa01ec02d8a751499027e280809f00b2237a08fc07f00fa01ec02d8a4d171a2b4202cc0590c6201fc03e807b00b6293401788d30bd2075c4d3409f8a0201fc03e807b00b6293411188c7005e234c40f87850e36027c2278b010bd61d340eb83831675027e03f807d00f6016c5268223103e1c6c3c282e11196047c3a6838314da22dc04f80990a46118240fc05b11c61bfc257439d813e02741ce87890dc5023e03f807d00f6016c526887f011e212427984f50dee158c2b38c530611016e01788d30bfe016a201c35107be0d1a02dc02f11a6016c4bb809f0132117202ec11f005e31ac469405b805e234c20188c700b617a40f885e7088a207c67186fb0e0a01f402e82210bed1d8e1e889d680bb100c463802f11a60d440808bad14260ee447182c90a261a0c2c5876280b7016c02e839d061e19f438d89ac9117030c1904403805e234c2ff809f0132117420188c30e02222c46f889f005e234c4bbc445164d227e38d8ab511c5222e01788d300b218c428085e7089e25da280c02f0bfe234a201c4030a3a140445b4403805e234c44f844f12fe237c02c86310bce183430488bb11b60b0c1c58ad71116) (ReplayFast.packedGroup 6 0x49c48c8915123a155456b8af91222284c48d412783520cfc4b8882b0e461c6c09389031062242a093c1a9067e25c4415842503521c8c38d85ff16b2049c4a5883112b1049e37589bd0dce079418285dd0bb6049c24a8ac3101625e445188f692f3299421e482b9056169c2d289790ed62a4e614805c92f320ac2d285a712f2040417c801507ca2a4a4bcc82b0b4a169c4bc877b07ca01724bcc82b0b4a169c358869b0d4a207c5628775149a289c010883d0bee30642ff882c90572d544bc87790d3620aa4bcc97916c31e045aec5090a2525e61f283e70eda1dd402e808515d6235e1a285fa9057283c658877d16ba0ee41f283e711ae1dd400a807d105616f4010439b87222e220a0c1a7073625e40a04b5d87ca0f9c00c4b3d8e361e42580c08d11011dce12287730bf520fe35785f88a13040c578434396aa169400a4245848a0d3c57885fa848b0f9c12241a98dfe06a41a180fd0206040447c8b01043e086410e8059009620fc5ae850a8687143c0d4c33f0dfe247c1a1893d035203b407e850911f2145437f8a6b036625220d4c33f0dfe247c0d4895b0a4626c447c894912e2299448641a9995206a253fc81f0bed06a637f8515067e247c37586e911f226c42ff894901a213cc56884330351203e30085f686870cfc37f880f1602087c1a18a7f146e01645a4810311f2144c2d08953123e1ba44d88b35929215445644a7f8c06203a505c0fd11f10d0e37f8b010432243410e821f101e0cfc48f86fb19560d0c28785130a2a2cd451b8a7f1416016259ac6ff0bfa2cd44ad4a7f8dfe247c48686e9166a256c6278433089229fa59ac6eb0dce07942ed88a3060a18c44b3838310892c0640786030bed262e08183dd069d203e407898b020226c24c5c80f13621bfc4078ae70206262c41f8b01043e086402c876f80961dba580cae712fe012c28f8443177a12ec218498b82060cfc10e8ab312fe1bfc2fd8b3b12c21bfc486891f12ca17fc60c895a901f1bfc4078ca911f1203e37f8949067e247c37586e901a2146c4b8890d09e62994568843312b6075c4074977921a25c610c897e8edf29ac28f84bd17791b7e15186de867f1bfc3b7898b067e32a447c82f10dd225c4580883f020225dc28789db043e145449e89b112922cf400a81910b4203044a980c316692cf62c5859d167a254a592ca9704e610cc232843096030cfc37f876f164a14240ca8ca911f225c43bb804b05e22d7400c85a9043e17dc2ff88ab16012d7628e86ff0dd212f42ce8bdb177a254c2198a7f94fe2522592c6ff0ede25c419f858b195223e4178834f0a1e276c10f893d164a17cc26280190b42254c4d88949167b15445704b2591f2162c2f88ae11362115c4a48bdb0aa20174505c5a112a525c637f8ca90ede0cfc0cb8b2500b60d1410f885912a6262c50582f10a1e25c42f94b358aa213c24b8c6ff11f214742c586e90dca26c422b894917b6154441f84f112e214ca592c6ff0ede0cfc4c585fb1417065c26282b113eb005400c883e93171bfc3b7821d067e0bc43738ab30bf617fc30184c512b625944c58b5d032a21fc59d8be3164a25824c5c4c5032e0ac400b433f867e1bfc3b78b55131620fc2898193068a2cd42fd85f712ca0ac459d85ff10fe25844ad84c313ea10c24c5c6ff19521dbc59e893d067e2acc4c58a0b0dfe23e41dc8b610c0625925b0cac11219262e37f876f15660cfc1788193067a2cd44b285ff1316256a59ec33f16c217fc59e4b61915e17da59ec76f0dfe256c178833f06a20f7459e896516a22d544c580850a26142c1a285fb08ae130c2184b558202144a4c5c6e70dca08741a585fb0d062cec4b08633133e176c125898a96a30f7402d82f106a20f6c43f834a967b144c59ac345165a17ea597c0c700252c064b38777121a0bc41a385fb06a21a0c5968b3b127a25945dc8ab8867f1bfc3b78a4b16021a0c3bb890d0a2604045968965165e0d4419f893d0bee0b0c3608b3b166a258259dc6a90d4e21fa59ac6330bfe256a597cb2d12ca0bc41a3881f043a021435384c312c210c42198a97088a256a596c69d0d3e21fa580cca90bf61ddc1788513067e0874080850b16020b2444d4b018a3e0b245808c0e8edf2c5c3b74b278fc61eba58bc5a71497040c2894a138d361e1c3bf487588fa06023bbc2f106a62d923bac21d002e1abc2fd476f962e21d43ba876f0a251dd643a851310ea2c5c59389cb14260f941dc8ca90b161ddc3ba85a50b3e2b14525801500fa005c4178c1d158230145708021108215444098880964f016c2d28512962f0bc443a834f162e087c591c5a500b12c5e43a8512962b0e244ba4b098e462dc2581c16b01d121d657885fb15e2040465482f1067e087c10c821d10ea1694164889b14d6212e4258b0181d201940fe4afb84f60b6257bc6070bf12bce10f83e5068d2bc635786b110fd2bbe3c8877895d72b1428947bf921a247c587895a852706e414982610f7d2b9617a82f3107d2b8e15082d884231a441084ad981c20c82565c3a7074a01aa3dfc20d0f7e07aa409c81315962b563a587490afa21f2567c3e5043e242437d8346959b1d343a48acb8cde21f22afc6ff0e320f4c2af8acb0b2f1a2c2cb830e95970f540e5871918da1edc325455f87a6072c38c876113f616643db89730abe192a0a6c3bb0299)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc42a0854907de0cf241bc6b300b90fbe2c583db177a0ee42ce8993003200544248b51106e0e4403d83ef0c16000a14dcbbd0536259c1cdc00312390a6e1cd8a2d0536247a19ec54114f62ef42f183b90bfa18042898345067a03f42fd884f0d060e6c62ac96717ef242c03d85aa873701ec3af896112ca0e6c48f4bf195960c921f7c72f0ec22eba1f5ca7b0a922dc41f783eb0a82115c2228bf10a1d2fce03d84ae909f0bc4607834a8f831f044274baf92c218d44b24a7b8b3e29ea5b8c089167e2dc2551c2e1070a0dea1f4c08b07d129ee39185490dfa151c2a180bf167e10bc04245418a822ebc53d871f0e022dd422b8bf694f715042a48bd917e6115c5d78aa307e2110c0418a7b13612a8e5358baf1545314e1788322989f0d442574c2b86a2226a551c3db177a167400c801510922d44526882d107a0e445514c058b3a2fd643f850e97e72f645d782ad07dd2fc60808082975f02245d74bed96ea115c2814bd98b3e2c92459caf70ec22e222a0c2ad0a8222ca5e6c2f1147d22ce5308b71179a22cc2ce8542979b29842a54541979a115c2a0850a9167006400a88b308a52f361568a610a8a15245e64bd18b3a00625e6c1970b3a006400a845710a92f2e389871712c12dd605b8b74977b1c3438b895e855b0ab415885fa96ff2ee439745498a922dfc5d7c197031e151c2a28725167d2eb628e88f897372ee44ac895f0c66258a5c6c95b12c22a5c4b24b89979a259a57bcae515ed0aa615882a90c552bde57b896696ff005c158821a96f3145c4a44b71832e063c2a245498a922dc422b808901160fc4044801b0a062dd455b8a9b098615125bac15d027d2dc62d18b24945b0b8451641d18bf6074437e4aef87be2bba2a4c5ff0a912d9638f87350ea12d8e5658b3d86a20c7a592c4570a152c8e2b289408a93022c0448a610036007c2298067027e15241f88a9b0a89152639185a30a912bde383870f12bd2bae1af8ce695cb1c1c384896095b3170c2ee4ac592c6257c54b895886671c0c1994ab58f2e0f3a50cc609143128963928c66879f0f341e7897293eb07dc1ae83269327005c4fa470193262cfc2a546ff95ca0c92093cb7d0a0d01ee093870100f51bae220845d0933126421846e780d62b2c56c4417894e2b2a08ec2ef0df101ee08e86ff125e105c03d8a6b1245185e3528ab4882f16942d38a1480f7142c375892b0dfe24bc03d8a25125a1b9430b89270c8a148c20b89c9124a156c39644178dd624ac37f892f00f628944968617124e1914372807f0e5a153c2ad84171249185e375892b0dfe24bc03d8a25125a1b9c37285130a4601fc16486830d4a24a431a8af90c2e153c2ad84650a8a2492407c213101d03fe2f985fb0c02088203dc07b0c0e17cc0938701023a1bfc49786af142a169c07f868300f6181c441892912421bac49586e512fe084c4218aeb01f623a45628b25124d2b1637f8701024e24bc08e8aeb01da1da44918517088a2c3c0d9890e80f71c0409386ff125e0474375892b124223f41618ac5124e2bdc11081cf164618c43228633125a24a438d807a96471c0409386eb125623f449086ff125e04741618ac5124e2bdc101823300861dcc3738b330d82176426386830866232c22d83b90a462b044744af78e02049c375892b05861bfc49782db125218cc02f86c0958b0b242ff86830bee1b041108631039217a2561c1f3064d047638081270dfe24bc358811d14cb085c57b49c58a422f02465c77f167a1e0208ec6ff0e02049c49786b10dd624ac08e8921144a24b44e286451195271609387010dfe24bc3588a651612249408e8921144a2ddc496411d8e02049c375892b14ca1bfc49786b10dca2b1438081270dd60fcc37f892f0d62299458489250dd21b943c8871b0f02162c08e892915861d0416d82a7138a18bc217846518b2248c2a8853095871c6c3588b62823b1bfc3808127125e1ac408e88cb8592249a08ec6ff0e02049c49786b114ca1c6c3c0858b0dd624ac47e811d16122494144889110b61ba437386331666176c0f183bf023e25d208ec701024e1bfc497811d12421ac45328b09124a0b244654ab58e421e02465c701024e1bfc4978a25125a1bac49589270e8719145bb411d8dfe1c04093892f0d621bac49588fd16462ad4561871b16ca2b044748a650f02162c4938b09124a0a24448885b0dd2047449482c31826047c599866791960ffa08ec71b0d62148c2fd821b054e18ac31789c50e86199c25d801d085e2ea44c6845b05f6047408c8bba96cb249c358892b0c6218cc4948b638c562d7615385fa96471c0409386eb1256299437f892f0d621b94562c77b005a1c6c494892d07162e22561c701024e1bfc49786b105912ad638081270dd624ac496838b18712a4e30085f4826704cc6154a658e02049c37f892f14970ab435885fa92f3038c55a4813855a088207fc0ff0a251dd6530845c8ee7169c591476994d626c42d385a510fd1bae38081270dfe0cdc497433f8e361e0c40942458d360b220d4c5ff1321049e4b881a9067e20ac37d8127048a0d0c28983450ee50d0e5ae877e848b169c2d287711525049e0d4833f12e220ac3b282451852049a122c1a9067e25c441587671495049e19f81a912e220ac3b287670ed21c84391871b0df61dd412283430a2617cc101804101fa) (ReplayFast.packedGroup 6 0xeec50a4d4183e6298269fc939070a246a69ec4c308620212503c723140d34ee13a898095df2bbc3c0414d90d623444ab8935029a249a69cc2a90e5a1cc4322838b127134de1ae81ed064d15061ae85409a6b0b4420c48b38e1a22ca687c7171a1d34c600b80191059304e1f2877a95d3304c3d74733977a2ba45918c750c76320c399893081ef03dc01f4d2d8c8e29dc008830917f6175c2794d2b8196008a694c5750e3e1d343a4887d0952127c62d85068a571bdc2954d258976135c25f86289a430ea418f832705e61c7c1d487510cba036c62d847d006929ee1ae83a90aea1b542bd81f314f5269638f89a5134127d628e88f6882f148c4bc8417088627d220bc979138a105c5754d1d82c60594190411d97f604744c14d1b877e25ca68cc00705da06ec1bc837f077e04e22bbc1970aed343e17086f8875719c41d5875298ef31dc37c4d0b803603a2684c38507f5341e1218910954b13d427780d3154933fe3288393170533f6042848090eb1c9400f887499ef21f43a64cf58a3a22d2672c093012a0ffa513c015144d336643e8750999f205c2684ccb9846331e28b88c89987125c2ec43a18742330a3a7c2750e9d330621d864f0bb1313e25a813c97db07945504bd596a20d225e7cbcf03f21b543ed4bcf8502197c0f8887d08ea06025c4c1f90daa1d425aecb0b12612c364bd892a8adf15bc2b68a7695f3038419349958c42269c3188994908f0204423808306a22c32459c39105c20de2373c35f0dcd11de23b80188b1301a42c4409981322c92216cbd519710a6657c883c826309dc31640998262167c04c82990c0610cc2228bcb0b1601ec5c684b70eba1a0c61442ab85562d720adcacb083d04c604c81310a76056c14cc59d0b420062143c4c50d6508562b2892282b71c942294131964a0264217801d02621c7c2a5842d05321d42098c099026210cc0ad86fb0e461c9430184450b3a168400c860700f6162c10a828711662e22143cc4f18d9056e2cf8099085e152c143842d0b1604c421984450c06056c10acac517362ef45c4807b0e5e1d845a38bc717d9056e00e8bcf02b6019414c8cc10f160852660c78b083e0ce465ecae30bf532d648981e5120132c63b08cab154e29ca655c937137624a2143c42d050e114c00c4ca192520f1c49b4c9b92aa2464483892903ca2bb264ac4c50bf52dc65b8890a94e729cc4954c6b98d62512647c9350c7624da63ac565128531b610f834696eb02245ba4c6b8aca258a633c7310e5a2d1c31a8ad712712f665858910961b016443f834c817702ec01f479992ce24f45d78c82847b1e6453a4215842a08f420f42878e4a11ec586425584aa0b2c1434bc1807e01044f44b6380fa090c4c94a6185e20d4c18f40998bfe0262527c17d027126f61bf837b052a094a42ac9bd10ad101e0b484068e032c9c0f4421b92720eec495413f827e248a0bfc05d043605fa1b3c0b5007d04fe1dd89308133026409f433d86ce226a09fc13f16c61c7c19e813f16c61c7c38044538c520aac316425992f6249a09fc13f0133115c12c80990a1626c42d0887f16762d9c2fd8255011d096604c8725149e114c53080690c5a10b412c81808e03114c530806708ae319a29ec6b114c904fe303813e867b115c19e434f83e60c7a09fc603026210cc22b8bd9027e01ec2578b89145201ec285850f10aa162c08088b2867b0cf438081910a0504fe09f8bf28637130c59f413f8df604fc22b8b250a7a140c5e080df142231ac2f884c5069e0d1c359803f06362f8a635cab702fd04fe22b8a4f08a62984033813f18cf152c45b850e827f04fc3418b250866162c5de807b0eba2e2209fcbf308ae04fc635801b18cd31ae5308a4f02fe086c63a8b7518d504fe229806714c2293c636801b027e31d62d08b2498db1bec0348b9b177a10cc0fe832507061cbc562413f82fe04fc10d8c6b802e16742a24c678a1e02d442a4c5b8a8606442a54c53877624b2461c2e1118530161e88922832306445ba48b3916630146154859843e2162615c3d1125930161e8892712522fa45e34bed878224d25e8c3c112752e961e0893696e3079448e4b638aea293a19ec543067a022459f4b39877624d2574c2a90e622ce45a34a7b863e0c9c17a80e8944b1bf451482f5010127d617982f510a9213e48d8af9123121260b5816d06490fae04483ea906f2b2c4fa41318bfe04c236fc2f116c5178e1aa8c528a930bc461542ad87220e2c48842a995ae24d2098c2a90e4a04c425382ad032e14ec2ce829b003221fc4d884528a832b2c19042a982620aa42ba8bbd0a9e10cc3018b9b0e5a2b1227bc2b10dbd0fbe1a8832087d7022c1f842ad855204c427b850a855304c45278b25032e0ab45e8413182621c9415483eb08ae065c60243eb82621c941548549144a115c1f583ef007e14421f7c725174a00521f5c18f0a8d0cf65f6854685370ac4314413187d604c438f8749080a1d42098c541067a11442248a7b07d62dc42f1854907722ba41f783f100f6020c42781310b162122098c5410bc60fac19e84510a92112453d8b7115d20fbc1f88083109e022c59f807b07721514098860105350fbe5b883ef07b611245b8883716aa0212574c5fd0a81213e56582f515d121265de876112ce247c5d78620867b29ec19e8b71055a0fc219ec3eb14f6)) (q (ReplayFast.packedGroup 6 0x162c2b082fd0d4604ec5e5858b0bde18cc2e1813b1796162c4a488b111c224bc49e8b8d16f210ec21c8a95131e375a2b0c6a31796158433e46a380f612dc4b0467d92b6321c18745618c6601ec54b8561096e24f41c2891e8ac319f44a188a511aa24a44aa89190ac22bb233ec67d12b6321c387830e8cfb01ec2e185db154e332c4a488b1125e247c2b0cd2b0ac1196e2c5813b179619f432d89628cfb04ec3c7867c8cb7196c4b3467d8aea1c7c60d465b92be17be342830e8bc321fc02c85e08b471804671459f8032005400b883c88ef2f1c6c18b1888e327fc196440584a20de20c6c6a3182504ee2cf8723031a168c5038b09080a2bbc1ef813b011211dc2388a04880b06342cf8723140e1de42f7850b139203b4584840508160ee42d180890a4601fc4e88a5b0a8e153c190807b1ba918764a38945134625022d1c18d0e46333435789c911ae167c0c685a30f0a17be3918cfc8a1b36244914509886613d218dc51d0a2e23b20c6c59f12120634325865b0c2d06362cf89090c962c5c2cf8dbb0e462424325865b0a12378c509850d1612187450289d50636063445f8547003e17fc2c4867d0bee11746e085ee8c3b167c484864b0cb614243918de314262ef45848683140a2754232818d0a8e153c30e465b83262722284cb090cb614244e446ab85e622aa32dc9091612167c5c287230efa1e14341864b00f628144ea8465063603b40c685470daa365445582dd0cb60cbc39f8a450436351449b465b9252249c38b82731255192e00a8da48adf35cc277413b88f61aac39188bb0a9a04ec32d86288397072c2b7864a9bcf073c1104de59262244c29f88ec963301ec58c429980320a626f1c7810efa1a6c3c84667976e199a6e3c2c10c721b0207cc2f101f12a4e10c8a9281f303e46e34de18c72377e15f86c096730e1454185bd05260de2525c3bb1251291659c8926803b007452249098b3e1c8c52589088eeb19fc0fa806a897712ec3ba4ddd870e0fec12f8376968733944be8b43130d272e1c389868bc329344e58a268533005400b8298876f197c6ad85e10bd9059620d842115960a140b283b69bb70d7416682171b95343e68789109bb3306449a4dd780f60b9c1dd8abd0df20cb4426801306e234526eac8c3065e24b453a890e882b012420a483f843220fa6e9c8bd16b222e245dc08908f622ea6e0c239044136562ff8d948c3b2e6c3968dc08c37186c30e419d833a25d26e8c493091a16da6e7c95f0b8625626e6c04b08b9372e30382409b93151c2e68506949f1edc33148658f0a21921bfca4f06fd371e1aa834898371d243a68d2916b6306a23bc59f0e46022c67e8b5508ed37164ac891d1866242a30dc6ed0c3517862f080989b87258c4af8a9512b137064b1895f04e625626dfc6330d7d36f610b8a929b77167c53548bf82c2120445f8067116d35260d283fc99fb1abc6a44477917611dc6d58cfc85f7007400f82fb0df9168e39185a3141928d63548a349b73366c6cf484b9096226a6dbc6a90c5d36d64eb892a9b6713142f94db18d0a267a6d7c815027936866d089449b5b259455c890c990f321c4ad4dab89862ada6d4c93d187224326d3c2b10d65010602085f69b4b006400b803e9b47245c16f892694ff17dc2f982af0d6505fe53f817e9b431a144a14d9f8bee207c2f94d9d888a223a6cdc4c30be536660b184229b2f0b7c5364d958bd60a0c2f34d9380ce0194340498990de229446a89889b2321ac45088d1131119f6255867c807f00fc2894d8f8c7624626c6c10310fd362e230845f0942135a6c4c619122522fe2a688bf0a8d10d628c84349b0f249c4948633125536160fa85e89b0710e43264d8185d61e6a5b6c66b16d935fe03380650cf91e961e182bb07fd07863d28a77008a078411a4d7d8ace35ee0d185ba9af3067c2df4d7785761b026bac5891a9935ce69583049ae31c3438989669adf069c0d280d488db09cc54f846c9adb256c32f8960985b2bb418381df185935ae25284d6942f135450b4d6981a6159c2784d6781a613c2325c1cb0c9529661d38a5893bf01ec4ef4a058e4628124d0c71d1341337e3528721005a283c3bc85a700b617ea611cc2319bd34b63248d2c80eb12e403a4c358d1e30d2325c70d0c95359603d86f899631d5465849e3812a278a5b4c9af16d1319e3868c669a2b00a468a4c298d6230a26b1c07b000529660328a588b570bf42d54bcf8e4a2f3a423c085108d277e38889de836714640d94a058b3e28126b0c2df0e7d291e03d8618945b1c34516440f8e3a291a167c703059d1026207840887571e241d54c4f8aea13fa244c489189d2f361a88bcc827b122409e4369885e0da2540c285150109261b182489abf16cc1ff4d5d812602542004d5b8cbe17a26acc19f0b75355e05289bc9aab1c7c32f8bcf0bd1354e3e981389aa309442454d4f83ee2982563c1f1158d114e25385e680c7114c031862c9a930fa43c0415d850201aa05bc0b702ba03a24cbc2dd0dee265c190427d8e3e09f46a4887c81730a0c537831f017203a26a6c4ab0d01096612c895a8d9b0bcc3664d31802a34c26a5c1c90081352633985790e9105862a181610a9934ae0698d2a9a8f24c44888ad111d50fa604483e89a8b1c5c139415f82be01aa3f9c3fb07fa0a2c0b987f29987124c6614d4380fa) (ReplayFast.packedGroup 6 0x2c3c1ae8085042607b40ea81650cee189c37e41658c0a0b54120408d81be141a042c02f008212a424f808388620206040808280830d745f58acb069d00be17982f50c0e0104221860705ea0bcc02083f1010a181c0178b0f0cee0b5417a82f300820d7456584310be636e43648164810b181c01782f505e6010437d835d0e7a110c587808d0cf60a0c042408d893e0232042c67b05a2090410b84310be6366c359813b0905020e04280830029023617a82f3086202320b2c42303120592017c02f05e6037c0208443086218942f943f1893e10c2017c3f1146a00bc546835d14de20dc2a086810d2e2702017c35d14de00bc4288a3f1a6e0bd404684430a0d063e0b7818f08310fc61ae8a6f10fe11e443088650cba00bc4288bcd064e05bc11d8419031e0fc243fc6a914c911e6302860110fe0d7400a86a710c200bc51f8d3705ea023423c8bde90c31804302835d14de3534430868090ff0d7453781ab0cba1c8c6a688618952141a423c1591a591a7e34f869d002914f629e8768908716942d38a65002920fe1aa8c48905f20fc49c882f127a04ec38d8721126624ec49b863516ed20fe4178337127920be3c98920905b162c588480194ce24d2325c9dd059d17860e482208b3f077c0038011060a0554613429d87ca0f9c41f8014848f023c317412b8092317c07e8abf031604aa0bfc0f1078a0cba092c0390076118c448407d8eba0a743b0405d86be0ea420e40598cbe1c743a485e7094e218201fc3e7002900f64998801120500d65f78d8a8043163c1214019875e1d2a00bcb7b1281005600a8019002e34c42ff817e802f00fc4c98017002a0064092813b0b9e091c01e8a27002e006400a8059007e264c16d859f024a00843198c19149a00d403e805d1571049601f899300b203aa01fc125007d0a663208b36807f00f4513807b0032005c00a803f077216ac1e88a4d108e210a092c07b00ba2c2a01ec017002a0064580864b132604ec60e85510c96264c09d8c1d09b2220414c807d04462eac00c8017002a00f443f882d10861784170838514da13c441780c306b6349c092482d8c96264c09d8c1d09b201ec38c82e7105a1be24ecc58b15c1220614c83b900fa088c43f8019002e016400a8d43069a17841ad82e1070a02344178a6d1101192e14c864b0eaa01ec5b1464b8b16192a14cc2991326276450a805d12f5276614c89930032005c00a8bc1077200fe389803e80bb1a0c02e48418cba1d4214cc87f00b2276409d8c1d00f6005c00c801505b620b42cf871501d6008414c8841006a293417086f909b228f450888808533155414c4a3d802e006400a887f09b228f44404bc38e361cf2416c0170032005402c82db0bee167c30085c310592ef62d48510975714545fa4a998cd22a625d1c789174500fe03d8019002e00543b0858b007d2e1e4a4856512cd27364e682e712592ce60ca8d9e965b36cc5e18d9e9387033c278484595f61062385c9c30bed194e4c68bdd01f62cb2250c3a90cd22112217c0c301c613c44a44131950205b4253842f026201aa21fc4490a0e2a042f642ff919a04ec47040098e161364542872d09de09bc0aa849514ee1e8402b87c7101a20cc00480d505fe128432986f8801300240538d33087d12862778495193e12844c14b098e162bbe497813b12492b56127837893970e244e5489b97ce259a425c89b016a212a561c2151259299e2e18936940f2fa44964a0597a6259a4ffc94b12a218ec4a64271849a09c24e4c42d13ad24264908ad7125923b62c78924917f32c46558703125624843428a669073243c4748839124122ee387871112990d3e1a7806a9157191c674487583f201aa41ec5571af520865c389510aa2251a329cd110b92194a250ccd105c60ae4329446195022b5212ccc8704b1064e2918192848f2104416802110422eac123445f895211720c9c1930a1d09263038248859b12ac2c142478e16268a0c9c52306c601243038247032621fc23084bf0be5064e30383630092148c0c981ad0f720384230845f09422b2c69a806a848f085c16682468ef320dc2268b0e8e7f2e1c57a472395962b0c035445585ca031418442a58d46179c15284550db11a8e2f384550dc519f626c89528cc319842f681f903e2060424e806a8bdf34ec43a428994d605de14485ff027619f20bac17702ea0cba2b0c713061d0a262c5813b0512259c4af8c2112c50a262b0807b0bde0a2409d89650b1612da144c2890276162c61086a288ef080c4bf428982761c7c2ce85a10b1601ec45888e1125e25844ad894916f2264c54a85c303ae2e3454f843308720a2448f83a91bb6243423b87510af2135c5e58723157a23e46be801288ef256c4b08a9503c6076c0eb863312922384458887b1ad61c8c47c8d7d14ee1ebc5fd8bcb08ed1c8e291898d06be116c08c832685132a7c144863311c221ec1f985851832243430382cd14ca092434188f90d8235f44c245ef8bde162c09d865b12c917be2c585ef0cb701ec25b45ef827625844ad8575152e10cc62c45618b1604ec2f7858b027601ec2b0896715ee32c22b0c65b0ac119f62ce8a7e8cb7173c2c5813b00f6196c13ec78f04f9196e5e588c3096e24bc65c893d123e2ce419645618b1604ec2b085ef92ca257449c892b0e1e26ea2b0c65b02762f2c2c5867d0276))) (q (q (ReplayFast.packedGroup 6 0x239c487891111f6281c48d83bb1581281e503890f122223ec572891f14722442572c07b11ce22f442b888d0e362c7434d8783141e279c2c585a719be016c48c86db11be2d1448b820715c2317c2a98557136a2ba2503c91502762fca502c9631b62257a412c92b0d0a24a236cc6451905194647780d1127d193e1ed8c488c83156c004462781ee20922fcc361160114261e58b94881b0d5467343dd8b4a189a1a2c50917721ca46138a0515ca1ca41a28a0705ce0f4460986db00f627ec3b083dd0b2a1032284c6031771103611f865087bb193c3208954868b2ee430183450206332a1a2c7290c622ee41a289710c0632a40258c871362144c28783dd0b1614542b28ae1191e276c2db8cab098e034428443458c06048c34f85f9068a016c28986d909a616943c6840d0db933562d0859d0029332e34f85f285730ba415c4cb98a1e142c07d81628ca332c44aa8651131132c6321863b1b210f764a1863b12810f6e1ed83dd00292f561788bd496a32d4417b4cab9b1e245a643c8f30c7623c262fc2e71631309e34d85f28db3180c26986d898470f444484c2190422afc4b389490cfa13bc39684330c6228145828bae983b163c04e4c1b94ee22ac0f385de982b01ec2ee86f903be26d2609c07b1a5d30162ea8d1e97eb16546bc4be793261bf2230cb1308c226825f1c1df143633425e7cbcf076d2f7e37786ed198630025b2c57516ca1e3c3a44bd789720a443db4bd393260c925e5c4d91ac92d56324839703ce336a1e4c68d07921d7a579c58b00be1d7256ac59515fa16ea004c009112504ae1ad852302552b3e17280cb0611286e37786f30dee31da3f5c7eb0419199e1618a89176e199c3db88ab1665264628f899093930b9c3cd87970f760f3c56a48878e0e308a03ac96900e91cce3948732907f1c0c19646cd86522722074c6a501d1146628c8d7c85f30bc444342f785e220fa082c13b1829037e17b81048103037c04041018202020206cc0d9010102fe05f8080817b02f4040410585f20202050c0a10101006e00d810487cf0bc41f38af30ee50f9e17886cd07ce0d240818acf00290f9e1f3805a8d9b2f14366808901162d5450d4bc585e220fc07e856b07ca1dcc28945118a461442472c8f511ca23aa5e0c51b01a213ca5ddc5511ab12be657c890e8547108c151841c97570ee420e412f990604bc49842f58e4a288c51482f492df1c944b78add010128d651a80150d4e17ca5bdc6f716db145c2784b638a4632a45a0c1770a15203e37986ef0e5a09e627385d882cf12ac20e841b02ce09fc03540e984f203a207fc80f01fd2cde1d480830e950a8e1518afa965718040418ce2962b03b423145e381c6178a589c74d0afe21b2586c3dd0bee058c4574b03832e367a580c0e31a052be648883c7123d297e1798a5e8767069c47a42818846106c0c481a082d305a4140831d07651b6e36d813b17952b2649b870f12792afe5eb8abf12bd22ee45d89610e2a254a472c5bd11c92afe38a8950951b24c456488ea8d531aa44a44a6f8a16143c0ca8bc50b521304314448b8382122a533c21312fd0a1e3b9828694bf0bc438543ab80d201942c183aa949f06544e88504949b30144a440c18182020241cc839125d195e32b8916947b1dec0cb8b12944f0b8448f46db8e2e1c644a6467d8cfa2522351c2af05421b6a152c6a3054a17a250dc081002a0b242228d3c90b30bc42b580fd1692216250ac60916d928462508a59100927761de83bf070e2c52420c71d108127061788b3c8e171c2c2f949b786c22be213ec13b04f906762dd819d0b6d0b363a682cd0e951a061d886808a13142422e46d381c233521b4c4470bd9018e0318d9b06d10b5e1d488050ce21b4c6cc8bba854b0a9413d82d693270bcc17ac2f50101221e07083550641198609d8582800b1c7432f89a1136e00140b68660910321d418f4847883a108c15182d88be3221c31545ad8c0a25b222ac01f0036352c2f885e8861b146c0688649061a13cc2d686f7108d0c3606880110bae115418681591a0121fe2e3820c90c31ad46d6890d09662cca41bc62b098618b239ec6a70bf51cde315862f093e11fa354c55112a51a065ad874a8c4f169c00a45f585be2b4223cc595149d0fc65718420862f34740d84247830e05ba11dc44308b108de2878b390a1507565f182870a1506ae2ff8162831f0a0c0fe41639b66367a074c6a5048e0b6a06dcb0d12c902e63968966816b1a9c35480148107064c041408d8476108a041c08d0c0e020c1d4802f06ba02d42558b03064e1c8c0b385f7046e108a05ac3a906ba297c50d86fb073e29e40748b5b1a3a274a046c08307520d7417a8a3f063e036c05a82830cba201403584ab01ea181c046808b010e367a046c5131b660a1c00a85f5046e15da041c6070f121e1404680b905e2020c53f80891b662caa05cc7370df9023639b86fd0cba1d0405c8163146a1e243c283a906ba18c417982f1062e01ec690808d0be61a0c0918419056a06ac0c787130ebe0f4447641ab8d062b6c0c7c6c112c9048e0cb8b40817328d432e83a906ba0c9c1908d37011a17dc0d58237031d023600a8db919f502165ad80b90cf5020e17982f5024500be1ae802f008212a424f84ab011a02141d4831f03da020a0b2c94b129a2a544a74085805e010425484ab011a) (ReplayFast.packedGroup 6 0x75c13280cd07e6238443d88b1010a07940ef81e7121a20e453b87af098e1ea402380b7129234ac5fd84f10b6a181c22e8049044d02de2198b95018602dc47c82490a4a0b4442884fe816f287408840858bb6075c2ec8265019a247c1d48085138202dc21289930dfe2bac04081dd94d626c40ca801a816f1394470887b016e0d7448681e318c502de0eb83a909ca238443d831f0df6318c1d4825d03c62144486802f0ea10216132891f019a0ea44b285db03ae17642e7807b11c221ec4588949087202dc130826b04ce07740f186c7121a13341ae819314c20c9c18f892f05ba1bec4c98b4b00ce05ac66c80850746304423e8c5a87472af455a8378816f17644a48439123e0ea421985db03ae1ca41f9807b11c221ec4588a770f5e1ecc4c387a910060e8c05b84150df213745fd80130376243441c8a61099a24bc1e78378882b21ec45882dd0c9a0c7c1a8892e816f0ea44a4832303ae0fcc470887b0dde13c43548415016e243441c8047032616d4113c11511f102de1d4870512921bbc19184f10a9e1d4437885cf11c222c41118013016e23e452c865d0db502de354854f03ae01ec08380b70a96127c36f892f01de089a20ac6ff111e1b6a191c1d711c222c4061832706ba0d7c4868b2f11f109964b2896704ca19141918b870e1a02e2191c96712ca09943228b7712a60c8c4b386450a3e10542ec843309fe153c236c70d1345105628f86ed0b86268c4b0854f13621c9462c85031452110c1b3432384ca259c4b2864515c909964ad82650c62081419143538a3e25e462c8bb1009629d4035432392b6259c1328baf170e0c8c2ff89490a2e18c42f38433088a13bc4c98a230cf90c8e4b38b87098509c6213846e84cb09945c3895b18de09942278b8684cb1b3c4b340cd819a09944b38c8312790996066896512ce24f41328b8715ad09964b3864512b618c410241e9875e0992098c75314aa039443840cd819a0bf449e878f12ca07a44a9813112b600144b0832312921aa433e851706a610542c181451976256c13884618c62123a138c51712b621ec45887bf0bfe0b0c2f581d715722ccc176868912ea0e1c138441590fa256c1918949127a33dc3a986310df613c4061832503ae07dc48682c3157208bc341820311b50d4e4ad8673089a123a191c44f075e141c072887113e21d4a098c0cd127a1e3c098894904fa173c5c68433129225e462c8a6b11f2153c4ec427d8e3a1182098c96503d230444a980cd0a2e154426c84ef09e204c44b0871d04fa0b7437e42ed8b222eea13ec965019a07a460889530aa2145c26c84ef09e204c44b084330f1e1c7403d86fd05e2264c497842d181610c4196887d04061d2c31285fa8483171c17686f883d3033417e8729127a1e3c4b288e110f622c4293827d134a1c7c694895b0db625844a486330b86176c5c6813104822c6413b81e90376076c4cf861f121a1a0c2328a6519aa058428941e989ba10e44b0807b10f622c44fc8bfb001a1f8440a81e884ef1334126c6871b7d07a621c89610b862594319852711c222c409e846d0c3e1a245b1824d12e623e40f483bf1581090621c86330b86176c17682ef16f600342b388151a0209846e3861f0d0e04f2098c4390c66170c2ed81d7127a238443d88b1018613ac58c82dd05ce0bb41778325064624bc3cb838306a636a45dc88611a35033649e878f123e2fcc513838504822524541830703ae29b4061871d16262d34098857518fa30ec221896f019904c649e8385060e030c0988c5d082904c638e85150a3a140c28288f9026221442bf8a81009209dc23f8626882b1c74061851f0a0614142a7813110a22a042dd8ae104ee066447c847f01ee1052536c9610f1e247c5f98a270482252449e838512ca29b44ad8a97060e10cc0618b958a3e1412536c601089e17aa120c93d070a01ec4b28a6d11f22a0c18380cb172a256c49e8385060e032c0eb896b0c0201642f486db12c218c45dc824103721b344b6892e848321ec45889f904812ee615d8229077a1a24127829e93f31e5c64e89f88483088c47088b10fce25cc10684cd0d0e1b34361892f056a0d6c10c8240972b24f44b48a830a2e2594470887b1162173c5aa81df00462e34552871d0a9e158c53b8d1118121762552cb8f0c8e2a92580c6f705c63404277489b935a226c398896682a305440aa81148b57240c2d5891488ff007c23f4ae98e3e15d43a846818d020b3253ac4a308b5130e53a891e88ff18ac31684c308fd2b96310891e8813106c2118189081206c214ec29d0eed210e4218a6a930b253c342894c91cb24cc2aa893a84e71c3c342827290bb0ea4151831e887f10fc0fc885d0a0a0c842248992887f0c8c21f832690731afc36382670522261206bc0d7000e355a2cbc7110b2d10fe21f8992875f21441d7857f10a221c40fc8839064a264c22485ec907321440fc857f10e213f42f644c98c92176a1b2c58d0aa613242db40cd86ca01ec066813b150610b441c84af0d9a075c6848203056a372a066c38500f6230c42a8a83060e04946ae88e5124a23a449580cd0a3a2a744b581a7077a100454589750b7e17042c6855312f9239654181d700f6230c1c2830706ca0eec6b083f5168a34240848203056a372c4724a07931a148c07d81ab0a15239e0768b20913f239c44f891c91cf)) (q (ReplayFast.packedGroup 6 0x144036806f00e201342ff8d91044602540488dd3046632dc130820303ae2304178860311b2099c0bc8325044e08f418f42678ad60c6c2fd89b102062cea130c095012208cc101826082f30e0c0bc426185b61e4c4704179812a025c6ae88c5075205e446e425588861412124c6c711b108f606180910126025c08a88b506be23143018b3311b1089e37e871d11ba191418888d8837f038c46441b78bf62cec1a5417d85e20fba0a0c3b50b7502c617e80d700f612bc11e822300f6269c01481530e1a0e4417083ad0c421cc413684970f4205143ec86f9028202c400381bb06fd050638683910e62269c4598a2d037614bc058c9a70c4209b438683910e62125c0a980290f661fd43d787e30f421f6417081eb155226f4058813900ee05f40a041a380521e843d781450fb21e6c37c84df0271050664488b281af035c09d870d07221cc45d987291042113c4ca40d78276054c38683910e520b840d1883110ce228c5ce86210e62334c55484970aca261c3d987af0ff21fd43e281b70f0e2394183814101ad06de09d81a30b9e18841a286990e4218c43bd83b91166092c31541a38722188432283ad129d05161368b270289066e6d98b0282a70e441708b7d02a505e632286c682a70374464870d07221cc42a78be0828b174c0df410b8852307a004c94912ce156c03d88e110f622c413286b5001102de28b8c9f09de35a468040a1899a16342db408584ca252404284f10de619f40508bcf12b502163078265129202144ad8d6d091e10cc277867d05ea17bc1db40859292031c067807b12ca238443d88b101421bb437986f50b8e33142778d171a021f9c41a808517020afc43f8331065a04241e784cd0b81021603d86c10d8e2e642668694808f252413280cd0a9e158c2b386a90e3e02141d487510c62011c37985c50b86258405b832309da177a05bc6a9129213cc219888f17cd02164a485670ac62594470887b1162247c05b810b010a1bd4602408592ca252448f88e110f622c40238085061a23e2085cc1b09e61bcc5fd81df0bb902de48f89490ace158c4b288e110f622c406880cb09da23e460d8d11010b02dc02380cd010a2592050c0b7125e25240238965019a014c48f82df1a26034447c8085810a028205bc0531292011c4b288e110f622c448f8ca911f20c340688b7b1a2502864a4891f00f624bc16f8523123e238443d88b1095e25a41b18049141234b2042c05304ca2594023863312c21c7431880cd010a028405b8751195e1cd205bc71d0afe147c07e8c9715ba1414221810081432594023863304ca014c48f89610e3a191c324863100f6238443d88b1125e0b7c05089530a3e2b7c2eb81df18221be460a84df0fe21ebc099838f137902862ba8ae916ca0e0c2258126810b03b448f89650c9201ec470887b1162252404285dd03ca077c552830d0ace310c47c88ab0fce2fec279830101fa24bc2318cb3041902164b28649010a2524076891f0c662584470887b1162175c05080b7061a282a05bc4331292238443d88b1193e02dc0db830b1a0102de44781008143247c03d892f05be2bb4523836f18ed02164a4891f00f6238443d88b10d5219f464f8d6916020512029c26512ca011c31989610e3a192431880cd00f60ea43a8854f00a62524042810b014219f427780b7132e051660886f8816f238443d88b106be23e406780c71a02304412040a18e3a0ea43a8854f016e24bc4a4807b0e3a0ea43a885790daa15ec06180ed014217740eb82550dfe335445b89ce8143030c470887b116210cc44789930dfe0c842a081ef06be243405088f9019e0b9c68082070661042e4b2863312c21c7431883a90ea2153c05b892f01da2524324872900f6238443d88b109ea13c45bd843309ba19f4447857b0daa15e44c9810b064215041af890d066223e4103810f03463402085c3671a1607bc0a240b792921c745e680c309ea13c4219867d111e2b741b340858c66258438e8b29129218cc4b0871d0c620ea43a8854f0c9201ec43d88b1125e28c42db85bb0d7a02140838519033a02dc486835d14f6265c33e8cb3021213c205bc209046608bc0858cf0810b263447c405384ca011c0668c5d082e23e431883a915d2254c4b2863312c21c743a8854f0c9201ec43d88b1107a06744d880ed00a624bc1738cb280a71c74594404784ca1ca406685db0bb2075c219808500a6131c05b8047123e0ea40a288f9034616ec2c58a6b019a099439483a9028a23e40d185bb0b1625240678cc8828b0d7c193831f01c610bc17889930cfa223c2918b40808f10cc0eb88e110f622c40f281df121a051421c8d2b193e1e5c3d3804702a623e40248a2a82a7068c08a4145921a0bf40a284331292147c62c850510a20b441248c97136102de219854f0ace31644a44053828a25942ec84330bb6075c029854f02a6155c2b385bf12a62ab44a4858b189e02dc2908dc8816f1ca41d489c110820a22029c6bf0d8e0a4402985db03ae0fcc470887b116217042db81a3033631fc47c807912e61ffc1628c3303b6247c1d4835f064e038c2178c9d129102164b285db03ae176406683f300f6238443d88b1010a01542428493086e12346238dd10b821b1c63f81790522121c3dd80790ffe0b1461981db044a247c3cd86df125e0bac0778330810b25942ec84330bb6) (q (ReplayFast.packedGroup 6 0x25401c88ad0122225403d803b006e2ddc44e813b19aa22c43838b830eba1d841c1868314ca22246038231111a075c4e08c22807300e404ac1a9012500e6450807b00722234092803b006e25c45fe8888807300dc01c8095110a147408a80c302210456048889500f600ec01c8bcd151e224204ac091112a0ea4049807b007600e40718aeb179a0b74198889081230244448807b00722c82048c09315ce02444424093812a222404988b1007600e44b88333112102561118095111a024c6b188b0812b02544488037007608c40eb80931162226401c8713022a22541a88167115a051c44e88590636221408880c3064e0e0c2b28730828f0bc444c8a911509045604a8891195200dc01c831b18ca221204ac03b012622c401c83328127024c448807b007600e45474093807602544448037022a223444c851702a6228411881d705e2024c09d889d09b213c406181e90c0622a43a18abb028e22b20f4c15311420bc409d889d006e00e444188a5195233bc44288ad18ca051e0a3889482a70b242ff86af162e367a08ac095113201ec17e812510561c6c06e88ac812b181c04a888d00f625b40924095812a10cc58788a1012e22143038883114a04ec44e8091112a045467788ac822b1e1438d8b36812b181c04a8899012604ec44e84d909dd025e30385231971025628a8cb90635024e09d85511139024601b80390a3a3192038c5ff0be6116425f823680df0ba46c0406d8e1a1c644a8405193aa168403f89cf11a5013e2c583b90c2d01362b68c00806700cc46c8093009e0144036806f00e201340488d911312170c113820303d2230403d86db05ce2d143b186f9118a238417f84d911922f0c67788dc8127089c10181e9118201ec04a87210125025601988d9044e080c0f488c100f602545a288c4812b089c10181e9118201ec3b189d711c20ee43c389e68067013c028806d00de01c402680911b22025404b8a010d8e1a0c319864511aa237438e803300f607a446082270406024e3b188e08067089c01988b9042e080c0f488c100f627f411387730f01024601988b902a6168c45e8091012608144648a07116a146c068811482a718c40a988d9012a025c36341bf80f62d120a9c153118a07a4185415382a61e2446e81bf119206a628f81a882a7092446e81530cda06fc464851f089e2ec20dfc5170aca32fa0a9c03311720b5412488dd04ce182c1138b9f16d61a8c40f81530ee633542bb88e1119a0e0c0df41538a26290c56581531179099e01988b90c1619ac26a86e2849300cc45c860b0cd227bc52b8227006622e416a8b9f16d6207c39a823d948615dc2894233875e141c228844910fa2f4a113c03312fe22e20ffc60d03ee0c7c51d899283d300cc45c82190b5a236402f8a00837f1c1c4e3416785e20ea459e410d85e2100a019c167117a0434027807100a201bc026806d0066262411181bf11b207a46c88bed11ba099c0e681fe83d306fc46c8167117a07a433482d083d306fc11e88d8837f059c45e8b590bfe089a0b3c10d05e2230404a809302ce0bd44624179889207a20b3c17906be043417888c10df6013c038805100de013403680331312088c0df88dd075208cc1dc83d111c203d43c281670e9506fe03d81790066043436d82dd009e01c4028806f009a01b44c4826d196e23640eb824918f6364465882890b86176455486f90706139c0df8326849301c4037806d00a2013402786310e5e0e0c19380e301c223243368d910b86203c6b2423380f61bec04a8097075208cc3a5863104920c3637d8a1084671e143c488e107b223620bcc10d05e22304027807100a201bc026806d00662624119817911ba01ec18688c50f0a1e2447088d907a20f62186c10d05e20c2e460809501260bd61dd83fe82f3013c038805100de01340368033131205e413688d88467013c038805100de01340368033131205e446c823304da2372119c8b519ea04344c986fb04650bae22184fe846702440498097022603b4605851319ee162c2a785b882f30434111860314bd04360bc810d117a08cc168c15311b909b604a809705d508ce08688bd046617fc5ac423384662364133c04f00e20144037804d00da21e46c881e5196d08ce1138b58821b013c028806d00de01c402682f51b2200cc11988dd04ce04344c48aa907060c7c0618091012609b408a88c5116a339407183551192230444982d085eb08cc46e826701860434027807100a201bc026806d00662624048809305ea089c46c867f022a038445a42f5812a025c2fe88d905d718d4363426d8122024c1af8115116908ce13380c3021a013c038805100de0134036803313120254048809305d636442e18233022a22d407188c904da0c7c1af8355118a2304672832b078e0bfc38a8bca85d7030c0488093022a22d4070887117210b461e382fe821b099c061810d01c6331a144c04f00e20144037804d00da26243848260821b024404988b5063626c4076810c84cf00cc13388dd064a09b61c183a91aba2312133c04f00e20144037804d00da2624384832507062aa43978b8b11a218c463d88d884c30d14396423d82f231ea113c095012e32dc0eb8a1f0bd105e60eb8cb680c7197c2f38d5b0e3a35540314033844e23640bc8095012228040198232844f05e404a80910466080c6524179809e) (ReplayFast.packedGroup 6 0x308441086db0ebe29746154051830e180c53586fb0bee01441ae8a330426303c56588d304721baa028c6030bee17cc37d831100fe021c535804b0e16294c2f0813500a22b2c208841309aa117c37140518df602241928d0b00ce212424085450e4e1e2452186cb0ea5011e53580090636011c164851301da05c403d805104b2014c25b80850a4e024c06d80b9806600dc4bd83d30b2624a46c387a304e636bc5e34093859e2092042c07b096e0b3c476405380a6170c4b0405194d6002402382c90a2601fc0768123010e02242f985fb0c0e17840738221003e073c02880350e6e1c74192878b1a16101c03282d880a31c945b386ab1aea151a023c0090a2601fc043808914d61acc023872500a205842a386ab14ce11d42c4878b06722b2c521404794d6144c02380ed0069011e0048683010e0224359805d008d01c65a58366808f0c6c023826480bb1c4c0384047808e0172038c07b0eba25ec476405d863624bc04288f8806b0e0c1d4889b0e7e0b3c49640098a46105c049805d00e2002456583a7074a04541c18821020e2bd44a8871905ce0e0c410807b0e6225444a3895909b2145c0a382411a2e026c05c872105b61a94047866480130d7c01a83270012148c28781190176264c18f40bb8882126422d4035801201a40c98035140e07f204cc993029500d603882f303921cec291850f192a17ec37e80fb0ee216a2004c0710a46002401a873b013206b42d4811717dd0266291850f0e7601c4004803500ba105c2c0852303260d7c07d85a917de12f408c8459064e0384035809902de2b1c22280ba81c30d7c193827b07d6106201ac35f0e760f741f080e1035e01ac165841b0f0e148c287811b006903861ee83e10b4a148c20b819306be107420c87870596135c03580e1064e116404c8ac7088a048204cc20103f900260498009035e01ac092873b035e01ac1af83dd05960f8420d876b05960d7c291807b0132143c13a80ed0566080c547412580e20174291835f00f626b430182650f161cec2c587610772026413d841a81330264193400980e2017420b85230326142c1af81070b1600241ee83e1083a1064094876b059632f2004c07b135a049409483b90ec2254c4a48517001104a620e86d70831049603d82650f162eac3b040718a46194c038850a8243036407b8128813700cc01b807b05ce25ec04e83d1059e304c0c284b9181a01e405780ab0fea1be404d838104c61f2a08bc11b0a1d026608b850e80e3162c02e809302760274132405d8a46064c1af805d00e206bc04c811713190266395871f07521ca41938a3f03d228a44c9850b0e9e063c4c0817680e31cac39485230326142c0bb80710af60492038c72b0e3e0ea4394835f02ee3354092865d0daa14ec165829b083101761d48523082e064c1af80710f120eac04c86fb073e1b9c33784d50ea6129c090805d09ee0db40cb81b48243148c090845a80e3064c20b817b0126085c03883a903260d7c51f831f022e081404585110bc23252102c07106be28fc08b81ad0326105c0bd8523177901c60c9841702f60ea4291835f040a01c437d831f046e092404381b515f6065c20c42498a4616a4285423781160fac422420586be064c102841702f60ea42918741024a08dc4c9850b0a1e03ec2d48bdb07d612a4222841904fe19ea11bc19306be08143a08125082e05ec1d48a3f063e038414188710dce33ac25484a5046e09242fd40718326105c0bd83a901260d7c3a88217147e0c7c070858300d2128c253849d046e0ea4291819306be01c4675874f0bf618b4124c3391b4e106211bc5230116178422d8119192a144210bc52300f60b74285850f01da03ec19885a904063252102c3a910ba211c04886fb003105ee1d4835f0e361e1404c82cd0e9606bc048414b81b20c820a3c6f90e62373a092c3a910821f6c52c40478a9e011c3ed895a81331e242508a59059900ee292803a812b0de41c0814b02f500ee01d8aea81270254049854f138a2b0a049c037012a24b40a3885b00f61cc41c1812505ba264c01c842512460e5428b809309b2249429180990a15051e3838b08824b0d7c04a892d15d6248c5618517040a24ac5e481471252249409d892f03a6191449385ff0249081601b803300f6248c42d81070a2e1ad43208925027624bc0e986310c06085a04ac3a906be02544928205147e2bac0618923046313642a88b6c840b02540c9807b0072248c28b89251246136437d83a906be041c1f98551040a24bc3c282cd0e9606bc1868090840b00dc492871911da322c06485bb00fa047c2434095806600dc0c988fd10b6041c03d813b0e3e1cac497892b040a0b744c9803912461c4c52f85ff124e296464583d303f61eec4b987a9012a01146b28c9d0a46142c0ed8af3040608c2102c3a90409089e28b8922840b0814395892a842f0c8406184f50866179c1888be8840b0d7c51f831f01c2075c0f489270e9e2a5449488410cba260436a81ef01b107a638f88711711051e4458892824b2b1c1908d9d01b104562268070813304ec2c58887125d00e64c98525007102562e189290cba148c5378099111d024e01985650e1a01ec2778d33047e1cb4398849504de21a2048c42304fe211a01dc9930073038c12a4037806e02544508039115a0d143228311115100de0498a6b0b16))))) (q (q (q (ReplayFast.packedGroup 6 0x5ca09cc3f3010a30fc4a983bb124a0ef41df83b915060b841c2830700ea219c36d813908022a2c16189030c2e162c0b9c1090c221052084c51d021104e6058895107e61b6c54181d7027200f42ff8d5a82730fcc04283bb124a069c084c12b11dd021654181d7016225441708385060e01d442983fd07f616f4481810905761bb438b86db010a252c3008d5a810b06640a7838505c2219c0ef808519120ddc0b980a502721f5c3ec87d301ce021c13784370bb10216061807b10ce1fd43f887e5010a09bc2ec843b086e24fc07380a3018a2c8447789250a4a0e62084c38507fa0b84183814f00ea16f41fd88531506219c1bc8aa3037605cc052828b0fe604e43eb87d90fc6021c04581eb0996093203ac38505c20fcc03d810912a6304461f8b0b04860ff41fd8afd05361f0c1838075154606940d38c708213253c084858b085d04264a7838505c201ec1fa8429124a0eec2088a83060e2d14590885307f608a411280a302120b1a214c429016225421fac0b112a20fd42148924885f0e1417086b500f602c4541830712a2090c4b58953031a24941dd8b451642214c1fd853f044a08a405182c781e60b1c3fe87d0831b1e0c38d818d07ba10a65c28999007d107e48f841f125e0b7c03d85ff059217dc10182af19aa108e28980ed0661107e48f81a911f2254c33e81a9166910762ff8882883717fc0818101088a36e4218418985aa106c4e98b6b03121a7a20bc33f1185105609185be805b1c8401641218e0e2d5c09044138d3617f46264411878a05d41fe4025804a00a411a41cb8172072a039c2df060e214c5238a9d00a6028c03942c585be32ca02ac05506ca311c32384cf0aa61b1c2db85c1052216440d382c500f21ffa205c4670ab214c2103c763040e026a14cc5690531101e48c80d111e5100e051832e87df235c28941ff83fe2c3c2268aca87d706b401a43e1937202e466743d7887a17721e7c7fb05890a9e1538de685e70bcc65343b78cd6114a1cfc06b159605ac1cf43b58196034c0d143b182321faa1d2ca8711dd0e8e53585a102c5020e1d480830ea10d86403843c84af15f442885750e3a095c23f404980920d8436985f887330d6c3dc439580f6090a1c8c68b01b5066e1eb8bbe805b2c7c0cd802c86ff05ac1d8832086df2f7453589b10c061a7459c436d8c6624d21b1c2f108190d7e040850286731a9c31742d3900a1d4c42882d305010cce3f780da8657038c1aa8521087d0c9e43a86de807f0f9401f4323858623ea0b4c1690bd90c66010890c862b28dc34f88c700290c36683891e8617065452d42ff98520f7217acc3912090b6625485e50dbd0b463c383df0efd0b2e29c85350342155c02942b3834a067c6a9803485570e646a441a381c200d2037c0b9006900de01b806e806700dc01981a2828b00cc0a240b7806e00cc05b42a1806e00cc4e4429b806600dc5eb4289806600dc33342838066272a13fc03713b909be01988aa84db00cc2cf419d806e0672133c037006611e2131c033006e0c6212ac03700663402124c0330e0108e601b8b42846f00cc01b856e839700cc0e54221806e30b210bc037182d078601981e0842300dc019897c823b00dc08e4205806600dc6954201806e00cc21a41e9806e34520ecc033006e29a20e7c033006e0f3a099c037006604ca0d7c0371a2106b601b8033042106ae01980370abd068601b89b482f700dc4f14013806e00cc0094023806e00cc0114177806600dc66e41718066198a0b7c03700661f7a0b0c0371939056e01b8bfa829700cc6214147806600dc61a4143806e331203ac033006e01d209ac03700663242094c03700662042092c03700661402091c03712e9048601b8886823700dc0198c0c823300dc3cf400d806e003208bc0370f39045601b879681cf00dc3cd40e1806e260a06dc037006625ca05dc03700661eea05cc033006e1eda049c03700661e8a045c03700661ec203cc037006601e2043c0330f41021601987b280af00cc02b405380661eba023c033130d00d60198a76803b18bc26087368037006c2c5813b07ba169c51086b103560cdc1558035104200743908db70c561194318806d0d9e18740ec8950806b006c1ee86b10bf60a841f085a7001226c428f89d114b6140c28286fd0342112c3b3815a8037002400d8047066e00d2023ca6b0c2e0b6c4418cdf07c2181c205881301ce04d201ac01b14d6002401a85ff0592011c1ae81ff0ef20c5453c40478d621abc2ff85f70276012c3858a5f0bc211542f58d6b089a2fc40a18d0b01ea35fa01ac01b027629ac01a801d957e007201ac13b07521c6c3c28680803b20845cd861d0d9e24b44a8895912be0b9c26c8b188037002403d8047003a264c00d860706ba144c03f89d10ef228fc028805315ee099401a8d9f0be6366c34185450ebe036c2a78259134630aa029c69f17b900d601a826480a3181c51a403581da021200dc513001229ac18d804700361c2c30185ff13a203b400e899300a22cec2fd88130442022c15582a1144600d439b871d064a1e2c0fe841f00ca06c2028c07b04b2014c04284b70a4e0b3c645892b12521a1405c40478012144c09180470c060144043808994be1bf2043c513030e048c0238a3315960e0c4f987890012180c1888a6b063601ec2f98a670d06234c220843108e6) (ReplayFast.packedGroup 6 0x1bd408280d7124a00f44818607077611c201ecab9166612cc01e411d8f062ac456682cd0cb221244a681d713ed02564a98951155a0e0c2a7874d0f06253c3a88631003a24fc2b1856700f6219c01a80950482171c13c40958fca1f4c03d8867012a176421c811c812b006c499807b0dea170c06b892507762c8463982530129030606b8924815f148c00d893300f632a449288e70a1d01160a0804507f208d200ec0af12a20074083891501821cc42a7851f0331030600d8933015e0e2c4a8401d8b9e02bc00e89ff12a2006c6418932815f254c0838915155a006c499807b015e0414594892507760522057c107122a2ab40578b29124902be1738953020e245419f894f003624cc433818b0c66253400e807b0df213941dd8b45164202bc06085dd021605cc1fe838909c609ba0b9c6470c920694159826f0702070407040c180f62c8405780ed168a0eec27281d70372030421281728183264c0408325194603020c5c07b003624cc37c84e510ce176408583bb164201d40578173801a1ed2093cdd10879041e00d819281531d441c18126803702a44a8801b039102a608381ff003601ec0b9894f0f1202a42d484af05aa18145d040a98f12041c0ff89530152065c0c5822505aa10841ab81ea844b041c0ff801b17e505ce08381ff12a6006c03d85ab0d6a041c0ff8953015205cc4c2805d03d505ce08381ff12a602a40b941ff94420f72083c17f12a602a408381eb813a2492083c01b02fe03d603d8971095d02a62c58a6b015100c601880948153006c2c580a902fe254c2c9859500f603d44a688bb03d6252c0838925187a12ba083c93f003624542c580a90b26165443382df1826036c05d87cf020e1bcc2e585c91ad204d408a80cb159e09ac18341078fde006c48a82df127e164c2ca858b00f6219c55e86f909b605840ff810701e60cbc231875b091507fe49f801b122a01ec47785130bea03b40dc846283d724fc00d891500f6219c2e181eb03fe240c49282df18261be406d81610022025c32841ff8036245443381eb12e2240a0f5c5c300f6079450d85dd159e2f8c2c28d6904a905fe38d8785144207fa07ac58b0036245403d80f512a607ac492805d000503d63c28b308153145c045ca6b127d017610c873d07b627a40818b3b0bf5007e2cd808b1051006e054801b00ba03d44a880a9124a254c4d6801e815303d44a88225129e08a4054821902fd08a607a80d7135a254c112894f12a207ec03d8867127e208428b8ad50211089602e8311129903d602e894d0e3a2ca407a892503d71e4c4a940f5875201744a6871d10ca03d43c282cd02d62f3400d41cb8c860e4c397416596220b3a02ec165065207ac03d81cb00ba1d8c3418203135507fe3be83e3141a00520f5c94f02ca0ca410781cb8036254a0b2c1cb0c1e249410c821f03fe059c1d481eb03ae2bec0b282130bfe2c32109c2f106a20bdc4ed841902060c5a0ffc0d70e4e2ca20f5c92503960864481821d04061e240b381eb11de2d44573869d075630dc0fe41eb82ce075c1d48351020e08bc15a8408839724941a8810d12a61c4c07c83b905e20d2c0ddc99d0d06235a0dbc3a90e3a2e8a0bfc351021a254c07c83b905e2262c03d83d9036e253207cc35105e20d1a00ec01d0d4a1c840e8401d803a29aa00fc2e707a2219c04e85950b26304c13381d8803b254c00e871d17fe162c54d892507a205fa00ec01f119e16a42628c95003a2adc10982a681af0bfc0dd82191206080c06b8a41163a24cc4a780330586245417880f9119608bc1dc833b03ae2a4461c40d792a206ec10c80d7122a0bc40e583df0152185c509893f129a2f244a741cb92a224cc56b8c8310422ea40d489fe837706ec4a7869b163a0b4446f89511266252c1c58aa905b625320ddc1bb126629040868951039302c448a41bb85b600cc48a83f30d6a03e446583b9037615ac47741bb8066245435a81a715820ff44818383152629840eb816481f300cc48a88670d061abc358803f002a1ddc07c890311de3384560827f18890666175835e832700cc499417f80f61d1c3b0417398220c3a0abc2b1032e131400a414585be304a09cc35d03fd02a61f9813911de0cac054413986a20bc409c831f0dbe0e0c0a24139827205f41c18acb028b2bd42258c6e82730d44178872900f604e40e4810d12a626b41a383b918ba1d8209cc31d0102110c09c81f906a504e622181d7020e252c0fe8aa104f625345b7812b86a20bc41ed8419062e061c5ea410987a6072a054c93311de038c2f18549039215aa04cc099088e03f45a88bdb0a2501260c9852500922712043c3c501b5021635680ba80eb0dc4174832c807b31cc0bf826280670b841c2807507e6021461f89530776249409c83bd077e0ee41838a8301621ad4433803307ee0b0c160803d1206162c46586830212021c091812b0749021e35f807b10ce17042488157028a021c37c882309d215c2019c38500ea0fcc0428c3f12a60ee435a84010066162c2d885af0b66232c34185d0807b0fdc16182c102e6240a019c0b112a200cc04283bb124a0fcc61f8aad12a60bf461e882a806704e404283bb124a0ef41df82e1070a0c1c541807507e601ec433894b007a225c0ef81e702e6053c1fb81230d8e09bc32385d30fca1be431989bd015200ca0b9c3f310ce)) (q (ReplayFast.packedGroup 6 0x3aa104c0c7044106c649c836d126d068e0d1813b0e3600fc124876505920cdc5cd403f807e1abc17f83ee827704ec0d88a0f007d04ee0d8876d07ca04ea0d8c2ff16c1068e3d5802c827706c42fd40a58e2a2c62016c13b0c06246c0bd80a5122e0b2c3a1891d0e36181c016807b1056243c44f898d01f703b407d833115e228ba09dc0a5005a01ec0bd88831232195c38a86f909b2244c3b486b10be502960a9817b0bfe06a448985510276136416684ef1ba208c42e7802d00f6243c44189190e2a027c15c80a50a6504ee2ff802d00f6162c0a985f7121e080c211402d859604ec48d817b05a2068c48e846d122e1e442ff802d109d0036006880d087904ee37b86f10596244403d885702f60c4448c813b122608c428b8551014e0b5c58e858b15c214c44c785b701aa11ac26387c304120384120891685af05ec09d89130aa20b2c4888ad7123904ee16582d70276247216bc18d082d0b4616e88a684e312340cf85b50b66036c29887ef04e102960528216859b145c4c8891285970cdc0bd891b02fe068c48e884f0596107448b42cb82f605fc3a1891c858f01ec3b0400185c600020c4c605031105e628f817884531c5411440ff9b7a03fa15bc5270e4d0ad629385a88567149c2c142b18a4e120a00dc54b00350abe2a1801a8547151c00d42a18ae6006a14ec57b00350a6e2ba801a851b15e400d428b8b42006a143c47b00350a062ce801a84ff11f400d42798e3e006a136c7250035078638b82a0804b00940f04001800209b2137c6d105ad099e5618908846f08dc183418986ba06220bcc03902f1072e38481ca84bf0e8c628425580da2812129c71718bd09363748a1a84930bfc1a1423580f62d7a119c60b0ee9019e1d78066845313642054225804e0ed207fca9301fd08860158254842f00ac10b421980f60e7200fc355003d08263c18412840f181c14e412d8e0604b20ffc7030ec507ae1a88bd481d31c8407441c9855e0a1a0e0c71b147906f61ae872281fb0d6c07e41578afa32ba005c00b00d903f607e8219069a17ec0ab85128373153400d41b381ca2f820d1c555123904ee09d81a3003506c61ee88af0f01068e15683ac8327090429b86f90b8a04ca036c19300d9024e049883a832f1bc4372832c832704ec6b840cf8a3613bc27880cf04a904c61d7813083170a043a9417f83fe05fa0c3c13302e505ee09d801a82f3142c18589b082e70b2c2a985348293080c41f41238a160c2c287408d811a0a8a08ec2df0441041e47f8dd9126d035e2a889308183061c0d840ad842210043d2839700dd02ae23584670345023e04b88f880ef0b9c04f86f909c20cb459081150f9a1f9c106807717020adc079408b805201ec0f381df03ca022c2d6842d13be0c4449e892f070a2a8c4b0896b026e027c15083650265022e18c88fe803b1a246bb401b8116023c492801b1266007403d86db168a026e10182da811f035c045cc110039019e283823308a2179466c405f808e2062024cb11036500ce0538402803f0bc443e82f9069d007600f8951003624cc0198915003a01ec02f85170a3a24fc477804900722714481857d10fa1034103892480bf017c00d89330066245400f8951003a0f0403d8867011624fc56a8b0b04861a0c04d80ab11de025449282f106aa15ac05681a5015e019c0348485011e03041fd8387006a06b4207894c81830f040bd83f90faa011c12f837c815f0d54178887d05f22202056c3fd07fe17041c1838707120a6c19080350186123427a40ab8d06006c49983c110ce069c55783ff0b820e1c1c482b50522131c091894f0cd2182436e409b80f6007400d89330116090c585805f15aa24fc1e088671296026c0d38aaf07fe0e1c1c4829b006a10ec2488b8e8137007403d801b1266090c2c583c11616017c56a88ef012a3234492409580f627ec173809b000e046a045c01d00f6006c4998c5d0485017e00d8933003a0f0403d8761003624cc02f8387078201ec433858b0b2a164c2d78b0b07fe0a4406d814b0115017e1e0807b13ca090a00fc01b126600741e0807b071627ac3b0401d92a6035c492801d12a2006c499807b10ce0e2c397805f092e27b200ec953020e245400e894b003e21f42428383003624cc03d886701ae249402fc2e707762c841bc837b07fa0fec12f80ab056500f64c9831306d1007e556895315fe253c00f82f11326249401e801b126623bc0d3851d124a0eec03d886716420ffc3d283fd01da03c41608389024628c42df403d95fe253c0bc803d120607dc4db88710ea217b42238660807b006c49983bb00f6219c1618b451a0a2a245db820304120e1c091805f19c1007e55686fc803b007c00e801b126625444108ad6803f007449f801b126602bc47781a70a2e041c48a807b0e5200f4178892507762d1459083fd07fe0a340788387012a2b4c2e084b1003d00f600d8933015e23bc0d38953007a0e0c1fe83bb018100f6556801d127e006c49980af11de069c28b895310ce00f43188ab10ea2253c2a785c10d7a100413f83fe807b2ab400e893f003624cc05788ef034e145c083891512a6219c08e803d03ae2a2c19280c3021e03b408285d9087610e405684e714622b82056c51700f61be427881bd015a159c0098248820b1bcc691403d929e006c49980af11de254c03d85db152a) (ReplayFast.packedGroup 6 0x25c42fd82031652049a0a3c7930199040603d80cd161600e44a28019019a1a0c0a385fb0be6087c10e8ca911ea2d3c1248513164a040c0808b6f0029051e341807b145e29cc6da413d931e00d42b18a70823b145c4984113827a2a5a00cc07b022600640668c850db608643ae8c3d0b1e12bc040c2f105d50066040807b019a31a408986db0f1e03345d280188103044c36d878f019a020400cc07b13be1d8413c858b02be0a3414e806b10e20bdc00c84ae822700e408980cd0436053c0a380cd0db600e410d814f00f607ec28483c901b61fb43c7811d174a07444ef891904f21d2c3a4828d10f9044e066821b0226053e36d807b10be321449b8939126a09dc4cf8c8b07a61d141b9825101b6058458c41478072033410d85170072044c066821b0f1e1b6c0fd807b0a120f2406d8b5b0c6231a44378955174a04643b0858b02be153c2558b8f00d610ec12e8283033d04f609e82728227033410d86db00f6257404085170a121d844ce82810b161fdc348895710e6142c289852301da23d41d98aaf07fe053c0898389070e08ac0a3421b80f636845ae41e196aa01ec1e4850903f62f8c06d813502c235a20e8c2e1070a324c54141c18b0a00d20d9c4d90aba359a0d8cc1303b1068626c825283232ae4106414f87fe33cc1fe4127920232d4686411d8d0a30c208cc4d9021e0a0c11c83fd0aba053c278410f89b210ec4f0409381261a4a051ca83123d00e60d4803880e70eec1c2807b0146104403984e109be0d9420281e0820f2c1c2f840bd818a03bc087408b877a3182033c1190f7900e6033871b0276022c01c80670e360bec37e8107017a26c2083c6a50e360742045c03900f6019c016871b02f6139436d813b1186041c045886b126a29144aa892712ae0e1408e82f50146088c379840500ed04764ab892700f62ed44d8809701da0d3a051c38500f6104403982b9013e0d94183861901460782083c0eb00cd016e3c1805a8117230c016817b09ca022c28a811d0de6138426f851d024e2b7c0f281a10322041c04b88ea834323cc04b890683232a5c2198c570a09049e27281b11271047601688c30db601ec37c85c30a7a326c1c28936811726fc461819109c2137c08e8939126e0d544908a9703be022c07084cf06c1047626f84e1137e06c4093892914960e1408e412789be138454a8277152e18cc0ef801d0342038405d88070b22049a0d8c9bf1256086c69f811d85562a7408e4191937e1b6c03d86f9014a171449b892914960e141558a9d154604dc08e408b85be24e403d893703622a540528c190b0a36fc36381df03422e641e7406780ce256c01c8a27123e24f41c2830701862a0c066851f0a060a6c38c808b0ca62eb2033c06718ba1c4403d875d046a1a0c06fc9b114d632a40818ab714fa0ad43b7810080cf1c4c535858b0536147c03382350b0e037c098c27f050903de09b83b081030f044b2403986ae00e2033c1910a0500e6033808100722ea4098408180ce1c7459480f7075e214404081790679020603380f704fa1d0412b857f0afa1c7427c808102620cfc69286a50476103c2fd8607054d04c6033827d06de1e3a07bc06703662102071cdab0671019e071871b00ce00e437e406781c61c6c09d80f701c6019c19f871b026221442be833d1326110c2188169856205ea098c7510a0e112c221867b13260cf207bc0e301ee15f43ee871b02f628a404082b1050903de0b480e38262038c292803909f6070442881ef0a0a110c07b89b083832714098c1c102620d64428851f0a0a110c4c98325067a07bc08089b086b307045f041d580362fe415141c1838213f41b7851f0096181c1a141c181ca055c035851f18b2066422181ef132607041b781d5156d070628f81dd033104c609883590f1d064613c8191038213fa19ec32503de0c940f9833c85630ac41f48ccc86b319a450c424780fe091c52d435782ae21f20b4c71b0a3e28a40cc4067875e1c6c03380e510e233643a8845102d10d5649c8a9512690d4e2c880da810f0f0c0434073855601ca1a7cb21020d0d3637b83750a650d2662e8c2e850b110c218415f84f21d243a68285055e0a8c4cd815e850f0a1c15743478bfe1c2a1a1cb2d0a150cee3468390865f1a9c1438628865b162c32d432b8e321c4c577404b8a3e31644bc8a6b0096116c25184bd09ad00ee307832912b6247c13280cd171a2a541d4843303ae00ec4e0851f1362293c535432980f60c8662e8aa6863b31b46c68348862b17f418a415d82da17f463d83b702b90c6638d813a862717f452841eb8e16367c08181ea861f281c18d430b82060a2c28942f78c0236120c3c251030d0b4614e82d085d709e437e42e989de10cc58242e38c7218dc01a40af89a216da04cc3590752059c05781f1013104862c7812085af342c179418b82ce07e40fb81f1179a0d441d48739075e0dfc1cf818b1696129c1b385e7069617f457142cd8e1e1d1434882cc85a30a3403542cd8a1227ec06d42818e1e14240d6875e84930a2c1408014831309e43a58749051a1cd20bec567138505ae3c483a902fa059c4d48753031209e40b582b300d233ac0fe856b1a1506461578191003507065fc8b3f16ea0a8a0cfc3fd00df06940cf806e80b71a8434d877b0382016a075c69b0f061c6c3bd81c10f061c6c350805b80b6))) (q (q (ReplayFast.packedGroup 6 0xafc0c9400f800a05ec26c807b021e26cc2778439001e1c64120817b0e321a9407482db14fa119410188fd0a6e0af4099400f801e001200bc01712610076002800b02f600e406b8551002f248c007c09b037d002e002871b0276001419b807b000a05ec01c800b10d624d44ab894112aa249c26c85510e2a13c415c82ed014229145b989d700660b9c04f8007022a03841c380db05c602ac344824f0c35002e002817b0e3200e4002817b05fa002c03d800f09b226cc12085510142005c49b892914960bb417381191a2e31cc06d401789b215442778439014218cc58c82e705de2484073801d05da02ea007c039000a05ec17e800b00f6218c4a18931002e248c2e18277003a0eec0078075051201da005c07b127221cc4a2895d125613642a885c30e2a08c415c8abd0df2043c277800b0872206c08b81410f8e35ba003c2e70116341407b837a800b001c18880048033058406d400b8dee2aac01b4007800e00e4187800b000a001c334803900461b6c0058005000e19a401c80191262163c1e082c68047252400cc4d90aa20ba2005c019001624dc4b0807b000a1ad465089290db608644fd850905ce2e64049400b80160066002800706160c52005c019127a0014003866910f217f40eb800b014500663878005000e19a42fe8b0505d628dc59f80190b1608d200cc879039a09e415781b9053a0a3405f82330625002e2d18a5f05d5001e01c80071292145c4ad89610b8624f443d807b000a008c38a84d90aa2043c37c84f10032247c00580208033029c49e851705da154426c87150d6a0bf4015898f15a614c400c85b6805716344ad893d0d6a00ac0d28155028210041fe8817051e02e2015c87b0d6a00ac0d3809c8057170c2e0805f0c7e2a2c2ed4021804216142e1807b17c601ba011c00700fa247c01c8949127a145c015898f12b6258400280af00b225244ad887b0de20a5c35a8045121a16b4497808f0a2e069c05e8ad100462f02057c517131e21ec37b865311f2069c5688201095a049202cc94912b625842e1807b19a21be417382e5125e16b402c890c80fb1b6c002802b0072001c49e807d013b194c47c407d929225844ad8a9f05fa145c4c7827910f6069c569854f00fa136c26e84e715b22f1c54580130c6200d40f487510fa60e0c68c407d92c2256c2e1807b0df20b9c040892e80df056c37c82e5044213cc1808ad8808b145c3778c030de2002c53181e500ae014c0688ad916a620743d484ed008900a62e1863f005100ae13c8005005616b45948bf280b316140f2822115b100ae003893d125e162c03d8b111641006623484d101aa1f2440e400780561c44003807b000a1ad401c807d003224c449b80d70452145c2db8ad507c101262a88517015d00ae0248019126a24dc5648039000e01ec3ae807d0d1e020401540498032001c56482348053078c2ed4019872a001e2c785930b1601ec01c800710be24c45648937126a170c00c80290e8a343c09484db02c21fbc6a840299262244449a89370b86217c2ca85930b1601ec3ad869101b600a44908d0f1ac60b840b080fd03be351a00cc2791652059449040078b1601ec01c801912aa01645858941122e16542c9858b00f61d6c348804911e2027428b8917001621ac03d89271b46214c08d80070269016613c8b2902ca249a00cc07b00322c2a010ca9f038100662ca85930b16001435a80390eb6008402c8019012624641488d088033145c3ad85950b2601ec34881ad059a01bc00c809d81fa12ba00cc5c30d6a1f0400c406f8b86145c35a81970031016603d8059095e03f46f2405996221432010c279165200840b2892880431a4406d81ad0b8600e400282791652008428b86b502ca216c00c402182ca248a00cc817153e003c268814e801f18fc42685da801714ac6b4400580f600643c7800b000a238c02c400b819a002c2b080cd0072003c49c893500162c6c00c80210f1e051c2c9807b07a600aa005c0210072003c49c8935019a1a2c346800b00572444498885f00f61c4c6458d6305c225a45f180fd026a079c6a3400b801e24e4066868b007224c449a851710be01ec00c878f1342002c0a3854f0b1e13644ef8c990a6213bc0948241026e109c08a4021819a08640078921019a0084488809d0b161d6c014cb11148d008600c878f019a002c0a3858f0469003e03d80cd1616049c080801900f6183c3c780cd025a0084007891704861a342ca87570eb60cec3f681d0801f1a343458517001e192432386b717ea0cec0a780278056009c0148b9310ad003e346868b0d06145c4d7814b00de0f2c3ac80b903c204f44b885fb001e23ea0a5c9af0a2e16543ab875b067607840a582c11abe1b1a0a5c9af02962e3c21d804712e20c8c5db406f8d1a1a2c28b807b0ec22f7c12d884d00dd008603d8020825b04040668683024e00643c7815f124e28e40a38917145e04b20afc0cd0d1a1a2c28b801900f61e3c0af885b033e243c0f08b550eae1d645ef806f80de1aea0cfc0190f1e0334010c021028d057e346868b078e28e40a3815f0c92191c35c83ff00de065e501885682bf0f1c34189af02be26ec517819682bf1a0c28b858b0eae078453e850b0a46227a0a7c06f029617020a3c9a1053a0a3443e886c824f01ec066803916ba00e44a081010032051c49186830e3a) (ReplayFast.packedGroup 6 0x197c38e8601160e0bdc6ad81d70dfa0b7400f8793121d007e18283830fb6129c035829d06062c6a007c00f1952003c00f806705e2000436d835100b2087407c834b077206ea02cc00f00ce00041d4816700be07f413d82130772007c17886db06a20b1c2c585130692212a00fc00f0002019c0b383a90e3a016438e800f0002059c5e682f107520be41b1865d1082007c3a7807303de18b424e86e680e71d3c06c81fd00d218b4159827e80df01bc327401f80020ea400782f91082197438e81671a82007c0f6849d0301016602c807186a20bc403783db025631b457d406f8e9e20dc071818e80cf01ec257805f92e2003a02dc36b07b10166007803d80ba0002007c00f00020024007807b012e12ba008c19b030a036c05d87d50fd20042007c00f04b200f4021c793125500f600786db00f6196c0fd858f0f2624a41ec81130fde04a2007c00f00f61c7401e892b008612ba01ec71d001e2fcc01e892700870f444ef8030807b003c5f9871d0f26010c491832b03f601ec64583d3017623a442d803d0a3a01ec3ca803109b215441188241069a13bc063810b01cd010e0078bf30e3a006201ec58f00631bf44c98a5f04fe10c422b8122803305e437e400f80b2011432d858f0b16003c13c80010106299c289829d051a01c40de40118e2607fc16782e707a200c2007c045032e016432d803d0b1616542c9858f04f2003c0218010801f003c4a2401180f6255c495895d123623d42e182df0e1e034437c814500220062021c31b0c0e144c076807f0372119425d804300b609cc64088f080b723cc203811080b3016c38e80590b160146533851300a201fc469827f0371016603d871300b1016e03d87110b1e01663ae868314f90106000815702f20102027c58f0cb50116303825e801f01ec007403d8056246a01cc2e709b204dc07780c7016500ae48c820f121d00765958000801f250c52683d880172acc0c7400592ae2f1c4ae4001800200140078aff153205b4005817b00720072007c00f0002001401c802b063614542ff82c90bee1abc40f81c9036900765a682b2801f0004002801d001e2bfa00ec0050e3604ec01c800502f6002c016801d1366136403d803d01ae248449c8c25193e13bc16f80a10866013c49b87150572027c08a804500af16440ba85ba808b1f3406d80f3058900f6002817b001600b400e89b30366136403d80010b9e1d54118855105da032c2778433009e00f4495892901421c54022809f0df2172c08a80e101b60b8c15d86890d86133c10b40458016230a01ec231019606cc03d82df007a0112027c0010016001438d865f0d4a041c676404589b2154427782ed136601ec4ae80a1006610cc3d6821108c21b0201ec2df05da30944d984d90e2a027c15c81150f9a03cc6b0403784062c5200ec0050e3604ec01c800b000a00ac00e89428057000420e8004803b00b449182df1262218c0bd871500e5003e54c866902b9001e18084f28003001438d813b0016001438d80390e52003c0008227005a0b7c18d851500f603ec28740018622065c03d802d02f61d54352800709b224c44918941128a00040d285570556013c2dd400189be138426c86f70de6183c01580a10002133c62385b70b2200ca000c01d006a011c02b80e102ee021c419800103be03c401b80748057007426f84d90de61bbc294852f0a5a330c0b9805303be202c1eb4007862200b40bd8755000e1c6401540378c1e18c432a862b0142092c05c820b038d00ae0d9819700f600ac06b8921126a30941188a8d193e13bc16f810f19a210e411b822501c2025c134802511fd00ae0d981970c1e01ec0158da3124e255c2a882ed0df2327c27780a1006610ac3d68211015a1b1410b8271038607141e1829e80672e64131402b80f6334401586f905be24ac2a88b55016d00ae37a807b021e0a5c66885c5004708940828308800f065c0bd89311246250438c802d05be0c444a2807b02f61be466885c5000d003e01c8023044e00e40074023800a05ec38c800502f6008c005802d0e36016c26c807b032e06cc01586f91002136403d803312aa249c4ab855104623094176809f0572028464f80e7022a02ec3e68c41058900ce26c807b0df2171c2e2810f052e0894118402b832e368c16f80211251008e0058005005a05ec01c8863128624c4491871505be01ca00ec1e7072e2bb2003c3850776001c5a240178b1a0d4a005c0050072002c00b8bc50635005e0058039044e00e4005800f823a0c6c03d8b2101da2632005c00b06320012005c00500161c6c007865f0d4a168c31582a705b5003e00b800f001600140bd84d90e3613bc21986fd132610c40b48673093a00f43a8401780f6001401c892312622d14590820301da144c2fd86b107b9003e002817b0aa2002c01c8943007200140bd80d71246154c38a854f15322514431807b027e0b9c5a2809f001e14a4297852d1bba061c1c0400f800a05ec03d82e7013e1c5438d82b90df2001c1c1838705061d4409987e70c620e0412786150321002e002800b0f560014005860f00f605ec01c800f10d625044938a4509b2154438c82e704621be401984ef13ae042c0e18066801f0014005831100f605ec01c801d002e1364007885f1272248438c82e709de359421d85d50d4a220c2fd860701d2080c47f8465045e)) (q (ReplayFast.packedGroup 6 0xb2007c00d0006003c00089630d36210a007c001001a00b4485800f071e225a007c00110ee258c188895f1b9e371431e863f00a6202c0168b710bba05ec03d800309ca0b8404f843c801b0004003800d001e00040058021002a001c03d80270c1e07ec011801112760f2428480790fea0092008c0010016088c0fd807b00ba24b416f8010804f00044ac86b512be2b1412a8273154e0f6414a84b50912060c19940258002002c49d8bd103a1008e0008bf680432c6c3418a7d17e5007e1e8864b0f2900560008015001e259a00ac003002a0dbc4ab4015800e02c4000800717e6088c4b8892d002a002c0a28b9700f6002c1e881ff13f601d4042401580022fcc0038971125a00040058b9710ee002c0a2807b12f60f444fd81d9012a02e42c2863d150e00d2007c0b1000d00360588966800f000400184e5123a215c48b891f01ea243c5f98223001a002c23686450e5e0564656807b0ad22e5c007800704d620245b4400d97e603d448f82230002002c487891710ae2474006872d0e5e05642b48cff001f002c03d80470fce0b9c1e881ff182601d4106400d8002002c4878917123a18ec46183d1030a06c2003c00b01b60cec4dc8c788007005400189170002007a001c003001a008428b800680070004006896310ee0084007817b0005003e005807b17c6145c26c8551046213bc05b820509920e3466b40038016000403d800d00422f8c28b896310ee09940fd8023125a0b7c5cb819b01b605846018d690df2003c001402380020034132807b12e20e6a010c0010016247448d85651345007605889588007000403d896711ee025c001400780c200740138006803b1bd400e400d801a005600089470162244a006c001002a003400fc0dd12b1001e005807b17c6001a006c517002a00340bd831109b20b84058800b00022c644af400d802a02c4006401d8de6171c010400d80020074006896712e21e4c496400d802a007c188800d068a074a010c5c5009a008a00fc0010016215403d890b16e22f8c531830518ee2b441268acf01a6171460181af004a09a4112401d85c20056000802d123a247c0e98001123a0c441a240078016334c1d08cc1006a056c6b282e50442001c2ee400d8002259c4ad890d17da2582005c06d000301ec000836f0019000600680eb0002002c00e800d002a21e400dc1f1068d0006000800b003a00340db801b0d6a007c4ad892f129206844b0401f983a1c444948227124e248c2c7855109b22c6c6018ad50d1e06b440b8048803b0034075801c8017003400f82f100020d4401083a90f12002c33484a10ea6062c5a48314804300041d4878915d62fac169400b801a007c000835102ce00540b5826f0015007e006818d003b12bc00ac00d0c0a000416a8789142e1cd411e869f0dc229942698014803700043c48279031219c440282d11491003e0a18047018a079c184400d801a05fc000400d8002003c006801f1292006c5e680c30462020200dc01b0042007402f800c8043003c00e801f0036003400083a9129208c406182f3068d007600d801d0019007e0d4801b800200341d4800f12ca256c00d8bcd02ce030c0eb801f129208c454a827912c200841a882f100de01c2010c27900020ea46a082d10105007e000816703ae2f341d4836301ca2a544b0871d0cba2104428827504f620dc095401b8042003c00f894912b624bc00d890d12ca003443d807b0002002447c803312c22e342e18a9504ee2a7c21c81db0db60b9c1298abd02c2004c41381cf0a3208b42cd403380020034004802104f2006c0184021801e007c5bc894912b6006c4868965001a01ec00084d90aa208c408784ef001210e447c817d018e004c54a892f11f2252426c817d0aa20284486895b0e320b9c68b824100ae08240198dde803f003c00682fd12ca00ec0bc858712c1006e000800d003609e400f808300020d741d482d1053a0a340f981bd063e264c0048b4a803f09e4000829b0105006e0068001001e24bc4b2895b10f601ec00d894916f213642a8823109de10e400480a111f2031c38c8241022a073c23b89d680370104006cbf3003630f4006401b80f612bc04b800f083e0036006800f12b6247c4b2801b12c230644bb401b801a00f45f9400d801e25944ad891f003e258460c890d012e003c48f895b003e25844b2863313ee077c60c892f10f623e428e800d1292365c00d8d6902a20584309401b8e2e0082006c00f11f2247c4ad801f12c2259431989f703be2e342198c19125e0b7c43d84e5001a09e414d80a90a0e2d6c2e68cf90546006c260849a801b147403d809f00aa0294270800c803f01ec257809717e6007c38e802b80a2181c1458162803f003c47c891f184a25240228bf2801f0004007801f0056026400f802b00120002015c07b095e025c00fc01f009e020400f80010056013c5e6800f02ce07e40f880c306a20bc402c8b1b0462368202cc00107521c7432f87db03020dfc24e82b2809f01ec257800f187a007a021c3db063900ae0d4800e803f010c007801f00560164027805f84f228a41a34059801e00ac2ff806280572fcc00fc00f003a007c027800f0c02007c02f81f505a200ac007805f03ae0bac16e8279060a0c241c180c30ea221c4123805880bf09e42f485eb0cea0b440ea807f00b30cb4289401f801e) (q (ReplayFast.packedGroup 6 0x220c011804509b201d2007c337000d002e0018011040e00340bd804705fe00fc0508a6b0c2e00940118045066e01cc2a8823109b2031c01481db019d001e000801d000e17fc005803b00b20b9c0a485f68017001c000809d0039001e000801d000e003c000800b0042004400e801312e20034011807b07a6165c02a80db09b2011c6548231011e00942c78551023e031c0ce814303c61322009c00f0002002c010801d00f60c840578044801f000400e80070002002c010807b003a0054013400b8002002c01b801d00f60fb4585400b8002007405380078f2600ea002c4e1002500060008005083a05ec2ff81a9007a001c0a985f70406319c2ad80d7037e248a002c001000e00f400285ff14fe0b2426280530d0608640404005800a00042ff82c90bee002c00c800f068d006600182c9016a168c5878623088a2892005c001007a027404040058002000c13685ff002a1bf40058a5e80030014000809b02f500160008007007a00ca000c005068a00f400380810002074c10d4001800a001c000803d14d6162c0334005800a000401e8007010201b43c9807c801709b404b802a800b000c0038001085a00f403d817914d626c437e8195105e02d40a685fb04061b646da4001800200f4003806d009204bc32280628003001400580010131002e0578005807a001c036854f002a0d1402b805d168e005462c832908660012003c007001606a40528003027217fc0bd82c9068e17dc007c00f08a9001e005800702f6006404d817b0d4a1c8416d8b77054e19e200cc17b0c0e220c04d4007800e01e2005c00b0032003e3188b768017000c00c8631007a006c005800f00e204e400f800906820e0c1a382d70005007e001800f027217fc03882d9064e295c6548dcc8017000c136800b0bfe04e4044400b8006006c00f80090015007e01e8019010e18c403d89710d9e153c1a08383003e000c4b883510102010404a80910182276a00fc00306a20bc4136806f063d006e0018019007a06a4017800f04da2ca400480308033000c00c801f005a01fc2ff8139003500b603d803d003e00640408041005a17fc5868064805b021402b8b2300c631d402d83348033007c016800101320064001402d803e06a41a280ad005a000c28f81dd01520662016c0ad007a000c178835117d629ac01a825f00822f94565808d0dbd007e056804f003e0c6c3e0802c8037006c2f4401f809e010c01e807b0102147c00f8068809f02b4055804300170c6c01e87c100f602043c98215124624ac005804f021102ae001826d02622f9a021c0ad01620c6c3e08043005b00f403d802d0101010e001835105e202ac02140b1802a02be4d88103016a037a056c00319520022055c26d065d02a62a786ce807b00f434d831102f60b2404d407982f6068c5bb403d86de02a401e860300f617dc10186cd00f100f61b780a9007a180c1888733025e30f431882a5068502a6001836f014e180c188807f059204e451b8a150bee367c3858acb08aa1b24365823c80ff021403f87930429029e3018ab312e2000c51b81ea814b000c1a883e70219028e219806100061c8400c40a1978a000a04dc34516ed01a642d81ab1255019600182f106a20194193806901f2312c4ed8103181e0c5c0fb83f080cb000c1a882f100ca0e9c68e8d4f108d02665948002812b09b41dc83db0f2a162c143404996460aa201ac2a1195d00b62aa8120802b000c178826d0df9001e17e80038006001c47d8003005a247c04c891b0092244401a807b061a2f64156875b1871001e0018049005a001c48f8035002a2be45d3868301fd0056001802d123e01ec0248a930d062f62001c0b1012a00ec16f80490132008400180370b9e01ec0498051070a341454182930029025605880a280ab0f5404a404980aa05ec0018049006a026c05080248137281c00140558092029404c8081000600d401d82df00f6026c02a40a58092028e01a8ca9004a000c07a817b014330940d48022813b0b2402986830b161582024c04901620b2a024c07b009212ba029c5ff1566106c2894049813202040018c3d0162215c48d890f0092014c65680b902e1026e4bf82c904061a0c198882d15b50266001824500f6026400184af003a1e4c61e803a813312bc04d809900fe130a04cc003013a08fc61e8098813b1a5c53e409b8352000a04cc1970162243c48c8c8b12f6072c14c83ea812b16643ca40338066337a000c001056d024e0008c52811f00044fa400b80162b52045c00b0571021e0008d92810b002c130408380160902040c00104c901fe0008b8680fb000456140798002099a03bc0011b9d01d60058b1880e700046e14071800235fa036c00b1a71019e00588be80c70004635406180022b1202fc00117350176000879880b30004615405780162dfa02ac00118a9014e00581fa80a300044e6404f80160322026c00b0df101260058b96808f000443b40458002257a020c0010f1500f6000878c807700044964037800224ea01ac001123900ce0008790804b000447b40238002251a010c00112c500760008966802b002c1bc401180022562007c0010ced0036000890a80070004001800d003a00b2001c00d005a02c400680030a7a0004007800d005a01ec001890b1832257c3528721105624b44d880370bf5003e007800d0162) (ReplayFast.packedGroup 3 0x3000a001c0bd8001008e01ec20e8a07035217fc1648153066e011401280230bee1a0c357803b0042136410182e70116027c01c811500a2275c09c81eb039e003422a84691bc218c463f816e800b0004008800f0042001c005803b05ce05ec03d8013001a002401b8033012630e4161804500be01cc03083890d8e01d404f848d00090026001817b000201ec0048025002a136401180a30095005601d82e7002205ec023804d010601dc2e286a50e4217ec0748203054e119454789d70c5603b407783cd010e127c4d8814300d6008c00b825d02dd004e0bd86070a7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2366449 : (runProg 6 (evenMask 217) (s2366449,get4 s2366449 0) p2366449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h48 h52 h58 h60 h64 h100 h105 h107 h112 h113 h115 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u99 := (R u115 (R u107 (R u100 Z1780 100) 107) 115)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2366449 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3598,(R u1 Z6 1),(R u1 Z6 1)⟩,Z896,(R (R (R Z1613 u28 28) u64 64) u160 160),(R u115 Z2677 115)⟩,⟨⟨(R u71 Z308 71),Z3941,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1100 70),(R Z1901 u69 69),Z2805⟩,⟨⟨(R u107 Z516 107),Z4037,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1277,(R Z2165 u105 105),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 Z704 7),(R (R u29 Z1454 29) u157 157),(R Z2376 u112 112),(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3706,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z945,Z1638,(R Z2726 u181 181)⟩,⟨⟨Z368,Z3965,Z368,Z368⟩,(R u71 Z1142 71),(R u70 Z1944 70),Z2840⟩,⟨⟨Z564,Z4064,Z564,Z564⟩,(R Z1318 u122 122),(R u107 Z2253 107),(R u121 Z3142 121)⟩,⟨Z751,Z1500,(R u107 Z2421 107),Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z999,(R u100 Z1720 100),Z2761⟩,⟨⟨(R Z417 u105 105),Z3985,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1178,(R u71 Z1999 71),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z4116,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,Z1360,Z2318,Z3198⟩,⟨(R u1 Z804 1),(R u29 Z1538 29),(R (R (R u48 Z2461 48) u64 64) u176 176),Z3390⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3914,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1063 6),(R u100 (R Z1850 u99 99) 100),Z2785⟩,⟨⟨Z459,Z4013,Z459,Z459⟩,(R u57 (R u29 Z1223 29) 57),(R u57 Z2083 57),Z2910⟩,⟨⟨(R u70 Z668 70),Z4161,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,Z2339,(R (R Z3234 u64 64) u191 191)⟩,⟨Z856,Z1569,Z2579,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R u1 Z16 1),(R u1 Z16 1)⟩,Z903,Z1619,(R u100 Z2685 100)⟩,⟨⟨(R u71 Z312 71),Z3945,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,(R u6 Z1912 6),Z2810⟩,⟨⟨Z528,Z4044,Z528,Z528⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),(R u107 Z2203 107),(R u57 Z3110 57)⟩,⟨(R u71 Z720 71),(R u29 Z1484 29),(R Z2381 u112 112),Z3305⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3754,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z957,(R u1 Z1649 1),(R Z2747 u113 113)⟩,⟨⟨(R u1 Z377 1),Z3971,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1150 71),(R u70 Z1950 70),(R u115 Z2845 115)⟩,⟨⟨Z576,Z4072,Z576,Z576⟩,Z1322,Z2277,Z3158⟩,⟨Z760,Z1520,(R Z2432 u112 112),Z3353⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3900,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1003,Z1727,Z2766⟩,⟨⟨Z428,Z3993,Z428,Z428⟩,Z1187,(R u48 Z2013 48),Z2887⟩,⟨⟨(R u6 Z638 6),Z4122,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1371 u123 123),Z2326,(R Z3205 u122 122)⟩,⟨(R u65 Z821 65),Z1543,(R u57 Z2505 57),Z3420⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3922,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),Z1866,Z2790⟩,⟨⟨Z469,Z4017,Z469,Z469⟩,(R u57 Z1231 57),Z2124,(R u57 Z2921 57)⟩,⟨(R u70 Z676 70),(R Z1427 u124 124),(R u48 Z2343 48),Z3241⟩,⟨Z866,(R Z1581 u93 93),(R (R Z2589 u113 113) u122 122),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z924 u51 51),Z1624,Z2704⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3949,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1120 7),(R u6 Z1921 6),Z2821⟩,⟨⟨(R (R Z551 u28 28) u140 140),Z4050,(R (R Z551 u28 28) u140 140),(R (R Z551 u28 28) u140 140)⟩,Z1298,(R (R u107 (R Z2221 u99 99) 107) u123 123),(R u57 Z3117 57)⟩,⟨(R u71 Z727 71),(R u29 Z1488 29),(R u48 Z2386 48),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3816,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R (R Z975 u28 28) u52 52) u148 148),(R (R (R Z1687 u99 99) u105 105) u113 113),Z2753⟩,⟨⟨(R u1 Z386 1),Z3977,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1156 71),(R u7 Z1967 7),(R u115 Z2850 115)⟩,⟨⟨Z580,Z4091,Z580,Z580⟩,(R (R Z1346 u28 28) u155 155),(R Z2297 u173 173),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z787 u112 112),Z1526,(R u48 Z2442 48),Z3376⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3904,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u29 Z1022 29),Z1736,Z2771⟩,⟨⟨Z437,Z4001,Z437,Z437⟩,Z1200,(R Z2034 u36 36),Z2896⟩,⟨⟨(R u6 Z647 6),Z4138,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1402,(R u48 Z2330 48),(R Z3209 u122 122)⟩,⟨(R u65 Z832 65),(R u29 Z1547 29),Z2547,Z3427⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3930,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1079 u150 150),Z1880,Z2794⟩,⟨⟨Z480,Z4025,Z480,Z480⟩,(R u121 Z1246 121),(R (R Z2140 u58 58) u170 170),(R u57 Z2925 57)⟩,⟨Z686,(R u29 Z1437 29),Z2354,Z3251⟩,⟨Z880,(R Z1586 u93 93),(R u115 Z2627 115),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u115 Z933 115),Z1634,(R Z2722 u181 181)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3957,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1127 7),(R u70 Z1935 70),Z2834⟩,⟨⟨Z555,Z4058,Z555,Z555⟩,Z1307,(R u48 Z2236 48),(R u57 (R u29 Z3124 29) 57)⟩,⟨Z739,Z1493,Z2398,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z980,Z1701,Z2757⟩,⟨⟨(R u65 Z402 65),Z3981,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1170,(R u7 Z1978 7),Z2863⟩,⟨⟨(R Z602 u5 5),Z4098,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1351,(R Z2302 u173 173),Z3187⟩,⟨(R u1 Z795 1),Z1534,(R (R u48 Z2457 48) u176 176),Z3384⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3908,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1043,(R u100 (R Z1846 u99 99) 100),Z2781⟩,⟨⟨Z450,Z4007,Z450,Z450⟩,Z1212,(R u57 Z2070 57),Z2906⟩,⟨⟨(R u6 Z653 6),Z4151,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1407,Z2334,Z3226⟩,⟨Z847,Z1553,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3446⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3936,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1093 70),Z1890,Z2801⟩,⟨⟨Z506,Z4031,Z506,Z506⟩,(R u121 Z1258 121),Z2156,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z695 7),(R (R u29 Z1450 29) u157 157),Z2363,(R Z3258 u123 123)⟩,⟨Z889,Z1601,(R (R u115 (R Z2645 u99 99) 115) u123 123),Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3603,(R u1 Z10 1),(R u1 Z10 1)⟩,Z898,Z1614,(R u115 (R u100 Z2679 100) 115)⟩,⟨⟨(R u71 Z309 71),Z3942,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1102 70),(R Z1902 u69 69),Z2806⟩,⟨⟨(R u107 Z519 107),Z4039,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1286,(R (R Z2166 u105 105) u122 122),(R u57 Z3012 57)⟩,⟨(R u7 Z706 7),Z1481,(R Z2377 u112 112),Z3292⟩⟩,⟨⟨⟨Z35,Z3746,Z35,Z35⟩,Z951,Z1639,Z2728⟩,⟨⟨(R u1 Z370 1),Z3966,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1144 71),(R u70 Z1946 70),Z2841⟩,⟨⟨Z566,Z4066,Z566,Z566⟩,(R Z1319 u122 122),(R u107 (R u100 Z2258 100) 107),(R u121 Z3143 121)⟩,⟨(R u48 Z752 48),Z1507,Z2422,Z3328⟩⟩,⟨⟨⟨Z141,Z3896,Z141,Z141⟩,Z1000,(R u100 Z1721 100),Z2762⟩,⟨⟨Z421,Z3986,Z421,Z421⟩,Z1181,(R u71 Z2000 71),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R (R Z632 u69 69) u93 93),Z4118,(R (R Z632 u69 69) u93 93),(R (R Z632 u69 69) u93 93)⟩,Z1362,(R Z2323 u105 105),Z3199⟩,⟨(R u1 Z808 1),Z1539,(R u57 Z2493 57),Z3412⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3917,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1065 6),(R u100 Z1851 100),Z2786⟩,⟨⟨Z463,Z4014,Z463,Z463⟩,(R u57 Z1225 57),(R Z2086 u43 43),Z2911⟩,⟨⟨(R u70 Z670 70),Z4163,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1418,(R u48 Z2340 48),(R (R Z3235 u64 64) u191 191)⟩,⟨Z858,Z1570,Z2583,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,(R u1 Z17 1),(R u1 Z17 1)⟩,Z909,Z1620,Z2686⟩,⟨⟨(R u71 Z313 71),Z3946,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),(R u6 Z1915 6),Z2814⟩,⟨⟨Z538,Z4046,Z538,Z538⟩,(R (R Z1294 u58 58) u154 154),(R (R u107 (R (R Z2217 u99 99) u105 105) 107) u123 123),(R u57 Z3111 57)⟩,⟨(R u71 Z721 71),(R u29 Z1485 29),Z2382,(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3756,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z963,(R u1 Z1650 1),(R Z2748 u113 113)⟩,⟨⟨(R u1 Z379 1),Z3972,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1152 71),(R u70 Z1951 70),Z2846⟩,⟨⟨Z577,Z4073,Z577,Z577⟩,Z1333,Z2280,Z3178⟩,⟨Z768,Z1522,(R u48 Z2436 48),Z3372⟩⟩,⟨⟨⟨Z188,Z3901,Z188,Z188⟩,Z1004,(R u100 Z1730 100),Z2767⟩,⟨⟨Z431,Z3994,Z431,Z431⟩,Z1191,Z2014,Z2889⟩,⟨⟨(R u6 Z641 6),Z4133,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1372 u123 123),(R Z2327 u105 105),(R Z3206 u122 122)⟩,⟨(R u65 Z824 65),Z1544,(R u57 Z2506 57),Z3422⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3925,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1074 6),Z1869,Z2791⟩,⟨⟨Z472,Z4019,Z472,Z472⟩,(R u57 Z1232 57),Z2126,(R u57 Z2922 57)⟩,⟨(R u70 Z677 70),(R u29 Z1430 29),(R u48 Z2345 48),Z3245⟩,⟨Z868,(R Z1582 u93 93),(R (R Z2591 u113 113) u122 122),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u115 Z928 115),Z1626,Z2712⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3950,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1122 7),(R u6 Z1923 6),(R Z2829 u51 51)⟩,⟨⟨(R (R Z552 u28 28) u140 140),Z4052,(R (R Z552 u28 28) u140 140),(R (R Z552 u28 28) u140 140)⟩,Z1300,(R (R u107 (R (R Z2222 u99 99) u105 105) 107) u123 123),(R u57 (R u29 Z3118 29) 57)⟩,⟨(R u71 Z729 71),(R u29 Z1490 29),(R u48 Z2390 48),Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3817,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R (R Z976 u28 28) u52 52) u148 148),Z1693,Z2754⟩,⟨⟨(R Z391 u137 137),Z3978,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1158,(R u7 Z1968 7),Z2856⟩,⟨⟨(R u29 Z590 29),Z4093,(R u29 Z590 29),(R u29 Z590 29)⟩,(R Z1348 u155 155),(R Z2299 u173 173),(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z789 u112 112),(R Z1528 u93 93),(R u48 Z2444 48),Z3378⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3905,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1027 u5 5),Z1744,Z2776⟩,⟨⟨Z440,Z4002,Z440,Z440⟩,Z1204,(R u100 Z2043 100),Z2898⟩,⟨⟨(R u6 Z648 6),Z4139,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1403,(R u48 Z2331 48),(R Z3210 u122 122)⟩,⟨(R u65 Z835 65),(R u29 Z1549 29),Z2548,Z3441⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3931,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u70 Z1086 70),Z1883,Z2796⟩,⟨⟨(R Z496 u43 43),Z4027,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u121 Z1251 121),(R (R Z2141 u58 58) u170 170),(R u57 Z2926 57)⟩,⟨(R u7 Z688 7),(R u29 Z1439 29),Z2360,Z3252⟩,⟨Z882,Z1587,(R (R u115 (R (R Z2641 u99 99) u113 113) 115) u123 123),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3691,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u115 Z937 115),Z1635,(R Z2723 u181 181)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3958,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1129 7),(R u70 Z1938 70),(R u115 Z2837 115)⟩,⟨⟨Z558,Z4059,Z558,Z558⟩,Z1309,(R u60 Z2239 60),(R u121 Z3132 121)⟩,⟨(R u48 Z743 48),Z1494,(R Z2408 u43 43),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z990,Z1710,Z2758⟩,⟨⟨(R u65 Z405 65),Z3982,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1172,(R u71 Z1988 71),Z2869⟩,⟨⟨Z613,Z4100,Z613,Z613⟩,Z1353,Z2304,Z3188⟩,⟨(R u1 Z798 1),(R u29 Z1535 29),(R (R (R u48 Z2458 48) u64 64) u176 176),Z3385⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3909,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1051 u69 69) u93 93),(R u100 (R Z1847 u99 99) 100),Z2782⟩,⟨⟨Z453,Z4008,Z453,Z453⟩,Z1213,(R u57 Z2072 57),Z2907⟩,⟨⟨(R u70 Z661 70),Z4152,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1409,Z2335,Z3231⟩,⟨Z849,Z1565,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3469⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3937,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1095 70),Z1892,Z2802⟩,⟨⟨(R u107 Z507 107),Z4032,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1263 u93 93),Z2158,(R u121 Z2941 121)⟩,⟨(R u7 Z697 7),(R (R u29 Z1451 29) u157 157),Z2365,(R Z3259 u123 123)⟩,⟨Z892,(R (R (R Z1609 u28 28) u64 64) u160 160),(R (R u115 (R (R Z2646 u99 99) u113 113) 115) u123 123),Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R u1 Z11 1),(R u1 Z11 1)⟩,Z899,Z1617,(R u115 Z2680 115)⟩,⟨⟨(R u71 Z310 71),Z3943,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1103 70),Z1905,Z2808⟩,⟨⟨Z521,Z4041,Z521,Z521⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),(R (R Z2167 u105 105) u122 122),Z3105⟩,⟨(R u71 Z714 71),(R u29 Z1482 29),(R Z2378 u112 112),Z3294⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3749,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z952,Z1640,Z2729⟩,⟨⟨(R u1 Z373 1),Z3969,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),(R u70 Z1947 70),(R u115 Z2843 115)⟩,⟨⟨Z574,Z4068,Z574,Z574⟩,(R Z1320 u122 122),(R u100 Z2264 100),(R u121 Z3148 121)⟩,⟨(R u48 Z755 48),Z1518,(R u107 Z2425 107),Z3351⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3897,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1001,(R u100 Z1722 100),Z2764⟩,⟨⟨Z424,Z3989,Z424,Z424⟩,Z1184,(R u71 Z2004 71),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z633,Z4119,Z633,Z633⟩,Z1365,(R Z2324 u105 105),Z3200⟩,⟨(R u1 Z811 1),Z1540,(R u57 Z2496 57),Z3415⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3918,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1067 6),Z1852,Z2787⟩,⟨⟨Z466,Z4015,Z466,Z466⟩,(R u57 Z1226 57),Z2117,(R u57 Z2919 57)⟩,⟨⟨(R u70 Z673 70),Z4164,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1424 u124 124),(R u48 Z2341 48),Z3239⟩,⟨Z860,Z1578,Z2586,Z3498⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3641,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z921 u51 51),Z1622,(R u100 Z2689 100)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3947,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1116 7),(R u6 Z1918 6),Z2815⟩,⟨⟨(R (R Z548 u28 28) u140 140),Z4047,(R (R Z548 u28 28) u140 140),(R (R Z548 u28 28) u140 140)⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u57 (R u29 Z3112 29) 57)⟩,⟨(R u71 Z723 71),(R u29 Z1486 29),(R u48 Z2384 48),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3767,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z972 u28 28) u148 148),(R u1 Z1659 1),(R Z2751 u113 113)⟩,⟨⟨(R u1 Z382 1),Z3975,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1153 71),Z1958,Z2847⟩,⟨⟨Z578,Z4075,Z578,Z578⟩,(R (R Z1344 u28 28) u155 155),Z2281,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z771,Z1523,(R u48 Z2437 48),Z3373⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3902,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u29 Z1013 29),(R u100 Z1731 100),Z2768⟩,⟨⟨Z433,Z3997,Z433,Z433⟩,Z1194,(R u48 Z2019 48),Z2890⟩,⟨⟨(R u6 Z642 6),Z4135,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1373 u123 123),(R Z2328 u105 105),(R Z3207 u122 122)⟩,⟨(R u65 Z826 65),(R u29 Z1545 29),(R Z2511 u51 51),Z3424⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3926,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1076 6),(R Z1874 u5 5),Z2792⟩,⟨⟨Z474,Z4021,Z474,Z474⟩,(R u57 (R u29 Z1234 29) 57),Z2135,(R u57 Z2923 57)⟩,⟨(R u70 Z679 70),(R u29 Z1431 29),Z2346,Z3246⟩,⟨Z873,(R Z1583 u93 93),(R (R Z2592 u113 113) u122 122),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,Z929,Z1630,Z2713⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3953,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1124 7),(R u6 Z1924 6),(R Z2832 u51 51)⟩,⟨⟨(R (R Z553 u28 28) u140 140),Z4054,(R (R Z553 u28 28) u140 140),(R (R Z553 u28 28) u140 140)⟩,Z1301,Z2223,(R u57 Z3122 57)⟩,⟨(R u71 Z730 71),(R u29 Z1491 29),(R u48 Z2392 48),Z3318⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,(R (R (R Z977 u28 28) u52 52) u148 148),Z1698,Z2755⟩,⟨⟨(R u65 Z396 65),Z3979,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1163,(R u7 Z1973 7),Z2859⟩,⟨⟨(R u29 Z596 29),Z4095,(R u29 Z596 29),(R u29 Z596 29)⟩,Z1349,(R Z2300 u173 173),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z790 u112 112),(R Z1531 u93 93),(R u48 Z2450 48),Z3380⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3906,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1034,(R u100 Z1836 100),Z2777⟩,⟨⟨Z442,Z4005,Z442,Z442⟩,Z1207,(R u100 Z2049 100),Z2901⟩,⟨⟨(R u6 Z650 6),Z4148,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1404,(R u48 Z2332 48),Z3211⟩,⟨(R Z840 u113 113),(R u29 Z1550 29),Z2551,Z3443⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3932,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1089 70),Z1886,Z2797⟩,⟨⟨(R Z500 u43 43),Z4028,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u121 Z1252 121),(R (R Z2143 u58 58) u170 170),(R u57 Z2927 57)⟩,⟨(R u7 Z691 7),(R u29 Z1440 29),Z2361,Z3253⟩,⟨Z884,Z1589,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3696,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u115 Z939 115),Z1636,(R Z2724 u181 181)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3961,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1130 7),(R u70 Z1940 70),(R u115 Z2838 115)⟩,⟨⟨Z561,Z4061,Z561,Z561⟩,Z1312,(R u60 (R u48 Z2242 48) 60),(R u121 Z3136 121)⟩,⟨(R u48 Z746 48),Z1496,(R u107 Z2419 107),Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z995,(R Z1715 u36 36),Z2759⟩,⟨⟨(R u65 Z408 65),Z3983,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1174,(R u71 Z1993 71),Z2875⟩,⟨⟨Z619,Z4101,Z619,Z619⟩,Z1354,Z2305,Z3192⟩,⟨(R u1 Z800 1),(R u29 Z1536 29),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3386⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3910,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1057,(R u100 (R Z1848 u99 99) 100),Z2783⟩,⟨⟨Z454,Z4011,Z454,Z454⟩,Z1216,(R u57 Z2074 57),Z2908⟩,⟨⟨(R u70 Z664 70),Z4158,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1412,Z2336,(R (R Z3232 u64 64) u191 191)⟩,⟨Z852,Z1566,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3470⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3938,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1097 70),Z1895,Z2803⟩,⟨⟨(R u107 Z510 107),Z4033,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1269,Z2161,(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123)⟩,⟨(R u7 Z700 7),(R (R u29 Z1452 29) u157 157),Z2372,(R Z3260 u123 123)⟩,⟨Z894,(R (R (R Z1610 u28 28) u64 64) u160 160),(R u115 Z2674 115),Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R u1 Z15 1),(R u1 Z15 1)⟩,Z900,Z1618,(R u115 (R u100 Z2683 100) 115)⟩,⟨⟨(R u71 Z311 71),Z3944,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,(R u6 Z1909 6),Z2809⟩,⟨⟨Z527,Z4043,Z527,Z527⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R (R Z2168 u105 105) u122 122),(R u57 Z3106 57)⟩,⟨(R u71 Z717 71),(R u29 Z1483 29),(R Z2379 u112 112),Z3299⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3752,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z954,(R u1 Z1647 1),Z2735⟩,⟨⟨(R u1 Z376 1),Z3970,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1148 71),(R u70 Z1949 70),(R u115 Z2844 115)⟩,⟨⟨Z575,Z4070,Z575,Z575⟩,(R Z1321 u122 122),Z2276,(R Z3155 u93 93)⟩,⟨(R u48 Z758 48),Z1519,(R u107 Z2427 107),Z3352⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3898,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1002,Z1725,Z2765⟩,⟨⟨Z425,Z3990,Z425,Z425⟩,Z1186,Z2011,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u6 Z635 6),Z4121,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1370 u123 123),(R Z2325 u105 105),Z3204⟩,⟨(R Z814 u145 145),Z1541,(R u57 Z2497 57),Z3417⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3921,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),Z1860,Z2788⟩,⟨⟨Z468,Z4016,Z468,Z468⟩,(R u57 (R u29 Z1229 29) 57),Z2122,(R u57 Z2920 57)⟩,⟨⟨(R u70 Z674 70),Z4167,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1426 u124 124),(R u48 Z2342 48),Z3240⟩,⟨Z863,Z1579,(R (R Z2588 u113 113) u122 122),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z923 u51 51),Z1623,Z2700⟩,⟨⟨Z315,Z3948,Z315,Z315⟩,(R u7 Z1118 7),(R u6 Z1920 6),Z2820⟩,⟨⟨(R (R Z550 u28 28) u140 140),Z4048,(R (R Z550 u28 28) u140 140),(R (R Z550 u28 28) u140 140)⟩,Z1296,(R (R u107 (R (R Z2220 u99 99) u105 105) 107) u123 123),(R u57 Z3116 57)⟩,⟨(R u71 Z726 71),(R u29 Z1487 29),(R u48 Z2385 48),(R (R Z3315 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3773,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R (R Z973 u28 28) u52 52) u148 148),(R u65 Z1673 65),(R Z2752 u113 113)⟩,⟨⟨(R u1 Z383 1),Z3976,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1155 71),(R u7 Z1962 7),(R u115 Z2849 115)⟩,⟨⟨Z579,Z4076,Z579,Z579⟩,(R (R Z1345 u28 28) u155 155),Z2283,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z777,Z1525,(R u48 Z2439 48),Z3375⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3903,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u29 Z1019 29),(R u100 Z1733 100),Z2770⟩,⟨⟨Z434,Z3998,Z434,Z434⟩,Z1198,(R u48 Z2025 48),Z2894⟩,⟨⟨(R u6 Z644 6),Z4136,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1374 u123 123),Z2329,Z3208⟩,⟨(R u65 Z830 65),(R u29 Z1546 29),Z2541,Z3425⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3929,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1077 6),(R Z1875 u5 5),Z2793⟩,⟨⟨Z477,Z4023,Z477,Z477⟩,(R u57 (R u29 Z1235 29) 57),(R (R Z2138 u58 58) u170 170),(R u57 Z2924 57)⟩,⟨Z682,(R u29 Z1432 29),Z2348,Z3247⟩,⟨Z876,(R Z1584 u93 93),(R Z2593 u122 122),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u115 Z931 115),Z1632,(R Z2721 u181 181)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3954,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1126 7),(R u6 Z1925 6),(R u115 Z2833 115)⟩,⟨⟨Z554,Z4056,Z554,Z554⟩,Z1303,(R u60 (R u48 Z2235 48) 60),(R u57 (R u29 Z3123 29) 57)⟩,⟨(R u71 Z732 71),Z1492,Z2396,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z978,Z1699,Z2756⟩,⟨⟨(R u65 Z399 65),Z3980,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1168,(R u7 Z1974 7),Z2862⟩,⟨⟨(R u29 Z599 29),Z4097,(R u29 Z599 29),(R u29 Z599 29)⟩,Z1350,(R Z2301 u173 173),Z3186⟩,⟨Z792,(R Z1532 u93 93),(R (R (R u48 Z2456 48) u64 64) u176 176),Z3382⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3907,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1037,(R u100 Z1839 100),Z2780⟩,⟨⟨Z443,Z4006,Z443,Z443⟩,Z1210,(R Z2061 u112 112),Z2903⟩,⟨⟨(R u6 Z651 6),Z4149,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1406,(R u48 Z2333 48),Z3225⟩,⟨Z845,Z1552,Z2560,Z3445⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3935,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1091 70),Z1889,Z2800⟩,⟨⟨(R u107 Z504 107),Z4030,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1257 121),Z2154,(R u57 Z2928 57)⟩,⟨(R u7 Z694 7),(R (R u29 Z1449 29) u157 157),Z2362,Z3257⟩,⟨Z886,Z1595,(R (R u115 (R (R Z2644 u99 99) u113 113) 115) u123 123),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3697,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u115 Z942 115),Z1637,(R Z2725 u181 181)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3962,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1132 u151 151),(R u70 Z1941 70),(R u115 Z2839 115)⟩,⟨⟨Z563,Z4062,Z563,Z563⟩,(R Z1317 u122 122),(R u107 (R u100 Z2251 100) 107),(R u121 Z3137 121)⟩,⟨(R u48 Z749 48),Z1499,(R u107 Z2420 107),Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z998,(R Z1716 u36 36),Z2760⟩,⟨⟨(R u65 Z411 65),Z3984,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1176,(R u71 Z1994 71),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z4114,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,Z1356,Z2311,Z3194⟩,⟨(R u1 Z802 1),(R u29 Z1537 29),(R (R (R u48 Z2460 48) u64 64) u176 176),Z3388⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3913,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1060 6),(R u100 (R Z1849 u99 99) 100),Z2784⟩,⟨⟨Z457,Z4012,Z457,Z457⟩,(R u57 Z1220 57),(R u57 Z2081 57),Z2909⟩,⟨⟨(R u70 Z667 70),Z4160,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1413,Z2337,(R (R Z3233 u64 64) u191 191)⟩,⟨Z854,Z1567,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3472⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3940,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1099 70),(R Z1900 u69 69),Z2804⟩,⟨⟨(R u107 Z513 107),Z4035,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1275,(R (R Z2164 u105 105) u122 122),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z701 7),(R (R u29 Z1453 29) u157 157),Z2374,(R Z3262 u123 123)⟩,⟨Z895,(R (R (R Z1612 u28 28) u64 64) u160 160),(R u115 (R u100 Z2676 100) 115),Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2366449 ok2366449)
