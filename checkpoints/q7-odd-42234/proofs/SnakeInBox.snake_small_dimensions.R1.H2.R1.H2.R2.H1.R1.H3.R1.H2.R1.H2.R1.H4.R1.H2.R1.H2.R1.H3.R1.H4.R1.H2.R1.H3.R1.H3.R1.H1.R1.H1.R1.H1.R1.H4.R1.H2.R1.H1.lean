import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2477944 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (lf 58827831894059) (lf 128656686547147) (lf 139104127639781)) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (lf 35737416605737) (lf 121510733439131) (lf 974899)) (node (node (lf 837756402579759250) (lf 16643981329) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 1843297) (lf 14093884494345342271550)) (node (node (lf 11476983971) (lf 15705112682) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 16175145189) (lf 3440925))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064422562) (lf 8707854109071898132676) (lf 9298226494919463764140)) (node (node (lf 810733704834072708) (lf 1089600) (lf 810733704834072708) (lf 810733704834072708)) (lf 1482931) (lf 8389369947) (lf 141303956185305)) (node (node (lf 14832345243) (lf 136349643374616) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 141302345490641) (lf 141304358904033)) (node (node (lf 99517413499043) (lf 138553498501216) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956063) (lf 136905372803273) (lf 3506473))) (node (node (node (lf 1679493) (lf 3162479) (lf 1679493) (lf 1679493)) (lf 11879686309) (lf 132506252353737) (lf 140203907735759)) (node (node (lf 10330428900450345598984) (lf 1105984) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464596172608782356) (lf 139103053766813) (lf 8255266907)) (node (node (lf 4228112407) (lf 12080119860) (lf 4228112407) (lf 4228112407)) (lf 105016045559963) (lf 1925347) (lf 3514795)) (node (node (lf 11342766243) (lf 139654889193596) (lf 11342766243) (lf 11342766243)) (lf 35738356228145) (lf 131407411962059) (lf 3473717))) (node (node (node (lf 1695919) (lf 3506547) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 136903761928345) (lf 13577312605488510992432)) (node (node (lf 7969822190145161576584) (lf 12482723857) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819308695) (lf 6376087583) (lf 139104127525053)) (node (node (lf 35736342749209) (lf 131953878499386) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311931) (lf 1044961022799544484) (lf 3293455)) (node (lf 89464347826477860678582280) (lf 119311039013061) (lf 68726792478797) (lf 3506497)))) (node (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 7315628109) (lf 139104127639725)) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 122610245001371) (lf 1859763)) (node (node (lf 1946378261) (lf 17046683665) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 53332555735073) (lf 141304358756543)) (node (node (lf 15235113123) (lf 17047289982) (lf 15235113123) (lf 15235113123)) (lf 139100905971885) (lf 16712081641) (lf 3211553))) (node (node (node (lf 237585) (lf 3424613) (lf 237585) (lf 237585)) (lf 7315234859) (lf 14966972619) (lf 62129856929839)) (node (node (lf 152834129723415) (lf 15301910628) (lf 152834129723415) (lf 152834129723415)) (lf 1532083) (lf 6510321741) (lf 140754200363224)) (node (node (lf 12684861589) (lf 102265856147496) (lf 12684861589) (lf 12684861589)) (lf 33539064487979) (lf 141302345474257) (lf 141303956250849)) (node (node (lf 125905692598437) (lf 136354743648356) (lf 125905692598437) (lf 125905692598437)) (lf 11732696719070832476190) (lf 9150666052578913616040) (lf 3309867))) (node (node (node (lf 918828892453732484) (lf 3342703) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218149) (lf 8855446076609906933904) (lf 16040943791)) (node (node (lf 119307280507029) (lf 15301927012) (lf 119307280507029) (lf 119307280507029)) (lf 103916265447589) (lf 1008927827197264028) (lf 68727732019293)) (node (node (lf 10805829787) (lf 125356405981236) (lf 10805829787) (lf 10805829787)) (lf 105015911276715) (lf 59930430971941) (lf 3211529)) (node (lf 11745419427) (lf 35738221944865) (lf 1071986469458690218) (lf 3391803))) (node (node (node (lf 270353) (lf 3424633) (lf 270353) (lf 270353)) (lf 16040468655) (lf 136354006106264) (lf 13577312604388730732592)) (node (node (lf 50031738740763) (lf 1638417) (lf 50031738740763) (lf 50031738740763)) (lf 12819161239) (lf 123710025195727) (lf 1153060608667254972)) (node (node (lf 53330676293661) (lf 1638464) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860077) (lf 16040927399) (lf 3277077)) (node (lf 101716705222821) (lf 128106595131529) (lf 62129722662957) (lf 3178833)))) (node (node (node (node (lf 1351813) (lf 3342685) (lf 1351813) (lf 1351813)) (lf 102816082649251) (lf 14832738507) (lf 139104396091597)) (node (node (lf 3557007381) (lf 3539327) (lf 3557007381) (lf 3557007381)) (lf 132503030833321) (lf 999920078253801626) (lf 991351)) (node (node (lf 6241394717) (lf 102264782405656) (lf 6241394717) (lf 6241394717)) (lf 12416524441) (lf 1585320401457250336) (lf 140754602934462)) (node (node (lf 55528357437477) (lf 131956025983066) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022429913244) (lf 16712016041) (lf 3309861))) (node (node (node (lf 630813) (lf 3359083) (lf 630813) (lf 630813)) (lf 4094009381) (lf 1712209) (lf 1648386740300103726)) (node (node (lf 10671546515) (lf 16912523388) (lf 10671546515) (lf 10671546515)) (lf 12550824083) (lf 68725987057693) (lf 1153058409375531192)) (node (node (lf 1302559) (lf 123156577386536) (lf 1302559) (lf 1302559)) (lf 34638576050203) (lf 8302034753247350751392) (lf 1157564758855909600)) (node (node (lf 8412490009117514285188) (lf 136355146301546) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866543) (lf 13355992209000642732074) (lf 3178801))) (node (node (node (lf 1302673) (lf 3457393) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 22817767444) (lf 17114718383)) (node (node (lf 119309428007063) (lf 16912539772) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163571364) (lf 1826911) (lf 1711436586065690684)) (node (node (lf 10671579287) (lf 138550545711156) (lf 10671579287) (lf 10671579287)) (lf 855787295844221082) (lf 195720049893412) (lf 3244301)) (node (lf 1384489) (lf 11806208975238779502624) (lf 1941613) (lf 3277117))) (node (node (node (lf 1319057) (lf 3539321) (lf 1319057) (lf 1319057)) (lf 12819226791) (lf 1558312547588472923) (lf 141303419347177)) (node (node (lf 120407194837147) (lf 15033171985) (lf 120407194837147) (lf 120407194837147)) (lf 104465954029718) (lf 140202833862815) (lf 69827243663423)) (node (node (lf 88521357631641) (lf 15704342592) (lf 88521357631641) (lf 88521357631641)) (lf 68723839311925) (lf 15571108006) (lf 3408153)) (node (lf 8560118009301034123428) (lf 1044953874296242312) (lf 68726792429613) (lf 3391829)))) (node (node (node (node (lf 1368199) (lf 3408225) (lf 1368199) (lf 1368199)) (lf 837765199746654370) (lf 15906513101) (lf 9298240007368016167116)) (node (node (lf 99516339658901) (lf 10201636888) (lf 99516339658901) (lf 99516339658901)) (lf 1080961228892078224) (lf 6510321755) (lf 1693419988264484920)) (node (node (lf 85837127663781805736280084) (lf 123155503644696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614280873) (lf 141302345490653) (lf 141304359002353)) (node (node (lf 1315106069726691365) (lf 125359358771296) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 35738356244527) (lf 132506789388457) (lf 3309863))) (node (node (node (lf 1417361) (lf 3506539) (lf 1417361) (lf 1417361)) (lf 11879686315) (lf 123709085573325) (lf 132507192090799)) (node (node (lf 31337759301653) (lf 10201653272) (lf 31337759301653) (lf 31337759301653)) (lf 33538661834789) (lf 123709890977997) (lf 8389615675)) (node (node (lf 6375612447) (lf 136350717116456) (lf 6375612447) (lf 6375612447)) (lf 94905178124558541550665754) (lf 9445746396616225063072) (lf 3350935)) (node (node (lf 1368103) (lf 138554572243056) (lf 1368103) (lf 1368103)) (lf 1144019321196232862) (lf 131407546245323) (lf 3309875))) (node (node (node (lf 1433735) (lf 3359091) (lf 1433735) (lf 1433735)) (lf 4228243499) (lf 188024407965718) (lf 62129856946225)) (node (node (lf 6789122479188201341064) (lf 11274616849) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163456660) (lf 8523620447) (lf 1711436585126035516)) (node (node (lf 14966579351) (lf 119859250413626) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 128108474179749) (lf 3162383)) (node (lf 57727112224777) (lf 112163609419908) (lf 62129722712109) (lf 3375425))) (node (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 1558312547588464666) (lf 9445818464107209818288)) (node (node (lf 102815008776339) (lf 15704342545) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542169) (lf 1008928926708908190) (lf 14093884496544902529118)) (node (node (lf 1008894837821472912) (lf 17046683712) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 68723570810909) (lf 66528037642341) (lf 3162395)) (node (lf 8560118009301034107016) (lf 129206509478091) (lf 132507057873125) (lf 3539285))))) (node (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (lf 1342104577880981547) (lf 1679437) (lf 130307900350669)) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (lf 62125695672361) (lf 121510733373595) (lf 1007667)) (node (node (lf 981871590655615122) (lf 16644186232) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953443865) (lf 53332690051153) (lf 115457101795695841518534718)) (node (node (lf 12013854883) (lf 16107765872) (lf 12013854883) (lf 12013854883)) (lf 139100906021045) (lf 16712016101) (lf 3522845))) (node (node (node (lf 6198790635083801870468) (lf 3539297) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 14027448523) (lf 9298240007367613317292)) (node (node (lf 810733705035423876) (lf 1638533) (lf 810733705035423876) (lf 810733705035423876)) (lf 12550840499) (lf 6241869853) (lf 141303956185273)) (node (node (lf 10805813397) (lf 138548666662936) (lf 10805813397) (lf 10805813397)) (lf 34638710399027) (lf 141302345490593) (lf 141304224751857)) (node (node (lf 125905692565667) (lf 139653010145376) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 136905372803241) (lf 3522857))) (node (node (node (lf 1417373) (lf 3211631) (lf 1417373) (lf 1417373)) (lf 12685025453) (lf 8265082710607389065360) (lf 140203907735727)) (node (node (lf 10330428900450345582600) (lf 1638535) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363446580124630417428) (lf 139103322218701) (lf 8255266875)) (node (node (lf 6375596055) (lf 13423247412) (lf 6375596055) (lf 6375596055)) (lf 103916399648939) (lf 1859747) (lf 3547567)) (node (lf 11745435815) (lf 35738356228129) (lf 131407411765419) (lf 3506485))) (node (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 136354476007624) (lf 111225344864161882050265136)) (node (node (lf 7969822190145161560200) (lf 12483436602) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416508055) (lf 69825364451359) (lf 140754468831452)) (node (node (lf 53330676293663) (lf 136351925076026) (lf 53330676293663) (lf 53330676293663)) (lf 33539064504365) (lf 1062975421309026468) (lf 3326223)) (node (lf 89464347826477860678565896) (lf 128107132035269) (lf 68726792478765) (lf 3522881)))) (node (node (node (node (lf 89070240841860) (lf 3539291) (lf 89070240841860) (lf 89070240841860)) (lf 102815948431523) (lf 1495254456089575501) (lf 139104396091621)) (node (node (lf 29139004497941) (lf 3441023) (lf 29139004497941) (lf 29139004497941)) (lf 97318524526761) (lf 120410684874907) (lf 1728691)) (node (node (lf 6241361947) (lf 17046839422) (lf 6241361947) (lf 6241361947)) (lf 12416622761) (lf 1585320401457348688) (lf 140203773386943)) (node (node (lf 8338730055520019054755) (lf 123159932829786) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971869) (lf 16175145161) (lf 3277089))) (node (node (node (lf 368657) (lf 3457381) (lf 368657) (lf 368657)) (lf 3288703013) (lf 16040714443) (lf 69826572574767)) (node (node (lf 87421443301523) (lf 15704563818) (lf 87421443301523) (lf 87421443301523)) (lf 1466531) (lf 8389402717) (lf 140754200363192)) (node (node (lf 14832345237) (lf 11274813480) (lf 14832345237) (lf 14832345237)) (lf 33539064487963) (lf 141302345441441) (lf 1157564759124410608)) (node (node (lf 125906229469349) (lf 138553766936676) (lf 125906229469349) (lf 125906229469349)) (lf 12819325103) (lf 1925227) (lf 3440941))) (node (node (node (lf 253969) (lf 3375473) (lf 253969) (lf 253969)) (lf 15906349229) (lf 14698569875) (lf 140203773485263)) (node (node (lf 101715631349911) (lf 15704580202) (lf 101715631349911) (lf 101715631349911)) (lf 103916265447573) (lf 1135030266232520860) (lf 68727731888189)) (node (node (lf 10805829783) (lf 128654940913716) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 195720318353509) (lf 3227913)) (node (lf 11745419427) (lf 96716463925156082222497824) (lf 1071986469458493610) (lf 3440955))) (node (node (node (lf 401425) (lf 3449251) (lf 401425) (lf 401425)) (lf 11745452199) (lf 1117015867454455960) (lf 141303419363565)) (node (node (lf 1270046982769180699) (lf 1638545) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 104465954128038) (lf 140202833862875) (lf 139104060407996)) (node (node (lf 53330676293657) (lf 14630469696) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860061) (lf 16040878247) (lf 3162391)) (node (lf 128105521160357) (lf 1044953874766045380) (lf 68727060930637) (lf 3211601)))) (node (node (node (node (lf 1613957) (lf 3162463) (lf 1613957) (lf 1613957)) (lf 129204361715875) (lf 15906480331) (lf 139104396091565)) (node (node (lf 1243022086335823893) (lf 1106053) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 797232803100295312) (lf 990912328639266970) (lf 1040503)) (node (node (lf 4093878293) (lf 10201071640) (lf 4093878293) (lf 4093878293)) (lf 16711622825) (lf 1585320401323032608) (lf 1153061708313116862)) (node (node (lf 55528894308389) (lf 136354072559706) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022429847708) (lf 15638012073) (lf 3162407))) (node (node (node (lf 630829) (lf 3391851) (lf 630829) (lf 630829)) (lf 7315234853) (lf 62128917192781) (lf 16175194347)) (node (node (lf 711652314142883974) (lf 17046741118) (lf 711652314142883974) (lf 711652314142883974)) (lf 1482805) (lf 8389369933) (lf 8523849851)) (node (node (lf 2214846491) (lf 125355600674856) (lf 2214846491) (lf 2214846491)) (lf 32439015923739) (lf 9445746397716005191840) (lf 1157563659344281824)) (node (node (lf 8412526037914533249156) (lf 138554169589866) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551866527) (lf 1630363545496281130) (lf 3309873))) (node (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 22817767444) (lf 9372026984762365821102)) (node (node (lf 119307817394325) (lf 17046757502) (lf 119307817394325) (lf 119307817394325)) (lf 846777897163571348) (lf 6510338139) (lf 1711436586065559612)) (node (node (lf 12819095707) (lf 139650057355316) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 195720318328868) (lf 3260685)) (node (lf 57728185999399) (lf 11806208975238511067168) (lf 62129722712165) (lf 3277119))) (node (node (node (lf 1450129) (lf 3187075) (lf 1450129) (lf 1450129)) (lf 16040452263) (lf 12765696389844770185242) (lf 9445818464107210014928)) (node (node (lf 102814874558611) (lf 15033573472) (lf 102814874558611) (lf 102814874558611)) (lf 104465551376534) (lf 140202699612367) (lf 69827243532351)) (node (node (lf 123705863954585) (lf 16107044928) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311917) (lf 15973810342) (lf 3424537)) (node (lf 8560081976655523119240) (lf 1044953874766045320) (lf 110016382146554406048989228) (lf 3424597)))) (node (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 14832738501) (lf 9298240007368016167084)) (node (node (lf 6641530511650192507012) (lf 11275378728) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1466419) (lf 68725987057755) (lf 206716307161144)) (node (node (lf 10805813403) (lf 125354526933016) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 123710025179345) (lf 141304359002337)) (node (node (lf 1315106070263595045) (lf 128657893703776) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 35738356244511) (lf 136904835899593) (lf 3408169))) (node (node (node (lf 1679505) (lf 3539307) (lf 1679505) (lf 1679505)) (lf 11611234469) (lf 123709085573321) (lf 17114734831)) (node (node (lf 18143619768329) (lf 11275395112) (lf 18143619768329) (lf 18143619768329)) (lf 33538661834773) (lf 139103322218715) (lf 8523833451)) (node (node (lf 2080595991) (lf 138549740404776) (lf 2080595991) (lf 2080595991)) (lf 94905178124558541550600218) (lf 1876195) (lf 3416479)) (node (node (lf 19730382887) (lf 139654083887216) (lf 19730382887) (lf 19730382887)) (lf 35738356260921) (lf 131407546245291) (lf 3375413))) (node (node (node (lf 1695879) (lf 3391859) (lf 1695879) (lf 1695879)) (lf 7449468971) (lf 136904298930377) (lf 62129856913489)) (node (node (lf 7969714099905612644488) (lf 11275477032) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819308723) (lf 6510338079) (lf 141304224653533)) (node (node (lf 14966841503) (lf 123157785346106) (lf 14966841503) (lf 14966841503)) (lf 35738222026805) (lf 130307497435301) (lf 3211535)) (node (lf 89462576903014139050622984) (lf 125357748953220) (lf 68726792478821) (lf 3408193))) (node (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (lf 35737416622121) (lf 122610379350227) (lf 9445818464106941382832)) (node (node (lf 120407194820755) (lf 15704662122) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023605) (lf 1144037465621479582) (lf 14093884496544902529086)) (node (node (lf 11208532131) (lf 14631370842) (lf 11208532131) (lf 11208532131)) (lf 95507501207548606221221916) (lf 62129454227497) (lf 3195163)) (node (lf 1400875) (lf 129207314784459) (lf 139104396091627) (lf 3359063))))) (node (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (lf 1342130966160048171) (lf 6241787981) (lf 130307900350637)) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (lf 62126769446957) (lf 122610245066955) (lf 203417839386674)) (node (node (lf 1286173) (lf 16912449553) (lf 1286173) (lf 1286173)) (lf 66524816023593) (lf 53332690051105) (lf 141304358887647)) (node (node (lf 15235080355) (lf 16644636792) (lf 15235080355) (lf 15235080355)) (lf 139100906021037) (lf 15638241481) (lf 3522847))) (node (node (node (lf 7379382255801213173892) (lf 3375461) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288703019) (lf 14966989007) (lf 1957999)) (node (node (lf 1237015) (lf 14630821978) (lf 1237015) (lf 1237015)) (lf 12148170915) (lf 68725718605901) (lf 141303956054201)) (node (node (lf 12684894365) (lf 139648178307096) (lf 12684894365) (lf 12684894365)) (lf 34638710399019) (lf 123709890961617) (lf 141304224751841)) (node (node (lf 125906229436579) (lf 128658162139236) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 132506789159081) (lf 3162411))) (node (node (node (lf 1679517) (lf 3285391) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 8855378520966094717072) (lf 17114718443)) (node (node (lf 84122774184073) (lf 14630838362) (lf 84122774184073) (lf 84122774184073)) (lf 11363464594523139899412) (lf 139103322218653) (lf 8255135803)) (node (node (lf 6375858207) (lf 119858847760436) (lf 6375858207) (lf 6375858207)) (lf 103916399648923) (lf 15772442787) (lf 3383707)) (node (lf 11745435815) (lf 35738356162593) (lf 129207851638955) (lf 3522869))) (node (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 123159866572952) (lf 13577312605488510795824)) (node (node (lf 1269787) (lf 524305) (lf 1269787) (lf 1269787)) (lf 12819259559) (lf 8523603999) (lf 140754468831420)) (node (node (lf 35736342732825) (lf 138550948364346) (lf 35736342732825) (lf 35736342732825)) (lf 33539064504349) (lf 1062977070777794724) (lf 3178773)) (node (lf 101716168335525) (lf 128107668906181) (lf 68727060930661) (lf 3547567)))) (node (node (node (node (lf 1122437) (lf 3178845) (lf 1122437) (lf 1122437)) (lf 129204227498147) (lf 14027432139) (lf 132507057823949)) (node (node (lf 1946361877) (lf 3473791) (lf 1946361877) (lf 1946361877)) (lf 132503030849709) (lf 999920078253867210) (lf 15168323762)) (node (node (lf 2214830101) (lf 92369177608216) (lf 2214830101) (lf 2214830101)) (lf 12416622745) (lf 1585320401457348640) (lf 140754603065566)) (node (node (lf 1351717) (lf 125358956118106) (lf 1351717) (lf 1351717)) (lf 851282596235411612) (lf 16175145129) (lf 3195173))) (node (node (node (lf 630801) (lf 3506533) (lf 630801) (lf 630801)) (lf 4094042157) (lf 16040845519) (lf 69826438324271)) (node (node (lf 10268893331) (lf 16107217008) (lf 10268893331) (lf 10268893331)) (lf 1466515) (lf 6510321693) (lf 140754200232120)) (node (node (lf 14832607389) (lf 13423149096) (lf 14832607389) (lf 14832607389)) (lf 34638576115755) (lf 141302345375905) (lf 1157564759124410592)) (node (node (lf 125906229502117) (lf 139653278580836) (lf 125906229502117) (lf 125906229502117)) (lf 12819325087) (lf 61030211084331) (lf 3457325))) (node (node (node (lf 385041) (lf 3408241) (lf 385041) (lf 385041)) (lf 8707709976289488486564) (lf 14631461010) (lf 140203773485231)) (node (node (lf 119307817394327) (lf 16107233392) (lf 119307817394327) (lf 119307817394327)) (lf 101716973625493) (lf 1135028616763637916) (lf 68726792364093)) (node (node (lf 12819112095) (lf 131953475846196) (lf 12819112095) (lf 12819112095)) (lf 102816351084699) (lf 1603340847951945764) (lf 3178765)) (node (lf 1368227) (lf 11806208975238779568176) (lf 1062978719843958954) (lf 3522875))) (node (node (node (lf 663569) (lf 3473785) (lf 663569) (lf 663569)) (lf 12819226795) (lf 1794139) (lf 132507192107217)) (node (node (lf 1270064574955225115) (lf 14630469649) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 104465954128022) (lf 123710025195679) (lf 2089087)) (node (node (lf 87045020344130017658339344) (lf 15033172032) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738221977645) (lf 15973810402) (lf 3227927)) (node (lf 128105521225897) (lf 972891882211803272) (lf 68727060930605) (lf 3342673)))) (node (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (lf 129205167055019) (lf 14027432133) (lf 139104127590605)) (node (node (lf 99516071190675) (lf 1089553) (lf 99516071190675) (lf 99516071190675)) (lf 1080961229026328720) (lf 999919527894007962) (lf 2039929)) (node (node (lf 6241361941) (lf 13423018008) (lf 6241361941) (lf 6241361941)) (lf 16711622809) (lf 123710025212121) (lf 140203706269886)) (node (node (lf 55528894341157) (lf 138553095848026) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022027194524) (lf 136905372803301) (lf 3211559))) (node (node (node (lf 1207006484530167824) (lf 3441003) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 7315365933) (lf 1513262256791060496) (lf 140203907735787)) (node (node (lf 1253401) (lf 1105937) (lf 1253401) (lf 1253401)) (lf 31339638579237) (lf 8389369885) (lf 8389615723)) (node (node (lf 2214846487) (lf 128654135607336) (lf 2214846487) (lf 2214846487)) (lf 94902964506261946789871642) (lf 9445746397716005126304) (lf 3187075)) (node (node (lf 8412526040113556504708) (lf 139653681234026) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114325167) (lf 1630370142566047786) (lf 3162419))) (node (node (node (lf 1695889) (lf 3506545) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 2785300) (lf 1974385)) (node (node (lf 119309428007061) (lf 10200743953) (lf 119309428007061) (lf 119309428007061)) (lf 828761849185206420) (lf 69825498701915) (lf 14020088513050138345532)) (node (node (lf 14966579355) (lf 12482773050) (lf 14966579355) (lf 14966579355)) (lf 846779546229620890) (lf 128108474425541) (lf 3293453)) (node (lf 26940786647049) (lf 11806208974138999439392) (lf 68727060930667) (lf 3309887))) (node (node (node (lf 1712273) (lf 3219847) (lf 1712273) (lf 1712273)) (lf 16040583343) (lf 12765696389844770185242) (lf 9445818464107210014896)) (node (node (lf 120407060603027) (lf 15301640209) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 140202699612319) (lf 69826975227967)) (node (node (lf 725166411895472272) (lf 16643981376) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723839311901) (lf 15973761190) (lf 3490073)) (node (lf 8560118005452542083208) (lf 8560262142083443753096) (lf 110016824881924623630434348) (lf 3473749)))) (node (node (node (node (lf 145137145610249) (lf 3473761) (lf 145137145610249) (lf 145137145610249)) (lf 1053944579064430763) (lf 15906480325) (lf 8855504637150434525356)) (node (node (lf 702645114753925252) (lf 12080685108) (lf 702645114753925252) (lf 702645114753925252)) (lf 3959857203) (lf 53332555816989) (lf 1693419988264484920)) (node (node (lf 10537361557) (lf 128653061865496) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 141302345490649) (lf 141304358969585)) (node (node (lf 99517145063587) (lf 131956428636256) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956091) (lf 136904835899561) (lf 3424553))) (node (node (node (lf 1286277) (lf 3309933) (lf 1286277) (lf 1286277)) (lf 12684992683) (lf 132505178595529) (lf 16175194319)) (node (node (lf 10330428900450345598996) (lf 12080701492) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 29140480991253) (lf 123709890977949) (lf 8523833435)) (node (node (lf 4228112411) (lf 139649252048936) (lf 4228112411) (lf 4228112411)) (lf 94905178115550791936065562) (lf 15772459235) (lf 3449251)) (node (node (lf 96218610196643) (lf 138555109113976) (lf 96218610196643) (lf 96218610196643)) (lf 35738356260913) (lf 130307900334251) (lf 3391797))) (node (node (node (lf 1433759) (lf 3424627) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 123709622395033) (lf 62129856716849)) (node (node (lf 7969822190145161576596) (lf 12080021521) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416606375) (lf 69825498701855) (lf 141304224653501)) (node (node (lf 8191210140627843104918) (lf 125356808634426) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026797) (lf 1062977070778040516) (lf 3244303)) (node (lf 89464347826477860678582308) (lf 125358017388676) (lf 59930565189709) (lf 3440961))) (node (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (lf 62125695688745) (lf 122610379350171) (lf 9445818463007429755056)) (node (node (lf 120409073901723) (lf 16107044881) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 1144037465621381278) (lf 14093884496544902398014)) (node (node (lf 11476967587) (lf 15034024032) (lf 11476967587) (lf 11476967587)) (lf 95509714816837451367415836) (lf 66527500738601) (lf 3277083)) (node (lf 58827026571307) (lf 129207314800843) (lf 132507057873101) (lf 3408215))))) (node (node (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 7315529805) (lf 139104127639757)) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446953) (lf 122610245066907) (lf 1859795)) (node (node (lf 2214830107) (lf 16912621692) (lf 2214830107) (lf 2214830107)) (lf 66524816023577) (lf 53332689952801) (lf 141304358887615)) (node (node (lf 12013887651) (lf 16913072252) (lf 12013887651) (lf 12013887651)) (lf 139100906021021) (lf 15638241449) (lf 3178785))) (node (node (node (lf 7379454313395251101828) (lf 3391845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3020251173) (lf 16040730831) (lf 69826572574827)) (node (node (lf 2080579607) (lf 15033475168) (lf 2080579607) (lf 2080579607)) (lf 12148170899) (lf 68725718605853) (lf 136904835801273)) (node (node (lf 14832378013) (lf 98967321215016) (lf 14832378013) (lf 14832378013)) (lf 34638710399003) (lf 141302345474265) (lf 141304224686305)) (node (node (lf 99517413531813) (lf 131956697071716) (lf 99517413531813) (lf 99517413531813)) (lf 11732417495893935505438) (lf 136904835670185) (lf 3195179))) (node (node (node (lf 1679533) (lf 3309935) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 8855446076609906966672) (lf 16040943823)) (node (node (lf 101715094462613) (lf 15033491552) (lf 101715094462613) (lf 101715094462613)) (lf 11363464596172608667668) (lf 1135030266232520908) (lf 2072701)) (node (node (lf 86441664369572614550798358) (lf 123157382692916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399583387) (lf 1876069) (lf 3178761)) (node (lf 1384615) (lf 35738222010401) (lf 1071986469458690250) (lf 3359035))) (node (node (node (lf 139273) (lf 3408249) (lf 139273) (lf 139273)) (lf 12819243183) (lf 136354476007576) (lf 13577312605488242360368)) (node (node (lf 50031738724379) (lf 1187904) (lf 50031738724379) (lf 50031738724379)) (lf 12819259543) (lf 12913288357932669026334) (lf 140754468700348)) (node (node (lf 53328528777241) (lf 139650460008506) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860085) (lf 15638225063) (lf 3227925)) (node (lf 128105521160359) (lf 119310502109321) (lf 62129722662989) (lf 3440973)))) (node (node (node (node (lf 1220741) (lf 3277149) (lf 1220741) (lf 1220741)) (lf 129205167038635) (lf 13758980293) (lf 132507057823917)) (node (node (lf 3556974613) (lf 3506559) (lf 3556974613) (lf 3556974613)) (lf 132503030849705) (lf 999920078253867162) (lf 8523817079)) (node (node (lf 4093911069) (lf 98966247473176) (lf 4093911069) (lf 4093911069)) (lf 16711622837) (lf 12986944728738600452128) (lf 140754603065534)) (node (node (lf 29140078370853) (lf 128657491050586) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022429913260) (lf 16712016073) (lf 3227941))) (node (node (node (lf 368669) (lf 3539301) (lf 368669) (lf 368669)) (lf 7315267629) (lf 1071978771065200842) (lf 1648379043718709294)) (node (node (lf 10671562903) (lf 16644087928) (lf 10671562903) (lf 10671562903)) (lf 12550824099) (lf 68725987057741) (lf 136904768684216)) (node (node (lf 8117414157133615939732) (lf 119858042454056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576115739) (lf 9445746397716005191888) (lf 1157564759124345056)) (node (node (lf 6641602578041397330052) (lf 131957099724906) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325179) (lf 1630370142700273771) (lf 3522861))) (node (node (node (lf 148437157003280) (lf 3441009) (lf 148437157003280) (lf 148437157003280)) (lf 1433647) (lf 2785372) (lf 17114718415)) (node (node (lf 119307280507017) (lf 16644104312) (lf 119307280507017) (lf 119307280507017)) (lf 103915996881045) (lf 1135030266232406172) (lf 1711436586065690716)) (node (node (lf 14966595743) (lf 136351522422836) (lf 14966595743) (lf 14966595743)) (lf 855787295844221098) (lf 1603340847951945764) (lf 3195149)) (node (lf 1433767) (lf 11806208975238779568160) (lf 1071985919098699946) (lf 3178813))) (node (node (node (lf 1187977) (lf 3506553) (lf 1187977) (lf 1187977)) (lf 16040452267) (lf 52233044189211) (lf 141303419363561)) (node (node (lf 1270064576834289691) (lf 14630920282) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 101167016493206) (lf 140202833862863) (lf 69827243663455)) (node (node (lf 87046200935750735069642768) (lf 15301640256) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738221977629) (lf 130857454813350) (lf 3277079)) (node (lf 6789194545579406164104) (lf 1044949476249731208) (lf 68726792429645) (lf 3375445)))) (node (node (node (node (lf 1237127) (lf 3375457) (lf 1237127) (lf 1237127)) (lf 129205167022243) (lf 14832771277) (lf 139104127590573)) (node (node (lf 99516339626131) (lf 1187973) (lf 99516339626131) (lf 99516339626131)) (lf 1080961229026295952) (lf 1810525) (lf 206716307161192)) (node (node (lf 6241624093) (lf 119856968712216) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 123710025212113) (lf 141304359002361)) (node (node (lf 1315079681447624741) (lf 139652607492186) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 1564735) (lf 132506789388489) (lf 3227943))) (node (node (node (lf 1286289) (lf 3457387) (lf 1286289) (lf 1286289)) (lf 90673421238059478307651620) (lf 1513271052884082704) (lf 132507192090831)) (node (node (lf 18143619768341) (lf 1187975) (lf 18143619768341) (lf 18143619768341)) (lf 31339638579221) (lf 105181121531399715726917660) (lf 8389615707)) (node (node (lf 4228128799) (lf 131952670539816) (lf 4228128799) (lf 4228128799)) (lf 94905178124558541550665770) (lf 9445746397715736690848) (lf 3219847)) (node (node (lf 8412526040113757855876) (lf 136355548954736) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 17114325151) (lf 1630370142700265514) (lf 3227955))) (node (node (node (lf 1302663) (lf 3539313) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 22817767444) (lf 62129856946257)) (node (node (lf 119309428072601) (lf 10201735192) (lf 119309428072601) (lf 119309428072601)) (lf 846776247694688404) (lf 53332690034719) (lf 14020088513050138345532)) (node (node (lf 12819095703) (lf 13423296570) (lf 12819095703) (lf 12819095703)) (lf 855786745484361882) (lf 130307766132933) (lf 3326221)) (node (lf 57727649128485) (lf 125907840344261) (lf 62129722712141) (lf 3350935))) (node (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 1558312547454246938) (lf 8892402629997261095088)) (node (node (lf 120409073885339) (lf 15302008932) (lf 120409073885339) (lf 120409073885339)) (lf 35737953542185) (lf 1144037465621479630) (lf 69826438225983)) (node (node (lf 1008894837821505680) (lf 16912449600) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 68723570810925) (lf 1908841) (lf 3522841)) (node (lf 8560118009301034123400) (lf 120410416455883) (lf 110016824881924623227781164) (lf 3490133)))) (node (node (node (node (lf 145138219352073) (lf 3490145) (lf 145138219352073) (lf 145138219352073)) (lf 1053944578930204834) (lf 15906611405) (lf 9298240007368015970476)) (node (node (lf 810731505810817156) (lf 12483338298) (lf 810731505810817156) (lf 810731505810817156)) (lf 168229171789875) (lf 6241869901) (lf 206716307046456)) (node (node (lf 12684861595) (lf 131951596797976) (lf 12684861595) (lf 12684861595)) (lf 1116994424494424216) (lf 123710025179297) (lf 141304358969569)) (node (node (lf 125905424130211) (lf 136354475212896) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956079) (lf 128108474212521) (lf 3457321))) (node (node (node (lf 1417349) (lf 3342701) (lf 1417349) (lf 1417349)) (lf 15906218155) (lf 132506252353743) (lf 16175194287)) (node (node (lf 10330428896601853558792) (lf 12483354682) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464596172608782372) (lf 139103053766861) (lf 8523833403)) (node (node (lf 6375596059) (lf 102266661453876) (lf 6375596059) (lf 6375596059)) (lf 105016045559979) (lf 15369789603) (lf 3482023)) (node (node (lf 11342766243) (lf 139654620758136) (lf 11342766243) (lf 11342766243)) (lf 35738356260897) (lf 130307900137643) (lf 3424565))) (node (node (node (lf 1695903) (lf 3473779) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 136904298930329) (lf 13577312605488510992464)) (node (node (lf 7969822186296669536392) (lf 12080783412) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819308711) (lf 8523604059) (lf 141304224522429)) (node (node (lf 1318945) (lf 128655343566906) (lf 1318945) (lf 1318945)) (lf 35738222026781) (lf 1062977070778040484) (lf 3260687)) (node (lf 89464347790445215167578120) (lf 1026932878649892996) (lf 59930565189677) (lf 3473729))) (node (node (node (lf 10403111059) (lf 3473789) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 121510733439179) (lf 1007735)) (node (node (lf 120409073868947) (lf 16107315312) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119913) (lf 1144036915530023070) (lf 14093884496544365527102)) (node (node (lf 15235063971) (lf 15302459492) (lf 15235063971) (lf 15235063971)) (lf 103916399665325) (lf 66528037642281) (lf 3391773)) (node (lf 58827831877675) (lf 119860593524939) (lf 132507057873069) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p2477944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27d6105834b13ee12524e6c34313361ad44d086c1131612fc47988a7098201241c286bb1346120c50f43498112114a1a1c9fd134623cc46389f5042a289c03183b313fe26841a48a031332170c2e285bf0d061c543878a1502b21c5c38c896d133e26744e388670e761ef44e686eb06b20d0c1c183ff128e103c50682bf145306342b14a2793fe26844fa83490b7e083c47988a707f201241c38a2693fb27fc4d0834913ea085410b820f11e6231c45386bd13fa262c1fe83fb13ee002c031804901fe0ac42608a24940723cc46389f5042a0d2410788a713fe2684514838700920fe403181310822100c1c1894712da0cfc1a183590b861a0c33f88f114061c5438b871909a205644cf899d141a271c43288670e8a1cec3fd87bd08b20b0415f8091011e065401a874d0e6b1cd43b580a8945327fc4d089f5069216fc513c6eb139b27fc4d089cd1447125c22749ff869227d410a8217041e23cc46388a70d661adc4d1898b07fa0fec4fb800b00c6012451180ff05620ecc0968350939b27d41a485c3042a083c47988c7114e104402484c113161af44d189cd0e1e1c341d989fe939b1fc439d8867139a1c5c4cf4a2586a2056c2474a2393ea085410b88f3118e229c35986b71346262c50a800b144303fc2474a0393ea0d242e185bf042a280c4d086e9067e27f438789a2940723cc46386b30d6e268c4c58a150e1927fe2148062869327d410b88c7114e280c1a4868b13ee262c35e89a313fe287e1d78350943b1cfc4154a1b8b1e25f2508c5770ad927fe45388c713ea085c1a48085001527ee20f85c6869327d41a4834d14250d264ff89f5140627ec24a898b0d7a268c35b89a10692284436d870c9433219c50bc73b0fe2113a508c9ff0a82171a4ffc9fb092a262c35e864513450d261a486eb0b761c521a4c3490dd616f434649fb940627d410a8217041e27ec4c586bd0d6e268c4d08a17143228444ff87090dcd27fe4fa82171406231c45389ff06a128662dd87050dc9285e34485bd0dca1c241a84a118b8e1b6c38783490d1927ee47988c7114e124c50a89a30d6626844fd84c10091280e4fa8215042e23cc46388a7068e280c4d18a1113421adc4c589f7092a285627a84f300c5284650189a313ea0d0c47988a714122844509c5410d1928463438a0f8c8a171a506c2f505d9282e3a287ee940727d41a38217041e23cc46388a70d661af44d0898b070e01244fdc4bf092627de225800a93eb23cc45389f513ee1a1c3448355140627ec4d186b30d7a26844c58387070a124c503c4bf009127ee50189f513ee1a241aa83570d0e23cc46388a707660ec44fd80630b9628244d086b7131613cc24a4a0393ea27dc344835506ae23cc46388a713fa268c1d983b100c60fe41fe8a0693ef27d446388a71406231c47989f7134628344fd85cf0b9227d44538a0913421adc4c583fd00c60ec45054a0d93ee268c4fa88c7114e0ecc505ca0106ad28261c389de940f262c35b89a1070e0e1402449f793ea23cc46388a70d661af44d0898b13ee27f4501c35514030abc4ffc2b1001527f635989a1070e27fa4fbc5cd13be0e1c26083550d16124a4fac8f3118e229c500811f13ee03f407f89f513f227ec4d186b313fe26844ef89fc93f317242e7824b082601224fbca01023e23cc453898b13ee1adc4fc4a0191e6229c50180ff056203cc4c5834f0d6e28044d089df140b15042e44a0391e6231c45389f5140a03f407b800b055e0d3c50085c90b9e277c1fe89a100c61acc5014a05914e231c4c586bd1346002c15789f094070ec44d14a0182a623cc46388a704ea018c325842b134627f435986bd1342262c07b89de93ef262c35b89a10d7a268c4fe88f3118e229c1ac8341023e0d141c2838312da01244a3841107f227dc07c800b0a8a19142e449f793161adc4d086bd13461a0c33f88f3118e018c32685c90a7a1b8c4cc87190e2e26744cf82fb1392219c39d87bd057e064c4fb893093ff23cc45386b30d7a26844c5838507f601224fec8f3118e229c2e685cb0a8a002c07f80f913161af44fd89a293ef229c479898b0d6e2684360899b13be040c03f89f705e527ee326864b00c527de47988c713ee0fe40e280628e9f1d6c39bc0350e6e1d3a4fbc5410b9927a61a3811f11e6229c07e80ff13ee27a44d186bb0d66266c4fcc9df134127de46388a7001623cc4638543031627dc4cd85c90b9a10ac139806293ef0d64341867f0d6a26841c1896d128e0bec4e488670e761ef415f8193038224c24f4c0ff01fa0d1c08f85470caa23cc46388a70496012420f8413091a13cc03189e90c3619342e789f58a8a002a4f4c579070625b44a382fb1386219c39d85790ba227a24f9c5790a99279635d89a301ee03fc07e88f3118e229c4f2806309e612341fb800b00920abc10589f1875e0d3a4f7c7170e1927b643389eb8e7627a6413854a93cb1aec4d183b101fe231c45389e513cf084400549e5918e229c1a789e3855e002a4f0c4130801277e3048607009127761fe84f30919276e34489ca93b317944ebc3710da127563ad804e93a71b3c4e8c73d10f9273e0e08570939b1c6c38c899d138e25b24e5c1c70ae127262bc8698938f1a4434d82f5060a0c1c17d89311232251c34b85770af226644be81c7035600840fa49c5833a0b524e1c6910d31) (q (ReplayFast.packedGroup 6 0x164c2b64b7391fe2dc62e9854a96df071c1794b6d8c7619e25b5c69d16d3219442cc74510b21a123a6c74d00692d9e03a80730aee15e459d4b6591d611745b1cb4f11ad2d862c588ea96bf0c045474b5d85f62d6459a4b5b90ce2a3a5acca81151d274e4e9886896af023c2294b5586021a6a418c69b10ca1d144188a2e96a7176c2a54b5190ce1cec3f88b4f811e11525a6cb2512052d2e538854a9693219c5a3c73b0fe211525a2c8d7168711744754b418bb61b3a59fc44f0fe21cec59ec8670d2d2cde59b886e967719f447f4b398af223fa59bca7308a52cd61b886d29667023c1604b318d6a1754597c6cf165b21f4595c73d0fe6113a594c3ef11d52c9e2678b2588b623aa591ca6f089d2c86027862f0ec220544234b1d83262c74532854c963f0e7437f4b1d8d02023c0c982fd05850e4620783dc871f0e44021838e963705ec17182d49633071c0fb4b17883210542ae4b158c7e072c2b74b13946a0ffa588c41f009213143104b0f88360f62586c41b07b92c2e4c1892d0af625fa584c63f0cf52c1e01c803b00ea188433e4b058a761582503c4c1140d2c0e320843d0cf52c0631d856c9027162c2b747c58f8a204c34c4aff85f62a3a57eca030d2d2bee147867a95f3222c54f869695ef134c2864af584ae0f4a579ca6910cd2bc6123804895df0c6c3564aed8a8215b2575c6cf15d3298443b4ae78c6a278a572c4410c6619ca571c5d10cc92b863a2888515791ffe43587fe95bf221c3fd47d382be03821d3c04f074e1d7c42287d295bb06ac2cc855e887310e42104adb8a7a1a3256cc76b10e61e1a409c74310e11d8e43988128e73013c39c876295af0d9c19c4ad5958e1be2569c0ff09292ac6558845095a31fc443d8818959f0c3c3574acd81fe0d5a565c60d00911e8e3a187a2959317e433b479d90d61e72563ca6110492b1613883b895332a643ce4aa38c222a8a561c9d10f7d2b064e887f2957f071c2b74a1f8552287a55ec4d90d261bf255dcaa50f352ae6327870c956f298440b4ab5954e1dc2559c27100c52ac63f98513155f1cf440d4a0b94162212556c5890d512aae18786ac95531f6c553c87b0f792a9643d88269547184c0244aa190421dd254fc73d10d12a763d8877990e61de254dc869153321ac3ee4a978b4e299a3adc04f01da1d6c3bdc8750ef52a5634d8a9394c61bf2548c38306a12a3e348869a951b0a8418782ec95170d84369479f8e7e1e7a544c6850f76221c42c4a878c2e0122542c63b0e1d2a0e3698a8190ce29fe43d887894fb29843dd4a7b89aa1bf252dca5b0f3d29e6312856e94ef1d0c3e24a7585420c2c1774a738e821fda538c45514df20ac42987f494db1fdc535c8210f8529a643d87f094cf0c643574a65943a1f02531c86514c3221c4424a5f90d221ac4274a5d89361b4a52dc85310d91e5e431879694b30cdc3e3c7450f8d295e2c186a894ab18043724a538ffe21ac4454a518a7616142b84a4f8c7619ea4ffc9ff0f792936150830f05dd292e39486a894930a741b382be948f106c0244a458e3e117c3564a35882228d2521c5610abe10743078048948315842af841d07b128fe10b85ce947b174c2d84a3b838216442b84a398c66173a51bc089031a0b5a518c68f0df528be2ed85ae942b16bc4f4c87713cb221c41849e38e3a1c324e3c54300150d0e1a1899b0d76268c4e389e313c30ebc38a49cd830215d24e3c9e1138e0d144e649c78686266c360898b0d76268c46388f3142a0ec44f1870f0686266c35a89a1139a0e0c4a383590d82262c4f0848701fe1aec4d18683118e229c38b871912da267c4ce868d138e219c39d87bd05f60afc0c689e9145e26624e6c34313361b044c589e1090e27344f249e18686266c35d89a3118e23cc360898b142a0ec445389e10d1627dc4f3c21106ad27861a1899b0d6a268435d89a3114e23cc360898b139a278c4638a1507621c3c38c899d0e2e25b44cf89c710ce1cec3de88650e8a1fec26886830cfe124c4f086eb06b20e0c4a382fb0582022422c80a514020d5c04389e693c30d0c4cd86bb13461b044c584f313c128b6209849293c70d0c4cd86bb1346278c46388f30d82262c3288a1493c727341a1899b0d76268c35a89a10d82262c47988c7145a1c1c4f1842b09220d043734a2d8686266c35d89a30c9e27341a1899b0d82262c5168a33146128d620986e294671a2c1a2848e94630d0c4cd86bb13461ad44d0871112da1c5c4cf8a2d0706251c17d86dd0e32267451888f3114e0e1c0248625139a1b044c5867f118e28cc247835709221a1c4fb81fb081e05f434d856310ca26643a285d3106216ca519c34313361aec4d186c1131623cc46380fd0ca2018a517c53f001528b61a1899b0d82262c47988c7145a0d3c1a8826f145d28c61a1899b0d6a2684360898b11e6231c1c28a2d069e0d441038a2f81fa018a516c9cd0686266c360898b0d16279424749f5840e0d4a4f1c3b30762018a4e6c9cd0562231c45389e2939b0d0c4cd86b513421b044c584bf11e6229c2608049070a231c4e6834f06a2082c07f800a939b27341a1899b0d6a2684360898b097e23cc45384c100920e1435d89a3118e0ec450a89f506aa120407f88c7114e002c515c5430d19289e29f868c941b190438c870c9407209c4ffc87b10cd27f648c808f128d) (ReplayFast.packedGroup 6 0x75447d882b0a9a174c1e5482b90561684475482b8d4200e42a3803b0c3a1b8c24b8b228e7f075447d8547007600e4475845b11e6301453886a10b4223fc30e85d30a9a20ac39f87f508a6125c25586e3120d29c660288fb17fa29c438b89070bb62e6a538cc0503aa23ec59d8a710a9930162a3857717fa2e1c2bb88ff0af6236c601c07300de30061898b1897fb23ac22d88f311f6242c35d869309b22fe45fe88ff17ff189c37c4bfd83aa23ec5e384550fea1cfc415855297f7112c0804bf9910a1d145fbc7ef08a92b562e9862715aa15325facac70a992dce35d8b7297e71aec5be4bcd86260bba5e3c5db16761c8c483409b8136235c5e689030136235c04480d50a8e01cc03788b70072225c5f785770afa2f1c46d81f702f606d404a800a97df1a445d8cb490d2d11ae39e87f308a5026e0ea8bb10136241c2358bef12052fc618c86aa97df23ec0ea8b2511e61ad425586cf17a721f439e88290aa52e6e47d81d5164a23cc48386b50a9a20a439e887d106312ac367446b920e00ec01c85470c4223ec235890b0d1e20c45cacafd0a9920c634786b500ea01cc2bb85790afa23fc46d86770c4a20c43a0c07300de0bd458c446b8a8e2f4c2bb85791735026e5d8809b03aa151c3a08b95120611ac38c88e711fe0c1c5f6c57917cb1a7c5f0ca030a9911ae2a380b501361d045ca803b00721b94373861d170e18ec2c5870d0a2a11aa5cac03b00721c5c3728b950c391d060ea8bb10e82026c5f08be517ce1b9a5f5c1cd0ae92fa60e68570965301d4037857716512f9e01d803709912f960ea80b501362ec43a08be100aa014401d8037112e027403e8079080213f424a4be197c223bc5f1c4bb0dcd2f8623680890a8e01d4038806f00aa014401d889707ba23ac27f8535092e114c3fa873f105615345efc57707dd2f763a2880309be11c25edc45317a31fbc5b7c7450eeb200c238474192162ec404d808903aa151c47d803b007200dc5e888ef17b623cc26a87410c3a132437547418d761c8c48188e70d1e0c1c0b5869b10ca219c43787450e761d0444288270eea1bf42a680bd072e0e742be80a511c60aa45b788da97b700ec01c852717b52f4604d8547007600e45e884bb17b71c9c30e86ea97a323ec48586bb013602d42a3805500a600ec01c8037112e23cc5e889030e4623fc30e88e70c4e1bac0b5849701460274004807d054e01e410d840106aa125447184d10a1a2adc58f4bd192161a3c5e888270e76219c5ecc69b17ab0c1c4734bd1976207542a94bb1816a23ec2ed85d3120e23fc5d887230e4e119a5e1c40109292ec647d85d311fe02d459d858b0b1211a25b6c7190dc9026e05a88fb00ea01cc1ac8bc112062f542e885db0ba6241c47f8bc301360b3c1658383178e238c4738bd110ca21a43a2873d110a1f745d8890b0e322db25d8c30700ea01cc1ce8a31079e18940b586790e4e23ca3dec7190dc5026e5e0890306b202d404481d50a8e00e401b889711be026c1808009058e06d43de873b10ce2ec25eacbc112060d6404481d517aa237c1808bd7858e1ef439d8b5a97ab0b3c1658bc717a71534413873b10ce2f464738bcb860e270a5e3c07300de15dc2be81f911b51f8e1e787438e861f8a5e1c8fb006e225c36188e30706028a5e0cbbd0a8e2ed603a806f00762e5e44b88eb07ba0fba5b9c6270d262df236bc4ab0dae114a0eac8fb0a8e01d4039803b007206345b9873b0ee21e6c3ed8889176a240c5cb88e717862f0446d819311be2f2c15182d505a202241ac8383120e188435a8bcd11ae0c0c5e380a505da0e5c1d781d5121605ac37d88f30c4a189c47f87290cf11b5e56086d6979706345e088db0326237c5e58bcf91ae2f3623088ea9797239c46d8bcb011206340298051007200dc1818bc70542029416883590726293417681b9072e0ee438b86ab0aee075405d81e1050e0f2e2c488fe83ab0c0c06181d507952f2e0c68b9e97872ed44818bc317930c3c46f4bc7817a05ac5e2c8eb08b623ca5e1c1930626236a5e0c07300de2f025cbcb9711cd2f062c881f893a327444144b97976a240c5b9873b0fb606345cb88ff177a2eec46d8193050e237c475845b08c223cc46b816b06060f541ac8bbf861e2eb25dec58f11d52e5e5da89030a8e2e5a5ddc07300de0c4c0fc4bb596e61cec4338bb497730bd418288db176f01cc03781c703dd2ed60c68bb180e601bc3488bb111b61a5c2bb81f917670bd45474bb18afa1a5a5d7c71915092eb615082d0974702245cfc2a105a92dce3f8844f11f61fc44138b7311b6064c46f8ba3120615f45cf8b53120e23cc24b8b8d0a9623fc2e88bab8e4e1b8a5cfc18d0a02119c1868b9e975315a41794ba78ba21baa5d2c5dd0a952e8e5b988db0326237c3f8818d061e2e7a5d0c5890e461aaa5cfc2a1173b115404482d4967701d403985d10ba62cea5cdcb8711fd2e6635a85db0da12e5e349890b172b16245c34b9386b20b425c8c7170dc52dce413818d11f601cc0378b73171f071c0f94b8d8ba62e2e2bc854a96e715dc2c68b728117059404580bc971305ac1ea474f8e9e013a5c3c07500e600ec01c863b16f6188433b4b85846208ac1ea4b83863207e25c0c2fb11cd2dfe17d829d06b60afa5bec4d90df12dee03a80730e32293a5bcc2bd08a92dde24c844e96eb))) (q (q (ReplayFast.packedGroup 6 0x1a4c26c86f90d7e15c4471817b140232824fbc5410ade27dc63d4c11979e00dc01d8c098d8e133a564c07500e618cc5644bcf977a01d403788eb1653116c1f947f390d61fca593c6450e190f2e5de83cb181127de0bd89f6879713341658b290d0e1a2464d853b11ee026c1e58b270e7e2f3c038806f0dbe1a9406c8c1111ad0f2e594853b07952ca65948b27806e00ec593482990d620a2594c8970076327464f8c75170e23dc53883dd1651327e64e805300aa327c38b86530ad932864fb868c993f0b2c64e86ab00a601542b8856d0ca60b7c3884bcf8d561cfc18788df011e2f3a64ec58307970f2c47b4c9b80aa00ec4e38541192d1dce435877299330a1c1e94c7b8d1a17240c38c7a992f01fc5e14c958d761bea649c051006e31e263ec051006e0aa463cc2ad0201308629d8be785421a32266c2cb00ea01c401b803b092e23bc5f384c9099a14dc3938c7918fa23fc48589030d1e3082648c7190c761c32647c6bd191d302603a8c08991f1a5c646ca630df1320664086fc981301bc6044c8b80ea01cc2e885db0cee18cc47d4c8998861b3a643c6910d26240c38f890a990b14ec2b64c8398ca2222614c397073a30a2640ca630d313086039806f19021a5c34d85770afe0bd46104c8189be31fe432873b910e1cea428c85310a131f6392853698f7280410c4c798e3614da63bc2a70d1931d6305807500e61c8c2ca867c94d714ec0d585870ac11fde3fb8a6b058131c61ce86fa97cf2f9c6388b4c98e700242264c7197ce125c6348c1c986730cc1e64c6f8b0e15723aec75d009d31b64e9869698d716042ae4c6997aa2d12527c07500e615dc5274c6790ce319643d880508e1318e55b850c98c305ac28688690d3d207e410881e98bf1ad42ea86ce98bb03fc5e14c5b8ba6153262cc9e90b61315e45b88971401315629d88f698a706342a64c518ba2157a627c0b70581313635c83670da52a2e35c8a8a98970bb4624c0a508b1311e1d7870e988b23ec31a867898872dbc43b4c41939217944e94c3f910a221c4254c3d95d21b4a61dcae90df10fd603a806f0aee0fd261cc36111c530de28686d3186b29fc40c4c3386b217443724c31872e1984312870e985f1e7440d4c2d877e1432615c1930aa130a64718c2785520d42612c07500e619ec36d8676984701d403987230b1219ea5ffc6bb17fd307e2e8854a982f223c3f8ca73089d1dd60478745966e1a7239dc6bd0ee911ee183869a8597134424b805500a20b2c48584fd09fe1a4c28a84bb08fa11ec3f889071206239c3598c17151e219443387450e76221443c86fd166a1b4c1cb839d11be0d644718c1585420d42165c03b006e0b2c26784eb09990b2e1658bc9855622dc44b82ad00150b2e165805100aa307c27c847d182a125c3468c2312061c5c509853b138e23dc04d873f010e0f2c35580d111ae023c5e443cb8aee0f2a611c8e700e601bc3488a19151e1a5c17a83050aee308658c88da938f22dc44b89c6983f125c28a847b0fe2240c4738c17183b28645474c1b8a761a3260bc07100de0bd418380e111ad1d06184874111b530563f8890308f6134424b88f311ce1a44038806f155e235c07080db05ea02246094aaf860e05ac34d850d10d32abc43447f180aa014401d80370fe2146427e8717099d1fc63f886ac981b0d6436947f18fe21464354807500de00ec44b8c0d07ba0fb44754c0d8b3623aa602c193058d2ea614381e08fe3134424b805500a200ec01b88f309fa133c38b87f11556237a3f8c7f1062a235a3f8c08f08a61fc439d881911ce2e6e0b5850c88f702942688497173611ec4814b9b80ea01bc01d889711d60fcc2cd83dd07d911ee34887fb08b10fd61fa88ea8597125c02a8051116e00ec01b889708f6133427f84c917361c6c28a8c0d059630145d44c0f88b2302e56f8864975301c403788b7112e2ea446b80db00fa002a5d4c44f0d16305460b87f10e76219c387835111ce238c5d48c0f11be0d6c6054ba98d22240c5d486a8982f1c2c60b4c1986b6238a60bc68705be15d260ac07100de1ab4070890311ce235c34883071822304e22987f10e76219c34d4c118112023c39ec2d311bd0b2e23d803b006e132428a84cd00a2015427f871b17361a2c26884970e7a0b2c6038c108ff71fec3a287ef089d3046387807500de0bcc2b48c08981f0bd4555830b1206236c34e863b0afe23fa605c08f08a629b46054c0d80a200dc04281029817014c01c82f505820a7447183570c8a086a604c3f311d5301e02888b7010202ca165c07100de22dc44b82cb17e6036c602c08100150b2e038806f15de240c34882cb061a038a165c07100de0224165473d89a201c4037873d11ae2ff44818691180a02245f982cb88a60b2c3f780e1178b1d140528bc4980b01c403780db05c2038a5fec3150d592fce01b889700fa028239ec039006e1cf44818aab178f0ebc1c64bc58ff6116239ec359072e239c34883070d36219443388690e8a1cec39e87fb0fe21f7422c8453016e0f3a5cdc00908f6113259dc2870cc129c65e2890b0d2623ec35d83cb03aa151c03a807309b22b5447f8bc70a9a20943a2888514e219ec3128bf294e323ec35d807500e600ec01c87230df2188431286768797075447d83cb120e1ad42ed854d10521cf443e88eb08b620ae41888f28797) (ReplayFast.packedGroup 6 0x8e42e448c786ce1ae42f288b915861b42462c0450201230e008800f05b1230600c8574917f171c449862290f705f443d48bd8afe270a45dc315121d22e60c98a48916f0b5416988b5848e06c2458c58f0d5d22ae14e88a585ee064c15f48978b361aba449c5c7047e173a443c16b06060f5243dc23b035d002e456800a90d7228443548639162218a430c8a710c1217e457885e90bb22cc42e485b9156216a429c8a310a5211644e884490432264410480991522022402c89b1009200e44f88028fcf22943f34063912e018a3f2c8970fc91f5e44a87d6802b003400a4875802233ea439c2631a8d009e0068026804700340114025801a009200ec0670039007e033801e80c7224c0314007800e018a002c00500c5002e466800a90d72304005486391a2002a430c8c70015217e467800a90bb234c005485b9196002a429c8c30015211645e800a904322e400548099192002a402c8bb0015200e45f800a8fcf231400547e5916e002a3ebc8b50015016602c800a80af015c00540198032002a00ac0150015016e02d800a802f005c00540358fae00d2027c845009d1d4e42287528f0b218c3c2478f90c61e3a3b6c8630ed91d9e43187668e97218c3a547a790ea1e9a3c6c8750f190a7e439829e8f4b21cc3d2479390e61e4a3b5c8730ed51eb643587ac8f9b21ec42d411990f604623e4c87b10091ee643d87c88f6f221c40142378fca08da0a3c7e5028d1d7e3f2875e8f6b1f943e647778fca1dda3d7c82110111e0642987808d0b218434247ad90ba1a123d5c85f0d09102e3f3840a853f1ed414f47858f6e0a7a3c1c7b9053d08de3d782368f031eb411b477f8f5608da0a3c785028d04663bf81188ebf1e0c08c47578f020462027c75f009d00d63ab80348ea31d4401a47538ea600d251fc545147d35563618470981f1a4c6074ad58d762b526a9c69b133d323e3478c8e992f112c64b477586021dd262ec44b18b92ed63498bb481170be40454b1b85562c6a58fc6bf163d2c1e0398b069aa31a3c34c4ccf8556333a548c2a31521293e38c8a4e962b150c58a4a398a8228e2144c06b051105b6034816c82df01a40b7443580da10d251dc543147510de03684369a9f1acc4eb4d4d8d6628c2517c6b5145d33ee11d8cfa9a8f01cc6a34ac98b022b22587c013161d300e2c88c02961b004c586444980ea11221edc01307b5009e00a8026888701d4221444780ea111a222c0750889027e007809e813b003c04e40a1801e0282149c07305250a5e0398296853301cc14c417580e205d20bcc07102f1008e00a8022804b005401240b3802e02ca1ecc01307b1028e00780a2852b01cc14a41b7802206da0bbc07102ed0f7600983dc87bf004c1ef41b5802206d20d8c011036106ce00881b2835f00440d74d4b881e10021c8c013072135262ce86ae9a8f08e414a4d4582d60be41e74d43825a133c6a0c047072934fe1fe848c9a7b137c37e4d3b987e1bea69cc3fd0b8d34de1cb8abc9a6b19d4213867c9a67298c5474d3187fa150432385c69a5f15042ba4d2d89b21c0255bcab70a2120de429883690f321e434d4d2b89b22ffa694c1b90ae1349e2dd855e9a4b29845ff47bf90d61efa691c1a90abd34861588350906721ec4194d1f87ae159243cc87910cd347609083509a3705541a84d198bfa17fc0244d17841e0d3a68ac3f90b8d344e11f821a9a2312c41bc86d29a1f137437e4815822a0b023aac035102a1d52686c6b51a1717543684d0986b23362683cae918bd341635986d09a0708541a74d0193da1a5a67fc59303f133f63c3875990e61d640274cfb82fa06d267cc02101b11d8640a8761009d060e0c18181069d33de10d834e99eb18942b64cf38a8215c2678cc3f0cc133be284866899db1adc24d86ce99d71a5c674c867104f21ec413855099cf191c2b6487990f621e43684ce588c21aba607cc0f0d2d323e26a8c8e99c7085c1a74ce186b2063415f4cdf8552334a66ec59d0d55336e26c845899b319843688a7f1099335e1eb855c99ab0d5c1a7811f13f12b2e2e886688c37183c56546198c32011c30d4cd3838e0baa668c57b1675333e0e682f2999b0114021861c999714ec2b84cc990fa206c25886d3021e1432663c4e50df933162a18be8998724c44ce89a312b60a1c1ce83cc998319fc341869b13fe0afa65fc4c3098a012265ec68f093213545574cbb808a011c1c64cb982b60ee265bc71d0d5132d616a82d102520272659c95f06c225c2520ca411963004c2b04caf8b462fc242dc85b0d092ace00c8ab2995b190c1d8870e995716542b24ca9876e1c42653c6e30cfa04b4121838c994b233c0314ca38802124264fcc9f1946242c47b83cb12062e1e2bb85790afa23fc46d863b170e150455f4ca3984a241c1e5890311ee1a4424b86b3167e15dc2bc88ff19162cba420c873108130961e5890311ee1a4426682cb092e12ec4798c9f0aee15e447f8c91184a242c312863309b223ec35d8ca1982e1be264fc3cb120632763488c9b892e2cfa63dc04f01521d7c422876e98230a7415f4bcf889e29bc2a84bbd875e0bca5a0c6b516812ed63598b7c94031acc36749f7850e19a2442c2a905e50f2e1e58bbd17690f2e1e58bbd179e23cc2a084cd00a600e444b88b7092e304448386010abe113c3f78887110a27dc31286451216)) (q (ReplayFast.packedGroup 6 0xd6c19c8337079a03b41288da29cb7001400c4e598bce153a423c8470caa18ba713c5610aba05ec7134e578ef61e9c10280ed0679395619e8e53840a1e9c4ea4e4f8a7617e47274e518a76393e2c0855e9c9b179c219865e8f8b064c2be87c51821392e5528e498326153a723c25b0eb539164ef86e49c8710a46a54e3f9c7e0ce2720c6330ad938fe3da88909c1b38345ab4e3d895a12a439b4e3b85fe0d8e14e83629c7305f42b14e378b0625ba71ac08f121932061ce8305190138b671686988beb17d401a883e9c67221c18a89249c6310c433c4c8d991a1a62717cb7f1c5b075c1e64e2b85fe1a6a714c5610aba389e12481ae9c4b2c5c2214e23927238444db4dd7850e0f321b1c3631bab063c15f4da58376078256cc287110d13de6e78d8d09ee2b644a889c1053a368437e8d55873a25da56ccdcf1aaa2b644df893d1b3a254a56ccd551b1a373c6d28927128e253c4a284991baa222c444888f0ffe2a7c3e4881f08b22a3c239850d06120c1456c4da59b9e36346aa8da51bad38165308e049baf0a746e78da11b9e375a710cad1089d381667a86f89c0707340d74dd79c061be26d2c5771b4a251c4a789451c0a323c4a586251bad36962bb829d1c42369470f899e9c4315dc4c98e1f96d21a5a6d2c29d1b4215dc37e86f9074a0e8c1ce86251bae16046d285851c37189c4c04da5893226dc47e869710de1dd440f8da49baf14f430085c70dc61b9451a8e189aab36346eb89970b06386c4da89a309323552706c8590fdd355659588071aa9375e6c68dcf1c1a375a70ec7f308a9386e29e86010dc61b942ae841b1c3304b42644e1794a61be270ac7431121384e13d874e9c230a1c17b83cc9c1f37c44b44e0d9b1a373c14e87cd11121be4705c6251c1314ec2c1856c9c0f37dc34d4e058aee323c31385811299380e3128c849c0314ec2ae48cf8b02321227bc4f70642233a6ffc27d0ccd37f61d283a30e9d37e634482ec9bef2b844324df58b121aaa6f9c6ad062a244a6e0c29d1b811e060c8835d050207fc3c04cef892e1b9c37183590ba217ec4a6857b050e33bc1e84dc19b422af26dcc287137536c66e1854c9b5f01b40348510919f36e41cb8dc11b5e256c494895d127e256424c88cf1b62258a467c95b12b212644678a6912ae114c04789111bdf0c546efc4610d59233e4ac895b09a6126440c88cf062a1ab423089569b5f37bc6d78dfb1bbe37cc362892f1326064c6fc4df39b5e37d42698df29bbf377c36286c3132a37dc4c74dfb9332134c4c64ddf9b5e0a746fd84d3125e377c4ca4dfb853a26844988ddf8326377a6f7cdef0d8a1b0c4c6892f128a26544c781931bee264c6fcc2ff0afa33a434d4df78c8a27ba477c8ef000a001c3f34df5925e36744c94df39262267c6ce89469be3163c3544def9bde26644a48df1131937be6f7892f128a26540c9829d1bbf216441287ef1bbe113a6f7cddd1bdd37c624c829d0fe31fc43424def934224c44a38193053a1a143d587af143a11c46efc4970dc617442a94dc19b8236346ef4dc19b1a373c6e08997128a37b614e8deb9b421bf26e0cdc112a6251c37e8499182d37066f486fd1b82268a6f4c29d1b4136e63888db89bcf1edc6aa4db99b1a36e46efc95b12ce256424c8a171bbd37966d180ea9bbf256c34989591b22126447087fd1032222422c850d0dfa1be409a8261009e1df46ef8de388e62cac4034ddf826a041c0754db99b1a373c6dc8ddf0d26265a6f0c6931359377e34989a31bbb12646edcbd1089d1e062ef87809bb30c543554db99b9e36346dc89531baf251c4a28499142e22246eac6fd1ba70e744a04dcf8d7e1b144cb4db9853a36346dc89ad0f9a373a6e8c3a318f5373e44486fd1b8b0e744b74db9853a36346dc8dc5127a37363e688891b971bf46e4c39d1255371e35586ad0b1e11926e2cd8d1b82268c53e896c9b8717443714dc1893236fa56cc13501ce05b456c80a89b7f0a746dec7ad1b77201c2384db99b1a265c4978a7d12d536de32e84369b6b12a42274d9d85fe36726d9cb690d3536c62be8b3e9b5f251c6d6c4d3128936ae04782c314da114a6d4c69109322cfa6d3c78702d9369624c850d009e1e2c0b68107021a11cc22987f3100d29f61ce88ab14fa1bf26d1c77b13a936863d6888a9b3f12642384d9d8d36366e4338d99853a1f326cbcc4905e1365628684a90e9d364e6c9830505f6249a6c9c92b05fe2502455c35b1155364635f86bd12b136366c68d8f89b2137c4c54d8d9346134c4cb42098412172a6c5c99f0936264a6c4c42507e5361e10b8cd49b0b10cc3a74d8395022e626c0c9a30936265a6bfc9ad0afa24f26bec26f04e6062a6bdc1cb0ae935e610b8d190b9135de68c85c69aeb018421485cf112608626b9c58b0ad935c635c86b512bd31862be8c609adf1a4434b4d6d884a11226b5c6b70d6a263a6b2cd651ad326d42ed89ac9acf05540804d658a9626b26b1c05500a213f204dc09b11ed234646889af0bb6269a658c01119613586008800f05a9357e2a284fb854a1a3227bc4fb00be13da6aec05b00ae13f26adc66f0ce2171a6acc6b90d66259a6abc1590165351e2bd857f135133ee16982d9054a06c2469c06f004d23462ea85e51349233e4ad895517362442466c93912c6253c46389a891971adc35c89589193) (ReplayFast.packedGroup 6 0x1d963ac87649d570e8c1d289d49d4306ec0ee4cef86c61d4c3be80ec986738ec4ff869a95130b0c5448ae189ee268a544c29d05860c846ac8a8915c230cc2728dea827704ec22c4c3399de0a746198ea10c4a18ac316899d133615042c4856c9b630a741b3862b0c5a096c4ce899b066e15042c487cb0f6a1efc4418c1111721b440c68c51133130ce498846d11e2296417b896c94b30a741b3804f0eb21df46198c4d0da212cc25a874d04530d8c1148a590f7530ce14e887d10ee1efc3e38c33067133be498829d06ce267c17f87c51332354c433886514fe1ee453086d1066e1bec2e885ad03f6189429d85c913352b862558c4d15c221da653c091058930ce73080ec95ab02442294a8986420b0c6ac83a507462b54653893115120bf448c829d06ce0c846ac8cef133230cc25984b51c6223c46d886d09ce33134718c7ad10f92a2614e83671c6224640478a89058138c649888f106ce33bc4cc88b914ee220c62686d1096612d46d8c5f10e9d33be737897c994f12ac619cc4d183f3a2443b4ad5873a24ac27b899f05fe366c6a947e3840a0cf227bc4ab165a3132161c4f70586254c4a88947124e1f8c4a78dd31d56252456a82f512820c0c48786ad08c2250a56ace710d7e136437e888b10522234428894111221d0c447881f111220cc3ce88dd064230cc3128ad50322307c4a682870c56189c1e683d312960d7c0b18cef1b0a142a60fc8df113a307c37286e3092e281c28582431c61307e4148c1e95ab18944a08ca7129a0a1c56a81dd129606e46974c3392821fcc619894d1b62288c3714db18ba217ec2d7894a98670a1c6198cd0994f36c446f889d092e13042858aa30862250c37285a1194d3abe4a5862712993aa604680c29ce31afc2bd894d12862ab44a0846109b22af4487888f112205ac40f87430a1a3aa424b8e709d571afc19089411d560c0c4878ead8b063762755c8df113a3a9c1ac8941128e136437e888f1122207c3a183cd050e25343058595194e1b8c21884970a153aa62bb83cf02d637644874ea78dce1b9430b8a069c5b14ec2af4e0789b2251a3f1c6bf1ba6251c6c98e06858713dc16189a1134624c4478829d08da25b41ad82f70fc61d6c45582c118222664047818d1c5a2462750cda10df538b62c1853b1d411d6e17b835b073a1afc14e87bb154e1f1c53087db06720cdc37d86fd079e04fc12d81070eb537ce3bd80ec8fc724c44d1896d05ee0d6c1ce899f1d4e2dfc3f1888b11222a7c3a18e2c8fc724c44d1896d133e1afc1ce82f706b61f144cc88f106421bec37e8d530fc621c4305874319851f8e1ad869b1be621c409c87e29d4f29dc4388d529d473a8c4324ea5933a189c4cd4ea38d7e2162161c2c31b72270274fce3d16ad3a6e2c789869d2314f42af4dd1830208626e0c3a51ba136e635f89771b470e746e04c9b8b061aaa161c29d09ee368c35f86c3127a26d464d892505fa023c16187c3154e29cc3ed8b57092e1b9c371897906b217ec6dc888685870b041618359032629544d64c9b8d7e3a6c35f86c3136a24f417f869b10ce2a9c4bc88ab16fe26b40c686010a7a157c3718577193530ae4d68d7f1855368e6d1893d1d220bdc4bc4e9d86b6399a748ce9d127a242423689791d3e39841b18e909d432904737c4611cdd3a461ad829d0f5a21643e587dd0fde0ce47328e909d3f0d6c14e87bb0f862a9c3e38a730fb60ce473283cf079a041c1408e919d2203b274ec93d12120a7474e8925011e25e41ad839907360b043e18aa714e61f6c2298887095a12a43ac82810e993a7649e8d9d1d3726fc18a86ad1d3311844c44e978fee114a74ac0ed06713a463be8db50ea5373615582ad10b9368e6e68da31d22364c49c4e938af2387a748cda31b9a3a3e17f82f712e93a3622c87cd0ff9365667e816d1b293a1e033806b03c53a1612b825f03b93a0e34d8e7b90ce29a47354df388da37ca228c9d51c7a1142735c9d51c7a113a6d1cdcd1b4613647354df38d36219c5538e610f720a7437283591be539ae6f4829d0dfa0e941d1839d12ea239c472869b10ce21bc5528aa7103e39841b18d9519fa05b40478e7b058239ac738c3590dcd368e14e846d11b224e4495839d06b6368c34d86fb0dfa219c26e8aa70f7239846f9c3391c8e0cda6e6cdcd1ce20bdc17e8df29d0321644124e7d88c2228a738ce7109b20c847408dcd1cfa3a0c742888b0dfa0e7474384c10dce0d646088e8b8f763a2614e88589d0f228455189df1ce53a1641487bf18220d641ad8e6b0dcd3a0e31283210dca1b8c1ac8497098230441c687bb0f86088c1218a61103e1bf41d283a3073a3a0c6f9c9131be611844b44e8391ca143428581670862361433c89729cfb37a40c984d91cf93a0601b8039079639fe1c686e69cfb0a7437e839d12de38dc3558315122639ec300860b12e22ffc4b94e7b8dca1b8c1ac84971cf3023c73bc2c10f8629cc5ab4e75934e189c4d24e7392e2189c4b94e7189b2398a737c59b0d5139b6330865f04fa3612735c5d1098222845038aa30c2e25cc4b78e69832615ec2a64dcd89b23732733c08f1a8a2aa41604dcd853a37326d1c8910e860e7446c846d1b4639961ad8163079d368e44587bf1cc2368a731cde90df1398614e83651cbf02441604e5d853a1eb26d1c8910e8622243dc829d073a)))) (q (q (q (ReplayFast.packedGroup 6 0xb0e0138953128e0b0c4a88e990e46253426c8941128e0e7435f86fd11221d0c49382871dee243c4a188bb11613bde181816b07a53a66013894f1b263a62761cec30df93b463ae876d0152116274cc027129e251c34d886514c2254c35f8f0b128139262a086010b0a3bdc2e44e33881e0f7a6e4c1910a992b861ce8ed0804f13dc57080269b2f21f4615c8291c9130461cc839b13a9009e27b893d1212268c16189c118561c8c4bc89bb06b60bdc1438d97004e26b40c988ab0af61f0455388510f3e1f6c0ee83d5079a09740b485070cd2179c2f487371d75009e4d1893d12f21c8c4dd828706b63cc449e897905ee0d6c608818d053a0b0404489a30e4626ec7948925004e1f646e48f32804f24f414380269b2f24f44bc872313760a1c17b835b1d3226b40c988ab0af61f043dd8aa70f3e2b7c3ed81dd1c660f340dc83971b2d3a6649e89790e4626ec143835b1e6224f44bc82f706b630440c6872313763a64799c9b50c0214f47444e99927a0bdc1ad829d05823ca44928089050e1b0c42c87d9004f3a6449e890b110e0f54719892502be038c6e580269e632a9c3ed88871c6624946e589889e5f1d0c4114e898b06157a615c4f7127a26fc7158867154a30ac27b89c109ee24f44df8e2b10ce2a9c43282c30e62182c4bc8b7f031a3cc474486c31b9e26d425f8f2e9e6325e45bf818d0c160c8474486c30dd626d465d8f2f8a7a158c2af859707b13cb614e8dc98d8621626d8c169022a14326d3c193104d330e214840089ef0a7416186bf09ee369c4788931198626841b38dc912da0e7417b8f2f0dfa1bec6d88f2d1e6221f443b88830f7e1f1c3a18e6106720f3c09f8cfd99fa05ba798c6bf11e20bdc1b38c4d0da212842e8875b115629244cc818d0b2a38b2797c2f706ce0a74445888911221efc53f87b90e8639846268339079e1284259813319dd37266d382c309ee330c4d086bf133a37246f486fb183e189c4cd85410c4a0d9c35f86d10ba217944cc85c90b063bda796c367053a0bf479487bb14ee1f1c4418339189a04fc2508a589e4b1efc1604dc99b4e37244ce4f23886a19926e4cda709ee0b0c66189a10d7e0a747188dc89d730a741b38f291d8537261b388f10d7e37226e5c461112d1ea63aa87a906ce0a7475c4dc9989a1b4425984b51e45330e49888f10d7e0a74190872312da26741ce835b05ee330c3ee87db0fb21efc3dc8a6106c60ce419b86fd1b731bec09f825b13aa189c6e54da78d7e36e46d384ab189a21dc5308dc91579369e6dc8da709b21afc37e888914fe3c92795c55f0ac6166c1ec4ac3958631326d3c367053a0e941d1839d0956313443e88810fe61efc40f8f2908a613646d34f2985fa2cca793cac30581397672e887c9e4b12ac6264f238bda37f275cceb90fc53c8618a8f1f8b121aba78ec2830bda198278dc1fb0c4a18ac10287a90eaa281447c4f1980da361278bc5830d5d3c56414854c9e27160c4bf4e7b85f239ea788c0df01c2048c0bb4f079e1e24aa6dcc4f705863c1c6dc4f0f873a1afc6f64f0d81620bb2783c7231dda3c1a458c4611161397635f8e5c9e0f3c1c35f89731e170e7455e4f078d7e3c1c55e8f09873a25a2783c6bf157a1afc1ce84d90df22ffc31289710a823c162c7856c9e070e74708c35b1c213c061ce86fc9dff0ab4155886a9dc33b842464efd89561a6c5408c4c9df7158c77cc87b0b993bde43d855e9deb12b456a4ef38fe62d3a778c44b055a1a3227bceed09ed3bbe2c0853b0c16157a772c49d1dc93bb635f8de89dd70e74774c35b1a8938be1ad8e2e9dcf0aac2a2868c9dcb039c2394ee382aa021a770c155092505b667e816c9dbf1444202850c9dbb073c2ba4e47814a02fa40ac29d102913de27b8e47133d3b6e35f8d989c8f24c46cec6bf1b3930ce14e8339066e04fc72348699d563b6c202873689ef1afc43484d90dfa0e744958c3309ed3a3630086ea98670bf435f86fd07460e940478c331202275471e83631b831f0c6caca7308a930ce35f86fd07460e945aa886f103e36bc619481586ca205227bc6bf0dfa0a7425684f71202370474644f78d7e1bf41ce83a3074a13dc715886f103e36bc6ca4edb8dee3aac32f8ed988121cda6e5c7a7040921a635f886909b21bf41ce892b0d7e1bf41ce83a3074a25d417e808f1b9630ca74ec6010ac539ee14e8e9c9b9701b403480670a26030c3b9881a98672d5427b8e7a90d31afc43484d91b9521a626c8c33120221a46d74c338d7e1bf41ce8c3312e9374e19e81fb0b9130ce35f86fd073a0e8c1d284f7186638ac437881f1b2921a64348e2a98670bfc34d89ff1cc113de17f8c3285870c841618d5909ee374c4a94dff8c5637fa76bc6fd07460e9436986cf0a160da4203874e9d9b03b419d4dd3928e374c703c88914fe3b326e9cdd31c0e1bf276ac40d08853b4e1b08ed182d60f3a767c0b708a53b362558a8b12813b2e46f8005000e2112764c87d1d8f1fcc5444ec58ffe3b0e6e084589ce329a4544c4ab089d13de544829d06420b0c6ac84f71ce2262a760c50d016e1162738c4a11ce113de27b82c29b4f36bc2868759021a369a75fcae90df93af626a84709d7705144ea4eb9827a33ba75bc007100904ee3a9877d02753ad6003885e9d6710dc288413b827603b2114c29d04513ac6440881f0a19) (ReplayFast.packedGroup 6 0xe8c114825b0f520bdc47286bf183e1afc14e8c4d1e6612cc25a873709ca27546d08e588f5320541b386bf053a1ea443487bb107921a662684a11c5520f662684b50966128452c4815918e0d9c35f88f50b0623947a587dd0fb614ec3df8a7f14921b440c68c508f5321f443b87bf0f8e36e212dc2291cba0e744728dd284530e8c3d488fd04520bdc4b942298d7e0a7471883670d7e0a7462686d1096612d411487550e6e20f440a85f311721eec3e38a61066e0ce437d813f04b6275240ac6bf053a1eb43e5c6bf0f96222c6f543a386ce1afc14e83a308b6260c474881502771bf444588890ffe29fc3dc8c4d0da23ccc19c85eb021604ea40ac29d06ce23a46e9887d0f7e3ca443448018eee20021d1c6bf074637b23f1c5e50cd10e8e3f18d9b0746320440a8d9d8bca21f44148e689b371afc1b386d10bca0e8c640881585ea38dc35743a387460e9464083670d7e0a74472881510fa21dc3df87c70f6e2984160836317fe27543d38205067a042439b8d9b1cad205635f83670da217542f58c4d1e6637f41d183a50d7e0a7440a810b0f761f1c72a47e38d7e37b43d4c39d12e51e563ad87950fc6137c6ce87a90d7e139460f890106ce1afc14e8c4d0da23ccc2f584b50ea61cdc3be8e3f93aa396444487b91d2933be27183670d7e0a746268f3308de129425383390e6e1ed44ea88911cb1296627283670d7e0a7452c8cef1c7e3962715c3670d7e0a743e38a610672396409f8a588fc7367471587a986ce1afc14e82ff0afe3cd4433886d10ca29fc55387b910a2298462686d11e66396440a85d10bd617543d483371e361bea3d4c815053a0d9c35f86f71d461d343d487a508de1f8a6f5c3370b5a1bea434cdd31d8a21f23cac75b10d21afc14e8deb0f2a0bfc715c9011c1f1afc14e8e311ba71afc6268f33096a12cc6fe48cd894a129c6fe479586ce1afc14e88cd06c61e5437e888b11121ffc54f8a7f0f723cd46268339120212d4259813b894204ea3cac7950d7e12846218c4c8f2b0e8c1b183670d7e1e544458889153e29fc3dc8f35189a1b4448084b5096617543d4479587460e9435f8bff1c560d8c4808e0f1e6a06ec4338dd30f2938ae35f8bff07460e941b18eab1ba61ff475c4dd3853a0d9c53f87b9189a205472b48cd86ce1afc14e83210f7629dc3e38a61110621c437e86f917fe31343688f331e6a18944d885d10bd62404466853d1bfa042c6e94e0f80ce01ac480857f1e6a296c0f04d9b894a11c2434c9b711fa0d9c35f829d1c56219c4328aa715be29847948ec28eb7009c434875b12763c1c6cd845b1259366e268872506423d2426f892e966709fc1e64a7d85f22cca3adc8690d7e0a740138a7d0eb624144dc8977073a0d6c17b8d9a8eb7134419087250eb63d3422d8e0f09761b8c3738cbb04960e3408f8125092214d421184449e9b1d6c39284d106423d247074f4b873a3cea707c6bf053a139426f896b11da0e741ad82f71e761f743ed87d90f7e1ee453082c106c60ce472c86fb021227543138e568eb70a7447e897306b6383c22f891f1e52137c3ad4e0f8e4a13441908e0f1e9312ec29986e30dce04947a3c24b07193cfe2bd8f449c1f137c4c84a7d90d2009c53e89b9190225da53eca7d1902383c22d89689c1f29f464087251c1d320617b8f3e94fb1c9435f829d12e60e741ad82f714fa1bf44d3888b0f7e0b0452b845f19013d160c98c5a9ca7116c6f848698d7e21a449d88d9127224dc4958d93073a3d1437e8e590df6189431389351ca624cc724892c9ca70d6c14e89c910ce2a9c3dc8b7f066e0ce40ca813f1ca53d164458f43953e1a6a79ec7e908692b1e5c68ac717fd3ce604484549b373cf479d486990d2366c4c14f3790a2197a751c06d00d6199a72cc6bf074638be31586fa950f18545434e239d0e064c47a4d9b9d462612165cf4300e201d416585389903023c48f4869804e3a3c43489b912ee3cdc1ce8a9b1e7521a67478c811e72366c4348e2299033a3c64089b71e7e25d2640ce8f0d7e320479f857f1e6a23944338865154a2a9c5308e3b0dfa1be45ff862512e2392472c896e99033a3c35f8973073a320437e888b11221efc7174f4380e201d429b4ca7886a00d43f64365853a0d946534ea3853a0bfc7518f349b3b36744db4f41893e113a79fc6bf073a3cec70a86fc9c4729dc55388710fb63cd47114d9b9e7221a435f8d9b0df6222c4488a9f0e8622f47114d9b9e721afc31286271b3622f44ba89b1115639244d44869873a25d417f857f0d32219c5538e3b0d3221b44288867073a23944344f3d8fba1f6c3ec87bf0f7236e65308363067236e419b4f3b86b6375a79cc6bf053a14044db88fd12e60bfc1ce835b1e763ce434c886710ca21c455387b914c21d0c1608339066e1bec1e7810d027e096c67e4f39936e25cc1ce8f389e7726dc17f897306b60a7479d869910ce2a9c7944f3b936e3ce671589b705fe219c4388aa71c5f1d0c7174869954e39844348a169c4725d41ad8e229c5f26dc71789729e6f26f44dc82ff1e6b15fc34c4e5983261f141b28e591bf9381e2c2856c8587064c72c4027804e254c4a382c309b225041ce86bf128e381c37e4f3386d23cc62f686d09d8f1bf4763888a9d9f1ffc3f98ecf08b13b063f987ff103e3b042294f0b986a1b3a74cc5e30da1)) (q (ReplayFast.packedGroup 6 0xaa444f82a1108a39847be8899118600fc01e800f001a13441c686eb0ba23e14312871505b60b9e1db82e71e953e16001800105422114154889f11420d6c23788a71f1621c43a1886d10a232c428f800b0cbe1984283827f050a3e141e74f7d9f16219c55380030002010442f82a1108a0aa444f829b0602023c160835b10d539fe154889f0d7e3df47c5481586022052237c8c305520a8401f803d1f3611bc73f4f9b892e28647c5446f8552227c001800105422114461871b116611bc4504f9987a6043c1e64f978e361c327cac405089d3e1e08983cf022204342294113822e044c2294f8389a6142a7bfc86f103e21b44288667078a144a461c0030002218c4618f7e9e9f13ac38848c380060004020885f11863d3c43e8a9f0d223e0a7a7c6b91e9e3e1c36848c38d723d3c17a8f8b10ce29fc368835906ce230a7c9c36710f132c600180010a3e002c020885f0d1215dc2bc8cb09f0b0e5c00180010a3e002c020885f09a2051438a8f190c4a3b0a7a7c0030002147c0058689002600447a748c39186227228fcf8500060004020885f11423d9c34d88650536147c42c446f86b611ba28fc0030002147c45986bf1efd3e464338f8f94d2288a7c6c19506da0afa7c5c8a11ece3e147c14f6780060004020885f05f63d9a7c3c3671ecd3bf610a85c88a3f147c450800100061c644318721114e3e14020885f05420aa4422889f05f63bf27c2c00300020104348885e8a3f000c000804110be147c7c38f850d1e22cc16d870e9f131a242ba4f858d12004c0088f850a3e22847c48867154e000c000804110be0bd414d82a10552211444f835b1156226c40a831111313e2628f82f51f053e1e28f82f500060004020885f0c7622cc3478f831142000c000804110be18ec459868f0c4a21945308f7f18e31afc6384f85915216042b04f8380060004020869b10bd32c665888a89f031acc59a451f8006000415088451142147c1ad8f7f8552200a7bec29b16d13dee2be819317c21a627bcc4ef14193dd627880628a3f000c00082a1108a22847ba88b30082217c17d829b0d12147c410808f05822a9c433863b0d3e1c3c2bb82e50add147e0018001054221144508f751166010442f82fb1ef2228400180010082217c01e800f001a1a44547886510e22b7c3a1851f01b2029422c84d105ce1c4228fc15f079e0e5c388851f029d3de600180010082217c007800d01be02943488a8f05ce21943888adf1eef134422c4f758552227c237c6bf073a000c000804110be1a3c17d829b112a1a6c433886514d22a9c3dc8a611cc20ce451886fd186611bc2274f73814a057c06c42658ade09941494f71807e00340088f6f83ea07e413282949edb0a1c0ee4da38aee000c000871f0e522284459800b0d6617944eb887d0b22291661588048083000c00082a1108a01044108f6d05361fdc00080031b46218c150884506e221aa020c3150082117c0018001054221143568a450d5e1ca445986930552227c2c8813a9edb368c01f803d05ea3db444e82a30726230a7b6c2f500823db444c845f0d5e228417b859111353db6000800305f221aa7b5c1930af60a1c78a87dd0799368e020872500060004729885298133d3435646a781c6037c0a5817680831a9c4538001000601044318da31146302424b8003000222c42c788210d561b7c45088c31eca21127b4c5fb0b8d1a9e6d186a70d4a1a8c4518013001a0fc27b2c16b16ae2b4428646a785ea125c14d86890006000418a88211eca1a9c65888a9054221146d58313032620127b3c2a111393d9600180010d523d8e2c788529ec319443874f5f8d120b7435385709ebb1a2417285749eb709c42ba4f57876e018a604c0030002136426988b30fce1c5c7ab40419b4600f40208c089eaf1a2c02084d109b222cc38687110c8a193c328840100c6054c24a4da3914e000c0008da310c63d5c4354f598bca002a7abc2a9113e3d562558f53965a2a2a7a8c5a70d5d3d3e2e885e50ac622a26d1c8a71e9e22cc349800300020a841548845113e1afc6d188a09e9f00fc01e87170dce0a84154838c9e9b116c451414f829e05da7a5c17701b13d26302860300913d0e1ac82d69e370e241c58048948f1b9437183890716291a578c6e50dc6157c0968af08fef023c3fb84549e0f11041f94ec586a208f41ab4ec38cbe297c34c4eb9829214c274acc1506aa09b46894e818356157a734c2870afe199a72ec57b0c4e152c72bccd1154a213272ace811e8939061ba816507a938fe36886cf06ea0dcc2028ca69c6f0c3c52682eb00ee0eb40594e2b86861b144ad4e0f8d7237b61a1895a9bd723cc003800510c1374e2a08e409b730ddc2f886d09b370c3c1754cef86ce128474b4c818c9e1c52628c54310b5307e0e3831303e92d5624b845294b315f434c49ff800e005a434c08f1b823ca23e2c2ff0f8920f6319856e8f2b1ca4556475b89be26321b2c4df132904fe39386e682771d6c11489370f2a23641b386bf053a04ec41e887d10ee1efc3e38a61066e0ce472c86fb027e189c4ea877b0f4e089c1b284df01d920f646c83670d7e0a746268f3319de12cc25a87530e6e1df42728e3e902b023c5aa87a993fe0b0209dc8d906ce1afc14e813a844f089c1024795926e236470743a38af224ca12dcf4310f908a63ad80270f2a) (ReplayFast.packedGroup 6 0x4001886319de22a42ed885b10a61504006889b113a0c2c67788a9007e17442f288ad0c66162c1328f709eeb15f4674cce90d3d3dc645780030002003444d889d061e217c67788a9061620142be869f10de207c450858b0cee10c422088a702d612ac2894f57915e000c000800d11362274187885f19de22a418588050afa1a7c4338aa503223d5c43185f10a993d5e0018001001a226c44e830b100a228414088af061e217c67788a90afa1a7c438874310da3e9c44f80630f02221c1e6885b114e0e5c1ce88b30c8a1c6c3874f4d82a202ca73ec867154a2e326d3c4df17fd368e2bc869e9ac3163455f4c098b12374a5a8c69f1b4e219a44dc003000221ac0478cef11520acc05a800d115e000c000889b03a2064c18f8b4f0fea1fe450e8a77058e0d641b8886319de22a42a885530af6174445687230dc9226e44d8b5100060004006831310be22bc54748a386da065416347c5814a0bca353c0a70d4d051e074839b028d1a9e270845888a30a040c881dc80c70d6c7d5403d8d223f4a009c7ff19b5003645188a10006000401e885f08a2018c0058f71100a22bc67788a90af21a7c4368851050e33bc454857900260034001800107de10c43348e690ba61894576885a80c7018c44f88a1000600046b0884506b60a7401e885f19de22a4457804110a630243e28fd505da0bac4338aa711560b0444d808f03861a9c44c47c5913e228400180011ac221141ad8451007a217c67788a9115e003400883971eae22cc347869b0f8a21c444d874303f209e41e64c0988a2004c006843d07dd018e4518003000200f442f88af151e219456f84510006000442f86910026003c00683ef07e2110421e84671f7a229c06c80a5015e312466d806309a222cc32183ab0e29291626f8458918f05ac05e46a7815e018a228c0110082003c7e48451115a000c000858b10a511464578003000200f442f85770d3e21b43cf8867154e2a9467788a911420104228880503260a1c7a288ab03ba216c40181b90a820bac1d683ab00c6191c2ba44518caa010401f800d00223f1a01ec003000200f4453845110c61c946044451807a229c00180011ac2211445088af19de22a422888b3118e1ca46d1800b1ee21a9c2bd8804918f00f460488a68d4f1acc67788a9000600042f289d910fa3f345224451800600046b0884519de22a438f8451113e3d3435885890016231c7e8445180820ebc38782eb0e2209cc7ba403d8a0200f422888b3000600046b08845114222bc02080b5011e05ac35382ed014a02f43b88a691fbe218c38b8e7c9fc311943564fdf89562d5a73ecd570e211a9e1cb83af1cf6227a228c003000211447b186aa88a31404228803d913239f401e800f001a1a9a228c4d9114205ac22885110002000c4298431002600347b9c58f07dd351613f8f1888a3000c0008d61108a22840b5808f1ee6218c391800b115e010444a881b10461fcc3b98743017a029405382ed072e35141e9836d04fe11427b9c0030002358442288a109563e0443e88810fe61ffc40f800f001a13645ab8cdb0a1a3dcc44c4fd9814a3f627eec6450e293f6e1d0874e9a7b1af469e4fd9872e0bb27ebc7190e213f564578cef1152010434f857d19a6226a7e9c4d308b13ef6020803d019a05dc0a682ec915f000c00082f51f7a22bc6b0884511420bdc7e8cfcd11353f3e17a8cd299b71a4c66d4d61808235827e6c00d0022307e2c88c1e9f9715f46b74fc985aa22727decfc9115a0bd4006801111420c1444d858d1f793f2632a82f5008200fc006801111420c1444d8fc7838e334c7df81ee9f8b123421685c69f87192c27987149f8304dc09c86fc9f7f099c14a4fbd838e07d27abc3b51ead3eee02e80b29f730a1c1b88cd89f6f0f347dac6d11f6729fc3ed4fb18d721b427d7c359114200fc01e8397075e0ed41db83cf0726018c0b58f79114d3eb635a86d284a7097412983cc9d3b14f474e4fab913a010400780111e853ea621184009f4f010400780111f4b0e0c16b4f7589de3dd27d1c4a10d6e1b4a556c72315593e8625084529bab0db46ea4f9f86da0afc115c22b07993e761b781691ecd3e6e10a83569f1708541d883569d7f1acc25084df1d7e3e027c2c37107993df610d83549cbf0dbc72f4f67951e2a6c1e74f4b8c4e325279dc9ed151d3cc62c886ae9cef0dc404784ab1ced1f8655087e09cff179436c4e559e4e1b426cac6250ae933be0098011160a16144514cb186ee3cc2342cd950d09230e26a86bd0dfa11cc1cb80e506a11f463a987d08a3f12cc367437b8ea61f441bd446f8af6395216dc08f19dd01067c588671f1e0004001804110be1a4416d42e7838e15d216dc2db0002000c7b3886a85b73e2c4328adf1cfe22cc16d8c4905ce189423788a71f16219c553800100060aa444f82a1108a3984438874310da21444618cb10a3e002c01f803d11420e3437585d10cbe198413f82851e3239961cd8e6485cf3e2c4338aa70002000c154889f054221147308f7d1132230c01f803d071a2e9c23788a71f1621c43a1886d10a2219c553800100060aa444f82a1108a32c428f800b0082217c45082e7062220141438f3b1c7619a41cc839b1e310b9e237803d001e003417380d9029e1c52173c46f007a003c00682e685b739fc459846f1f16219c55380010006))) (q (q (ReplayFast.packedGroup 6 0x18943b08575038e0bb418f885905661e0a05dc8e7073a238c1cb86f111ce235c18382a90a8e30942bc869505e60bb40e388db063e400c1c18ba681371a3c34a88ff007e1c0431284590ada15d40dc81c711b616a4182828708ba0f4c0f080bb11ad00fe475902d007e150429d88f703aa00ec1ee8a71120601d4037869111d6026c5ef8b948137150447d809b120e14ec61288f70ba2174c5d588fe807f29c429d903511fe00ec1ee807500de00fc23150358a8214ec47b81d511f629c44818b978af2174c5c8c69117292e3e16a80771969271e11783cc8e7b174432c86eb06b20f320f3c2f303ce0bb2310c161079d026e04d853b193d0fd607f8354813714ec310807100ea026c29888f309561cf40448a71120600ec47b83dd07ea11ac43e845314d2219c34b867f0a821b3c2ed88fa8e7b29c4481873d11ae2f544e34b678bb615324e3c62100e201d404d853111e612ac5388c1d12051cf6038809b00de036c05689c6813714ec2a08b6711ee29c4481868911f6026c0ea85db0a9a2874436887f0d3e2e6417a8359171e1cf25b3c07500de00ec5c8462194e2240c363805100aa2e5c485868f203e14ec47b85410c4223ec0ea85db172a2d9c28e84fc958f1a3c5634b978d8e2e5c310c0390076150429d862098ab239c54588e2972f315447f8b61172d40c6029805100aa12ac25088f309d623ba62acc5514e240a648186910af2179468050278bca316e814854a972f01d403986770e0a19f2538cc5514e223fc2a3807500de00ec8134a718a8e01d4037803b14e22e462bb8b9694e340d446f86550a8e40c41e58689007200ec2a0854311f6187404d88a906b229c462d8a1d10fe2e645c88906a06b40c481a854118b723ec0ea8c5aa06b40c44168a7311d611845b140a388c2028a819c16b18c540c681688eaa05f12ac62f502d807614ec1ee807500de0fb2815c0ff0925311603a80730ba2176c6225029943a21fc36750278b122e5a812cb2505952e3e01c85430a760acc0da8541193e23dc1ac807300de00ec81289070dce1bac2e8861d0e461c64338890311ce242c34782fb1ef62e3c46d502586e2239a811cda11a79408646d807300de071c18881f6a03f23ac80f807500de00ec1ee83eca03f01d4037858507e53fce2c38ff2a03b168c80dc3130d5540661c182a3069d405e2e985aea02b085c2e6500d85aa0b44094900ca0270a8c168901186fe0e04024500f854a14fc16a82d10abe1584094841d201b092c024500b8e722122804c35509121732717c2551c5d401e2c88a66a00b1b3c36985eb06d61d32801c287117a297c33050018a7e158a6f2c41f025a012209ecfff098a32fc55183850dc9042e23c8471027a042c6f24fff8dce1b8c1c38aa29ffb277c1c586e69ff707142b74ff98d6e310a7fbc25b0da614141e78a9b0d353fd637d8fc104ae27527f9c58d0c453fc62c58dd28be700d441f85f2939339f44e44fef81223fa456884529aaf02046ab4fed91ae001c00288209fd710cc25488a09fd305a4256850c9fcf1a2c17582ef02ae02ca04fc07d013d2f1e01c8037178d12162e7868d00fa12142264b3985aa01f465a4a4f949e2ce27f2c0650dd61ef41ac88ff079e0f5412a8fe3850a1d3a523c5410c8a15b2000c001148d3c6e0008f1a93ff00044ff4a8780022a1a7a4c0011e9139160008e4495e300045784ea780023a9a72dc0011cb535e60008d789b0f00046c34059800201626bbc0011aed015e0008056802f000400b405b8002016a00cc0010031230600088c08c37000430d4cbf800232fa66ac00119a934660008d18996b000465a4b1180022c42551c0011545281e0008a06948700045214049800201224fcc00113f1277e00089de941300045044e9f811e05ac45180c31d3e1d2400f4fd58c4a16ba7e8c45514d22d6a7e6c12d02420d4a79bcf3710d93f2635e84df0df13f1e4f68d6e9f7b1a4470f4faf881e0ffa7d5c243052935760008d5c9f4f047c0804f7584760862456c00111593d5e000801900b2016c677c6530ae9310630986e49587048408148b39052152a457c6251a5d22b631288c091530b4c16b83190361229e27283a10e01228626c850a913f1c6c371489d86e21b6241ec5411079226e0538459027202f244cc0010032005c14d829d177a200a132c5a100c7116c3544041888200fe2c583ee801f1a44620400d95862922001c5410c923bf2000c003000200340078899062a217c67788a9061a21141888805032622bc7ba40118a8219142ba400f801a22bc67788a90006000444d889d061e0c2c42f88a1100a15f434f88710e8600fc7d3889f00c600440b588a704ca0104459800f0e36002c14385d3079a216c1cb88958c8a1c3a020c265001a226c44e88a1002205940b0803f1f4e227c0318f57115e000c000830f10be33bc454830b100a15f434f88710e8621945308895073a1afc51883cd04ae0a1c4ea87390e6e21242ee862e8023003444d889d114200fc7d3889f00c622bc0018001061e217c67788a9061620142be869f10e21d0c1e783d5073a0a1c45988ad001f00fc44d889d0082003c00882d7115e000c000800d061e217c67788a9061620142be869f10e21d0c31d8faf1ee31c64387403f807e099644d889d0002000c00688af061e217c67788a9061620142be8f3a807f) (ReplayFast.packedGroup 6 0x31b604d807500e619ec33b85fb0e59315604d8d2d11e5301e2fd86e297bf04441e744a5894e129439b4bd980120402378c6fd0282116204dc6f101352f561ba8b4d896a1b4a592c07100de00dc07180e100ee0282564c3150d5d1e0e032848584fe3f8a165c08901b1026e24282cb01361a445a6409b91ae026c5648bd91205026e24288670136134403a80711f1e14d204dc86714fe1e0c48584850136241c03a8071164a14d424b8711075e3152592c7c914fe1e0c485809b120e014c028805509d640c447786b708e63e8c0728359143e31523c1c4850596026c483807500e601c434986b30f0623fc5ea853509a22f7c37c86250cf62c942c5846897bf01d4038848517aa14d426886930596222c3f987ff153e116459288d712062a3c05c845497ab0f2c7c889030d262f6446b4b458c4a28c23c1c09b120e1acc349848511ae01d40388ac912062f64433886514d2298456f8bd511ce2d143498c4f00ca1bf41ce839f0ec21e0c3e64bd591ae1a4c04d89071592240c5ec886515be313c3598a6110ce29fc534848500ea01c40328b571962125c25a84b30e6e14d44ea84d10c561be25a2c4d1144614d2564c48520491d060c08356890b2b24481872911ce1c7c485805100a6015404d89070e8212844778497190e235c60184851d96023c09d88e305522d1404d89070e3e242c394805500a60144765813b11c600dc01c839511fe00fc03a80710ba2179447b8583180e17542af86a511f621ec8048530968b353c70e887c890b2b24481872911fe239c60188db050e026c48388d717aa2d14028805300aa1d0425088ef007e0a841878485180e23dc2f286d111061d0c1e6868d072e2f7a603c583164a1aba242c35909092f7e60382ec97ab0c0c60188da9593235c5ea809b120e235c54788e710e21d0c4378aa110ca2b7c4368851168a1d0425084b3096a321c0328ac90e4223fc61c87370e922f7c053816108b203040a28c99003d30e61b985ed10f12f7e028805300aa23bc275809b120e140401f80650fd6275421a827f17be39a433388db0aee272a5efc62504c21c541e683af18712b2604d8907151e239c4328a610d2a00fc485872b203e11a45648bdf1a9a18946b94ac98d2a321c04d89070e56239c5a28741096612d4032873706e621e42f885e311ee2b2447d4c69811e0b1a627c0a709ca1162510c44b14412f7e032839f074227525d3c44b013a1f940d282d6968b014402980550136241c3a084a111de1acc35c86b51216238c47d84eb16530ebc7ee47419432321c47587410aee1a5c2c789028e83235c03a806f0e822ca448147418e822a3a5a1c5e50af231b246fc4a1089d1cf601f848f0d1a0a8c64944cd8d720d8436842e586e60f3204dc2e500e2133403a872512061c6c393809b09a214c45a182e511ce1c94481805500a60144393871b0136242c5a288df174e1a3c47b88ff0af21a5c4328a610e7a31c447183831d96219c5348b6291bf0b9439289030e361c9c47f890b168a23dc2e8868f0af23402242c03f006e0a84169868d08960272172c2cb204a240c634807500e2133429a82e50dce4094481890b0d1e134424288df0706239c4718a8f0d7e0e745494bc790ca2a3a242d02512062a3c62782ca85cb133437384cd00ea01c429a902512062f7c2e882cb007e40b417282f51702239c46f83050542236c0e38cd30e1615d2172c8f7149e1a4434e8867154a0b940ea854c85cb00fc0298039112a19146978bc7075e073416f82e5038e37440d8848505a940d62c389caa05b2f7c30588ff204a133403a80710a6a0b2c5a1902c986330c41e6502d92060d6434884d1007e235c2348bd50b0a239c547886710ca21c45348adf0e8611642b881c708aa236c05b8c7d850e0f52614c2c914812f7e26686e2974f1334375473d8dee01c4266807509a214c44738b43099a23dc34785790d2e219c55288710e86235c183873d0a952d9666787e4968b01c426680750136134429888e712161a3c47f805300aa2f7c47d86530c4e2d942e886dd174e11ec5a24ba791f61aec43388651066298437d8c71072e30a44718c7d069e07ec2d84b6591f6189c03884cd00ea14c4347805300a201543758ba710ce21945348a6118e2238c1c18b651d952e9e01f8ba70d361a5c81a88de97bf1334746860100e201d4268853111ce242c347803f00a6014401c803717be238c1c683b9073a1afc81686fb11162a7c34d8697206b0c142bb8e8111b540b6150803f00a6014401c86250b9208646e88009199e0bac06880b297bf1334746807100ea1344298805300a201541c18ecb17be313e4338a6916c902ee3c3816e8137239c485868f099a23fc029805100aa026c47b80bb073a238c6278bff11f63a341c18ecb17be219c53486f116c53cd622587e497bf1a3c5ef4c4f92161a3c4458a9f17bf1bc423d88d6899b12ec2664ba7807e0bec34c8f350aee29c655f88da8177242c04d88f711fe02ec46b86f19686407a05dc8e7060e1a3c029805100aa407c293847b10ce21944388aa714c22b7c3a18bff0dfa23ec34186bf1d1a1164471835907060f3c6278eca813723fc2bc868f203e1a5c438874310ca2b7c530886d0f3e151c473809b1686239c1ce88e305520e841cf83970af21a3c34b886515be298434a803f00ca116405280bb0df2)) (q (ReplayFast.packedGroup 6 0x2e0a409c3670da11e0e0dc8a7880772f0401d4503863a07562c886aa8077240c348805100a601546cd88d716f601c40378813120620ac0ea890b0f062c1c473869710ca2b7c04d88f301b2029401d8ecb05f621c43a1886714d21c6447f8547184a116426d85030122293c2e885e71fca14142274503813623cc6cd88d700e22dec037881301b2240c41581d512161e0c58388e70d2e219456f80a508b2136c028805300aa00ec76582fb10e21d0c436885110ce2a9c534871911fe151c61280651146114c73584a9095a1414281827f15963f92409c8e712060154029805100763b2c17d882b0d2e219c553803f0112204c5f9868c90270a6c1548c19058100ee5bd890310561a5c4338a6905422e7401d803f05421a346cd88d712062dec415869710ca2b7c4338aa5013623cc038806f00a6014402a82cf01b2038c0528fd311de3cd4231817b102500ee58381d5121600fc150868d12062dec41587830d2e219c53487190a8e309404d88f300a6014401c805500760b4c37580890c3a114c24c88ef0c8a2fac79a4bb782fa06c25c3c3830dd52dee481882b11ce1a5c4338aa716f6238c6cd88d700a6014402a830d06223b2c45588da96f70bd4481882b03aa242c3c18b0711ce1a5c4328adf10da1e7c4338aa50e3223fc6cd88d700a6014402a830d06220aa41d78ecb11b6064c1438f4503ba23ec0dc82f3014a11642688fdc8fa31f441be4b07960e40a44834b6181120b62583c8ff160e241a592c2170b912c1e5b089030d22322c527c9031a0220ae48181d51216151c5c347839206075448587830aee15e45278b068f07240c3c1890716f6239c5db88db060a1a7c622886714fe1334471882b0d6a23ec0ea8b2512152ede6228d9b11ae0c5c6b7886714fe20ac33f8c0f176d20ae04d882a96f7241c622805300a2015476588e713da2bfa3c1c9030f0623aa592c3af11291e0e02a805300a233fc765878311b62dec47f8547184a1b8c2e88be08f07366c46b831119fe2c943c14feb837e0baa592cd9b11ae00dc59280a1019201ec5c0c1c705dd1e0e02a805300a233fc7658b81013623cc5bd88ff1b36235c0388cf9014a368c43688650d22214456f845909a2136c3c14f9d80fe123a3c1c1d512162e0404d88f316f623fc2a38c250e1a1c444738625072e370c72686611f3a1e0a67fc09b11e62dec47f8547184a366c46b803f00e2014c02880550dc61b9c47385d106b23fac46d831719fe0a84346900919f20b54052819d1e6a1a44477869718163f4a804c2cf177133fe6cd88d7062e01cc0378da310ca2b7c80482cf19fd40260388d9b11ae0c5c04d88f300a6014402a8cf9014a1a4422c8fd309a223bc150873d05aa067479a4feb83aa242c18288bd050e21b443888510e8630c25f0cb8103262f846d14b7b83aa242c5b08b7a960f2c1c47f4c4583aa242c2f28c4511fd3e3e1e783d504aa0a22583c1d51216151c03a80730cf618d45834f0580123c126cdc0b511d62f046cd809b00ea01bc1f6c46707d93c160bd8cb49b37151c01d83dc9a5b2a942a64c99a01618c2409c03f03aa242c40988ff0aea19145c688fa98db15e42e98b94902718ec4094c23832633aa607c18d172907560ea88e6980730f437d473f8d4a0bb20eac73f03aa189401f8f0511d52d96117823507a92ab620484070a251f96116828883ab026c47989030d1e1cfc31287e50d2e21c43a1886f103e219c552806509b2075447f862b155a05ac1838aaf0a22197432b83d507a6045c1d08c991b092ab6475809b11e61364347873f0c4a1f9434b886f103e21b43cf803f00ca3fa47f5856d0aea164c0dc88db060a0a1c22881e114e31cdc3a4801c83ab240c80f868f0e7e18943f286ed16c2240c03a80730cee31b42e881d517291f9601f85770afa29c239fc03f0fca15dc39f89030afa272c46d473f8fca15dc60188db11d615ec47f805500a601445b28ecb181e0c5446b809b11e613647b2808f0956241c6118aad0c661cfa607c09b11e6136435588b10e46235c48384ab1ec92d9604d88f309b20c3c35588b10e46235c483816b0956318c5da47e58d26026c47986ed0a8e014c02880550fca0e5c1ce88e31a5a240c34b886514c2366c26c8c0f176a13f464780a5120e23bc612848f01fe2d926cdc09b11e6014c028805509b2303c64780a511de333c79a4d2d813623cc3f2839d11c60aa41cb854700a6014402a8d2d11161fcc3ff8cdb014a2a341768ecb062a2d8a696c2a9007e1a34154809b11e600fc02980510072015426c8bb50df2241c35e86bb11de23ec79a82172032300c0e681b7031531561508d9a8fcb026c47987e511b6300c48186971a5a21923f2c09b11e631544458889153e29fc7c889030fca241c7c78fe3895628027c7c5e511fe16246454d3b8bb62e642a68359193f063416847e58a8e074462a888b153e3e4448186ed1f1e22443a1888d10a2327c01f805300a2015434687e511c63f8c1ac83831d9634ec17b8dd711fd3f8e37386eb0e46174466888fe9f230c1452c47e580a2014c3768321077207447c88f8f151a0c3c04082eb039a1f927c8c09b004d3e3e04d82a90542009c4714e1d8bd21d3269dc07500e6308c2c48723155a18cc33e81d511f617445fa8c949a5b29846964c9984621532649cf350d19321e3138d3b19a1) (ReplayFast.packedGroup 6 0x3ff480a8d9112ce225401b8b950dca0e0c7fe90151b22259c1c48f1b082219148105025806e001c0028802a043171c81085ca972b00dc7fe90151b9e2e543708f1b0822283e2a08a0ea043151480fc26d04312e5601b86c51ffa405472283210dca17ec80f812b14aa26342e8867f05420b5c169818d06160c3c49789930afe2e5280fc9610d8a264280ac037097e130478d8e449ffb00dc7fe86e2a01700dc1c18e450dce04ac1694ee38d121a1c0ac8ee2a013194438a4c8b82a2322a7f2cd7312853e4e2ea894a9ef716042b74f75894228027b5c5850add3d3601f85749e8b03dc1aa4f35841e1722799c2670ced3c0653088da9dcb0dcc14283cc9dab00842334af38c821c3234ecaf30d393b060ab80869d7f108c76a4e7782a203ec72fcccf00ad397642886609cb708e41494e559d9e143271bcc7115d21332718c1c103e937565308c709ba3073c2b74d9b8f9a22243814c3b8d6a30ec5a04d85848e0d3a6bdc4cd1aeb2ba447f4d638822100269ece310d9d34ae4ae81931251340624a848d0242040267fc043099d324e4b085e512b9322e03f810093ff00dc00289fe98eb12ac250898a98c3315c24a848d0242105c2674c57884610342234c518722125424681210836133a627c1c305d5231e04782f9118d31160948394981f0ed46074c258c961c32607c64d0e1d2fde01b8007000a218a5e4c3f107e610541ee4bbb832636aa5d3c273007700dc01d422983a208a25cec5d31cb904ee376813a89ef0acc27b4b83860a3182265c037023a0122263c4c7008a132a5b1c2f71ed508a637682289567179466c4a6d8d723e4a09dc2b3027513de37684f685b70a7416d4a458d263afa4f8c2a91c6d242e17f8f7a82db01a40b649078d1e1be2481c693189d23fe35f8f0091f70be473b48f785ee3752161c57b058523ce35c8f3291d71b1477248e7885a35d2409c6b91025236e3498d3c91af1a4c52248a380da3aea415c69108b11a6e2a18d7a8797151480a42b9855227c20ecc26b1ba1026e0be8f7480eb15046284071916621f2037c037000e0014435406580fe3d3202ac037000a001c460405382b20bca028c1c7127100fe01b8ab28077001c72d403999b6270201bc8eb007623dc2c288e700aa014c02880711d9600dc17d82f912062e7446b4037807e242c475807500de00e4349803707e500fe0ec89031056241c38b806480730764481805500a601440388ecb173a235c0478bf6806f026c47988e7007623dc415890703b2240c63a88ff00aa014c02880711d962e7446b83cb007e00e401b8a6115be019438b86a51216358c26c8d2b19b63d9447d80a509322e0c74688ef0abe0e345198adb05720bba032c09b11e6239c01d88f71056241c0ec890318ea23fc02a805300a201c47658b9d11ae023c1e580650d561b9c189835911b60b1c1438aa716c50ae60bd8f3483b30154029805103b2219c534803f1792026c479844f0932228c477406580aa014c02880711d9600ec47b803f031a157c5d388ff14da019434082bd05722eec34d89029777026c47988e7173a2eec46b88db050e2d1c5b1c7db110d29b602a805300a201c476587c3154e29cc43381d912062e745b141d980aa014c02880711d962bfc4734065807623dc01f818d0abe2e0c47d8ba711fe174403289030d221a6a032c05500a601440388ecb11ce397c04d88f3031a01945ce8bbb11ae236c0b5808f1baa0a1c5a387710fb6213405e80c31dee05040ec8e6d13ee18a46c2469b8d36286401f805500a6014404d88f3093223bc5e488a38d1a331479a47778eee1fe2415c8a30ba200fc01d88f70abe063453688d7173a240c4159020973b23ac01d88f716f70c546e54a6d91ce0154029805100e23b2c1b8809b11e60be404782c714da3f7a415cb7b10ce29a44154b7b80aa014c02880711d961cf617f8a8e80e7288c746407196f6239c01d88f711d61614039809b054223ac03a806f00e20c3423383f280e3240c547886714d2288c4328adf0d2200ec47b807100de303c5ce81a50e7a11640528f3901b1303e481809b11e62a3c437881f007623dc46b8c1902d62f846074073854200ec47b88eb013623cc1e5859b00e60c3c35588db1b96235c0b58c19181e206c41187f30ffe1d0c415890718ea1c5c47f890b050e336c7ec8ef6983300240d28cb4981f026c479803f00a6014402a873d0a1a126464988ee97e70abc3464be1892e30725e0c2fb06e2330459a473d813623cc029805100aa134426988ef1e6a1cf25c1c03b11ee17443008b8297730aa41d782ea974f00ec47b85d10c162e0e451890684b712ac500868f04b529e660b8bb491c721f476088809147228c5e0809b11e629e447184ab006e00ec47b803f00a6014402a86cf19da1b6433f88ef06b22ee45c1890306362e9c3464b8386b2026c47984ab007623dc01f8c1301122e0c16b4bb9807623dc01f8bb897832dec53c4bb985a22e0e0d28c9296f7239c01d88f716f6240c18288db03562ee25bdc2f511ce00ec47b807311b60c0c46b8dcb11d529e6415805500a60144765809b11e612ac3f9887d14f12c1e5ac86ce94f3227447348e394f2315c4714a7980aa014c02882a11d96026c47984ab0d722cb44094a4f8d720d9c72a48a390fa1fcc415c09b151223ca039c03b11ee1674039806f0356))))) (q (q (q (ReplayFast.packedGroup 6 0x267a883c5590a7e0abc1ec9107081e12441a585690315442e26c899e95f32be437e4ceba2421a1c675842d17d5442639886e299d7442c1c883db07ba011c1f291210d0e0f2c20a82af0aee444c248910906960d0431285930ad2062c0c681b719d6446e395852e99d733ac4dc89c1137a26cc4d5869318d933ae1cb88d119d6446c4688d65224e1a4c88e51279aca153c892c4d91331446e4168a1d154a29cc43f884d089e446c32f8ea3095619fc71f896c99d726ec3498ceaa24712ac4cc511d99d6447488dc455089e022425582d305ea446a675c9a719d626da890c54317e5447e4dc89c1137a26cc56389aaa23b1fbc3fa8a61143a359435986fca23312ac88c511b9332266c4e4899ea2332cfc59889b0a22f163c1ed511589562cc2889d11107ee41aa888c49106821baa885d10b09e62ae427987070b0a441e1ec840f220d442e279910b1571443e4eb910d8d9e12ac4b6510b89e61c1c1c8910987ba441e20a842ea20b0e1c024510387c210541ec48ad915a189c03a5101906616c27a2d0111e8943fe0ab815106ad43f61588356a17f001c85f4c41871231027d2c2a31f49422e84582d69c63067471850fb8b32412a87cc68905a943de29d858721eb067c52047d5834e0b621d4c7d5075143ce2ba85730a7616a2878c53b0b0e15ba877c3051bad43b61c883ee9c0f14ec70350eb815a0c7a874c3b709e21c52873c2ab039a333c17580af063d395e79f85d31cad43960aa82a906ae346c11e821aa1c707ec1548356a1c324c42bf899ca1bf006417950dd8556015a86dc49916ad3dc63218f70a1b31ecc7c750d783860bc286ac3112195434e2c990cca1a313bc7cb50cf876e02c417950cd8c9e15ca865c3b7219302bc17850c786e20f3a860d0bd218143165d38570a06b14ec81a50c38bca1b3a860c15b085a09d485fc00510b942f6216815b04ea001a754c1651d5142ee324864713fd42e631e863f13fd42de33d8673048a0a4a85ac78f0ea142ce15090b18616334a857c28719b142b61ac82d2a1570a841858b809cbb175472e50a986be3c62848c57f212241d2769c3611da61f6c53f8a5ca14f04ac04e429583ee07d41208294a14b192c38a50a385420c2c62750a192fe261c5cc8980a13f150c00b509d996a027402181b0a137069416a5099839e0ed417550978c9e19444ff50958e661c32849c1ad201a158a848ca9b0d3d423e46980df01b214ac231508d927a254c53589aca1170a9c152885c8dc318b43ac43c78dc20f1a844c09905a5318e1c18b87078f0b4c04c8aa28777136435984ab21121b4c1dd8a8f10ca21bc530881f185a2af21ddc4d907760f1c6318abca11312ac35984d910fa21dc4408a9f14c2207c5478abd07861432843c48f091a03dc1fd80489db30dc435987dd10fa222c7c283cf1a9e2cd41178ff502223b62842c30702d63d9a841c6870b9e224c0ec5081862a0c4c0114d17870a345a83fc30b0542403283ec91d060e25c283dc6c30d82256283cc3b5201141de0b983b7015e057283ac2871ded233637386e30d1f184478d43299116222441987ad065216c2252c68f10ce219453f8a611cb212941d288f30d8a23343ac9004894b21945308e5910ce29fc47986c50dfa138c3ac89d5094a4012839c213000d41c60c0821d1afa15d2837c35502a6040a836c78b02dd41ae3759069870e0e1402450678dce1b8c1c38a86827b1c9c09e4c599732176c62c50658d0e193c2ba4c8189de3202590cb211461271e11a89c6845708c4115506384160d3a830ca6318e1417e387871104de10b4002505d8696407a52ec46d119629726f2c9ab0afa24ea01bc0371bc9403601b900ca02700dc809413d806e04f27ffc0371ffd403e01b900e800300dc0004f1b806e3c6a543c037150d3d2601b8f489c8b00dc7224af1806e2bc2753c0371d4d35e601b8d789b0f00dc6c34d77806e35da003c037000d001601b80048c3700dc30d4cbf806e32fa66ac03719a9346601b8d18962300dc5884aa3806e2a8a503c037140d290e01b8a42804700dc0114025806e0092024c037009127e601b89f893bf00dc4ef4a09806e282282dc23506f52b0e1aa834f02a62b0a82cc58b0c7a15ca82bc03b0ae541562fd85ca914b1a0445250538a86217a828c0371e361b94827c24905ad3ad601b8eb4994b00dc27984f5194941363878ba705e5412e01b81ab1d02158420e900ca09334cc46d5011806e4042823c247208b04b41c950438496092416c4d1189562cfa3bac6910d2e21bc40f886514c2219c53f84d909562ed43598d110a1a1dd437e8fc104c205b2820c4ab168140fe2a18804a07b00dc2c783ef07d61184011503b806e277c2e45039806e0e1c1c283410092281c1fd84909d6f00dc75b503787620d3c13787149a37056c68d50318d2233aa816c2ad001229341878077116d40a6805844b10c61acc42e500b972a270435b8996972b1acc35e89948b7b26e435989ba83d700dc7fe90290c021b844ef8609024204ac5ca82a320160d5416b85bd0b76085c0d881e503d615ba5cacffd202a357c01b8b951ffa40546c889672052277c262902d00c2017432684f90e1940b65ca8ffd202a36444b3902d0e1e1c340ad90250a82239a816cb951ffa40546c8864512cd08662e685c704de08626afcc731abd40a65ca86e50706) (q (ReplayFast.packedGroup 6 0x8241f490c10aaa458c8d38ceb10a544de1f490c1041244dc2c2919ea347298c6a6516ba0220b5a860c20907d233ac1cb839122aa40ac89b805923461c2c86091ab22d6173419f86eaa35713442bb83db00b6218c359858f1d6a1a448d551a38b8e172c343834b092544de24684910d0e0d2c2e64d3f800a214a104c3e9041215548b18ceb0aee34fc0ad88e71e56166c89b8bf723461b8a89bc15b000a3ad4348902509a20e5c35c91ab1a23001475a869109d6344269fc3e9041215548b18ceb072e15dc79583e507c6167c1eb859b0b2e46bc69f880510be002c34891ad1d1a0d6478d886b226e46c654d90ee9a7f112c69f8004a35f054c02b844b091d46b61cb886300b6200c402885f0d2e2cfc43884ab0e8637ac298815f10d60d8418283ce9e57467c79583d884130fa46758208a3471c241dc42098722455410491a322d2123421683dd008e40828d1c391118a124c1ee86871e57011c10c420984ea082481043e999d60fa48d18f2aa357217c57c885ca35328848be848ca34716148d151a7800a10a481551a5a23a27028d1d19f10a640ae225902aa2a7258c4d889bd136e454c4a751a18ca60152757ceaf12a5467e20783d8a33b25944e089bd127625443488228a337258c4df813b129d34466888deaa32725944e0813b12a13cae8c98f2b077209c413a83e90aaa15d28ccc95f0baa25828cbc9b50baa26ea88ac44b10c6216c430911500153cae79583e90aaa1c2c8c984f31e9946561b08968a327017c6a59154a3230a741ad8338a31f1a448894f2b87d215642aa8ceb076e463c345844b0032005400b917d05de124429c8101008a047c08d83d91e560b5c1f2859f01b60c7a8c7c68d091e1234041917d80b6352a8accd2b127d44f63498988a22321b443f8697099a25d25b1c37116c52d4e4af895d12c627244b04afd862e0b4a1f4cceb07220fa45a991110dc61c2457e872522f92bf61f4839116a644f46758577231e4444371870909a2455439884e922e6456457e518f87d20e445a991110dc61c24675872722f909360d9824ca31b1aec4c0517d872245f42258d5ca2fb124c07f8d5c96a744f41f48ceb16a5453e002800a96a7445c5a9513985521a325a9c3af22ba0e448aa83970aee2d4c8a784d1227242fc8acc0051d6a216c4048ac70015453e1548a21002e217c00c885b1012002c8b9911f85de0bd44e44b53a2ba15dc5a984d1227200140378eb507b61a442d2911f060a3ada5a9c5771442218c42f885b101245cc34b8a0316a544f61f4839119d6461424980ff00b1447e8ae915922fa1bf44458a9f0d3244f21f4c39122aa33ac1f4914f07720e448aa918d118a447c248514f872245542bb83b907224634462914ea31b13cc8c5c48d22d3112c02d514fa27e12440028bf709d637ac42d880909562c8c5a948c5800a23141ee513989a213a48b991390dfa222c4448a9f14fe1a5c4d489b1137a41044cf43e987b6163c02e839119d6461424983e9091a447c29c83db09a2099c138827500c20f7c1cb914f22d12dc64d88b71136d2bf64df8afd22ed45a68c485770b2615d434483dd0dd632ec45b82f522d146268c486bf0d76257a8c4c9670d8626d28b4d17322b245a48bbc9ad136a26ec5c689bea2e71a4434989bea29f19e439384fca23f1c2437143e999d644cc1f4453980f2453a1f4d185076a01741ed80610b1e461c1c8849307b60fa41f2848d09a20f7c1cb85770e56447c27e8539023605d40808c8b00f2037c18691730d2645da8c3cd7112ca1b0c4d95113a22626f28c2c44b00b1460e4d589b316e226e28c0c8d10da145fe02e806109f945f66b289c0a2f725944a88977115624ea1efc3e3082a0f7a8bcc045008e0e4a8bbc8d122e61bf44458889105229fc2a586d122eb25bc1b88948a2e726b44a989bb12f235944e889d8a2db0eac0034cd98baa33628b0c28712dd454e2ea8812a28723448b689aa99d733ac8a991610a7e15648b9800701fa056c2488d4b07f6450a8b9c2af04e245c6108818aa2df0ec41d98006a2db26cc2e989b8a2d71a1c3758341092544d634889c1135a44d48b351698dfa222c54f8697136e26a449c89b1173a25d28aed10722b9459e49e8f9112f1454e67591530b0a45828b2cd590d7e25928b1c27504da17228b0cceb07224554003915f84ea1a6a8aed13b1381456e2668978a2b3209450e8a6110da1bf434c89bea2af1d0c83a515387b60f6429f8559008a103c8a9915582b6054c24851538012001c01f810104da124c345818aa2a30edc1da8006a29f04740804ad7853a2b5a8a6c0df01c2048c050514992c225cc4a6899d1cf6247a8a0cb4f123d33ae8a08ceb2291452e0138956a28f0aac8a351498556156429f80611a6216148a3c1cd07b2062c023821ca28b040402291438b0a0f628a0cceb00be0e4400483dd008a04042488493085a1a1c5f5513f89e6124289ec9b113522d4c4de513b8d661aec4d95139937e27043488697226b280c6b24ceb99d6160489a51379b261a7a89acceb2267162c1ed51318d22308a3bac3bb0ee9242e348890aa25f0c64168512d938213644d05129937613644ce4ceb99d6160c894512b9c2a41d2894d11719d5441e35986b5136933ae6759107085a449e29f8beaa227444c4db510799d61614883511d9512268a889c9b1222a) (ReplayFast.packedGroup 6 0x3e044aa521b8da646b449f8b3512a945168d69145127d486605789fe9d731b4c3678cb30baa258454589728f530a845f3844b237d0cf61f1833d1d721ea437585850412161c2c083590ab215542bb919f07b2011465d91732432258c4d889bf136e24e44ba8627050e0e7463888910e860f3417a82a105da2e7c17581cd1acd48668b989571842262434b886514c225a42258c7111fe189426888c10922322c66747a987c616043d440c785d6031c1794f099e12255a90bc11107a948564d98a89133534fe0038d3ea3bb00ec4ff82f0a1bb175433047a987c6161c3d45071889647723d4ceb9067a0f8c10485550ab21ea483890dca427258409d894ca423257c09d894aa41f01fc00b4f939f26253286ed1730aee1cac90791130d2e219c86e8a6913722a244ce520f87b21054022919f241e322c24884e92342073c87991330925483e90791a109d233ac297853505da035c234520f999e073c02c82ad05e51ea61f185810f5148364b284ab12b51ea675c833d07c608243d4514782b2451a885d10b137d43768c3886710ca29fc53090dd22cb259c4e08979232e13328a3c151092143768f4862716f91ea686e805f1a9601748c385590aaa15dc2c2914700ae03ec058849105da134427682f522e6444c34f898910ce21945348a610f5247a447f8bff12c12df65be8c7112ca2ed44ad4fc589da12440a485349e570ff47e24eb9a0e20f8c2aa82091a62467c7958eb90b9a0aac667916502b21242905c4d912b548264a982fb12f1481e037902511fe42fa8fec1cd0031478e150830b05a141c62c283e297630ff4274848c8f5325dc544896c867b0f8c2aa820917621bac19e87a920e2397c08f8c790d19397e247849309e6352a19ec3e317621b8c37585550412112c19e91e31f4e397c8fb51dd8d160bcc01d91dd003147de38a91f30921478e1f1855504123f0c2c28eb8867b0f8c104833c97630f8c1048bb1067b13d47ee907086730cf419c8259040941c627a805f0ab215546a5848d0d16112c38a80570b0a15a41ec818b008e41c28a2c37112a92ec61f18209176247ec225868b0ab215542bb914509e634440038d7d0d35477634581c905e54516225871523e6451424851338d1635f48c24bb197620f8a85acdaf11e13ae68cf8f2b240a001a688c4f31a22218a5d8c5550b0a467c1ec868d0926011463c454fa16a065a08acbb1022a2cfa1f1c54f161a0f8c22583df07220f7402283db07ca3ae48fb8057226644241c8820909ea12440a88ccea3ab19848b0d16112653ae62a783e307222c3422583dd008a040424886eb04123ae42748cbb08961a1c4628ba723d53ae62a78b0d0dc644cc398854f07c60e44586844b07ba011408084910dc61a1c72fc4f30e0a231602a869b11810f8e2a78b0d226623147708e3307ca0f8c3718e5f0e6213b475c848e9cbf2c344628ee100be352c3d4c20923f51a663d48698918b397c4624d6780ee005a462cb0d0412477446284e91a96124c8f183dc918b23142a78b0d22664422462cb0d23ba44cc10484f31a96124c1ee83db118a011402385930ca231e414c869b23a9153e89982091ace47f4343844b161a0f741ed83df0722011402383e50b8e173410c8181240e153c8fbc4ed23ed153e34585770c8a164c2a791eb22ca1242903c10120e610b424852058b8e09bc2e6520392a22d3c491520192c231344a650dd855a43728ffc5e5102547f672f8d66a3f73f742a08d31112a13d438280110b9209ac02a454fa33a45cc013919b12ba24a48ac893f12c2324c2a782ff140622f272fc5411a622c341ee8391008e173477090730431359e89982091ace2c341ee83db0722011402385931cbd47de24885310292040259ed1431679397e225868b0d0e15dc72f91f709d613b427491a1230a1a6c0e58d7d23d606da8fbd14323ed397e2488c8b1cbe04028fcd1430722123427591f7a226463c8fb8b22a3c701148f14b3da2262cf48fbc69710ce2a948c1854b2245359e1048d66a3eb0a9451551f38856352a8f1cc8b23c547c63488c8c9acf2c341ee8391008a12342498ee11ace01fc8f1cc7923c508362a2820d0b9945960a880fb05e6060402b50eb85e60bac875801696fb25e44b6916516f947be24691e5092547b629c82d6a3d71a2c17982eb061a355a8f4c99b23b62af28f3c2ed05d6005c0e489fea3cb055429c51e38d1a159c17951e1839e0bca8efc3e507c614ba8eec391091937166e2895c9aab35544b251db92be0e744b851d9832625428ebc0050201475610f82770ace1a328e9d1ab0da62d0465950c189d210ba569cad300b53df64b885d512e52dc61d582a91ef92c8e59190c1167e2dc28e8c20f0b99473e3598b42a2d70a8c8b551cda3722c328e5c15713fd47265418d6ea38f009c4b351c59346254c4bc8f651249470e25e80489a23016468851c1989a253462f894aa37f0b5c168830d013946f6095812d05ad46ee1858b9ea26f317c4af4209a26e08248dcc585161d46de18682d08d3b1a742275091860e42428dac30d173d46ce0ab815300ae0ab404351ad86ce0d844a051ab92ba2a2c4b74ceb85560ab402d4b3da3562cf48a18ceaa35726a44de9027136d44de5868208a1832cfc4d44ceb954a29fc367918287d33a341c28387067e012420785cc841343042c2913702b6))) (q (q (ReplayFast.packedGroup 6 0x30541aa826d043547661238352a39f14fc00b51cd90fa20a42a5897ea31f25d41b8894ea26b1a2c2408ec4a23f26d44a58f8112e10cf68b582a304760cf288dc36112cd44664a387f71231445e91691c6a20708f413b49f5870a27d2066d1cd0199430618a9226a0c71a4c0134f63885a194a719c4ab133515568a1888b111220a453f854b1356269c4d28949222a25ba1a6cfa723d90d164a589711336231c48e433da0220d3a104c3df1355034e212842d0cf10336066833d069a082406991a9146628aa069c33d041203341a68e4309260d140698a2b0aa9344638e8cac84130d3406980cd067a082471991a91a220abc8314e339c863b842aa82af03060d3c1088189158e001a2aace4320563d8a1a6c33d01a603342aa8e33092615042e6834d0d1938ce2c78e3299c70abc6714e4b868e1732646c2af19193446246848f081e03dc0244cf181fa0d5a4e6c2b10d19034e06680d3067a20162a0913881a7033419e80d30aee15544e6858b0b1a38cc8159121100921162ed897e900b217c42288092262201259ecbff0c4e33c2563c42d0ae927362aa80cd067a034c2bb83dd07b60e4402385932056124c770848d036e13444e68ac7167a34261578d08967b13a48848b3c9a13150c0e44ac790be2024005885b158e21724e6c57709e6342434489cc9a1334242a191710ad22312684c85f0032005c404800b10b61a4488f4c818416062a2aac33d019a155489c4c23855e3d5a4e6c68d068a0abc3758d10819b156406646978896214a2acc583222d0f9642f88451012308c40243dfa3b224ea066c0cd07ba011c1c883df07b6112c345833d01a608242c58593036e0f94375855922121a5c1e5801921d51a5e91c844b0d0e3d5c91984e9226915661ee804701a60f6c2c981b70b160e442258687067a08248fd8d09108a2024460800b100a216c43586251cad0f9606683dd008e034c1ed8593036e162c1f2839107be112c19e82090aee15648b989cd0796217c422880910c6002c40286970bca392c43349cd88961a2c3438f57139a48cc2bb8b3d09d2446a2acc0cd01a60f7402383db0b2606dc2c5839108960cf4104857723f61564684886110c6002c8c79118819b112c8e783e5019a214a2acc68b190103368608581067a473c1f2919f08c648e48818559089608241e58d09246e118c27484690e5614d40668ccea3cf26e431389c0a39f112c2c28853218216141ec8415233e16042ac868b067a08241e58d09246a473a8efcb4f1249473e8ae85772226463c34b886714d248544c491cf0c4e488459f51cf8d2e219453086f922fb13644be5135885e1a2c3438569085a062c1a384909a131a2c34391cf1a12060c8329170a183112c2c28853067a1bac2c283d9082a467c2c0855908961a2c3438209079634248849239246e13a42488347031615a48604d098d161a1c68483570316121c2b48714a22b0dc468541bd8d161a1c0de4cd9935e25c463e8934991b085c1ab40d792de176c4b840d585461a32069d1cd04120cf48be82a30aee2e1c815911507ca440c1ed83d90aaa156402385830b02161c2318469247203541ac8c8d1902457439580d310ba2014005886310d6216c143862719b1034e15180d30a6a13a491e40d381a6035c84d4c8da05634c41e585c70b9a217c32283470d2212442688c8c81ab0b5c06a82d0837b001c0de9170a22b44541ed858f2269473e07e84f523ed44d688a83db067a08248be902b170e162c89a91df239e0f2c2bb8b3da2ba45cc59e49cd8a86017c02e80fd0ca627341ab51cf90be2024005886310c2217434884ab239d477e88a83db0b160cf45c3859307ba011c104917d054615dc8fd91f90d0e48c289ad11507b6164c2c5833d170e08248be902b054615dc91c91e72476164c2c585770e5644d48ef84e9247a201442d880900162e74435523d8546150c003821106ae121c346523b87ba011c64051e7867a08248be923920560a8c69883cb0032479a0e4c007039245c28f3d1e705e60c349135135a26a26fa91cc0fd09da124288ac583222934261a3821123ee44fc684522fa30a086a88ac5590aaa0cf4104917d20562e1c1518e510b0a161c1ec8047082a48c491a922f054645f42aa85870b0a0f64023923124721a341519115090e0d5c0c091eaa4731614815855907b2011420a8555091a124488a80fd246e10bc151856903160d1c8df52378ab21554919522f8b0a48ba91ac5591ca21cac2c38555067a40ac2bb852f1f8a45cc26884e9191a48cc3465171a2e2001a919c8c522664682646c5c7240a189475b8bf700de3ad464690bea46315dc3468c810e66225438787111ec244543278d0989ea001a640d02b09d632042488fdd0e2a402407e8625000e3adc5fb806f10b6002c10d82870d6a1754684834ea45f0f2c4294c8d8d660c14646517d8546103c1c890110ab20d3c60a916b01fe132c107820b22f905fe0bf90f8a45b009c908921312ba24a449f89550c4e395a915c13b1291488e0e782ea867b0cf49119116a453017c29c5227a28e02ca912c2a1061e2e7c346817f82fe22da911c583067948864dc84ab133946e618a82ec9e9f0b5c168831b013931e634584931dc231e23d4c71f1e9d0f8e1c487a8867b0cf48dc83e29aeb35d4545521f95162ba4638521d9ab21b4c8d68967127e) (ReplayFast.packedGroup 6 0x25d2995c53d0c021574995855ea6a314f4300924d0abd4d3e3438a409a3f1b7468f8f1aa69b4c7c247534b882618729a4c39d2291108e25d8fc517c61b8c1258cbb08460e329a3c67d1a6a110a9a2c2c11e5a1eea98bc97912a627044b389a3262e24929a1c4130ab94d060d591e2a01f06948074e5589b2395299fc41b0ab94cf6626933b95822d5a99cc007000a116c42946b188be1ac2564c45f15914cde8cf8ef88d630c743584f25873a3c9299ac2410cf939ee1ad829d02d6023c17c8e7b14fa3a5c1cd8399154e1f6c1ea89d5050a38f2999c09505a54cc617c87f6a65f1e8c42b532d834a2902995d19f2653481404d85cc9b970c6c6e5532782a6358a992c30f0d553c961b0829d1e4931f61ad829d05ea05ac04782c1154e0c4c3ed8c7d12754c8e15e84529e4b0be40478f251db14b6e98f82d305aa45e496d5321848e01227f3c2a108963f9c97e8cb4a63f01e408e809ca63b0c74357531b85364c661a482d2a62f0a7447d5315a4364c4e5608fdea623107c20b867ca60b24c473d890ca5a724dc4b0894d12e64b4c17b829d26094be64a485d31295108e08f8125194612442118534a2fb3a9c97c8f1aa08725bc4ae8949135a266448d839d1cf5398e4ab917d1cc53f1639284bb17c61b8c78d841308323f1495f407b8492410c03d82d0a61f336c4cd468f8d1e1b9a03dc07b01394c360c982f700194c2e4b289c11342248c4bb89512613355473d52bda57a248a983c41f0c454c1673c891e89f714fc27d5303800e453a222c423081a111260cc2a518314c066b388b6a4d7001493552ff831a2e8a683c9a7134a26648918d0716e52ff622f8bfca5fb05ec00c4d3b954a29fc69d52fb87ee2fea97cc615097e1b8a97bc3b71bd511fe2eb874c841b281c23f860904194bd61cb8714a5e727944254d3d895634f28ebd09521d2475c38a52f18c2e068c2b152ef92c224a459d8954a5db1a4479652eb92962dfc4b852e99262249c49588c712194b9e2158400a5cb2a1c3758563048e0e32971c99b02d62472970c1ab23752d4e3488b52a5bf1a4459152dd9e5a2532636c69112ba31b44b052db848e047c02452d98d221f3296bc5e70a954b5650386df034e478a969c97306b62532968c9af126a39a44b852cf861a02ca8e0cf490b7212f48e052cd872e43ba965c37121dd480653483489a73192c69c51c181e2124264bc07f192e1254208848ea26f470489b9200a5930ff444952b38e2209d495948bf87fa22fa963c9f9047a0e4a962c14d02ae0382961d1ab0d9e1b4c64985e506c225ca7acc005000e3d6440449fb87f627ea960c961099a25ca95fc045083e2fea95ecb5712a14aee1d9805724ef112c93b52b9882212526b1c48f1ac6125295bc3050d2238ec7328e82a4831ae492051d7876a3ad2719ce3313652f0e8eb8bc2a56b0ed438752b3876e2fda958c96f099a2572820d18723a648348918e330bb61334820896c9f630ec46c38058953b46b47d8428981da2a7414443ed80460fb2941d23725054abe3488577167d4a0e9418986a55b25b4545895aa0bb1c2482e8494a55704d40b752a993be1304953ca090dcd4a9610783f49cc71afc73152a383f628f2950c99b09b222844538fe90e020e7c78c529f93be1baa57ecafd0dd54a761c18b8715fb2bf404c89dea02b40547fe4811806a204425b529b842e062a257c4af14014a662a2818a8247048c09282d299030abc6405297855e0d5294ac2630cf109b6136835097f712345fd8490978b2f14432529380120272948c35b05f60f32947c95b053a251a946c06d00d2144a7f5c2ab1fd54a2e49f88ff12814a264a5836712bd4a1e2f883691a094a16367881324192d860c68b60a507255c5458968a5030fec1e5527f87f604ac02451fb89562182760c2b123f63b04002527d9e8a0fec2e64f4585463d14024527b9e361b9a93cc08d0179361e2a282af1b0d49de15891faa4eb1acc43e8ed91fb70e7c7ed5273875a0eac75a5271803a078a937c2a320224992936c06900d60f4a935c00710113ade0028eb6a20b499468b9104a4d33c6c37552678fd210da932c351069e03dc92d4ded8d7e37b2931ce851a9a095412e81dca4c317c41b98d04a4bf1acc26e89d50e6e12c41ba86d2a4bb10242a5525b841e01225efc8710e86219c53f837517be1b4a172ca07210d0a0614082e4969b0de45a64bb784762eda7edcbd51fb5496625a81130da5495e2f7854a82930dbc1e7411b8292046c0ba525583262d9a929c833145d342e05282ee865322241948d0a9cbb31c41438e5d1119424e0239092a4a341fc8bc91e2a49f0c14183890ca49b49340d68a071d19493612386010a7a069478d83fb0431492e02f84ed194548ee91d8888a49320dc4465247896a12cc3a650af86c242ba922c0ad002d490e04c82d894932a9c53f881314921744514524186ce0a7419b523f85fe0c24487523d8b7e0d5291dc8330b5d48de9198986a46b10048155233895625f28d3d1a714412bce2798af2a46321ec2e4522d870a281a8b6c3ad22d90fd615883f4a42b2e1c0d68a06a3f703fc5108ec506a212548e1812d0822133a8fcc0cd0ac5342e53f8d0aa3b321ec8ec81ae9d6b001475a51f78d160d5a77ec6391df9340e8b18d02a38712e48e14d859b0a06ba67fc04719fd46fe8de91bea3db)) (q (ReplayFast.packedGroup 6 0x6f493b83530ae2073402d4353837a1cbc93b83531cde160c29d90710ada017491c865286a7160c29d93ef148106f62c1853b037a15c49a783531c0e109c8c590f7207a28841eb805b20d2060a8c5c53b1a4607048c543538a7643dc1a9534f885615b287bca07226a44e21a9ca21091a4bf49a741bd8b0614ec87b81bd27e248541a953f18b0614ec9f893f5940e44d49f9cc230d194fc69a180f7150e157499b86ea86a74aa43008e9127e21b7c43d83530b9906f629d8d2327e24d0c07e80f723422a1c0de855d17e646a29f8c6011d1a157499bc3d720d143de2c1853b21ee4fcc9f89215266d4fce2c1853b097e281c1ec93cea7e314ec510934301ee2a1c2af93efa5fa15c29a1c4911946103c9a153378c023a4499b855ca1ef160c29d90f71a4628849f6c0190ae14fae1d983b117794fa603282ec8d631ca42d186b0989f0c4c62753e7a63e0d529f2c9c1135626e44bb893b190e26ca9ecd3d904d906f602e8061230a067c0de53e394d2480a9f0c007000a01bc005911510b548be8e18401245d4f7e02c8acd85622b32917c211068e48bc24953dd8d661bf45748d04a7b7085466a53d987ea0abc02c4c038d66300a9ebc2930472090c1a751f7a1be47dc24750df9442084402c5071a4ee437c0599070a7ab13b42748d3ea7a714f41078f490b99473e9e7855d08260122843d1c3210d437e5f982a92272473c86f53d19f820f3a9e7c5610492157291cc0fd24ee323402b41758e4a12ec5f1922d070e41a420c8a350a6a14bc91c845f02e94f3647c874ea79723d43a7461f883e187a9e4c3b923b94f1e14781c303ed4f1634482f297e714fc5f9426d84da0d529e1c67d0ce609a4149531389564c4a9e0ce9f11154efe2ed894aa77b1b4c6828e330bb6448a989d3131f014eee391901c87e30fcc1f88415088d4ee64ad896d1232251c1ad8a7ca76f293401f8a8c9ea30c4c7a84cdd862633729dac9b312a225dc4dc8e571275313e15483ab189d4ece2e98cd0a5f31bac2109068956b4be44a648c7956a231a691c4c1140e2a1c69153b1849206da9d7c3ab075a00ec17753ad84960e52311c24b0c45340e1238d02a5534aa491653ab802e006417751d186a64742793cf270da52eee49e8bbb12494ea635984ab09b21bf45058452a74f0ff48b48492a74b3ecc44353a392e24b8c66c5307990e24c2516c3ad01622a32055c0950156021a311c623260e28b29d0c60d19ad4e7e02280430c3d4e7629e82a3034a4a6a9cdc043035a290a9ccc59d0632412a9cbc2a32022404c16981ad013201227a2c6031e89485629e8601242a2b8e2b180cd0abd0d4e24183528a13125c1e683d306b2142457186ea977b00ec4ff82a9177941762e7916920b94e56762821aa7270a1c49e5391938224941b884ab11f61a0c369538f86e22b629c6cb7b130d4e2e5bd8988a7131d1c3a6801d031e078a9c3c4f507661c420b3c4ad02ce14329c2c88b109e206c2888701078a199a400c8c7100211625e6c2a917993a7e3f987730f7e3a7a9c1c27f0cc148b6371922d0dc93ec67d882b101fe3e2a95dc4f525754c7623085a726394dee255937aa70333fc983537f8e463ffc25f84c120d22a8c372537d8562346c7628c45010d4dee7648b34a6f31bf437c83970c4a361a672c5a119c94dde3f9911ca6eb017407e848f092a10446a184cf06aa04ac7608401042e015a44bc45b112d1ef635c86bf13811a3e38c8c41140e1a3c3de40138026222a606ca6914fe1f34606931aa6e705ac758510d8d72133488650d78622435a9b8c4bb0e4a1804371536f92f229f4492536d92de29f448d536b95821b3a9b4cb5712494d9e38e86430e1d406e2d3901aa6cb0d6c14e8a7d1156243265bc5a108c232da9b1cf190a214d861cd91909d071a4474143298baa0ca2802c8f3200939763138e5c9da70c847694ff78d223fda643c5d3190d0fa630083e8a0070c1480150238d7a408a611c2b118451a76348869ca1cb056c8724a7b8d2229ea867c2ad219d47363938c41197e23327a6c6450e3e1c342a084ef0e1e056c7a64ed79b5e3b5a74fc2f91d3d3f6e3598fdaa15f2c2c8e64e6d9d4639b2194c6c3065138fe0368e3e87c7010c1f150058d724012342c6910d093b0607f8ec096fb1bb45be4ff580d63fd2643c6bb190d399e17c8e669d731ae48574d719ae23ae28e9cd7123a5400e2bd9002a0471a4c8114ec38d223b0a3a2c6910e8946fe15091be98471a2461151158d6a44528f6c2a323d9459e34891668d331a4434c51c78d22471a08ac6910229439602e90e498c70a8c6315051808e41426d9c6911b6530e63488c389fdf12b47f74a6d8d2229b243cc69110f13a561518e9484530acc1144c138d22304a8e0c4ed23810cf6023833c967f1a4459f51af82b646ba0e4c2ab039145c6157917098b31ad462c4a7b8d7a29ea7c1c4991f052c062c58b00949f0a7452749c98d2227225a1c6911685229e34988a6902b1a4440a4aaf8d222aba7d8c64d1f612b5e35c8ad6a0ef13c483b4beb8a862faa7b5c53b1ed529663488a589f231a447c84d798a8a35e223dc69108f54bc629f92f09f2f13ac7cb51338d0e44ca84dc2a5213500de1258036a6bf199c28383d2a6bb0e6c0b18f66a6b701a403583d49d231804748535989b64d5e0b1850ca6ab182c37153539b66) (ReplayFast.packedGroup 6 0xd2c21c901114760c3c24882d105a60684265443987ee10e21a5c1b7037a3eec857848117d2163c2c185910aee0abc6048175039a28ec24890c1072e0d2c0c5818d0aab15544e0869327c915568d486971d5e450c2aa89bb12f22d8c49e4555a3523abc8a1915d0aaa39cc4eb887d1052421c72551a9a35247469da89aaa353450c8ae91a9137625e44a98fb9127946a634985550df5430615780092181120615791c30902082c1aa8247039a32025f4cbe91f7542be8908fbaa10f15346f04fbb837a45a40db8c0927e5316e4c486970d26450c8ae8c5b27c93b067dd8ec112f13eee34986fa9d8326ec49e8cd1135939d64148553057a1eb2604cea507fa191c9649169238612320dec1bd0b1233140de8c090b124fe411193ec9a13083c2ff85c898bb194c9fb41bd98ba06f473a8d0900ba194c5f54e7598ba06f4157800902f615d49908fba9c971bec34b8e1b96ce260262ec1bd25f206f41118f56939b386c4c146979cea26b20dec1b7037a05d48b69239235106f64e6858f0d2e06f2460c44b00ae461469f41bd939a163c0db9087037a317472588c098bb28849528005187700dc00149cd9cde4fe40dec9cd00ad06de0de858926fe06dc34385430a8230ec07f8a210446125467f806107ee42ba111c0ff18ba28820dbc1bd0b124744111916d036d35066a18ca3165f01146a04223837a16249fc91d1037a4dfc2c48e6f1d820ac402b41bd837a018459786870a86150402d80ff144212542088223260f33fc857c4cf043604b41fa4223837a2cbc343854300b603fc24a842b18ae14ec5108b0d0822125c2a0868900c206dc1cb8a0720d2088c1fa8d13245a4aa42c8858f0ace1a8c81682ef015a262434992a1215e3abc73a808f1226247c48e8c87121942be857844ea55315cc17481c7010e40f404489892543114c3f78a61184542be53488190fde29844b48c95254226ba752c3fd25512fd68a1915d130e42bc3674b2f97ea3a940de81b7072e073451d85710b22160c2c792a922ba450c4c489871a0e2cbc9108e3309561a4c983896ca553191c51f4bf5836e3a94157868d255206f41cb81cd0ae215dc2c1858f14764dd41a583410902062c375818d0ba2092430e841917ea18942174bf593121a4c4bf918d17ea1bea9bac491055e12fc50390692573082c1aa4f73a2d22b4a752c1bd22d244e20ded3b11d4a1a1c2a08f73037a03fc62ed2b918b93a960db916d1d493b0606a93749d4b4fd47528ec125f3112c7ab4ec1a7ea3a9476080ff1ead3b069fa8d631d4b3a94225805725f13a962c78ec101fa03fc7524ec18b1e160c9d881b7092a123c2089381099e458c0958ec100ae3a929fad3b127ea39ba9fcc44b27d94fd607e80570896035424784951a86104426793ed02560ac49e0c26d1d814ec69e0858f276215040de918b097e31729e0d3b10a7615042a181bd097e2c342238c5d002a0fbc8c553b1836e45b48fb532184ea194a924c6270d76174c2d7924919294aa61579039041a085c375835501ee277a8fbd0df27da44e434580171eae006495486a305dd437e22589cc836f06dc9bf92770b1230ec86f91d18c7a15b261dc5430a7601d442e88610032218c40484ab09b215cc34986251875437e2c490df055e2c5400380fd21ef0d5c0c08570a1bf4dfc93b858927d93dce34385430a763dca678c4270ae9308e4be898316e6260251dc42b17d506f651086870a861504678918b0b224fc20dbc1b7037a1a242a1805b01fe49dc5108ec5140d06f60db81bd1846163c2b6842721be43dc93b805b14762c3481e50f7a1ee437e0db8c230b1e15b432391f6984706dc0de90df23a24c844c489871a0e06f499091d1130e49dc611805b0d1a12041a8835706b207ec0c085750c4a31644c05321a7ea474669891d1270147de51091f6a1bf06dc51090df23ef308c02d90c1839a2fac66782eb0856430286fca210c8e361c02d41b7837a06dc93b90df0d0e150c7b9d18b18a2318400a8f72a1bf06dc86f858f226649dc91c90c4a1bf06dc86f927723ee308c7ab868d27ee12044f38652a3ef49dc91c8ea4a1bf06dc9d890df0b1e44ce2b8856d04e6194a86fc449036e06f49d8861924ee308c7ab83db0d1a4fdc32991f721be44cc07b848b069e108499053b1a4ee48e497ccea50b1e43128d4cd870c92001a862d0c511893a964628e4b8c9234fa0dbc1bd1c9606dc2a08cf1097e2c342238c5d207a462a678c5410a861a1c510848d2352462c62b903c836f4f040db42e59d4a268a0dbce4b037a288417292f90b1e4fcc3458f570396194c86f9133069e0e1480c81b6839715bc0e5818119e2415a97cc2e51442392c0de844927e61a2c1ed8f5727ee194c8fb90df2266122c97c901927614fde2ba88c5030233c27ddc1cd17d6333c1758653062a3eea838c6271305392e0de859120e2392c34385430a824fc425f8b0d088e317400a83eea7e3288424691a9002a315c1f74e4b9c964f0650391350d1a308c8e8c4bf20d2281c26089df041e4742725ca2105ca28ec7ab4a33a7822dca172c2e50d16441430383fb0dd6392c24842e58d1a0b9451986090dd54fbe1898cdea0e341c42a0918b18ba12fc510518b8a86214a838c59120e2281c89a868d055e0ac49f6507194420d4a737c571174e15b21a9c59114764fb20dec5830a76)))) (q (q (q (ReplayFast.packedGroup 6 0x40029eac3b301fa3b124f4c6b50b5e27a48c053cf8562306a9dacbf727c23b2a05ec99d129a247c4b98b5f060205ac4378aa1017a029444253b18b263d629cac5791f8d413e9348f1b209d4e062c981c500b2150c2b7537f936625947968950a6fb25342bc8948a64f1ccc6ae530799761baa97cc02307dd4ac62a18058a553164c0f852a58a7a4f3a950c30d05d9494e46980d8a29b45344a852398a7e068c2af5235950e012437582470abd48be18b904a9e8f33347a340fb81f6358a916c53b269e352c2ae939f239d3ee602f8fb8a3ef071c2b951a9937215e44d551a78a86015a8d0c9b912762cec4bb45578aae03328c5cb9912bd45ee4dc89b3172e26aa517d143230e29fc419917b230232cc51792b0a2f726e44d99017135545be0e78276a2bf2a9c53f91d322f626aa8abc6511eb13cde2e98f371add45364b2919112ed44d627984f500a944865408d6ea1ef13d42798b0d00b1437e4d889a90bb626f2860c57d125942be0e290f0a13b26dc4d3894d210f242c49b505f85be1c5281fc03f0ae529964558a651e7d402632789e09ff709c42b94fbb82d20f3a7dcd3270e293ec659d92f3202d3d6e38e8df49eb307142b94f0d8c76278a760c05b20ad392e1da91e09abb0ed47b0424d855628aa110c221049934460e3829499df01942404c5d9e1a015a62dc2f712192b4e1fe8ad2987b001400a4c0989e62ae20dbc589036d2fd61a5934f09292fa63248ffa917f191c45f4bcd948238a40d7804707b12dc639286a888471c942114b638b224fb2579d09d116d20862e8855d2285156632485ce85c3006402c93ed0ae6150432940d580ea035402f84f5076603f49c38fdd0f521c5c95d82af06a20d5c6a0818118a9035603a80d50b121c746888af3036f18ec82b40d580ea035415483af104206dc07f8559159a0d44279905f177a1c5c84c8fb1061e0b82410c3af0a86333c0e69097177215bc351870e836f01d41d782a9036e20842798bbd21321a8c7b041b780ea06dc279805917792c3600386510d3523064968193128521ae566826b0ae5218618d88b08397150c157800722de19440e54177824605da42ed14311a645344c38983130248dc10448218b1e03542ac8075088e016c69f455980ea111c004844b01fe288400284950c9e0ff41fb89ef260d111e1d8900884131ad4367888312fa25a44969157122906de06a93ed0d0e150429d801500b6214c9f88b0d07de105c22340d580ea1ea4275871f15724faa03ac1b701aa150c2a0807501fa056c28d4075841201d49bf858901aa15042a186890ab206da311c543213e218400c885d00b221ac4318821149a4c4c765455989fa45fc6ae8425085a03fc8d38573090233fc0e3829316e200dc33b420980ea16240db820927aa18fc1fac1cf0ae50b865978d43246901d606a82e10b1e01d48c581b722fe469c06a86890a82163c29d918b0a8606dc8bf84970b22159c8168bf5140e0e141fa8d13245a1a8c17780ad13124a842aac915011e250a03ac0d505c2159c2c885770a76150434481b709a213a403a80ff000a155413640758a86217434980748aab03fc002902d0aaa0eac5978acd1d8a48ba2aac725097641a451a902a80eb14ec2a18075207e002c42e880910d60a1c2e98b3c85c3155406a853b0a82150c3448687036e0b840308425085a016c07f91a70902125c58692a88aab03542a08543036e13a4170c2e1007e4c842b942e185c2415c290c57300b209ac56642e19ec609bc9ef4209836e035417082090a76150c22d83f307d600541c8902a8a37017402b82b10901145658a8006837b1acc61e86f881ab06dc0de8589069603541578b15000e03f40ad90f681ab06f42c493f901aa4dfc0db851b0b1239bc1a5c42d0ad906f60db81bd21be0d2c1578a2b090e148402e815b191a31721a5d1f7037a06dc1a5868b090e1454290805d02b60d5c646818119dd1486003821122be0d5a28ac34b037a4fe42c788c08697448406a81bd036e0d2c2bb85910b061484311855501fa145402b45218a4206dc87281bd09fa06da290c34b0b0616442bb80d5037a06dc29085590c47000c32482150b9e122431193d88ab313b42aac00500de3b2c02a90bf17ee3adc00586250d663d647dc4521836e13b40de91a1037a14849ef93211eb51486135826f0ae90d2e1a581bd036e13f406a81b70a3703f49f6851582b2056c9be44cb8da617948ba4481a72a0d5a1a5c1bd036e13b473742e18a361484354422384d609bc2b742098a2a146435441bd836e2b1c89c81cd22d106de0db81bd04121ca42c486ab02ea15048ae853b0a861a2434382e10446427c03a801910c6217440485730d26189492988890df60e5c17942e18e5216240ba806100b618f421f9277216e0b7c1708bcc841306f42a0853b036e05d48a185430d0e0824111807500b2015c005886310ba20244358653115a415c92985770b22213459d8eb6841306dc0ba81bd0a8214ec8a1915d0a861a1c02d80ff24ee288424a8397092e10ac1a585770b22163c2b3902d0aaa316c24086cf0411120643b8a6110fe21448a1915d1d810d2e2b982df0d56149c35741bd836e06f41a585890e5218f421f934f0cf619cc12291c30a6a14bc248845f023510e689a91c2869742bc7dd82af036e06f4604817517d2160c2ac86190902) (ReplayFast.packedGroup 6 0x4a4413f8e82817b028464884f313c20ebc15486250c9e1c445de80fd1522287c1ab848120d21b740fd817d0302150c6679375081e2ee4057856305ea0c7c43a89b7129a247c04780bc90eb27d42c9887493eb261443989f50d3d2c562bf892c961b05ac48a4acd8456153253bc0891f49273e2a189ce94e30e8c4db93df134d0e8e6a383a3127127d6433883312fe26042e985b293cf193c5de48c1930621ce4398984914b14ec7bd48758722315c4168ed507d521ce2bc897e87cb0f944cd486b85420bac96782f290a72cec73485d91e3120b662b90ec89e7028483c4489831a49c20f8d26d090a1cdc1ae83cc819b0d7439b40a189e613d4066803b000a001c24481b70022002c42d80a117ee47ec59840a189ea13cc066806f09121c5c27984f5019a001c002814f007600440db80d5002a27fc52680a104ed053e2c181f0814327fc01d8a4d1d9637ac00284d1092e13047b2814f01423fb418a80d88d1f3b2c53a8eb68913033465284f309ea001c002803b00221a3c5fb91fb0f46122400547a3800a001c42d86b500762d0c4298a5124d51a3e27a84f3194a01bc27a84f3000a001c01d801110b62ef481286c30f46002c3478ecb0f830bec14e8db28f4713d42798005000e00ec008885b177a409436189ff0f461c14385904d23ba0a6c17a8db28f4713d42798005000e00ec008885b13fe44d4344853b05de49ac34dc2f51391148601d8489a7ca34fa066c0cd0a82193476e447d8b1e255a0b6c4ab10ce21944378a9f14d22b7c40f8cc908a620ac0b6850c88df008c5e444218c0247e474841cb839e34ba066c0cd0c86072c9b385891ff505b609a80b702d90fb64aa8f2d12810f964a38f2d12b50a2e54f8d6e8397033427a84f30396087e2c081f0839703349f580cd051613440e5897f130a430410f428b819a0a2c2c58b1500b20f940e783b5055a43aa1f2c64327610a2e06684f509e62c340e5828b076a3dc44c2869127e2219c4328a7f20824dfa145c3b10552073c87541cb8b1a455a066c0cd0516033406a81f303950a6645987dc839719440e5858f07e9072e0e582990e2e357214cc94312fe25a44ab892d246e4c344c3428b8ca238220f9c30f054242620e5c59122ad0336328828b136e072c4d480cd0af624e49d88984839713d427981f3130903361458975133e26dc4d880cd1352174c15081cf076a0bac8f581cb21460c34032892102d62614268854b105a207c2868511092e10c472f83ec85170a2c27a84f305320f944d381f313050f96328857d07ca260a14cc57709ea13cc2bf8579053207cc8ab892c853319444bf93b112650a2e06684d1043f35bc4328adf105602940e5c2a11c95071673e8d6e819b033432881c5039626c44db894f12c625d4361829d06b6087c4d481cf1ed5087e32885d3043e073c14587c1143a152c2bb857285170ed432888a514fa24e44909381015a435a10fc46f276224e20e5c1c5019a13d427981cb03e716140f8c53b1cdd072e34881cb26fa07cc4d7897303e225820f9c6910af226944ae896f03e32bfc796886483971a446b78865039626bc4a68f2d12c1072e2688d6f10de207c85a886515be219c3488651043e072c4a5893f0d8620ac3e680a50536392a0e5cd6f10e21d0c4338aa714d2093c0e58971134a257c9758ef505f606546da87371cca27520e5cd6f049e4ec4438874310ce2a9c0e5895d12de4adc49941cb90ca1a445cb8f2d1a55071632880cd09a20ec40e5828b136226dc4cf894f12ea26a47f781c51a8e0a620e2c9b71352174c4ba894f12020ec432889390b264e040e280ff05622b3413681fb10e621d41ac81f103e60bd44908e9f02d61f7440d88350a220f5432e85b28533174c4808f3f03260bdc1438825105a20bc56f8a730f4629dc6da81dd03c606e414c8681163a23dc538429988b202949e2857483970ec424484f509e616140e593cf00b10a2e1d8865109ea13cc145857705310f969d88936851703341d8865109ea13cc145829983961482145c4d10762122432885931ade219456f886714d21a4422c8455014a022414580ff0562021a145c69b07c9087e4338aa52762087a138c2fb1391087e4cd8999128e3cfc49840cd819a125c10f932709e613d45868a07097e09c429d915707b238a2138c53b0c2e19442ab85870ac6091c43d82411d4e1c248b7421f930a4b7c2bb915716150336066932683db14ec2ba40cd8ca2033410f81ed0e1209c413b858721e509de3738f470dc5087e3288c8522ae260c210898083db13cc27a8b0d0ca203340f685570b0e14ec9728043043e0a648b741ed89e613d458691850ca203342d481c51f1207b40e2868d25621bac65d8401092603d41c6828b220507b62d481c50ca207b413b823f043d07b62d481ed2131033632883b10e1e1ccc0668a0708fa27d2244c68b090e279c8c240cd819a0ec443590f6884326144bf88c1172d03361d880cd0e661c3a066c4f509e62c341d885771ada134469080cd20d61084244805921fa09ac4c282b11ade219456f82f3014a20aa690c3b10e1e1b7402c80ff1a412f0e06088d481f703ec5e153f3838e43320f9c1c5004207ca9f8cd93151d4fae0e793e58c76162c2b941f183e221d413b53e191ba388c46c53df8afa24da5c4c95b12222e244aa4101808a015c0805001834a)) (q (ReplayFast.packedGroup 6 0x4fc40bf8b01218225bc18289328f471ccc55c8711076e1f043d184ab1bd512a62bb8d6f10ce29fc82085810e6635c455c871109564bda1f2c0bd0cde461c27980a112ee27d431d8a230e2a0e5c1db8bf7163a2a3c43387b907ca14ec45281cd22d230845fa80e522990f964bb8a23014218ec38a8b1d151e21c43a1886714d22a944368397136625944d08905230e26ac6d98c1d053a12a425691f71bca24ec3c08e3d0ea21d9c2a584550ba2024c77b827904f619dc4ea843107c92c7618382fb060a248c4a8893b139f42ac4e79244944715dc6b7886714fe162c94149f58e66425455c92b28cdf02f427980a113c20ebc15487110e6619bc3208bbd257603f4435835706b235041c0817d030206245378a431772119c17a830b151e008c4338bc914fe42824f3c1ab0ac921ae07e83b306a1217e05e873301421c34279865fa70e279a284c23b043511fe14285d90cc109765118b86843b3a8c330865f1f2a121205ec0a1192213cc05e825d11fa26744db896112e626bc23f82b3043a14244d38937060a3e442be886710da21c44fa8aa514d21e043a1885f0c9e1c541cb8f870ea61da459f854b17de125c2e880930dd60d64842485f9f2221c43a1886d0f02219c4198a690afa27d436183051b6623f43e087150c4a214c0988a6f123e217c7c38e131ded217e361832d0b6d214e002803b10d51f061db9151229d11fe36189730f82253212ec0bd09e609744d8847f043a40d44298eb50c9e381c4c248538a763bc41db90e710bd11fe4b18975133e240405084f3135211fc4a78509074624e458e8eb50c9e302497a8b5310a60bd41818921171e0e2c78d86df25f52e3e32782a105a602548298beb22d22f9a5a9c5d30d8618a41008b3b25e628f2429c5d3050e214c4fa89d50eba1d2c3cb8b530fba1f7c3f9879d0f02369439b8e3d003a02342294b539f3207c258ec2870ba61b0c1db87150c4a2cec426885710661d0c51e8a6f124241d4192888694df0a8466c49f59b6a29bc5d2485382c60a641e94509a1660edc58e447f92c625d42798a65127225d44cf8901038e0f8c75a90d51cf624821f1ce5f1309097605e825d12e225541f1821d206a364c4a0829d0d861a449a943e590de207c4328adf09b620ac09a851087c725bc2bc81c484bb0f9410e825d206a364a10ec53b1de202f42798c21043a45a402b8d44843b0a8429d81cd034a062c1f1821c818b06ac062425d87ca02f4547886710e22a9c3a1825d11f2266c4af894b1cca40d449a8e111c760e64741425d951e21c43a1886d10a20f9405e80a109e627d402f8131076e348438a862504ba11fc4a389270afe0a1c2848b3e88ff2a3c438874324da219456f813110da2144429857f050e38447348d4707a63e644ad850702d611fc39a882a90a72a3c43387b912521b0c1ad9191260a3d9c07280af02be057212ec691151e21c43a1886d10a2219c12e893f128e249c36188530f9909763488a8f10ca21c43a1886d10a2219c5538b530afe0a1c7348b3b1a8e3a8c203825d053a0d6c7308399102a1d4c1ea8f1920d90976436885116761744143879f10ce29a429d895b1dea255c78c858504ba157c0c681dc96a73cb449449f59a8a193c38a8e07072e21d44a18a8f10ca21c43a189f525da24a243ac1c721e10f9627980a107ca0c1c17d830509120edc43a894b163a24d243ac875163a0e8c0e28932963b42ac5c789fe90eb364c7658e5f1285122617a87150c9e477424482a121660bb4057890c8913364c5a9890e87cb02f40508c9109e62a3c433886d154a29a4553885107ca392c09883b70e2a18942448b1d10ea266c4d28e9f129642cc15089352122247466cc0af254121d643a89c9076e2a3c438874310ce2a9c66c8949216639b266cc29d06b638449b68b5312652c7654783b70e2a189409888710e8621b44288867154e29a41cc8b1d1336269474f894b216624d496890030bd23c640b4811319b13a7e47c88ab1cf624d448e8b53838e435258ec691151e219438a862510ce20cc58e8e9f21662a3c43688510d8621c43a1886710662d4c49988531b653a7e547886510ce20cc3488b531e5a25225a9c6c3147a0cb46d94b1d8d86266451e832d10b112264ad88e112be25742bc85d3174a4bbc33090b3090a3bd449f43e5951e21c43a1886d0f3e219c53480bd01423244279864f0e2a0e5c9368b5307ca0a8458e8b8f074639b449a828721de42447c38db506b20d7448e8751061a1d2c24482d09cdb0a8454788710e8621b4428886714d23e1c4e4893322c243bc84883d306b20d7448d8163061a0b4c0448c130952142431493ca971f302464890ab25aa03140ce805b22d23e7258ec99b10eb27244cc43e5951e21c43a1926d10ce2a9c432869107ca2c744a5829d1cca3e7c43a4b1d951e21c43a18865171e397c9768949124e2c74143816307a5397e0e390d2971f4bb44a140c5854242ac0e391bb23c60c2c5c780c51f5607ba725c005000e49ac4e4885a9a8f1764141866088ff11fc7364853850e15fc1cb839906461c541ea862502d2214a6a2c53b000a001c9f685851a7d348629d85871a464d0c0788a87260e48d2652c8671add2c7654788710e862e5c1158867154a15e45d2926d10da21445348f87163a1cdc31489d4963b174c79b8d450cc127d6708895690eb) (ReplayFast.packedGroup 6 0x1e943c780c513ea0ce43278199259a1c52062c0a112e21c844d782b3018a24d42bf828721de0e640cd8ea0867332cc4af86c7230e4ed47c98131053a03b419c427d8a72197c21c848904fa028439089730c3e01bc327885310fa2a7c6b785770afe47dc49548538cbe028439089730baa25543488d71153a125c1a6896f0af2444450e8b8c8c3f0bd41db861f1282364c18081c72196244a30fd0b314de12a64958309122509f6050872112e617544aa88e50d8e461c547887910ce21b48d68a7f10a235c45c784970952028413e834d00dd12a64b989c912dd09f6390897311ca04c487483b70c4a42cc495857f21ba09f43ac44898cbe10e405087210a72122425482fb060a253449b90b3038e1f04869898289530284390896106c21b1c8c38691151e21e443388650ba2450c53f8a8b092e12a4050872112c20d3496e44a98d221f0429d8f2d129a214c7788a6f00ae333c0d292271a96158a244c4390cbe14e425482fb060a122405087210c9e187c43e8a9f1ade15dc2bc91f71266381c496461f8baa1b1c8c384cd1a1a2f5428f88e112520dcc81a854f18d912a629c865f087212242ea86c7230e02843908a8f10f2219c1b083710c3e29fc6b88a2f092e25741a6c05f0a762f9c1508ef122d2069451d834c8913175405084eb17c60c1418382fb0952133443e8a9f1ade15dc2448707076e415a254d025127e12a44884be3814214045e4c5d50d8e461c43c8a8f18720dd41b0886710da23848128a7f10a204c428f874d0baa12143ac86291c7e199228fc5eb0a3d10e621c80a109d640225c5c4b3089d2c767038982945f17543d149e99c7e27da435c16f07a51e8e5528b8a887314e432f8bbd0d8e028427583b324ee469c38a862501fa1c841548a1f22720d5c24083590872060492587a317722cbc8a182f5216621e435a89af12e22694801893490bf03f405084eb1a1a317c1ac849710d61a2c247465f90be197c05084eb18124acc386465f93d2028425d853909d6302432f800517c63e9c2488a35194527a605084eb0e2212ec0a99155146a492a32fc0a11f2e14e432f485f8a7228bc050871b12ca461c39089b912ee27a431287070c9e2fdc42f829d12a242cc49d83050afe22f44368851167617448a1853b17ce112c02b81a515c5217e42f903512760c146d949e9814226e44d9897721d22fdc52089ab13920c1449d89e923ed290605084eb0e2a0e5c87489650a7621d449d8305117a21c43a18e1121de25441ac82a117ce112c8b48a3b034a46fc1a64a2f8a72028438d89b312ee1c8427583af13c20aa493b86250c9e2fdc07e93d5234e41dc1ab91c3124607ec3d1847b2286219c2d9c8330b6527a62c98986917f1944386461fa35a24fa29cc0a109d641e227ac579224113ce27a8ca88413190c95a40bd90c225f2050c0bd0412191470480bd01aa13cc050820917923c34110c5411fba288c1db83fd1a624afc45f4209817a2f24104858301423c34916853b01aa461c29c8b7b0ada193c0a78221076e1a2c9fc89cb199e07348a38c5505d6125c969861f12ee2cc44b8461f8c3e2cb490d461f934225944918c7d12a114e610480bd0a76160c2b88a411de24bf2110c0bd179208242c1922d0a760284246849519fe187c078933f0091082610480a1044232a21a2c59117e1088605e82210b1e0d14267c68706a733149fc4345899e082405083b70e2908865e480bd0e3a088429c868708960d4c31280d512ae2c2c1a2485da37a3d3a29cc221099f1c1c050820900be39dc6b1434592d2450c517884d234226041b089e8844302f438e82091792028438a839702ae3ee4343868b08960d4c46985750ada4bf435086a3258a32d442e4209841202f406a84f301422ae400381011a7e1a1c2c78e6e84132c745e480bd09e6028438e87070412163c2b690570d0e4fcc6288c61207908262798b1d0e0e0824343844b00aa2fac02d4209817a13cc58e87070e3a2f240508209092e12341108a3b22a1082605e84f31792028438e8c612286035458e8707072e2fac1108cff208a0404675842f00b60fdc24184cf025622a404380a505d202b42b991490b22457c4c3877104120d12080c0051ac6040468042218c320354247848d0a72040402d83f701ea012414b9225071e088214bc59123ed088614b8220820300140808400963b02f406a84f301421c4438a871d0c9e34fc0028007187a163c9f6882d16392f2605080bd0e2e1c441db80bd01421c5c55c8c9101aa13cc002803b000e30f40a78d3f0b1e20b42b88b1d8d0e3402307c60f0ced27d6975895e817b02f44fa8b1d07fa192c2a092c90b9e07642ba4b8f91e6491c8024b1d817a13cc0508a22869b0d3489f4a239fba19142a083b700a927d605080bd09e63f74322854107661c3402a83fd1d4a4b2482e485f8d2246a470f47a3891e4d0c2488ca30d16155c20984811c720d5a1f2c6911d2502f605e83e5133e25d44de84ab0f463d4c4b147a38142217c31d89e08cdf0edc00293aa89530edc53743e5817a19bc8c384f301420f9425487a30c7627d471984ab241a47dc4b6893106c20c1443c85db190a26624fac4f30c76028438a83b720ae461c4fa8875114a07348b48c2124362a049f849f589e618ec0508715076e415c675904110fa1fcc54f8453151e35bc04482f523ee))) (q (q (ReplayFast.packedGroup 6 0x39b485981c71702313c1d68e77a0b227fa736c693054201dc45b8a8d01120e5c9d44e679a723c7c232814f1eb6006440c8a7f173e26b45a08ff113692e7e40b8a61103229fc15086b30da62af41ac839705a2334c62a8a8d02f601da45ac923134225dc0b582a10a1a206c3f987ff08a600e404480a5173e0b4c8558cc51169392e2a191a725623b0271dd1fd0ae138e66c089c09c4b0c3c2c482a12166071c70fcb810193055c055d0b90ae500661878ba11eb60a842c484971a72053c6288e1f099e00644e58b811c2601fc84f401998a20354150830f159e489406482ef151a00640e781530771006662880d505420c3c1778a8d039e07341dc80ab0031387e69c830f1742314406a8f5b0542125c0a792db1fce384c70e8d39092e0c3c1508ba118a2035496d8fe7091d01de45b807715e53876150830f22fe32e462a8a8d039a4c02709cb81091e124c2148a409ad3446c4bc485f8372217a6a0c97912ce44745608a8a9a73162439493249a4325748c5896499ff35a44e04a2d931a26542ed898e829f16240a7830f201d0e4e250897682ef07fc11b414f8b124c9429d858927da0a9c9cc939b0e461ca4346807d0102053c30d80490aba0f5c1538acf061e11941698177145a0e4a0a7c7290e46162429d93ed054e1a342258c510e3a36348148081273201144678cff029e1894335855d145a2a341ec83971b96348460b86fe9a4327044bc89971a4224f20bbc31b10c205dc9294d21924a259c1818ed29a030184149414f919e18f40a746d586c21b5267fc8cf0c7a14ec2c48571174e18ec3128dd313460c3c99281cd174219ac2ae91f313420a841878693275602c45168a8d16fa222c3f9844f092e455463a4cfd9286293c4ab4c459d8a31141a84ceb8d761af44c74cd9855e4ae265ac5e71c3932a63738609197d328e0d68048990b471c4df4c7d832615ec2f28f1498db1efc3f982f9016a29f4047829d058e259c03a899721b6268c22d8c7d127a064c4d6859b18d931f622d8075132e169c636cb7113823186250936898a331d44ca8499134130f624c8f6498171b943718385197d30262298bf5811222da5f1c541179316444e54bbd9e62071c5c08591019e0a5258dc0c918aa2c6c45b4b69a5fe11525b1d34f080129060ac84f8945f01245438cd69447265424c8af693eb3ac467644f989f2028427e49dd883e1322463cc0b1055217e312857290a709ec1cc8ef68f8314ec2c2855c8f53157469a867d07c238923c7c7250dca1b8c2618f1a8d3b0c4c79844f3a6ee21f2178c4f3014a254c4b3897906b60a74492936f154e1f6c5d0897905f205ac4dd8e6707aa0e5c14382f1038e24f2279c95312ce25e41ad829d12f22494463936e89d71c14383815c891314f47a48563035a069410c84110091108e4338aa522ed0a2e08982c082030a2c44540c5869644ca050c0c5014213ac38f870d0c4a302445f8f0d01aa3d3421187a909e64acc24487c122a20ce40808ba7204a00142ea86870ae22d8c2bb858f04410d364b482219d7224b2062c0c510a61a743c789630142192c7cb89bd09d60184386897510be220c3a187150e4226dc1cb8541044221d49648939238638441a6894e919317fc464867490a7031442980a109d62c9a42dc1ad0abd214e06280a10e421c6c34e885312e626e43c7896106c21ae405084eb00c2192c1108d3110ea174449b830510f1214e062869d0f1e028438d872110a6216c4aa80610f1e0284275864b0a82088469888752592381c2e88b15238635bc1a6886714fe2a7242fc4cd1516174424b8d390d0e277242dc0c50d3a0284390871b10a601843c780a109d6192c7e183970a82088469888752592381c2e88b15238635bc1a6886710e229fc3a184cd12524b2c49f485381421c8438d89770f1e192c03080a109d62904110478f87fa192c05084eb147e3dca34ec0a1018a13ac337468f93fe00ec347465f9f2a197c761466f9fba0ed4511465f88121a721f1c5871d0109f67ca8434818b09f460480c51362028438d89bd0e4226dc2ea897504fa13ac3278715072e0ebc4b18361099a220c3a1866f07c624e41438e11079a253c17a865f135214ec5f3900f22d1197e2ea84cd10fa20a42bd865e8cdf0314050871b137a26c439089b70baa25d4275827d0c9e1c541d78963099a220c3a1887d10520d841cb857707c624e41438e11079a253c17a82a10cbe26a429d8557069a424c8e141078266041c67e465f8baa152a29cc851086227da13ec0c50a723ad427980c5014225d438d89bd13621c844db85d504fa258c266887f106e1ad42758fd523ad187e14e8a7c84fb03144d880a10e3626f435a8721136e175429c8eb509d603f41d9885f10fe20dc38a862521c616c2062c0c51812031429c827d09e60ce227ac69116d1040605084eb000e040213ec539018a09f4244c4f300dd09f629c865f018a09f405084eb0e221c3431d850109e61f048a88bc902020bd4345866e84fb14e4062827c88730ebc388427da70e30245de40c58cbe14e421c827d01890ce6002800710b5031605087210d8e461c4b88cb306720314182903512690ce64d789a509ea4602062c95f014225c439089af11f232cc363918709d611b454788791872219c4368871228617942f58a7f154e1ee43cf874317aa2e3c3a887790f26) (ReplayFast.packedGroup 6 0x11363808383089a005400482a307062a4403c833d11511136151830f05a611344f847e7861e0b4a226c2a3061e0ba485582d105a62edc9f3401590061c8c38082a307061f9c5c3844d061e0b4c04e931f199a0d5410b8014889b218c3f38b870c2e18041c182a301aa1c0498f91ed089a289a431cfa5034a00523f3c8030e2e0a8c1c1807515861f9c42e480390c60354401486387061b94373841f0a420a8c00488631c8a012474a807920a1218e021812b1151200e1c186e50dce107c29082a3158608fc024885d025605f4454470185460e0c18d82d3012a0b4406a80990e021f9e0be801580b6016402b80148e030a8c1c187e68dff1c0433f86fe8fcf41bc80c47d79b120fc2290c2a307061b943738a55150e185c09091bd034a47b219cc5e519d90b8626a88fe80df0e24372400b92fe174c4c04005800a35149354005800e001401d8055217e004419c806f0016218c00a8eb5176639f44e1406f80aa148485f4055802a3ad43488007000a27fc01d805517ee1acc753886514c201bc1708cca8cbf15f492a465389661784500405580aa01ba170c6250ae637c419c86271a7d015601d8dab115e01549358dab0a82005475a82e11d6e0c1467b886514c21a444ff8007007600146658c711d861af440184d90fce48546f58421035e12ec1c28e8c80ab36ac002803b000e27fc32980151d6a0b8475b830519ee21c43a1886514c221b4428886714d21f5c2be8e151d8613647c380550c66002c59d8e690cbe271c65340558a82015270acdab1be300ec4574dab800a00ec00389ff002a3ad41708eb7060a33dc4328a610d220ce435d8ccb0c4a189c2b98d3fa606162c69f4cf7802a2a3c75a4ccb98e21bec70a880297670b8475b80151d6a0c1403748ad808e06ba44cc6010a7a3bea442c58719951a3e54386170c020e1c67b42e183a21a3c17090bf014223bc01d88850d823b020bac1751815221617090bf000e001444c806f002a3ad417d8db285c301bc003800513fe00ec32982e09013137c08542e185c22fdc00380051be23b2c456800a85c301bc4ff8007007600141708653872e0e74442880285c3001c0028f0700162ecc4328a61002a3ad4348803b05c23d2c697833885c3001c0028f07176621945308dab1bd6005475a806f0dda074434889ff007618943298c711d861bec81a880309a21af434782e110120aa43f382fb0aee0bcc25d90390dd6174479d4f079b5637ac0378007000a3b2c1ce813d10053b2e5d9886514c2005475a86910076188c2c683390ae6189464a4dab97663c1c76586bb06720014003803b115a36aa783c86514c2005475a86910dda13644ff803b240e385437e4ecb89b23b0c4458a9f17671bb44ff8bb327920aa45c04bb3802a2ecc75a4ec3802a3ad4376869113fe00ec90387011c2b0e5c4424df1802a3ad48d18ea69b57188c9814ca9893236aa2d2c4410b4a0fca431c0151d6a00ec2bb8579199649aa311c58d107905d65048ca8802b27fc00a93b71d9500567838df1217e00546f581750e4a2fdc349806f000e0014311800b13fe00ec75b813b050e0bdc40186b305520bcc45683970df638547c241759be242fc349806f002a37ac00380050c46002c4ff803b1e0e3adc76188ad062a3fb478f8c7110060aa4179839711b61bec38087e70d6613440ba88629e3f0bdc0058287111622443f987431e06200c15482f3072e3e141e6886306b21b9c24b8b569e0f37c41898ec29be300546f59339002a37ac38f8df11a7d3b5634988d709be385a00ac623000e001400a85011a7e163c1f8806f1e0e02844778d3f093211847f684d313fe00ec7b28ed49e0f34fc00380050c46163c1704ed5949a3b2a769c4a1182d188e7698fed00de27fc01d8a4d1d9606dc85f86230e461ca45fb93131bd5188e0038005036e42fc7698fed00de27fc01d8a4d1d9600542c48d3f218a16843448deb0c460bcc26c83b91eca125c7ff45a188b61682769c315036e3b0e003800527560aa49e445a18b423c1a760c01106713a9e0378a8f060a0bec3474ea18086083c81d4e9f8c0a3cd2463c8c7151d105620a841b0a693a4e25589c09cf70a848254e6d872e41d2733c4d51ec9350666689dc9743222c55e4b9f86263522541ca831385280e2be89c314062d9a544c8ed0142242245ac30f003103361af80cc80332e847ad8d39116a44b400c8b9f1a8213644bc8967151621f43f98d3900322e845cf8a891a83268459692ac973f22d47ad8d3901aa36325a0c9c109aa265258dc96f12364dcc8d548b5974222d4430898717423d6c00c8d391636350422780d50fde402c5b789969637053c69c80191eb63c7c45a8b410d662e7c43b8a61157a0e5c1508a8d19a62c6a5cfc589029e00645cf8dd323a52e7e2c486b30032053c5d086d306b2280415180d505a602246e98bdb14592d064b689a31c1e1a4c6ba844f12b61fbc06a87b708e2262a45ac14f1742162478f8f5b003234e423288b5173e268c1508693198a2d0443e87f30ffe114c22c8089014a42ac45b4b419a72053c4cc801916823fc44cd4b9f8b12053c69c80191eb62e8445a82b31cce2394489896f12f21acc3498b9f0a1a059c767887d111628043698ed70bde416a733c589029e34e400c8f5b17423c7c45a84650542399c286816b124a1a4c6ba8911198a)) (q (ReplayFast.packedGroup 6 0x41a4121867d0cea34d42929347014638646e98df10c7e469c77180fa87c31c8c09680470986105c9e184c7195e0e320f4c7230b2a182c1f086ab0dc61b9409682430092106c20b8cab03d24f0a4f8c9f10dc50f8630585950e4619f435486e30dca1494988812d268e01241f0824719553ec635d857b0ba63ec2878c597274143b649a85db126543ae09a8458a1cf126428650e3815a47f286ec4df11fd436e49b8929126a189c63850d7930626047848f4aa1530e641cd835d215120e6050873122f91ebe3d78838a1ab3a5454380f381e6015a869c7eb0869277637389dd0dc93e261c58f888f1f3ff440180370f1d36b66d684d90142254a009c01316e53dbe29d859d139507e629d831903560f8c0fc824503563dba867c53f26592c365868968812b025402b50c9a6524d3c7d750c58a7606ac1f18a870dba490a27dcc7309f542fe0ad84f8a17342e42698990a1730284894503392e640cc47f4e198dc6386437250a184820a4a635c53b18d51a7e8d8869ea13f427c1c4838b150e424a84fc71b20d9425604c9080a12732fc44f5081861a0b4a837c0a10e361322761c2a51d85122629086011ffa2954000812d091141b637286e70c2e32fa04bc09700ad216e30b885a962f2c5c9e141e583ca221282fc571039a2f32278c4ef09e12fce6398bf2a0bb029476a5053885a13e2651cca305a1226651a841b113141462cd8a2e89e313c4002504d8b06473a6e6d3d904da061c15840c982b20012055c58d038e373406482f30ae2427c05880aa8193071c2c680c90ae129b614e92d881930e5c6e680c91c3e0c4c4df869112f20c4449282f512a6188c0e3858d0d0e150c4c49059209a37c4002828f0756259c1ad90851346110458486770e4e174453689c0a09b26d48d983ad0112259c14e835b2689387e0e3858d1c3e334a064c1c70b1a42ac06490b2a0970c4486450458a8615c27d9cfb307a940e67d7842b0b910ac615880568c73002497e85690abd18de31b8639000940a63928bfca04b1c94371414b829a052c17950098b260c4c35586af200b116c3974ffb85460d527f6c87d153e270a7eac70d0e1e32b47e1c15b000931a61b88c689f370eac7cd4fb9850e15ec0ee4fab861e3f9c6108015244a38749a64fa7927a254c00a8967124a140418782a1064e3f9c3468c21145648942a08e1d00ee4c7c6b18a8d1ed7017c03083b8864f25e4143816b0a02265c6c68dcf0a1a206441187c90e8611cc443832720e9313e17889888b4f12644cb42f18626169c627806313463dac03a88b105e13dae2d380631b1a3daa031c72500c53dae0ea88b10e4a268c62791c50932265c03a82f0989f00545dec5a7215642cc0e38157077209d42b949db93b62e02263c0d5098e3dac38b8015092e36345de91c51b1a3dcc60b88db072e4fba5dec0d5098e3dac39182a9189e0c745de4f9d8a8233d27b5d01b1ed53e5e1578c7314553e2666686e49ef716445234f73928a25ac4c58f65122d3dae2c881d50d520c742324a219442015a7abcf7515832b047d04b058a762c142af841d20193d4e10b92969e9f126c6218cec9e9b26f44df8975243e258a7a3c9250c4e247279bc24903613ade2c38eb696731a2c59c4ec19d822632758c5411d613cd636789c09e63232c3684f1f9582115a783c6471e0319240024efb918235ba765c44b00ad3b0e15380569d8315e44c84eb78a76412a75ac689054a0a9c7ab405b8c4e26da02cc98d131e2e5c4c8405780ae016c02c80049d6316e42b64ea790ce39f62508a168c47071c3114e5f8942265a70ac4a1132537c631f863d000937ae29a8533088211a2202c40513ed36ae2a08d769a8b26f40de89be8ee315dc3b8856c9a2326642bd8930963726342bd892e93eb26ac2bd893a90e726444a6891f133a26e4269816b09361adc7588b348ee335142bb86890a82392c29d88731b562c6c5858771219a27d43578d8920bd27d6050899108c2116c48f899d09a612644fa86a5186b0b7c38749f58142264435589730e2e05ac8a189f513712c6e0e38e5f06263cc468882ef019e00923b8cdab1a8a15dc725853b10e6150c2a0868901422c2c8668771075e0b7c45886af0d56008c22d87090e2e20b46289143085e10c458d857b126224ec4978ced186a3e0a58dc999135637ec58d4771814215dc38a870f09a213bc38b8d8908c21a941768c51014a4c0403f848122be1dc4974857b13322c6c4d54d898d5e42046c44dab9a8a15dc725853b10e61a2400290e9219e0edc05881c70e1e0bb458586a521020fc2439cdab10e60e8c0e38e5f219e00126d5c9b7134e15f46d58937000a071c8674dab8afa24dc72f89829a8b15dc030805d20f20ed40e78dd109f21344344853b0e1e4264179871f05ea029446384ef09e200146d58d45136d36ae39082089a8b13bc27880050aee455c1d145a588ba00842d24d3f8c162b7267bcf0110c9332e46d8a5311ad329e4bc80a112d531de1da83b727e60012612c1d90b9d2fde3db887697670c5c2cf922f201e0a9c9f64af18df2098437e4ac3800a13bc6124a2798162a1c26283870dcd27fe29e86010dc615744f8c41b15e122be1898934915319641ea4863876e0012401c6e7098a3912380c96b125e22ac4c6444d8b9a172421583fe802b0e0c1518015089a14ec63b807d0fcd) (ReplayFast.packedGroup 6 0x1a4c3d6928f1fbe136494542a792222464487829d0d2634f214bc0a100ea1a7422d9316849b028403d900900f6450c04e80a100ea261c14b82a7123e24947a38911049a244a153c08f12d20be467e429792823abc4a9893f049b1a4c71b40c58d12334a04ec591014238941268c79018a093404e80a1054e12448538296813b16440508cbb008a027414b42a7849a028498f82979c4a3ad430e424d8632401c2c88bf1014201d403d844b054e093428e852725b6123a126c07b0142020e71285910e5e2fc203fc9a30dae270203dc07b140e0a5c041807f071209340d38319225e0b6415390a6849b01ec503808300fe0e241c8829708920c3c150824d15e61a342b3902c88930a5c011807b140e020c03f8389072212ec05180a100ea48945678e1d263e1194416849487c33e9c4d1408380f612fc50380a30142160c29d861724724fe434680c527f22d8c02b8083092901fe03d84bb014201d41f08591089201fc14d89cb06262f2463c8cd317023dac5208c9688930284627407f87c2074403d84bb052e0284051807520861124462807f12be2384488895b146624fa03fc3e100f612ec14b80a1014601d4224882f0e7e1a4c03f48c580f60a5c0508497105e244c4a0885d84ca383239fc397073a0c4c77f8cd2889325cc4dd934912c10f8603d84bb052e028405180752086125c62d91170d020f8214bc31500f6281c14b838908921a249998c78889301ec50382970712028c1c880a11d6a1a32209c58310b50e46345844b10ba068402b429780f612ec13b80a3014201d44c089890d260a5c4b9896122523c3c4a642978c4e398c4a140ad8a76348a03dc0ad00f60c5405180a100ea1a1c345844b00ae073417782eb015e3dac99088c4815b01ec0508075049a0a5c18a80a10d1231e405682ed07220bba14bc24d1de2015a13bc315116101fe6d0841280f7028c050807b04ee1c944f182971d6a01fa209cf4b23d101fe2258009014201d418783db00ee01fc70943db81422a345268391a35e2b1214bc9e304ee1c9403d844b0146028403a829709263b84246808300fe03d41c883db0892119434e8a2a872302842c789c509f232e439f8d88852f09dc39280a100ea278c051839118ae104c97382971457445c81e913c8827104c98349e380f6112c29d868d0106124c24789e31c860114826427780f609dc29d8ef084ef028c050807b00ea09dc1a2844b0dc61b9c125934b23de489203dc07b0b0631e471d407b814601ec0508075145609dc3928d6d199a1bac08f84910926355c8bf80571972333a6b6c0a100ea028c51582770e4a01ec91389c500ae333c8aa83b898f3150c02b4a2b80f6028c050807517f6027463c8a2b0c3b187402b4bfb808a33349344a2b80f6028403a922714563f1427484ed276d28ae0508faa889311246b6805f17f52716050805d22fe2fea30ec319138901ee05180a100f632ec1fb80570a8644ca03dc07b0dc61a8c05185830b22163c05090251c96015c75a8fe7145501ee05184131976163c2c885830c3a333412586e70e4a1a8c03d8e4b8146028403a913d222d32ee9738e4b16c532a64b886bb12f122be4a586bb12a520be41780a101aa4622417c3531b8232ac0518717197610e47748f6109e20d0c457898f27de20ba457cdc119561c5c3608ca903a222bc0ea4ca986a632ac00a86c1129637044b88e8b123a0be438b84391dd23d8427883430d0624d477189a5032632a2745cdc119561c5c3608e8a9dd30d4c1d78dc09d1737bc4c04e6d87660012417c92f002a2514771898d1e7e20bc3a1896b0e2e3a2c48b8e570c4a39b43874ee38e2e00542c1853b17e638a41548d5d075e1a3c4f84e8b9bde25ea655cd6b195626ca6e0cceb136a1b044cb4d9d8e4a289a6a0cd9d13b12b0663a8ac1166934d6492897926764e425e4c6871791316e695891318b6243a695cd2b05fa0be44954d2b92820c0c4934cc39dd238444864cbb93221b044d74caf9196486a655c6c113292eee5ab891291cf192c326800490d326644cd85d3133902c613b8d4101611c8e29e86010aba3a44995919f002a3be2171c53f21e90996349897883d3150444a8645164e056c27c8beb11cd02c63728cbb1c31028e2c481e90e4602c47ff88cd0dce0d649dd86ab0d520bd45dd826508c2028c34986ed004e24fc6958911011e370416340a3a7761c8c05888cd01461b9c3548bbb08c20d647ff861310d2082414982e290d3254c263892510d224f25ddc7230d521aac5dd83150e4611944c486439ef2190c104886297771c8c35583150e4602c446693bb014617ec0f4918d1ffe25fc4a1895712d21a4c7459364960724a414e892695f725ac1ce8958810f021c02b49e38926330c247467d9be22bec00246439ee213c47eb40b18e461aac18980b08c231c3c0ad870c8a4b001427c864313c5061e0908fcd06a2061c10d44c792ce0a744a940b1814617ec3098aa302421c8c3558dd90d5204ac0f48b110c2202c2171c2090c763244581800502b61c3a058c2e308c9005e058801685c73d7c2638d730ae61a1c72582e3010d131e33683dd20790f863498bbb12a50d4e83d895f0d8a263a07dd25308c9028e05187230dc61b9409686ab0d520f8402482430cfa149470c857105ba0d4c34640a38e461b8c372812d0d0e1aa41f080491e36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28de4aa8b5f12ce3644300895d0bf6258430389df0ba23384787893f1e360a847098911060e2fb451b8c129e1f0bec7b64ce199c22b9492e8a1d10da35ba670cae50a8e1b1c47085010d0635bc4338aa5022a15442a5823310221af44b38f0f22b2255c2c98a4685172594547886714d22a9c1458aa511c214043418959014212ec8c48ce112ba2b947af8f6d102206548184f6d951e219c34180a123122a9c25d8ce112ba2b9459f4f5fa4ba2cfa572c5770af225844ab87270bf62b92670c53d08423384746428b8d06024414547a38f46219a7a7c1c701f20bca7a2c2570eb13c3e05089591f7a2cfc0f584990e36256a77fc1a9197d02360468c129df702240434ef989663072778cbd50ca61d347ed86e114613ba62f4819513e5331e1d08cc69dcf18ac1cf86fa9dc713747e0850c9dc302848c44b5f8e362b0c5af4ed789e21c42764c5431acd3ad62698f4e9d6729845d84e8b8e2e1c3a730c6b31dad30ce7308c328c0b1b1c3024e63a2764ef2725c6c7208138ee34a8efa96a715ec5a94e1da51e4ee26d3cec3260131a617c8c6897631a4c6d346d58d721b5228dc0570a350a961528bb09c270a8484a4dab8c6636aa156c6931f9108369b8807a8207083476540f985560ab202bc0f900ad0216042805680fb01f402b407980f2015a004c009020502ce00480b29c1b0c0c7b64da19ae236241b084a112b136261c9896a9adb247c489890d1c22244269ec15f0a6133f624c935699f7127c59f4ce79de621f265dc99509a6268214bc8c5052d23ee4b588fb122d325e4a2813b12b13096462891e981f001c4cb8601201617444e084a116f64dac9b44bf192ee3b246764be9934225dc0b58922855b0ab402b4ac3981e0edc5614bb1834a062a5afc7110e1e193427840818102015a225c12b01b1001e003853d054230842258057034a07340c58ad38b7607b2302d10d24190b2e74989a280ff3bc47738056800f180400384fd15a601fc16589bd12c6267c4a7892109564cf2165c0a10c0217e427e82cb15d6174430080a109fa001c03f82130c0a483449f891114af4cec36746058ba2028427e800700fe0b2c8318967124a24f44a982fd011e293a165c601000e02842fc807f02e211942fc8601014240220b8c72f14ad01fe56986010bf2001c27e903500fe02840b8872f1bdd05c60509173233501fe5698985206a18042fc800709fa18147a485d10a7a160c03f8e6f07fa191c612857080ff234c050821302e22bac5af896712a60d9c18a80af059601fa5afc69322952bae4e0869323252b6e5f48af295a7028430085f9000e13f430286030ba214f43488ad312a625444a3893f004e3f8c12d8ff310fa2a7c4a18adb121e008417a81c717d20a5256dc47b12812b4e05086010bf21a5427e8ad3206a4672569c0a1000e180427e82130ba24a1443e8a9f15b635bc39e857715a624a256dc6910142001c01386030c0a18047f98ad38a7a272a07ac0f500ad1ef604b82d284271ef46ac8964800f001c2dc912715a5001e569860509fa14f410980070b9e07640f6400795a6191c8e080068427084c2ac4ad380ae18148e1844b17623d2407a848f09da001424985b90a7a3b7227ec0d515a63d2407b84fd09da13a44f1c0050cb70ac47cd45bf8afe24f227ec0a115a63d2430185d117e213f44cf89bf1fc61acc43b8a6122e60aa426880f70dfa4de41cb85bf24ca04b49d344fd97e202843008adb15a613447a485d10d22196c27e93dd16be21f454f9209151d13f607b83591ea613f434884d101ee02842e885bf24124e9c35986fd092e2baa27ec0f706b23d4c05089e302b62f849d384fc8cb73d2407b83970cb6278e1ac8c268cb717e456d8ad309a218040508bf10d2217445af887d10ee220454f8a61103e278c4a68953128e1acc2558d6f0cb61be25afc6d11a0a1b64749834293c72b4c5f885d1072e13445af8d0510fa21dc44087ff14c2207c4f14b5f81422a3c39e82f519be24f24f1c6910d662bc485a89e28cb7196c28549e396be1a444f1882a98f3323485e8a3e97e32b6c3008ad31e9214f44de895101ee2fc42df8977274e0bec5f045bf81ee0aa47cd80051a360eb409683570b7e315e815805697e3323410b90bd0b9e10a48b64ad39e9203dc5698c8d1ea604b42488b6b87fa45b2569cf4901ee0ac43008a2115a6015c01b812b08964f0256dcf4901ee1814301901116d63d4c2df8adb1d96125256dcf4901ee180c8088f53054609b468d8adb00092dae29e8f4524f92b6e151916915b52b4e8b48ad281ff03fc02b42b1855e0ac2579cce700092b1628090b894671a442be8b6a94573b7c75949e382823b420b6c69110ca05b45308af0821f043c08b850c8b7b26e435b85bd014226424e2c5831591231613b898290e70e2c67d473f96ee267230ec2a7242511260ad8e6e854f1a4c4dd429790e625ca126c591052d06d66f88572818b07dc0fa9045052206d204ec97912a633fc4eb4075813a0c742c880a100ea093422482a7157e0ee406244498b223d62126c09d049a37c4153c31d0b2202bc4ed424d813a0c742c8807b01420754564872e813b02742c8824d004a0a5e18981c7183e2c6482282410369093603d809d052e09340508075105e0a9c1c8c45b0f290a9e821930b208221f443b8a6123d2176c1538a610fe6) (q (ReplayFast.packedGroup 6 0x22d41f7871d04ee395475980d719fe4c4c60443ef8b420fbc01143f59a662ed21eec8d1108a162c1ee8df107ea00121eec28f1806008c60486c71cce43b41ee8e5514c61e5486f808f08aa29a443389c30afa1f2c4ae479591a216843ca8d5d1d65298e468858b198a0eb428d4a5d94c60ab21eec8d10b163314363828f1cce22d486f83dd151e21945308b450a36219c53f81310d8e0a3c73390ed11a2474c36685f119fe028431d8a2d14ba43a475945f190ce29fc8e984090d9a0d4c438874301ae1b1c690839d17be0f3413d85f0968b0e5c1d683b705be0d4c67f8b450ae50f7636388d1116a437c2c58cc501f20f741478e6705da0e5c0ad83b702a633fc8248a2d1d96358a601c8d10b16331407c828f1806025418688b6980723441ee8f0d01f21b1c1478e671caa300c17682f3062a073c86f80051ee2110422e817316b645143638a7f22be125c29884ed1f4628b27b8c0d715fe219c53f8e4a98070d4c14788d10b161b1c1cb8c03228a3acc79983b719fe1a4c55e8027111229fc6904f339be240fa786c0f91e1a4ebc1764f0d8b16331407c8f0d05e6073c794c51b00093c3616f81b5875a06d2601c6c711a20fbc86f845d08820a3c2c585d11e1a0eb46014f0d9be23ccc0024c0386a60e5c06b8e5506e21a443638e6721da05cc0ad83b70a6233fc24b921d1506300c43b857d0f8e26944ae85ad24810fbe3948dee87bb23442c58cc5002e23442c58cc5051e17446f88573039e49140028023087a0fbc33b8293008e0f72147c8d11e1a18ec88386c719fe18942e8828f02623aac06b831321be0c2c72a831118120bd45478b5d10ca21bc2048a61154228c41cb839f1e9e17c4052808a9e1b1b1c2e888d1051e3aac06b830b1caa0dc418990df05ea03e40e3858b1ac2150c00b8a8f05e6219c63b83ad14fe441c5368d20851f3aac18981c720b2162c0028df1051e19dc33a84410e5a13e483c4eab838e416407c8cd31702055c0028df12761357675582b30a023572755c6c71e1a3aac67f4f0d95ee2342755c5011ee21a4c75586c7093601d45164eab9aea035a6aec8d10ba206dc051906319fd06de2c4871d1aba18ec7868a850ce60edc21281b68f9743b43638e67134a17842f188f505b60d9c14e8a2d1e5239e405087bf096a33fc6f087371d561f2a759ceb3133117c62ed89a50be24f322edc5e30bb64f2a7b8c4d9224a3ace2ed899a8de313943784845908a2602733c2f52286399c49d8977060a0bdc86f801912a1399e17a914321da3acc733896e9d6743b417a91430bb625c4733c30505ee437c00c8e549b2f365c8768c090606035a72ad3bf1291365e49d8923060625da604c91d0bb6246a5f6c58b087a19ca5e7c87d10ee2a7c5308a8f0dfa264c26a899e95cb483c0a880088eef35bc5408b4c89c7138c1d086fc8a6f0dc47d1447d89a214da209cdf10ad9040e4ab858f0f2a11f4081841312ca108464986cf1102207c5e7895917da256c3bb86af15ca25525f6c41312ca11f421081030f2a324c367887d0f7e255c13b89110b1e116c7a88acf12aa24fc8ac8c68979f104c4b2847d0842040c3ca8c930d9e21f44ab82771222163c0508bcf08b62b3c5f64bcf92ce104c4b2847d0842040c3ca8c930d9e220440f887d12ae09dc488895b0d263952209c9570f7a104c6cb89588f7b1c94729441392ae163c3ca896108fa256c3bb86af0d56104c38b89550a82259c572895f1d66205a3bbc10312ba1e544b0847d061e0c4c8ac89290af62f3a209c95b08da255c13b89110b1e1aac38b89551b1a040c4ab858f08fa02d40b58f650a1a24fc40d82a1061e3db43f989cb1811040e4ab847d0a762dec4888f710f7a1c5c392896712b6104c4aa893f0206399c4ac41039ee21ef439289570eee01ec081807e8f7b3dc44ab8b7b1222163c4ff895500f61ef44ac4f7192ae3dc44b38f9b0e3e394a7cdc9570b1e3dc44b3895501422564210896516f624444ad8f9b159e24fc560c08f15813e6e4ab8f7112ce2554050895912ca11f45728f799ce220627b8c42112ca255c5bd891108fa23843768f7912b61a4c73884d9182e1ff440c850d157a2bc44818f709ef325944ab8b7b1222163c23e845b159e24fc99d921c8f7b11f49928e53127e256c2698f648827160c20982a1061e4144807838b0f793dc60b583a69e4310a485f47958f2a24447bc8f208f2b3de43ca8f709ef3255c230891108b63dc64ad80a30842259423e88b5262a24fa7b6c30f054207341758a4d0167055c0594f0f8a823b8607c868c88fb11f42808499241a25644ab8d9780f6163c5c4c4cf00ff150403f47778b1e01ec05189611d1a4d441ac8be3127e2554494828705ee2dec4888b891de61f7223ec95b08fa255c2c7845b159d02fe22a8777017d338622f8aee88fb11f44ad895712aa116c5b889650942256405089670d2612cc49f828b11c22b2448882f91ca61ca44b08bed10fa3b646588fda97db3bcc49f4a4b8b2a292a57bc71d20392b96230891102d62bda51bcd9713ad0a2e210828b06a73b841a9442192ca084c05088ca85170a2c5af8966851728dc3638d91097640944b1828b127e2b944ae853d249a1082572cd91097628dc812896315ca338459f428b92aa1af417d828a946f1a0c4aa8a3712c61c94814880303d624441ac9331127d) (ReplayFast.packedGroup 6 0x44723ebc3191a910b6e4da82db0fae288c1f0c989016226ec4da89a30b4e294c4d683e116f62c664d185a71b1a4712529c98905e224f41f089531cae25e21f0c2f1056621841f04a23934626ec81789c08faf0b6c4d189b5137640bc60f42db8fae26d44dd85d50d8e20bc36784a1132e03548b240b185b61c7c153882d136a294c058882f1446254c567845b1311288e38f89790d8e44541b8887d205640246b188a9a71631b4492482d85b61c7c15387d793821ef44c442db816218948fb82da8ee331dc18980f919a50b6e45482db0fae1dc44b647d78d8e189470491428ee30a9c52988a905b625c4363877105962cc23b8c6c701422fc44b542db9152294c153882f05b624d449e893101422fd4497453980c2017427c844685b722a43638b19054e02c416d80a10e5e1aa499280d508c24c5a16dc8a90d8e2c6415380b105b636346c0872f0d524c9423091c485b722a452986c7163202c4312827700460b6c1d783b5076e001470390cd0ee2450c16f86ab1c9620b4384887f0a7210ba16dcb190c4a02c413b80230e1e1c5467a86870d1214ec2a187d71d9229049128061115231d40328a530902040c59882da8faf37e435287d691532c6452982a70162189460f8c3d115225dc13b8be91047268413b8923197631445118f651036208c4a887f30e86114c04487e706b22b6449d8e0b98ee42ca61ec2a7183e2c6452982e513823634178827712f224942d38f651f4d307e050807b13812fd62ea8eb496d302540434b19963202c431288a9163202845298c5113022cc44c34b19854e2622422cc1f108a071c1898b190d120bac1208fbe969714ec7404a53854e26ec05089910e3e26744178625016222a44dc849b184a25cc0b584d30a1a319440c48a98e2e3a2c35582df0ae5196624c92d2854f02c432c83db137239cc03d8a650dda0a9c61288a9002a4c94081872505ca126426a903291531bb4757865907b626e403d8a65184a137c4548c3d05c922a63de898287b7196461286ed07b63abc04782a711fa39cc792837112c2035453284a11e3e3e8a1edce0b0d8e450c0588acf264a0c3c15086ed0cb20a9c46286251eda15b42b98687038e489403b8089151a3d5c1cb8991275203544ce852707b5196605888a90d5e0c5432c48a98cb211844e646598162189c5b4899b0cb222a45674a4f8d26331c52989028cb3189c3768f47169626cc3158eaf17ea12844c780d502064a24739829d011e0be453e8a4f154e1f6c32c4bf58dda3d1c757808f0c4e2d2c4d98f1f223d22a622d89cc8cb319642f585ed115239040b093cc96d31bb47a38b691ce52f6e26c86931142143432b8ecf10fa3f8a5b4c50116961bb4058872f16d24c947574b698c4e2d2c98989b296972d2c13b89cc969701ec5328e730c4e1bb44178f4716961c9417292e309aa12642868f65102e3abc530801523d12d2e3768f4700f62994739862701621aac5a5899b0f7a26025a5c4df0dda12647b2830f1d5d2aae0528397199529964c88627131d27be5528a6916d21542058d02d0c4a3f5c7ff87171d1601ec1d78103016237bc462831517d63d744bd85771ffe1c7c2c88583155618944f784d1105e2604496897f12d2299424c8943116e02245ed4aab9262266c4cc896d0ba629945a58bf5128d051e0538146816302c42c78f1281633ffc312858f0a8e3a2c1d787170e3e01ec2328aab01613ffe8128fff205b40b42c79070a05b163c4c050258b1e26042c78987205a1c7c2c1858f0aee20bc4c1897b12fa40944bf502d8b1e41c47eb502b8e3e2622813c96b093625da812c49b204d3ffe0508fd78b1e26224e8c9d114013f3639281749f93160c7004fc581123f061ac87e69f5718cc2e44f9b8a8e188c6bf4f719ade459c2bc80ab13752896512826d091e124c7b0c4290009289607e8a249e1b1aec31390169e03164c58c4ed789c61d62759cec305a5329e26984d9194d39e66468d871d4a03f47804e6d8446396c33b4e5d8562306a3f3c2a10fcd395634884d31fa602dc286479589e21e526b1c9c112f226b44dd8d411279357608e8ae49a5719442784d2184ea472a687c5e5099930fe387870d076213c2604c70d256a13c2308d0d10c224ad40024c038d1a01f445b4b45861e326a38fcb450e3e0ed41db84f1157200125dac91512d2250c14e835b05f239e216dc98f123a252c49a82fd05b52d1638f820491a3023c48b42059ec23b5a017c61d02061bb457588d10bca1a4c0138a9d0a02040c30e88d114c61a4c493857b11ba1afc43b888314c21f1c3a18e5904ca45141ce8287198e0f341e8875913aa34ac0838e5d0f0e1e9c19d816f005e0812531c693027523463768de1245521162c88abe8c3b1bb430e42658dda2504132813a8f972cec61f82ac818b22d418981c701891e5673687108be30e8468740dfa48a037a2d0c6cd089d0fbe1d093d087bb1c8465684f10e190a3e2508b3e847316348fb40d791a2174436388450b160a3c73383dd00c218f45f68d73087a2fac33b83ef21be16843908d33220e1b1c67f80d70d221a2473390ed198e08e42f88a8e84730a4c121823927ae0d541cb80ff11b628b22d0c6c721be399c7598a8f10ce29fc2d08cff014228b4149849b0472090c15c91d28b431b1c376872c87df23441ee863d108a17445f6828f0d8e))) (q (q (ReplayFast.packedGroup 6 0x1b3a031c4970142155c4e080ad0e7a003466e8b9f0a4e281c031853d000e3a042794a07814203540a7895327160acc98b47d78622019239ec0a114bd1a6e2bf89ba8bdf0d8454145a7861a4c7a056c0a10aae270405684970b0616042c389bf137605dc49e88bd238612f43eb886714fe317c39e85ef136a0aa49e9820f1a62000c2418005075a0d5a2abc0a10976281c2608557150e4bc476585a70a7630847e48587227232122d3c557140e4bc426084bb01421a6c2d392a5035a06a411d82470d1201ec4df91c701fe0d5252fc9bf015a2f8239ec0a10e791f5e29d80ad092e02848e184bb097a06b44e08ae30ba2001c30d915d00c62c1c4df47a38006001239ec5d1000e457436745bf85620d52056c0ad0142254c81a85be8d37155c543856489e7028406a84f30bdd16fe006893d05fe26fa056c2f5014202b439e81ad0356281c8e1800d02ee16042df869b006e106c700473da1f20b6401b8ae2815b0bd4050873d137e00342ce86ab0fae149c00c80ad0e5d1cf6050873d034a06ac49e8309012a249239ec2f5175a00dc29d8ae28d370bd42df9011006e411c87c8ae28b7f0bd475945578a76155c2d3ca070142125c691885b001a24f44a989bf14321cf2211cd6f04e3297c3344177937e26ec4d181770846169c4d682cb165a27046768f35132e441c59f853d000e09c22d3c9bb084626fc3d18f70884705dc4e089bb232e27042f289ad0a7a17444df82cb167e09c62bb857f127a3a0434d41779312307c159827112ce25e439889bf1376268c2118997187a26b424489b50b4e328478d927b09920414095853b02ee33f459f83e30b7d05de4d681770ba21f020bbc9ad211a14ec2c2857f060a0a1c45e856110da21bc438818d10a2207c59d89f7107218a478c835d02ed33f62ad908a994326b430a8c6d87ae1f0261ec9bf137615e421189971b52268a41cc4d719f9108e60f8731137e26ec41c9015135a15e42118d6e983f09c439889bf190a482426389bf0d222a3c60f89ad10ca161c4ff835310b1307e4df8a8f10ce2a944dd8579142e125c6e1854a84e326fc4dd8271135a15e43988c1f167d09c613889b50e62307c4df92af13fd09c63988c1f137e09c44d685210d37482460e42718b5625e44dd854704e2254c1c18f890dca1b9c20f804904921a6c8094c1f937e26ec24b9067135a2fe437389b5070648244e44bf9a54e1b8a5c4d00b1c721b4c4e04b719d9604a40434a0b912a439421c49d1a446486417645ef987a259a193c58f064d0a9e2f28c88841b17bc4e89256837b402c06a821282772dec58c8c5b02e2003409d82a7041a03543498a0b037a25344a28f9312962bae5d88ae995d23dd2505c995137226cc5d8888b0fe6480a0dec1bd15d636244b5891312e22d5c5058bb095d72bac43e887714c23bcc156891695d70dc488a8fa3131d083600682a702062bac30e8265235a1a4c60f413b8b362e2458c8171001a08340818aeb04ca1a4c09d89450942137c6ba420d8a7a2c642cd9139055231cc1068f4901e6196c57983ad06ae16ec704420d8a7a083258cc1710b360c9a4fec4a1131d0b3629e82cd012e3d242af4327a64a4014567420d8abe157443d83d7089905c6006859b02e2083451182a7105e1ef45bd83271632262c4fe8bf905592c6624c8991131e25144688bf916e5288e29e8e910c0221ec2ae88a9a0721732193cd8d0d263282106c171001a083406a82fda0c6040a0b8c59b002a05c49a8807a82e314ec2cd885b20a20e2c0b88ec305ae13ec04b41718b36216c0d290510716025c3f3409d8a7a3a4430093290aba3ebc1eb806101361132006c93d16e2268c4c4809d0b3622a44dd80630a7a288c2af800d02e2372c00a924d124a040c2d3832682e324f4454898916e22c62006c09d1312166c45480630a7a288c2af818d0aba0f5c5b8893d13820b2c636895310f605c449282fd001a040c06a844c99ff3b2c3464c6d96e2262404e88a900c614f42cd8a230aba0f5c2af81ad0092069404b89c107c20b2c22787f310fa3f043694a2396e2027445480631346174430080071382402c27988309153027451189790146270404e898916e20dc416583e1166a22a443e409d9ab2254c63680a3138224f44d681931ac620bc67f8bd30139358e4c4858f1ba631b65b88d59127a262458cc277137625e44a989a3124a2c6406a810306b631b43ee8ad89ab3262443088b500c6150460147238b061c8a6a4cfa31f8a3e8261ecc4d12a52dc65b8898898070c3c1508f6d1805303e4fc8f5296e3303c1c8845b0b1e2dc44e08c3d1ac60f861f08d58987b116c2c78c3c981f116c2c78c0f187b2b3c4a94c0f92f20e44031854108b6163c5b889c116f6303c492855f031a31a43e18a73169d307e1ce8c710276224449387431bad06f64b9899106e2128426f81bc97eb0d3c1d683ab00092fc6023841f2785294e030805d09fd288e0a7895287c30354805417188c205c216dcdef12f9018e4dd89b505b621f44148a2312a6294c03d898905e224f479f89ad0b36018c1f04a539312288c4a989c105b621f4417897906e231b44928a532716358a529ca5308b63d42529c9c109e60b6a511c2db10fe20dc4da89bb016220bc51190171359288e4c4859b14462b3c992845b07c21cba511c30f183e0b6c43e87f3112e) (ReplayFast.packedGroup 6 0x30c3b9c229116a23f2114c02b005a0134014804b279a195405887e2818708a446a808900ce01a4427877301860c0c47247e380d601b43328ea30ba2174c2bb8e2d11e908a60f08901063622c447441e1805600b4025804d005223249e5857d000e1f8c4828229279a3f2c0f0886f06b22a84168808900ce01a417a80c3061a2352464c7e3120a08a4044802b005a0134014804b000e4f3403380690a76232458282f5151e1e0c43788fd1542290c061809911a92326035806d0aee160447e85d508451f8e61e8229011200ac016804d0052012c03380690fc64f2c7e5886f10e22a843a180c311aa46dc1ac935b11c91f8e29d808900ce01a4547886f1542030c46a8099150e2b8c2af422991ca0c1454788710e863d0c9ad41e19b0635ba03fc8f11212136485a4007953608a400389050a8223940f08901060a1f8c47a878311fa17e472881a5183a12844768ecb00fd149e29389c28f0701ac036857f0f0622f40c6886d0abe214456547e383c224044728229120a01ac0368f910afa21b442888c90fc623f2464c06b11ca0784480830500ce15f454d88c91f2107860f08229120a23c42558f792519078600388e51536074438f8d3911fa217c0f0857b11ea2c64474485f85ea0c0c357845f11a907860038d3911fa239454d8229120a07849ad926d06b20d841cb88e10fce2b2498f8c14800f08a4482806b009a012c016802900da00ac51188fd000e4f2c2f2857b0cd2237451188fd005600b4025804d0052001c9e581930af62a6c2a0806b00ce213c3ce8d2903bd09c613888bc800f296c51188fd10be08a44828a9b0a8201ac0368c110abe189432285d1000e24244768665109a29fc7ba4c1190be2a6c2a0855f1d62173a52dca9b15da217c54d85411a4d288e42f8a231c9e23d2511c8dd0452241454d883d0372281c47283710f3e1f7c17b935a940f064c035806703b60bdc472485f91ba2a6c0e8804d009600b4014802b10be4f2c0d9817b140e20f447e4a078452241454d854100d601b42f2857b0ade18943318c2b109d22a62fc8a0690bf23740e8887b10be2a6c2a08e270ae1217e0c6855b140e23f442f89010a82074445480a10b9a04ec8cf48a98a8222a242fc2ff0f0715fc29388bc845308a4472452794b63a1a287cc9d1d1908a628788f50a822a6c30081d10a4e24041828229013a0fa65f08b86813b3a441f486010aba4ca404e919e87d34854926422983a22a6c28788f50a4e240434889ff0a8218042ae8e9111ba288c43d846d014217242e68a890c66103c114873111c212ec15883e92209149e29385410c021574748801526a24322293ce91144633cc0bd8ecb0a4d143e54d885f1202239428782f506061abc46a846111d1143e42f890111ca313447e857b00d601a462780151822238447881e107a64d6c1ce83590a1e2a220f0ca9b0a8201ac03387dd0fbe1e7442881e10f063a8a287c06b00da143c2e88669109e1e74743818d177d143e00a88e100d201b437586e5092e1c5c00684d5073a143c797926c989f2a6c62688fd0af6151c2a081d127c21e744278cf51d45217e4728c4d11fa15ec54d806b00ce0c146d1886d10a21e7c751885f03c1313605189010afa23941828a9b00d6019c4e188c990da1e7c0f081b91079098e2e486751192098c1494a9b9536307c4808c3d860a239254dca9b1202307e2c788e898231c943c74c09847a32fa5a4c72510052a6e5a4886d0f3e2a6a5a4c02b005a012c026802915c629649e54a9b805600b4025804d00522b8c9e5857703a201ac03393e103c23a1c0dc818d1692302447e8ec305ae0d6454d4c098a8218cc2ba4a9b91ca368c54d935a969302242bb8b4913852b8e2c288e895af15042ba90bb05dd29b60e6809494933e6c2bc89ba90273a9401f42f1841e0d52006c2f11312116c34e800c8c9b1c9435542f1801a0bc432685910d52313c397464d85e2003432680a3059606f44bc89c1166a21f43f980a323491936803895285e3268c006898908c20bc41658d350106254a279c0d901ba117446942c594fa0b148b984f2894f3e8c4c842c58d7229b453f86b906ce302453e86d3102610240508993094e0b144db8cb10e6e25d46088a7f18121b1c53e80a1102626dc2f289a905660c848a9853d12ea174457187b924822b5c0fd80e50b921734325864d1f5e001452482f920ee2482604cae3173f18ec3908c0897131c84583c63518112b8e0508b888a4b1c7c38e8ae70c6a1c3c1cb815b248207ec2e584290a4929f653e873d14fe0d9c5718fa3132d2b8e5cf8a7d94fa1cf453f80a1160e2b8c4d64b078142003403a85911ba52b8e8ff89ba94fb2b8c050873d14fa2c1c55383670d8e0a74165845f26dd11261a5844895c70d9c39e8a7d15c62e7e38f8b898d8e3144583ca7f18992b8e53f8a690d8e265c5c4845f18c129f653f86b906ce1cf45cf800d0da61c7c36380a118a1297e1b3829d058222e471a4a078a823eaa39ec29d0d721a4c3e645278a7a3b82162ca7f189a2a9c25584a111e223b42938901058a023c46a873d138a23d239ecaa714fe0acc39e88d91156239239ec6b1118a179454e42c5809a012c016802900560d9c14e82c1058a0bd439e88d508be3c5c9e581930aae236239ec367053a29f4472455797c601d2293c69109e71ae46cc40ad9fda)) (q (ReplayFast.packedGroup 6 0x33600380cc91eb001c65a48f1800e3262404c007101123b60038ed0820f001c083454f800e153a474c0071cd523960038b8e91c3001c63d45f5800e17d246ec00727111216003848491b3001c7924811800e20421bdc00706f5235600392749193001c7ed48b1800e497a42fc007164121560038ed88dc3001c37044a5800e1292422c00720b51f4600387d08217001c085481d800e38f23f1c00718651f860038e828faf001c6fe47a1800e3aea3cac00713a91d76003875c8eb3001c3ac4739800e1ce2027c007009d1d8600387608ea7001c3a94755800e1d5201ac00700691d4600387508e6f001c39b474d800e1d323c1cca712d91dce21684fe8c0b18143674765a18225fa3a7c45d25f102ce17780b305d510862c9854115b509a613484208e7b4224024466381ae1b3a326c0070ec9176e0f58cea8af712844c8452789423072265c499182505b6359816c87bb068404a42a789421acc15342ff93f2085c9634001835600042b242e78b162c241338a8483970ee413a81ca852b3b2c07a808684e30a840e3830b215615c476482d284d3232c3628994845336b44a341df842e015a0e1c05f17e903064c880a3132501fe2658a0080db0ce44bf4069808e0762014c74f000f0304376800711b200a4480859103862414359869300d2237471288fd00da23c403f81df102e29845ff86f91f3a23e2036c0291202001c46c806911ba1644533845b11d101a600388d9005224042c883130d3a071c0ea806908be116c3948025180208a414a40698052240400388d90182070c48286b30dda23c403f806910320e5c39e93ef11c101a6034806d03be2adc55e422984d221120e1c00711b200a448081c30b22193447880c100d201b40ef851110361ffc66d81d3814a276a0e1c00711b200a4189890081bf16443b840c18052240400388d90b221dc4484406b8d0e15c2033c71b13e21f02026c72107ba32b43208794809706ac5d6402b81e60122014c1d300d601a401488dd11ca2a3c437887115421d0c9ad83d306b60e5c47082a90096001c46c806700d20bac17983110055012e00381c711b100b617587d705e500ae0528bc28053001c46c830b0052037c478802b00d201b4437881f0a223e0c0e1402b83a62a3a014c2a1000e2364185802911ea06ac474859f160900a647488d5000e2364185804d009600b4014802b038e42cc85585930ae2055c2a08ec921f203049e6818d20b22e5c47e41df89a6070e26c8a888183074c00388d900ce01a400290a303860e5c53a88e5014a49b43f080c083a7239417d88dd060e235400388d903a623f40e390ab0b1a411492241db8d761bf20e9c1df11ca0bec46e81db11e20bd400388d900d201b426c8511103a205c0e98a610af22dcc47488f511f214f40bd41df91ca0bec46e81db11e21a4400388d900d201b454484d30a22206c3ff8fd3014a42aa0e9c85103a63a8a0edc1db11aa0c1c47241db85ea037c46e82fb11c9074e312800711b2189c47c854105cd037e00388d901be23a42c980211c6202520bdc59f1cf5037e00388d911d246d40ce845d0042037a061cbbf0fce3154546817b1acd001e07c81db000e2404061818d005600b4025804d00524f2c2be8c3d0a4d06ce6b78499166d001e003882f005600b4025804d0052076c9e580c3031a4f340d981d30af623f44748391014623c448285db1161074e015802d009a00a402593cd00d601b4743879b0f3a2a944278b67120a028c47e80b10ba6198a0d9cc1f05ea00ac016804b009a00a40ed93cb0186063400393cd0d5608a447881b30f361e84552881f216a074c5b3890500f61c5c47684d51211074e17a81d10af623f4474801919ca316a0d9c2f5005600b4025804d0052076c9e581b30af6074c47e8a07003223720d9c2f503b6030c0c681d100d6019c0ef81b90ae2150c0d98da71499076e0ed88e88453217c47241db800e030c13882290a7616142b88d730c4a05ec31d8909005600b4026802900964f3435d81b9120206340ed84df19fe23b20edc69100d6019c37c888b0f3a30f40ed42298722028c70488f104522412138c5850a7606340e8806b00ce01b413889010ae206e409d8b7b0dda1c7c47288d5151223c41818f83185e076a138c8fd0b0a14ec2bf806b00ce15c42b681b90c4a077c9978ea2845312ac312863b14f22422061c02b005a0134014804b000e4f3406188dd045224043b9890505fe09c447a42ff85fe064c2be865f15763a1a138c02b005a0134014804b000e4f3411489010186237417f8773120a09c447e86b51ca21744547886714fe275c472427180d601b42bf85d504e11dce06188dd0452240417f802b005a0134014804b000e4f343b985770fc623f457187828ee71dcc47e87e385fe00ac016804d0052012c77793cb032615f474388270f351dce17f802b005a0134014804b000e4f342bf87730f070134025802d005200ac9e58e2315763cfa3b9c53b0f0508a63b98905045223c43928e5311d108a63b98905014623f4003807b11da08a442a881f09a636ba3b9c0c311ba00ac016804d0052012c00393cd0ee620bc3f188e4916312ac785928c8fc70dc417b8fb526b51dce026804b005a00a42e885db03c314ec74440c3800e078448080c305aa0b5c17a835911ca4d6c3ef88510ee5030e0f08901000e) (ReplayFast.packedGroup 6 0x25ac0fc8991009626342f2887d113a0c7216ac0c50e3e1b1c628831904d207e44c8804b131a179406080c3125e20a4615854d128a0634151831b06920b5218cc1f91322030c497896b050e012c4c685e5018a1c7c36380c113163144418887f1102220c428881f0e862cec4fb843306320e3c48b431986062e6c18c8e411dee0dcc39b826111450e3e0fc8991009626344bd80c3125e25ac6a0831d90c2251217fc54505fd0c669d286d083f30304061892f009626340518995116a25144b581f9105e28b451b41f9818624bc45a894512d6012c4c680a3132a031438e80c10c6a2b9c0fc8103195a3f542128589216d07e617b86b9117228dc3dd85d10f8e1492060c0c300962c6c4c8859d0096030c58d8991018a25ec65b89170e3e1a540608c5103f22652062c0c51322004c63040c5818a059e349800c818b19540b3800d0186325c4bd8655018a059c009898b001a030c497804b131a0c9c4b58afb1692321c4c740c586b2059c0628167001a2bec4b581030026262c061892f0096263434a86c70182028c3929029050e245c18183cd0fba1f7c3df8851115625143c7898f105a4eca062c38f12d600344ca816715f6004c4c58319018624bc025898d1a7226442b08303018a245a0b3c167132a25ac061892f00962634009898b06320c744a28d4107c115862f282871f6d0c76187804b01860c7415185611abe22da2b0c04b01860c741f38167059e031459c8804818b004c4c58ce10e5203121f3c2a305a60b445db8ffb03864c7c08e800901290c764b5831d128a012c4c6898f0026262c00680c3125e34e45ce8990863b263c009898b063a0f866278990863b012c4c6800d018624bc79f882513ca3c320b3c0131316003434a80c11f9a059c4b54319801a20bc8058fcd1b21059e32a80c3125e012c4c6898f01623ec2062c32712f5004e4bd800d0d2614046c6804b131a030c49786950b1e09dc48b80c505ea0c3c4b589451ee6009c00988d10326314408180a501820aa40b3839705e606e47dc8b470f35059e34980c3125e012c4c69075190e1f644c785410631031613b89170b1e003434985011b1a030c497804b131a1a543558013014a0314060896b0606059c00a82a9128a0bbc176819303720e5c7dc8a9920e9059e4b580c3125e040c57d912b11fd03166c68c510e5e22d47b94013922e003434985011b1a336c3fe87ff14d229fc40d888b1b6a059c009899518a20f847f18fdf1cc22e6c42286d28027245c34980c300961a54060801312d6263c400854118062512061c69501860304062898b01be003418980f917c62e044c780a500250c665308cf50dfd031606187250fed030e0618c51018a2514803845b12f503164b580c318a21644062831d08be1aba062c0c51322012c4c689950186314438f83e113b221f43f98b4f122d03162c880c318a2012c358869d08b6009406240c38186245c98e897a8187030c4a28319132a00541a28717177a25ea18cc31900963dec4178b2d0cc50c66061894512f62a5c22d898b009626340068d8d0d2638944c885e511c628020fcc08f016a25ac235887d1f02003438f898b166a1a0c47d40c392f6030c4ca82b3016a406c38b87251b1a3dca061cb570fe621f4061896b1f022bdc00640c3809626344c885e5113a25aa025c96b1416003438f898b0b2a1c5c4ca8e7112f6282c006871f131630f44a28dcb122e1654025892f0e3a26443ed8ad920ea0d641cb80c2809730f44a2897b0b36282c006871f1316165438b89950e3a2a5c18c81ab009607e41ac83e70ac2159429e90f90ba220bc04486d6987b1654505800d0e2e265464286830e3e262c61e88fa990b1654505800d0e2e265438f937b1315282e5058c3d96f625ea505cc850b2a30f439486ed1415326643d8d84987b165461e86ed0e5e245c4c589952626167645a894483f316740fc4c8592f632144a2931d122e30f44ca8313112e4c4c4c54c85a63a245c61e89950dda402c18c88970096262c6288d8d06b205ac61b4c3da06a30f263dc53b139530f63768c3c8fef394c4bd45958fee33742ca8c3d1329165666e85950fee282e09d897a8b2b16546ec9325122e25145058c619316313e1c8897a94171fdc006931312d51fde3fb87111572218a3fbcc9b05ea14ec2c1834b08921c7c4b593251bb2251448b870f20a629046678a0b02060a741ad87f6989b1c3c79085c6987b028c0b8897a9867402c1d78268985f018402e84f8983f1b046df894e982304ac1c582d2980319440f642ab91fa1d32059c2ab01652f661ce800c9787174c4b7484b9bce212a5d6cf3705ad2e3e278871496e3174453c91428fab0c5c3ea4b198a822c62590c1f10f292c6632385ce917f13e445f80049613040c1ce8eeb1ad9110e9e193471a02110a571c0430c1e09045214adb8c76233a431c3b510c52b2e29d856295931d6479e4abba516254a55bc9991736246a54dc3d3045a1f42544d0a907a91a7e0b1848487471a5449983a30d3d29e62a285cc94eb251480c895880b702c402d4a678a7e025252dc62510e9288e0a9811f06822f62503c0fd1d8a0d445b8839480b7016c4d849f9842e4a624eac5e30bc21d32484c99f2216134c0508992920b0dbc7dd45f396ae2452003c0070be524060038ed691fb001c7a243a7800e0e9a47cc0071de1)))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c25580770f1e00bc06a804b00da06f414b816700fe1be4578887d11021ffc40f86f117b623b21b2c14f0956003403b878f0d8e06f439786a91bb2119409d8365052e2cb403f478f8d8e0c4c39781d480ef1b1c041814f0d8e06f42558077111622243f98a7f0da61dc61ac83490fcd01de363832703ca053c00681bd00ee059c37e8397151a438c62a4077861e0a847b684651e2e01dc69b8a8c8e4b02943fd8cda82130424075406d911229fc03689828b3b03b42cdc77b0f29118636381bd0956003444487c91d790f8653087b71185053e1f0897d029e16744be83e10b36291c4cd814f133a1754050804b18ea383c0f28c8887c325f42c7814f133a26642f2897d1c1e0f8463a872508c224643b88a57128d1dc60a7899d133217941f08c7512fa1c942308e0f0d8e0a841878f6d0d9e21f43f98453011222dc3b880828e4b0f84025814f133a26640f28725054e0032392c999029e26747078acf0ee2251c4988d4112d90f860a786c7014200341b2897c829f25f40a789a30e3a18ec7ad8c3527c9053e4b683e10096383c45a89471582053a1f0c1e50142035400688b502061a4c4a38a7d11120d1647f896c829f012c5228e7d07420e7c3fe88e111ad031605c814f0f7a031441889430e4a1e3c38f8981001a0d144968b9d168a25fa062c7bd104602e408189e50e3e01ec06283e10019279638f800d0206028c5f18a62906302e40a780a31305208e38f80b90e4a36747e687bd029e003405180b1130626044bf8fb1125a0c4c0ea47bd92d2053e3de80b9930e02e41c88987029e248c23088230d3a20c2411c823225920c60a78823138202e445a8951037a1a4c27b896501aa314434987fb182e2bc437888ec829f208c4d08977017222d44a8883118a22d047b240b98172208c4e08987029e0d9606a8557064e00ba05cc0b9104603144e08987055a163c4fa40b9829e26ac41180c511161fcc7a081bd13820d9447d89b901721cdc2f489e493eb1894576882c93cb208c4e087f310521a4c4c381bd029e27944d540b99046031444587f31e8206f44e0836511f602e24f2c455089e152c73a8c5113ea254422d8a9691f722243e4888b0fe6128c229810908e502e641180c51382222c3ff88d711221d0c4bb89b9037a02e447d892281731fcc52784850f2a0e7c22a80b9016e0f4a47dc8291372261c0a789ab08c21a7443083df13ea1542471c4e315e21e5245fc1bf13f1215e42b816e91730ff400248978dc21d32443c75924cd215e027878a909f10d401a87ec829f053c4c3483192ee208c41889c0829f053c18789510626208c4bb8b7b12462704349813b072226848968f65004e314406a8964829f208c4bb8b7b1246166c4e086ab112e1cbc4d0912d029e25447b28c511063035498481029047261c4118861109e1c7474d931d148e4e3441848238e3e02844278be912ee1c744dc8e9b1046261a427ce9b0e3e26840508c511976213c491932512a23d944bb484f9bde261a422c3af1b0d20c605891d0905f01741d984808fef183499f464ba48a33ba2ced035027507962ce8c750b3a012c35b81e51b1a1c7440087f710fa20bc62f88250c9520be8618dfa904b191470447a78f4e1e52400cac513391fde2ce8c7516551f7e08f8ae48daf1f9c1d78a1f1aba2a32357c48507a9168e45a80268b3b1674050800d01aa040c0f286c70e5e22d4114869309ed167605081e50d8e1cbc2d18623038e15c429d807483cb13440f286af0c962b9c6c6859d01aa040a2cec6af0c9607942ce84d115ce0034992901d20c51abe2ce93250d5e1ad426886d71b1a31d421c921b10fa1efc6ec86b11c391b5e05080d505fb0bf400646afa03a07922cac625119d079635785ab0162165408181e50dae1e0a386c49b12f91b5e35c8a1509991abe32584d10d5e2c9c00646af8b2a07943c18693020638dc312859d15d9165606a84d10b29192e358899a83cb167426885d10d6226742ea85e51336266429e86ab0abe1574357853d0c960284994919f03ca04ea325c4d11b1a1c34994864b1f5d1ac626c84d3001a028402546af81aa3634388870d0766192c45f459d9436167426c800c8b3b286c05084d30095165621c8d8c8a4b373c6c8896687c30e7414e9022871f26b44da89c913750c7618880f91c3d0c661888241a48a0bba0fbc39d204507d60fa824103ed0b56363900b132e012c4c98305151e21945308691198d0a661b98b6510f107e62c5863b05ce42da061c04b1ade264a060cc3f2015012e025898d018624bc062871f131603040fc89910532265438b896b050e0b544c7882d0ba6395c330894510ae3e243a1897b13ba0d64443891708c22bba16ac0c50e3e0a644ca871705aa1b9c4ee812b06321f9c4a2431985322654062871705aa1b9c38f89dd024225ac025898d018207e44c880c3125e0a1c37285d103260bdc18c835b143e040a16ac1f91322030c497896b050e031414c89950e2e0304025898d06b20b542e886071e3625140c982f706333c543ee884f18610b56062871f0532265438b8e19146a283a14cc0c503f21c7c36389911316030c497804b12d60a1c18c826905aa245c14c938f110e3bdc4a28359072e0a8c1a8834f176e4c7c16b429983f22644060804b131a179414c42d592f6031438f86c718a20c743f982d4863b) (ReplayFast.packedGroup 6 0xb1468789450eb63ce4970476386c21ae402589930afe0c141c88a828eb7263405089ac8e83115408a80928e533be40144725855e4a6a38fc6451c0d1c766f888a48daf088c10d46c985d215c2354c6251c0d19e6319867687531d841d4464d95e6018473745f38542284a224c5810891034e0698a0c87630ecc1d880050c8217ec50684290b960cfc37245eda1ca1d0417945898ef604222bdc63b0471155e17a8e7b0953493c2544555925e028449e44e789661cda230c5e5131a012c4c9839108bf40d4497445b925e1b1c62882c512b2012c4c98d6b20160f6c322845f08b63b0222fc6c70d9235ac8058c510c8a24bc552854b131a116e8578c33171d04de1e6813707a9030632280c087b71b1c8058d6b0e4218d4060425587b61d6412788710e862194530886714fe10242f184a1096a1d4c3c580131c2a1d8c2ea857b0d9a1ad425586c718a2125c47c8e5f09ce1c8427888c7080a0f3c12a83d4880b057c95580b51bd50f6e25a89d4877f14ec45486331cd90e4618284ab0afe22f4143886d10e221443a183db077e0e441e68ee50d9a1cdc86989f687230c1414388bd10e21d0c1df857f10da21441ed84ab07223c744278e68877f0dd490b43918afe0c1445e886d10a20f6c14388710e86219c53f84ab077e04dc1c883d487b717ac20243bf84c20c1445e886d10a215fc25587390eb21fb43a685ed086a27da1c8c6cd0d9627a21b2c75906e61d32153ca6721f10a5e24b8c12844302645338a4283ab11ec438874310ca29844338a7f14d20c1c3598cc7089e23243668d4d11fa0f320ded0691d1a3bfc74841b7893e11c20bfc86f103e21945308ee282cf0e840ea40779172172a03ac6930fe100be2a1809502fd004e017816700ee004c38f800d052e15041ed81b70096035403a8103037a01dc01781b7009603540818541052e088406b88b310fa13344b4422180261c7c0068167005e150414b80d700ee2c2c03a804b1eea088443b89a7134a1d6c6f08d24852f14ec017422189422cb47ba85e5130506f606b8b0b12de08844d3402f82ce01dc4c1829700ee004c38f800d005e06f402580d51e1106f6009871f001a01dc26f82a712fd00be14b807712fe004c38f800d0d260a5c2f28391009603542ab829700ee059c585802f0026040c1b281bc87232ba446d436591a60c3c38f834d1806117c03f41bd805e0c3c15081670d8e004c38f81bd001a0f6c37d8e37111234ec4b8434d8542072c67f81cd18a90a5e00989c5005e0a5c02581b780261c7c0068693036d0a5e1878c19054233fa0dbc02f061e0a8436380130e3e06f400684a1036e137c60b87fd0dfa07ce7ec88d6836f00bc5348a7f1a91059e0178d39002503862e48e5b0cf101fe0b980af01c100be0f9802f0096128403f8077036e012c250807700261c7c0068f8112d100be01780130e52407403f816700ee03542c48df502060bd46e9914501ae2a7443e87bf12860a7452f936c805f059c009871f001a1b1c14b834d01aa00ba1a6c16700ee01fc009871f001a012c4c1855512fe17947ab429780ee01fc0128167049901fe009845f0d3a004c5fe8729118a059c38f800d0d8e01fc01741f380ee250a0f0c4df0d2629843db81d591c611cc3bd80ea836f21f43f985f282cf01dc2c1853b206a417a03bc0130e3e116c03b8a4b1ea204ea03bc01307221b1c009871f08b60c9c03b869d005e003203bc01308b61a74009871f0d8e0e4419380d50096128413b807f129a01dc4b9407f80261c7c00680d50096128436381bd00fe2f7443b414f89be0a9a03bc0130e3e00347c0887d0fe62d5c612890d18fa246a036c095116d004e009806d062a01dc0a783af0e12040c64d8ddf03d2035c7ad81d5118a2c2c058834c829f01b40098315029e0aa45dc90e305d9053e036801302ce1c740f280a100961adc0a784ab18864b0c65784fb248a2a320b3c01300da01dc38783150e0a414c6ec8569219501de03681e5062a004c050804b0d6e053c25580770c761914327886313a20a841548c43226d01de009816710c62ae400989e103ca028402586b7029e12ac38e8c4300ed059e38a801280ef028402586b71ae22094961406d8026028402586b7029e12ac03b8fa30d9e0d642e8816700da07cc5df86d7013635c43228a0480db053c255801300ee059c050804b0d6e1b3c2e88fa306b21b1c14b806d195e0ce418982b922ea21ec0f041678142012c35b86cf0ba206da03bc14f0956079400980a11ff2012a036c0a11f4632bc1ac82a9075e4fa450f4013801a1a4c36381bd001a053c009806d009601dc18782b309aa12ac76986fd15e2138c1b288190a1a0efc0b34365895630320b3cfa30c9a21f444087f3103e114c5cd8fe9012501de0a7800d002601b402584d50d8e06f423086fd072e01dc0a784ab001a01b402584d51aea040c154816717361cec40b416791761c94176406d80da053c00684ab01aa22d40818027243e296c2ab401380da053c0b3801301aa22d40818027206a155a0b3c14f001a1b1c0de84ab08da13540b3832116de053c36381bd09561fbc43b86d30ee232ba0b3c14f001a135436381bd0956040c5b782a90fde21dc369835902ce2504187931882cf053c25587ef00da2eec18a8ce512d101de26a84ab18863e02036c365029e00342c7858303ca)) (q (ReplayFast.packedGroup 6 0x12c4c9896b13221344348886710ca29fc53086fd1df230e4464464185522fd427fc7df06ad09ce0ad827300c213fc1da827282df05bc7b3427382b60e5c268896b0096264c34884f111de32e44cb842904e62644320898d104a24bc1828a5910ca29843b9482580a608e23b9c6fd027a402a382c04b132615f411c892e8c8325ac02589930d2204f45ca8a93044109ce154804b1326014c2688655051209cc2bf8ec110ea24ba144c96b0096264c17a86c3060a0bec1838995125e251448b838305a206340d581a7197e2bf402c42738096264c4cb86911aa2219c4328aa514c22ffc37e898f201615042e385d10c021902029c42d1062014c695899680ab2514076895880a7015431284d100a624bc13982891322012c4c9857f12d60c1437691f10a4a05d46754289925e09cc4b5804b13260c1431284d1051247c43198cea851324bc02589930aee15f44bd898d0882182c7779335278509ce4b5804b13260c1431284d10d222e5437c91f1111615fc2be8a9f132208844c6405392d6014c4ac80ed019342cc4a240538dda0aa40648273038e014c6f8427394a63d8a02ac96b0096264c3828519132e1dcc292900b19d6015418282fb060e24bc4a2891705524a7202ac7050ee6402c393899719d61494341842d0096264c412886710ca2a9c53082a904e60a2402a892f0a8205540ac8d1b152232348ec82f306b21b744a28569057e157c0c9898c904b26440258993138622f42bb8ec1125e06f44bd86010a7a335a3b9c6250096264c3488705132e134437c888b153e25ac3b98a8f0096264c1828307104920c613a8fc2904b24bc4128916889b496c2264825838e412a411c2750f4b056c216800483bf20cc5308adf0e9a1cdc37886e10f2a28c412c85b08057085410781df000a0fe401545a1858a2d6a0cdc6c3033616842a546d99cb21d6447246c38db21b0c17a804b132625ac1828307125e245c3de87a513191ef60d592e1054e022473d857717dd1e96061899108b716944bd40c388b6287406146d98096264c36c892f0ef30c144b546d98db240d44c646d985ea012c4c985470db21c067608eab12f51b6602589931ade219c3638c51142d1b0e4a2804b13260bec4b5450783560a9c5d942218096264c110892f060a2a3a110c5070b3a012c4c982fb060e251448b81ab04424b822cec04b151e264a283c59712f5030e02589930af221b406144f589e21cca19ac92f11a20c4466f4273855209bc139865b069e1f7c17942898c4a0aa4268890701923702128c7df069d032621681c70c92032417942278abe04ce2c2897a81db03b40258993053a13d414440ed864203b457d89970512219c162899507320e6c1cb804b13262a9c5bf82fb053a0d6c16088710e8621bc40f86d906a62d7c4c58133170a3f742688db126c504ce02589930512219c55382c5132a0c841a98b7f031a25ec09987010b0a3a42099c28910ce0b144ca832101da2bec4cb835316be262c0b5891702be012c4c982fb053a0d6c55382c10112219456f8691062233e4052850708b103b602589930512219c5538b7f031a0b144ca82fb053a0d6c16088710e861ee455286d906420f3c1e68e11125e094413f86c306a603b44c685871d2103b6086835b053a012c4c985790b3a089c19a813301da1de419b459d8096264c2bc87a5066f23d42a5425186b6012c4c982fb051221c43a183cf053a219c55382c1021a0f343dc8337232204cc128859c8db30c844c886d90513012c57f899283af0d6c14e82fb1116222444887bf153e1ee43a18b7f0582270c19b9191079e3e7c1e681d7021a094409982888f431c84278897b08820b9a283c4d112b20d6c025899305f6262c6c68aff26ba219c43688710db22a9c428874313221ef41cb83990f421c54312882307aa14142838f7f1cd2117c760482392b20e64025899305f60d6c4c58aff10ce1b644c8886f103e29a49ae8285078a3bd44c88f190fe3207428947bd8096264c17d829d06b63e7c1e6827f00961f844c946d992b2219c16289950db2134464887918096264c17d8959053a0d6c4338aa7058221c43a1886514c21ee434889970a4a2bec27283cd079e46440868df31fe91b664ac804b13261a4457f886710ca0b14530899511fe265c1e3c719150a012c4c987190c86262c64888630e16109436c89450542233424b8aaf122e0c341e392af0ce51b666488863084a1c2c1cb804b13261c644ac82fb06b62bfc4338871154a1d0c1e6827901a619ec2e8860b0aee19062a5898c8bdb0ebc154864120a629040aa85ec83ab012c4c9857d0c4624ba0cdc04b132626441ed887904661d4c3b4874d0ba22a3c4338a690d8e1a440cd85470a9228b43a0863312f6162c22086730e42265c0ea896a833708cc3aa879103350f6e1ed88ca8d9712cc17d8c1c88b7012c4c985791ade219c534845b0722113a22dc04b132617942bc8d6f10ce29fc266895914d21ef45c5892f0fe21d3422d835906e2251418586cb08a62d845c846cb86e2251402589931ade219453086910d961e3c4cb8ee7198e1d6222dc92f0096264c6b7886714fe13344ac86d91a0a1b4472f878f08b625123f8c04b132635bc4338a7f099a256493089970a9a1e3c0ca89448f7b12d40898e7e8f1f0a8c1d790b08ee302840258993194a02843768a6914fe) (ReplayFast.packedGroup 6 0x25140608995213e265c02a804b132625ac0cd8691151e219c432887114d229843a18f4b1f0e263c300853d01b612141e6835917c23a3206dccc7114e14943128b871d4232fa061c0c1132a0154025899312d6066c34882fb01da2a3c4ac886710ca21c45348adf0e863e1c06d811d131a030c51384c30c2a1c6c375899706b23d9c1e6848509ca43aa08ec0db12d6012c4c982fb00aa066c547886714d221c43a18f87154a03042808ee91022307206dc96b0096264c17d819b151e219c55286550806030c4c68ec125ad030e025899312d6066c07689590182265483482fb151e219453080550d2241b438d89971e96263c74686010a7a131422640c181b625ac0cd80c3131a012c4c980c10afe117a06dc19b00aa1b0c4b5804b13262a3c43887431dca2194530886714fe1b1c34889972016331c773851c8183030400d819b01b62ca44ac40c18096264c4b5819b0d862a3c4328a6110ce29fc36380550caa1a444c78f4b18be44546868997072225146d0878f125d01560cd896b023a265402a80c31319015602a819b0caa012c08e872b132a264c4b580c1151e219c53f8397003608fc2bb857f125e3f744c791151a1a25141ac8da105462d2c27d834f206e344a11fc04b132625ac0cd805501822a3c4328adf028204744ca886d10a208fc13f82610cc2118460e414182820514415423f823a26540cd80550caa012c39580db0dda0ea208ec04b132601540608be1023904ce08a8028823b04744a280550e36265c57d86c70096264c0cd80c1151e219c55286550a0208fc36e838520d2100c099898d1d823ba408a8811142d04ce29d8bf3227204cc29d855f035e071c035423f80aa1c6c4cb8afb055225ac1d0804b1326066c0608a8f10da21444338a69072e19541a786eb0ba208fc12a8e8d150e14ec5f98a65020a1b5c2bb821c84ab04744a280550e36265c57d804b1326066c06083970caa2634760825484433e54211411d80aa1c6c4cb8afb12d6012c4c9819b01822a3c436885110ce29a41cb865507062a4411086eb0ba242cc497857f167618945328d870c024a7c79b811d1f49088624b8cbf08a6022419e40c18096264c4b5819b0caa1b0c17d8995128a1c6c150899705122bea02ac3970096264c4b5819b0caa006c02a82fb128a0a841448afb077901564b580c1132a088419a8cbf070a0e2402a4335872e006c19a83bd8e22265a19ac22101822654025899303362a3c4338aa50caa140457d9067070641a44c68ec1128a100c08a870484ab012c4c98a8f10ce29a412a42218182265411086e684ab34b40c9833508a9088606089950096264c547886710660e5c00d8cbf0e220e5c0cd8655132e2bec154834f1a2e41b40fd898f1b82299451e898c8183012c4c9896b03362a3c4338a7f072e006c060837506e60ef411084610966139c3f582550c4a1c4c464899684ab21b4428819b0a023c8a110c04b183a264a060c04b13262a3c4338a7f183a066c686898f0d8e25ac23086d11e620304805419b8096264c4b5899108b61b0c1ed819b131a15444cb8721009a2c1c4ac898f06c20884433887110f229fc3a18a8b080a0f3c1cd8254880b264422d83db12d6012c0cd898d0442219c53f8bd50aa2265c026895913262a2c3908b07131e1b0c1b088790bc6139c3c4849710ca2b7c00d8501080a20ac09c82548aa315444c7819b131a264422d83db0096264c4b586910442219c4328a7f14c2331c47c83731d3115460cd898d1322075631988ce8337264422d83db0d86012c4c9896b0d222a3c433886514fe29840ea899724c2331c47c898f0c46066a0eac04b1326264422d86c3151e219c53f8547003625ac390804d03aa256416ac0d70999075656187108337012c4c9892f0afa25ec22d89910d862a3c4338a6917160f6c4b58a7f17aa2194530886d0f3e2a940ea8053132e0b54930851d0336498a0eac96b08b60dc42a3899107b61b0c0258993151e21e443380d7154a07547de8bef0a470af42a8445b93222654393864308b6148c09e85248e0b2cfc2a881951021116e0258991132625ac1828307125e116c48b452393221c9c32189970b3a21945308523027a2bea291c991239a25ac025899313222a3c3938643132e1a4437e8945027a1e42139c38304e1014e220872103f1006e025899304e61b0c5478053003609cc4bd88cf10ce26342c587051ba6035c4f5451d8d86012c4c98bd50e5109ce4b58273019226542ce886514c2006c02589930d2225ac28e899709a223fc09e89588a3b1e8400d41ed842a14f466a40db92d61dc43b1892e8037006c4cb84f100a6073c0f6896b04e6032400d899709e2073c025899313221344348898d1b46219c4328a7f15be036c38d89951a1e25641548c4905e5036e00d899709e2014c95a401b8ee62654025899312d62644139805309a2032441286870d16006c46380a503ce15b200dc68b0d0e25ac13980c90096264c02984d10d2224bc2bf8287117a21b4432879f14c223fc5ff8959131e361c0ba851d0a46231c052857503722ea40ee82ed00360634459831f00fa036a459c30d152220c698f8fa4904b25ac13980c9104a2642064c04b13260c1417d80c9125d2096025899312d61344348859d10ca298447f8bff12b220144c747df83263ee23b9c04b13261b0c54786b30d86))) (q (q (ReplayFast.packedGroup 6 0x219c4378871153e29fc40f874305321d6414b8cc91dbe1d3216ec11f14c208b41cb8289066a256402589930d222a4416e86f90c4a01941cb833512b22a441598a750706047c14482a30dda006c025837d05e60c2c0c1826b263e2a447d2833d176e086c290853b00563da439842dd85ba047a1bed31f05a508b602589930036262c4b58691023e17c41448917066a1bf4518837d045a26521bec96b0036262c0b5804b13260c1c08f8691151e3fdc5e7886f10e20dcc40f874307a6095c14bc8b1155a12ba116c96b0036262c0b5804b13260c1c15986c7151e21bc438881f0e860f4c1e788fd045a1f3c3f4837d0062045c6db85128513012c4c98289132a25ac08f801b0776262a144c30d066a2564144939712d6012c4c983bd125e0c1415183830c2a0b4c5c38089052d0a261de830d066a2564144838307cd0ef6144801b061a0cd44ac82a3023e1bb402583831c260b4c04489dd0e62318c24b8b370763012c1e48992866b047c376804b1326006c4b5869101da251419a82f5060a0c1c4978917077a0ec4150804b132635bc2bb83db054e48ba1edc04b0e02264a1dec96b0096264c076894503560ef43808d6e879335bc1e3c57704e10ef64b5804b1326006c3768691076321945308d8d11fd08961ce8ff507921dec39b82251d990e4618682a11e36384c651433592d6012c4c9811f073a1a4454a82dd8036363a144c9950d86012c4c9801b18a2307212ac2a3061a0ebc7098a1f15ca0bb211fc7510ece1d02113c53b192211245d7419b8c6a1c641d8870e821f012c0878992823f01644cb411d8bc60da443c410f95fe25aa06dc11f001103263128bea8117055441740598116134402c896b01922514025801b132a264c3618a8f10de207c4328adf10ce29fc534898b18a23bd47ef86cb105622745e09359015208cc3b5874c819325ac0648959075e0aa402589930036022c02c89950d862a3c4328adf09a2262c628882b155e029495089168193012c4c9801b00b226543618a8f10ce29fc06d40c1958e290202cc96b0116006c6178059019203044ac82a905e6056484b801117d6192a060c0c900b2012c4c980c10116134434880ed128a0a842ce8bc505e5032602589930036262c060808b09a2071c49780c9023a0c3448b816b021e0c841e389910b3a0a1c848886f10e2207c3a18a890a21043e00d898b01920474186891702d60acc0e3892f03720164025899301821b1c04584d1175e26442ce857f050e21b443788710f3e207c3a18e0d1dbe0f545c2810f0fa1047606482dd038e24bc0e681b900b2012c4c9801b0182022c617894515fe03b443689590f3e32645d789910afe0a1c0ee8193131a14ec34782268193016402589930116134434880c9128a2bfc076886512b22b7c1548c4a8193016402589930182022c26882a105da030e05288c680b3012c4c9801b0182022c2688397075e1c2c3848959078e07a4076899117d63d744a2859d10da21c43cf874300b2245c18682410372071c49790ef0afe0a1c1ac8c9f03b90306045804b13260bd4060892f038e2ee44ac896b01da0c1c0648945122e1c2c1508beb0631030602587791325022e02589930186071c49787790186071c49781b9011625640258993023a32444b5899101da15fc143894505421674436887101821e7c3a1871503ba0e5c16f818d172643ba08ec04b13262d6c045895914fe006c4ca80db92d6314454540c38116256406189910c763244452899512d6263436183610b3a219c53f8b990022263a061c96b0096264c045895901da251415080c3060a0c1c4978917063231cc8fa40c38b3a0044045895901da251415088710e86030438a839700b2245c18682ef17d6491202cc01b1316012c4c980ed128a19540b59075079e24bc1ac887523c6063402c40c190e21d0c43688510036262c025899301da2514312864f0ca2218c00290b314de24bc48b8e69212242a456c408b8036262c0258993088e0aa41d7843913c2193c31d8005132204c40608bb905e60bd40528151015e287c48b835912d61ccc0b5838320d225142018a8f10de21c4550874301161aba060c9e1088e193c00283af1fba073428d4055841e32fa00dc0550aee030c4a280c1132a006c2018f1b0336012c4c9857f04e224ba02ac0c3128a03044ca80db131a427c4cb801b08063c6c02a804b1326066c3488d6f10ca29847a5850f131d036e00d804b1326066c2bc85e71f8d006e025899301822654061894512d6066c32a80db1d8235bc4338a6904aa0c144978307122e047411f85d1154a263400d854d031a25ec8f1907f08ba1b7420c852e84ab08fc2e8804b132625ac0cd865501b63b046b788710e86219c5348aa5131a0304061894500aa14047c38289125e09542a6818d045620445d184528513012c4c9896b0336195406d8ec11ade08fc2e888710e8601544338a691f0e21b44288aa5131a14044fb827f8a9a08ac427425581860c2c4a2423f8096264c0cd865501b63b046b78867131a030c4a2823f05ea27ba11fc04b13262f844b5804b1326066c32a80db1d8235bc438874300aa219c5348f8710ca2984060899501862514348889f170e265c29289591cb2331c590411d892e32fc229838901121f5206dc0c3128a012c4c9896b01b60bd41828307125e1ef448b40db8186) (ReplayFast.packedGroup 6 0x218405188c50106006c00c86b1002a040c34a80d921ce205c53082e101f607a407640d9817a3ab428180a3118a2184041801b0032031400a810302be03ec06c81e917b103ee58586b1002a040c05880df8932002c4c0892d10962cea017c689005d036605e8aef0a060314430831b0106006c00c86b1002a040c7fe81e9092e003447f8ccb111602943f9834901f502f638b80a3054202f4509800d10c20c6c00a81030106006c36280b11daa02945268a8d215607340e783b911a6053404a80d8817b1c5c00688610636028c00a81030106006c362868718e62f2446980bd01623b540528a4d151a073c7b583b9258a1a8489940bd97920a84430831b0e4601b2041c01501420c3c05e8861011601ec80a80830a822f8c267834d11a61a849628a6e817b028418780bd1fce020a05ec8b5061e0314193872f1fc1020e2f9807a803300641878015020603144b6894706b6020c05e80b512620c0c00a928f2231006604180c5002a040c06f800d0d2600642d1899c8033031400c899901be00343498015020625b41ce86bf017a020c49880b5190e266c09d8c710dfa18946c6854103a61f74781894712fa163c2b78ec31e0a33fa0e9c0c501be003400a810312da0e743498083126200644cc8c871336150405e80b50f7e22ac60189468277020c00c80c51a2225b449880150206037c006828713320e7405e8303016a222c448879d0f7e1d0c45583cd128e0d643f38bbf031a07740dc8a4d0166359a00cc0df001a03143498083002a040c09d899d0032009a09dc0df018a020c32a813b12f9037e06280bd016a004c05c87171b8d020e06f80c5002a040c006869303a602e40f2834511120b14041894683a703140068015020625b41ce859117c601ec00d831303a6332a05ec0c5123202f498e897c817b02f40458717018a0b6c48c40bd818a02f400a82fc817b031405e891886fb03a419d40c580260312195c17d0a11080e3d3820285132c342864179893225b20b8c42d084e14c2097c12d0729049e0c084ff030503562a28724813f1af476a4015802a022e00980b8802b005436380c501aa0aa404f812f0e2e0ebc38781270116414a097c1710019049e38b8438813f03547cb4015813e035400d8541148e003435e856d0c4a417436380c5013e0aa42a080d5024e291c006801504ee15b432382890046028c17683f10d4a2fe41959069082e106c81e40158d8e031406a801500360aa43768d8d025e12644be412f92fa006c4a189690ff63d9446b8915014a46e2093c541013e0eb4326409f81aa1b1c06282890552284c2a0858f18e6234c04f8bf9025e0c541be83ad07560014323808102f22774093844a86fb2fe42a082a905d60cac2b48178825f0aa4509809f17f21b1c062858f0a82035400d84650d5a04bc44a800d0d7a0cac0bc86250ad21f1476a432b9a3a27720bcd069141228d42e3412f875a0eac16f80050c8e34ba04fc2890b1e234c06a8c730a821b1c062801500360aa438b86a30d4200346c686bd01020bbc1768569072e0eb401f8ea11e22027c0bc88db11121f2409789df1a2a0122097c38708e2021424b812e8647020417742898626035400d82a9038e4fbc5c08bb9072e0294665800c82e3004c05c80a3105a0aa400a801b0d7a05c4144831320ba2e02144c0130172028c41680c505120afe24c8297982e0ab2144c99d12da26644a3899b1cae24c20b8c015014614ec2c189cb02e22fcc5e6411f82c60e841e7410f8206258a076c00d137d012e436878110e21d0c43387c90d8a0d7c191832b01da0f4c13d804a81db11e428284768097219c3e48aa5009501ce436878110e21d0c43387c9154a2194348816b10a60f3c1af88590656012e23c847709ae4974014401b823e01646e08289132a0a5c4a2810f10ce2a9c4b5804b1326006c076895905f61a0c1be898d0c0201cc398910914aa0d6483482bf0836063474e4073823e01646e0896b0096264c14b894501da25641be898d0512265429e810f10ce2a9c17d868300e60d6483482bf21e206347488e9d0836467c6ad906680e7047c02c8dc1052e25141be898d05122654087886714d201ca1bec01b0096264c144899500b2151c1be8ec107922cfc24b91088793012c4c985471d82016400d8731023e37041448995052e25144b580ed12b22824373804b193a264a1dec5cd0b9210ac5fa437d8096264c4b5811f0d060a5c4a2810f10ce2a9c1d88a690036262c6da837c87630bec7c6437d8caa006c4c5896b0096264c08f8297128a0bec144810f10ce2a9c437881f10e21d0c02c899705821aec2fa890b125e047c02c86231b810b06341836f120a0b043798db0866b18a49c142dd86b241a41ea840302d21d3214bc059052e012c4c9801b0512265408f89970a4a37042ed82a307061cc416985fb05ea0fa214bc04b1326006c1448995023e25ac0448059132e14946e085db07061cc42fd8b87092e304c229830514d224bc43383b08513047c3638059201508b62a28b24823f047c376801b1b1a25ac144839f0096264c4c58691045a2514087886514c217c44338a6905f6231c3ae84550eda023c05442898036262c08f822d128a37dc087422d8096264c4b58289122e0c1c5e3896b0036262c144891702d6012c4c98307023e1a4453085f1045a0e7c16e8995151e)) (q (ReplayFast.packedGroup 6 0x3854598405785520ebc03b82f3018a0d5c66781cf00ae0012062c64f0a760d2c4f04077875e0aa4050807709fe0d3a03bc2a901420ebc03b80b904d6300205cc4810436010c5724077875e0aa405080b1042201da058d0ff014501de05084fb016213c44f0820b055202841d78127177202e405780cb01a201dc00240b9801a0aa405083af024e2ee4442831e816302c44f08439001a18ec39940b182b2414c5f540a3869e036c1ab407782e204bc0c38009143d00ee667851a806f00dc65580a122b900de01b900b0c8a00dc03b900b141e00dc805826900ee02c401d82b10172006c35b8f8b09e20d0c26880a31356171421483ff09f229041d98d1b001a26f4158856d05da079c4bb8b2f061a24ec4918c51170502e67c583570b960ecc7b0403b806e01dc01d82690a8200ae2e4802b0b8d02c601b826913c2402a051c03704d2402c4f0803704d201dc29e85c9042a171c80584f1085213e47d783b301460a8c2b1855d010e166443d40a3801a00dc805826900ee14f42e4821509e2171c21484f907663ebc520834309a2006c35b8977007600ac4de835106b2028c4a88381239e158c0d582cf059231445578c4d010e248c2cb908e8147003400d86b7137a25dc17d8a29198101de01b900b04d201dc2fc808b85520ebc0f6808680ef00dc134900b00ee0aa41d78087042a150466a4087801a1c3c27a871480f7003444a84f51fb901de2ff85fd006e006c35b807712763fcc6e94077801a00dc00d86b712ee26ac2e889bd0afa27b47c840638e72212201dc03704d2211480540378142084c01b82b101fe085c2a2803b0b9e2dac66a403b806e028410980ff056203f407b80b1007613f41e5848b00c500ee01b80b10142084c07e80ff056203dc01d80630b72123485e8e7880c715149408f2b009200146818d7c80770284109803701fa18dc03180ff042e122c5b8803a80c7003407686b3137900ee23680630142084c01b80fd0c6e16f407f8545056215e45c8818d01aa35f4752803a80c726ac359875a806f028410982b1011600dc1a883551ea6083c7658a2500ee018c05140779d96056c0ab849524fe021a031c0a104260ac401b8f531d96289424b86b301da018c4d68a49167d00de04580a1042600dc808838107f60bfc62b854113f500de0508213011603140508213056200dc51093a70cb600140ad8159140d00de76580a100ee1acc109808b00f60d641588683025e00dc05c820f0112172c04383fd21fe278a03dc0a100ee1acc0769209001a028403b86b301da022c109846d06fe40441c0897907f60bfc182830718ae155449291c3082e491403d817680ef003404580a104260ac44de897700ee0c1c17d892312a203140678ecb16d101de00680a1137a022c10982b100ee40441c083fb05fe315c7658497092a028c60981591df501de04580a104260ac432d80c51d96033c0438129188a4eb419f83ad00ed033e05082130116031432d8017000a028c9d340c5947e2dac646408b8142084c158808b07fa17042e185b906ae458c1d6800481730284076806312a626b4524869881170284109808b092a1244765821714f200dc7a9408b801a028410982b10172189433f84d1085a31e47658c57092e470c411835106b2351452080870112022c3598d4312f2304c04a8307124902e61078ec506aa09d412585cd0d0e1e9424a40b18142084c07f84830142084c07e80f7055e085c2a28a79083e00dc02492650492204c64040a38142084c05180ff090628fa051c00d0142084c1588497137a028c09684bd02563d4c4d0829512ee49148968aaf1245028e05082130146085c2a28c0e8147003405082130562125c4de8ecb12ee028c1fe849509a213a44d08aaf1246022c922808681470284109800518763732045c00d137a02246098083012a248c1838976810700344de895105f625da03dc00d20163b2c10982a90b1a021c396812b1a3219ca00cc6bd08f100564d08be91455004e54780ec801b0034041807b062a004c051869d1ede093406781d28027022c46280130172006406280150206028402c871703d21aac2818ead016215dc4b486b101bd01ee00680c508ca1a740418019002a040c05180a100b212645da400d801a006c0508013017201ec5f180a2801b006424c800c81f723dc78c400d84ee004c05c8015020603ec14e818f0e2e00340fb801502061b1407d829d10ba244a0c7c2770b1e03ec80d80150206020c00c808b0cb21b14358818f17a22eea0c7c0190d62005408186950106316c362808b06b63d947f7890d050e2cac3ee880710362c246618e6508e63e0c07683990662291c78c891d0bb2063c3bf40fb8106006406280150206250411480130172079405080590e2e12640f4894b128609dc07d890e83cb031404182291282006400a8103001a1a4c47f802711161ffc66d80a503a70c4c2c889da81470054081800d018a020c831408b8146022a005c00b130504ee050805881f72e6c6f3881681b305a434f40bd808602644394083811602f4041801b0b1e1a5406c80ed0e2e4c9206cc0190b1e028c36389f5057d02f605e80830036006435884991c420a2205ec0a30106006c00c86b1018a0054081869510c2231405e869301da1c5c6ec85031d5a07a42bb80b101be25a205ec86112d202f47568503018a) (ReplayFast.packedGroup 6 0x140e13d88e089ff2a3c09344fd86e61cda27dcd6f0942274a01fc03f0e3900be29d802e89eb162c1508cc505de0bac364853b1d56369a276cd6f10ce13a65348f9489cf1984203866689c70c2c75544cf8b4a244a264c69115f112c618d93a2817312c405c43bf8b020efa0b6c4d902d9130e198918289830d4c8f4414782c2051a25fc047209d00ae116802a836f1b040db44bd80864f4a236c46d099100262368008892711b463943ff88da0ffa00dc49300351236246801a891f123c00d40ff81fe006a07ac0f5003512ee260801a8907120c00d40f181e2006a243c487003503de07b801a81fb03f400d44b9897e006a257c4ed0035129e274801a892b12f400d44918976006a245c4b900350ff61fe801a87ef0fdc00d43fb87f6006a240cecb003511a6363803713b1119e36380370da5003e3638037001d119636380371669118e35e880888c31b042d743bf8bf20efa22fc6bd11c5116e35d8900889b1a4c378444b8d8e398a069c71901a5047635a811c828f13840a344498baa2cf2223d17b02a1095635c85ee8143028412a431981f20c621f5c74f07d5105e20b8bf0885b1af4271442b8d26331a213c5430c71109618b90c4880b35bc0a843e9a2ce03b2157c2af117d0f9e2c98e0a87c7164c4e5409d8a7a02720bdc30b02f50f6e1548bf4879318f45f643b38c7a35ca1cac59318ed0e361858e7a869b15042ac434b862e141a1a4c71b0c210a9629f82a4868f1c6432143458a760f8a1a1d37d024d0cc68d48150864f4824076431fa1c2061a18dd07d02e10c566f28150860335fc07641eb9b26062203fc1eb006d0086010845d00fe0c02189cdf104710c060e3831285b7364c17a82ff05f60c0448982db12d20b26010859305910b6e6c982ff04720b6c6f8430f8922006a17fcd9305ea2504183890f061e0bfc4a18313804203e42c98b8105924f1c73b430f838e364a17fc2fb060e243c0578d9305ea03e45c042fd892a006a16dcd9305ea0bec1808913015e16344ed42c9838e03e478081f51f7e334a15fc6bf0df900360068a70852b00344844289801a307a0bbc00d02ed09de0068f4c84eb00346a2426f801a2302135c00d213909a600690de84a30034939424d801a463a125c00d1645090e0069112843700348b94213801a45da0fbc00d2335079e006910883cb00348474051801a01420ecc00d1d1d074e00684628337003418f418f801a1caa0c4c00d1271061e006899e830b00344ba4183801a1cc20c0c00d08cd05c600689b082b300344db4155801a1cb20a8c00d137904be0068732825b0034234412b801a354a093c00d129d040e006892081bf00344d440c5801a16a2060c00d133e26f4255805901da00dc8b989091aea043c060801b01a2031402283fb1b55036e2f88af10eb1034625586d3186e21f443b816b02c61ffc53080cf88b22bc447040c5801a463c93783971d8d0306255805901da3b4c37e873b10ee205c61686d281730dd40b48c3680b300340688635017208b42a0802b019e2e2401b80a1143e0d6402c89bd1b16028c5fb86d280b33fc406789871712034431a80b9045a150401580cf006e028402c856d0aee287c1ac870d239102e60678b89018a028402c8dd30aee036c6b7886714fe314405c80c11975036e00680a1137a258c6c580a317ee2a2a068cb890bfe03440f486711d6220f40ec8a3881ab1334676895a81a3150431a856d0c6a19c462340c5801a033c0628974819f17ec5b68719180e033c2fd819b0c6a0284096838d048608f40698b1320a9033e2fd8719033618d462086e51ffa3c6c38784112041031606285410c6a2842062cd6f01422e244b69027006e219c3e480a100b21e0c23840c381ce1d32060c4d3255902e601b80a100b231446338d6e816300344c240a3801a028402c8909006e26f46c5847080af00344de86911eed00b61d782a9005a4784006802d014201841d7864104de2784617804d00ae26f405080c480af00b40508061075e190413789e109a209ac5dc82f5018500b615483af01be0d441ac80a3014202e4058818903f6049c02b802d01a218944f084f1018100b615480a1075e028c05c81271772037c1a8835905ea02c40c4868d005a07ec052805700b200dc34880db061a355c4f0862501aa26ac49d89771bca3e4443280cf15be450c7e9804d1341036e00682a901420ebc05180b9024e2ee405881890d1a00b40be831f015e036a06fc2a901420ebc05180b9024e02c40c4868d02fa054406dd06522e100b606d802d143d036e1d78feb0622355c4f0862505ea0aa405080b103f6015c01b835901a203542bd91432352033a06ac0d710f1034600689bd136231644d440cf806e270c43c8867220226ca016c3af05520284093802c8173120405c825081470ebc15482f3038e0aa41d782f300ae0284067861901a20604051835702aa2784335843881a3015c0678619009a0aa41d780a100b200dc24080e50c7627842688c511bc5033e15483af05e6033c34681850ace15ac28d89e120ae109404393d70ced033e15483af199e01de042848080af0ebc154807705e6015c0c18a1f0a760214346405785520ebc03b82f300ae060413583470901015e56d807700ae0aa41d782f30ad2073c04340cb81420314547886714fe1b4c2538d0d13f9031600689b1136e))))) (q (q (q (ReplayFast.packedGroup 6 0x1742a8812103420c2c2ac41a1824200240d08567897201222acc1b1008e11b407f43dd8482043c2a382690ba22e1c1c1851b05360b441698c1100ba154498f83dd009212e400480948aa33fec136832a87bb0a6c16983dd05a114b62f8879480bb017419581c28a570a6c08780ed072e14ac296812707060c3480c8a9105a20b4c0be80788a5b06140c383a1073e05a43ac804f0f2a1d343be881d1dea02441b78a690fe61d5c40c80ef09aa3fa2295c18507420e7c1cb829b021e151c0c381030a3a049c292881d0f2914961d0839f1eca149426a859b01dd1496047816b07420e7c5ab87f900520dbc3af451d87064064548931f05a60b5c1858bb68a3705c406980ed0d76177c2ee8187052a086c3d6881b111606142158fe9112e1be2287c19b05d505260c281270d761bec26986250c5a05a43a6823d0291134e35d85f10dc21bea120c2950ba205c42e985dd0bbe151c13483f301a60904076821b09a60e740c244d38d761eb444582be848305c414e81270d020a6c0768187030a134c287888b1112223c44887ff103e1d0c14a8241061a015c3468481039a342c22c424181da06141ce829d024e0c8414d81031fd22e6c0b58755092e14443d986eb08620d6457083d105ea0c0c13c89ef031209042bb90ab1ed6348433b450f852a23fa269c68109aa134a281c185053a049c34081870dca3c6c3718497097213541e482e089a723fc24c83c980e622221dac48d23ca006a1bece431a9648a4247416982d2058c014424183123f3c7c7423d824e076411c818881cf1aec316847501d2039c014415b8d7616b41be86e081a7151c13483f30ba21c646488baf185e056c00280cb879202c2039c6c118c9012e24b86df263500f64b98bc312e100ae58a8982802b00ac2e8808b02760054065839710c60ed41d7864f21a20d4c03780d3047a26bc4ce897312c22c744d38983072a003449b8d6f1f7a0c14432887100962b7c3a1807326ba00f428183cc847b022c01580150196218c32785d1076a01bc11e83e710ea002a11ec08b0056005406580d310c6193c86885d1076a01bc11e808b0056005406580d310c6193c86883af06a6381c58a8d6f10ce1f2409d897d09a6367a069c5d110c60ed4037817104820562037c57b0e32034c03782928483218c32785d301be381c05840cb802a00ac0658baf07e209041f9c17102b2174c06f43f18e360812120c0cb011600540158baf216608f609d823d093221a211ec00d0d22092a065c08b054204ec610849301960c3492282ec8197005404585d10542427c610813b0926032c3e083d724d23c6c03e849705a60bd460e818502060a540c381e5889e2b445cd40cb802a022c150909f184204ec065871509a2355c17682f501622a3c437881f12d225f448a816b21cd032e04585d1002a308429d82a10276124c06586510c9e00142b4801705e5032e150855d161e02043758c2905d90056015808b054200dc016801503ca2a1410287110e1e42cc8a1864f20a630845208a6f23d60bb4011856905ea06041f882430196261a0f2c02d0276218c32781e50a76143a0f2c5d12286035c1e48986802b00ac2e8808b002a218c1f9823d03ca450c06b83b3130d07961868707054204ec61083451c0e124c12082e900fa079211ec70707e60e5c016813b047a143e703850e864702cc191450f8ada15dc4678987013635bc1fcc86714fe12846b8423da286035c11e872113410fce1cb853b2286035c39089a100ae08f606b892312ee00b44b289b3228609a44d58037027615ec6cb8315127601cc5e540578a860a841869245170200ba00ac02b005a022c150813b216608f429d82692286035c18a8e671356270c32a863b0e4226cc4b289a10bbe1774433886510de1c5426987c915be207c4758057006a02943f682ed061a005211ec08b005608f431d856d0b02162c06b8986847b08f40e783f309e204ba1f9c23d039a450c61090b3005a00dc15087150c9e15a45d38a6f0046005c04282ed02ba04bc17a852b0a5a0fcc4c3809b0197032c54786cd10ce29fc6b8423d827608f42498be6847b0a8417582f3014a0bd411e8151118e134438a8017212d08f615082f301ae0204610409b82e217540ac402b811615043228edd0ba219142a08059013601a462383af00562a4409740698a8219142e48a0f00b20a8409d81e9025e1a3411e88630cde0ffc03491ea847b150432285c9141e10a485283f91476407c934804320dd026e2e885410c8a1724507805905422d7c87484f100f600144f08a3b203e026c2ba823d09ff0b7c16844ef8bca25bc06f924f0745091e1b086cd030a25cc5a1896e811713fc4a3808b173e2532045c50f129240d428d85d10a1e252432a84ff128e022c2c2806712a2291c7c940678b0a14ec033408b8a361744287894909fe251c045871b20da227c8498b0f048e2b2a045c1271282249c6c988bd10e21d0c28d85d10a1e252429d865509fe251c09d89511f26191450785c910f6022c1ff840f1595022e322865509de42941cb90ef0116451228dc50f1292049c493857f1b2614ec4a089430b0a22f4436885119ea2cea287c51b0a8e195427f8947156a1794287451ba72a049a287cb5f12a1142624c8c1c89ff049c16d813b09fe141e433850594d22dda199c8330f921a0c2da833308ed) (q (ReplayFast.packedGroup 6 0xf6402980ec868f01cc134833b8a763b820a3c07304d2233c31d80ed067601cc134858102a233140a38480867701cc134853b0b02081c81a85711842380a144cdf11ac23744002843f214219da103c0730ba2394413441478942051a065c18511561eec10d8f2c80e717440398bab006901ce01a85d100e6081c39380ca84eb1aec1ce83c90e05081e0398269018718f44674093861a4e5a039c093006a01cc1a384f10c7609a40e788a480e705c401a81850126134406186c10a2e146424b85d101da086c0a38cbf08d612b4087839d00e6222438186250ce6056e2c580b0828f05c43608185028e0542061c4970276124420880ed0436056a049c035012603b4431863b086d024e04980c302a200dc24b8185006a05c40a3848b0822081c7c08fad1516049c1ac82a1021e06b4128916b05a2169c7624207830a1a4c0b8803702a2051c0ad84e510fa21dc3f98207021e3cb429d85812736049a103c2a904a23b1407e8005049e081c3ac83db13aa404456a812682b705443768d75021e0aa41288ec501fa0014103828d07b60d6413a862522dd051e34984df01a60dd44ea8c8301cf2bc422d40d389be034a061c497006a05c41a387270922289c076821b021e137c8e682888127125c0c2803502e209a406f8347092232fc2ee85df01da086c36084df08d612b4087839d00e60a7444487030b5a18b4073880710161fcc3da80930676056c061409386be03343a887950ece115c0a38092895b0a6c1288385069e082c1038f2888d71b046de44378e421c4a208c48b092a0122207c441016102fe04780be835f10fc253853481e303f425780b986a21a2c247407589222e1a02ec0f1061d010e0c38b9b030900d602e80df006a03b456d807500ba037c01a80ed0ba2026c0a88235206a14ec2af853b027633140d78047008611b491a4075806a03b41598014806b017405c8171006a049c20786bb00e9103e37680df030e174424b84ab0932054437181831ca2101e0d2850283430a8c1c18b870aa21fdc090846c806b05c437685d1006a026c0ac81510436068211ac585016100d602e8235031205c405c803484830bf4247841116c5088e15880050a2a088c12040358dda061c10d82b7080e1fbc3dd8ef5089e1954255803511ee0612203c6bb10b10966240848c846b017481a80de8407161c31f8f5883cf0d641ad9341024d058e83386e5097241a2077c2590405033e20181630b6d02e605c8103030a103c0c48303086e061c0b5868100ba05c40778127004e023c0f380cf080e102455841e7846608d45b28aa9058d033e0f3865501da061c0c29313006a12b406741e781da061c0c2931302a217440ac81e70bb2175c24b80cf8a4a033a077c43701da017406f81710ba211ac04d818301de0542235c05d01be02e40c2810308d606940c3829503ca1264281c481184111ae02e80df0ba23942207c43701da02e4081818500ba037c0c385d1081e4c4c1a28126881f01740a8843701da06140c380b9020605ac06f85d108d6049c14e82f9011e043c207818d0352140c0f386eb0caa0d6483482c708061f0c5538a730fb63bd45b280348a07125c7b284d509a712ec2b3440f824e040c0c28187081e41a4375849709a5103e0c3840f09a70a547b2440f892e12640f385990aca157c20786870a7e03fc00d446b80ba037c2e88344886f04ec05c8103030a061c14a825d89320792120c0ff06ad058e0fd9069069d03be2908503021d033e0768681030e0a74067865501de00d444587f31de9033e0768159182e3d2a05cc187052a02e4076813b09322cac09d84990d0636ea05cc0b50172058c093805d02a20a540c2868101be061c0b885d1019e222c47f8b73021e056429d8391170e16043fb40cf82a20a5434085d10ffe116412080a5030e0adc3768151052a02d40c2868101be1744087839d11fe0c3429d8391019e22447f4874304ba19540c1850284bb05440c280df02b200d469f90f1045e08d40e988d30fa60f42120c7f304b9058e02e8151052a061406f818702e2174414e8fef021e058c3f4824102b211ac07682b7086e0a74087846b01da033c14a81870a16125c375906918da02c2067c6831036205c3ff8a61089a033a120c5d90bae1d320b1c29d021e0a540c281871fde0544340868300ba05c4120836d045e17640ac816301da11ae38c8c910bda311a0b1c3dd0fb211ac1d0816307a111ae3b580a90dc2385c66d43dd94c2036a120c151052a1a040c385d1048204ec07681a1006a0ade2038409089e2b444504035806a20fc2fb42418d0637720d0c655052a03b40f38bff092e305a05cc295030a1a04341818702e21b1c2ea85e30bc202e401a87530fda1da47aa810f03420dc4068802d01d906862558683017202d4049845314d220640a4c4370a15033e3408683052a033a069c47117ee3eb202ec51b0d0209040b880d301da151c1f982690bbe17740c381850a560174077888b11221fcc3ff874308aa0aec15b8091011e047c3a9876f023302a466d40ef8566061435d8c950be21bf426981a10c5a05a426a874d0ef620740a4809106de03bc08c87da80bb17440b885dd0bbe151c13480d30482146c295810f01da049c5c383dd00ba3e9404485d1170e125c35d818708d62e820d0c6bb192a18b4296405d821e049c1c1829b0a8e) (ReplayFast.packedGroup 6 0xe2c1c483fb04320d1c257830f1916288c667400b801602c2115c2f5045505f62a084910b2e176c25784a71d420d34002838701ee163a005c00b131104d61fd9268801725a400582590a7a18040be839d0476219c3e48957073e0e74231813484b305f4005839f073a0e5c71d828b12ae21945308259055a12442ed45ed85520e0c28e8e13253d176e324864705be149212cca611b0e0ab41548d17028e096407f84af13c50f2e3ac848511ea198217dc8f504390b7e2578004851738ec43387c90c4a15044ab846305bd05f6348800b0796180429e817d0516222c54f823a851731c437d86bd026a0a2a11dcd6f151e15dc01582fb1d02250a0bec6010a7a18942e485c7233e3a7411d8cbf0aba15dc0be86911ade219453085db09c21bf426888db0a7a0d3424080f5091d176e46d8134879725fc0058983079609bc34885011ade219c436886510e22a94534885114c21d0c63886fb0d7a3d7c1458491114e17540828f8713be0bec5c389428bab087424285e90b9f213c3334597892215042928ea1028d14963248647000a03f418783fb0b7241aa270c6bf0515131647a8425886a121433443cb92fe002c4c1826f1ade219453086250d2210941e5843d89ca10ac47f828a879735bc4328a610d2210b41e544258c561894212843d060a0bec4968943097f42cc8558157039510f63ac8d6f10e21d0c4338a69154a3e1c19b419793ee065a212cd6f10ca298446d83cb8a820b7a1a6c9df06990b7e75082a9028e12bc2538005042a0eac66a41478922051c1fd9069009201cc07b8f52828f28fc0a341358a7a18041f9849102660f2c1fd906880c7018c317400b80162622099c4910dd502e62708135118d0236251808c801702c410d800b026602e42bb802b0a7625a486b888b153e2a3c17d838d128502e610d800b017235ba13ac9730ad226ec0ac83531ade132443284df14c228c4312853b10ea2fac30e824b89022f9a099c00b01621a4471d89890173219453090d680fb05642ac82df049500263758cbf098a0022005c0b1131201f4005898313020b6c6998bb0801702e40158577001609d472e40b9817235bc4328a610b2d02e68c689810922002c5138d6f1306086c4328a6117fe13447a5839701721bac8348403028a189c436885112d211fc773813281732a1c36e80f701710e3e72e8481055212445138a870dba03dc077c35122da129c51d830e80fb01f405840c99206040a03ec00b144e032403e898881930e0c2bb802b219e10940d5834510623a5203ecd6f0016086c064918d00f903264338a691cba124c0648cbf16aa06b453b40c9870643545c3407d9ade2194530838300ea185c54380f723da2a441cb80c90df5002e190807d01620b6c1c7918d01620b6c1c7821b12fe250c1378d6f10ca29844338833154a002c07742df822a2042077c26f0a9a06544c18981018b2ffc7a58627028a03ba03ec26f043601f424b824a80fb0a8c1c182df061a015c06282d32272124c03e42df97f60e0c37582a30a3a0e541698fa5097e0c2c16f8524818b0a8c186805705a244e42408cc5033a03121cad293263e3a52039c48100e507e65d7839510c610f40fc45cd8c4a08e221bc437246103a636280e926c1144e081857b0a25172e0fc80b087330e6459945c58592040a289c2c90161127614e8fbc881f05a42898511093a1cdc20745c18a1a142c21981688b7b022c17a82f700a22ee22dbc7c9021516b607b83508b531d8442345838b0625b22d3c3fb003611ae23580fd0c6d168e10d84df157516760c482c986220b222cdc949156a0d0c2a54599864e0e3a2cbc9cd055916464a9894b176225322c7c2b104d903be0778a3c8b07268c1ce895a865f0f9c0064019865e00622b5c16b110e14422b4c9bb073a258226bc3cd079e058426b420b91b626ea0e1ca3b163100261058cd903860022072c86710ca1f2453086bd11b6137c1cb847301ca305228cc519170d0b964ad82e518e1159e47f8e730df1156629f8971176225ca29fc4df11b623fc8ed8bb112c114b641992a3203114ae1f380b08a4b031482281b08a37245418389688a331b9c55181828a2f25e4182893c837f25cc5cb896e816706fc05942b58d2220a454f87ad0a9a0ad44e144d782ca1212230c9710caa271c2fa440f89ae1e520adc6c10b56011c3d5883708c101860ad840f0a2e043c65f86130922125c39386730c4a0614376821b00c1145e65f86130e4e302a25ec59913cd12b61fd85cc8247048c30d446b81ee35e407f44378a7631ba20ac41507b1067e0cf82ae879748141e58005090212bc24643f387fa12f41e5825887b718ac3ca41e78a82191c0f3434d8b8e0fec0244347800a41cc1a642e38902123a13ac2e30901080e101800484b31044240820787fa129c24641e787fa171a033c0f70035018626f8274808f174401a804707e6026c0a88061016214ec03385852265018602383f30136054401a85d100c202c40f3853b14a216143e09035039a157c1eb832b01f2081c087913920d202141aa420784360c842e881f710b63c6c65f86ea83cf02c402383f30136054401a85d100cd068e58783d9170e22b20a3c49104b1034e0f3861e80e703fc2474047806a05c42e88073006e09a40a8853b0b02081c0a38047273606a40d1824d068e120463584a101a6))) (q (q (ReplayFast.packedGroup 6 0x120201ec03d00f201d403e888b024e037c004800b0a0205f40f8821b037609660c282f903b2167408141bb91221d0c446885111161ffc0ac818503760e8435381030592062414387cb04273e6410541bb830a056426f86bd0375082e2f480e683772234428888b0fe63d0447d85d480fb01f400440e789ce173a03ac079007a037c0048075111a21441c18159030a002c2a080550ba233440c4859304e101e601e80df02b20c8410d800900161404312862b0a8205f47508cbf00f2222c0738127037e06ec0f8c195001906fe0ec8b75031106ee445812711221d0c3ff879d105205643158625030a06fc1d086a716ea0624143819305863e647dc88dd0f2606ea0dfc88d10a222243e4888b0fe6137c35e8159030a23ec0df40e78016002410d803d0c4a0564315817d0a823a8465f8079111a214444487c911161ffc3f9882901be0614280838300aa4a7c2e880e7020a137c19081bf0d4e040c04c8c531f4906fe35e862b07b61d643bd8347093e042623c810908ad01e62a080df02b2061421688db0ec21d641cb87990e8e0aa42f68b75024e00340c4828703260bdc413879b1b4a3ee400e81b9016a143a01ec009007a25cc4b785791ade2194530807d12e615e46b7886515be2984190862b02fa1af446d844d074d00f6004803d00f20b6c0df8a8e838b1024227407580ea1af4151821b0df60e5c68b8cbf0bd906fe4328a6100f900f601e8321001218ac03c82db02fa2a3c35e84df10ce21943e48a610216236a0bac759028f045447a41019ade236c43387c908c501e6004807502ea1af426f854100aa1b6c03c80e7099101e61cb85ec807b002403c82db151e2194530803d00fb0ab40be403d951e2194530821b02fa10b401e40798012002c03e8075055a01e4445800d153e03160cc8a8e80eb0e0c2488075018a4a7c2dd80f71ff501f60048625018a1af403e80e78aee09cc00640c587060a8c2488075253e182407b814704da346c253800480fb35bc4328a61085600f62d5817d00c60e7c105400980120d4c00585010d8e00f403e80ed137626b426383e480fb086c03e818500b6049c0878eed18e101f610d807d06860b6c062857912de1a5c4ae8d3318e1031616d8973018a096203ec21b01ce25bc34b807d12b9039e073810112e20b6c4e4410184360d4c080894b12be476c6b782db06b61324433886509be2a9c3dc8a610fc631c2080c1c501cf0d4c4a6849d12c100f601e80ed137626b42bc8d6f10ce2a94109407da0c235ba01ec21b001200f40c2817102b2037c087839d249100f610d80090016040401e807d01ce00342bc89a51b8a0ad47a540e7807a17441a98d6f10ce21944388a6914c21d0c2ac8ee7085604cc3ac835901ce26946e28f4a81cf174c47a91db1f0e43bc0f8831a80fb040401e821b0012002c28086c7135e269c4b085690bbe17740738d6f10ca298403e41018436002400581bf020200342bc896f0d2e257463882b591162a7c23d81978592246a080c2b306a604044b889a512be476c6b7886710da219443884c914d22144530874309ca39643ca819706360c140f8c2c91269065e3c68f8703e200cc7ca819717c904067e38dc502023d2a13fcc71059224420dfc21b0012002c4b989a712c215a47e380e78aee00340cc8a8f01ce21943128dd4833325cc17a83070042247a073c961151e21945308abf04e242ac15f85590d0e0e2c64584d10922123a004c00b001202fc07389b51376174c4d640e780121b1c280800b017e011c55a82db007a086c06280e7008e2a3c4328a6110da21444338aa714d2269434b86bb0bb2175c4538ee727961e543ac811301221e343f482c7086a39a40cc40e7808e2a3c4338aa510ca140436385790ba617a42f3811501ce1af438240e794c23b9c21593cc818b011c547886714d221945308aa7135e269c2ef85dd089e031408981150122152416340c58d761d3440884df01cd02fe10d8321018a06140b880ed02b2016c06f8127173a06240ca888b017d06563f982c9169e040a05fc18901da1aec0ac81851e963b9c45383970eb2337c7a782c90e8e0bd40528103003e02fa062c5990436096413f8ca912e225bc4a081bf0af2065415a88351116031213fc259272a269434b89490d760b6c547886d10ca21bc4288a611542229c7a58ee70eba0e5c3a5827f001a475213fc1d10592246c7a7801f04d7023c723425984d6253416d8a8f10ce0b24534914080f329746b7400987060a8c005827f170e01d424b8cbf001201e40b880ed02b22ec426f83c880f301e44da89bb135a15e45cb8d6f031a219c9008fa480f309641c48397152201e419e4389801a1af426f84c884ff0e0c151821b04fe03b40ac80df07120e5c262d019216613121c4d24902e109fe2e8827f13764e544d6427f843609fc7398ca912e225cc4b783890af235bc1cb852d10cd09fe1c182a30016096413f8397203213165db88b305a10e26739897112e625bc64a828b8af2040213fc5d10436002c280828b04b200346b7886710da21944388aa514d2214453087431e96269449a830513ee3e1c7ca827e868f1fa4262428b935e269c35d8259001a24dc6b784c917220c14433886510e213940c88aa514d229843a18ba5192a3e1c44b42598b2609ca02ac2a307062e1c02a83bc843312440f3813324d2) (ReplayFast.packedGroup 6 0x4f48e6835300aa364c062892b12de25044aa829d1465031609e8055239a364c24887270caa1b8c09f85d106b203146e2839d025224fa062c3530d22049409480c512b904a61a9890b160636ca092c949124e15f47e34055838e163424887270dc60154336857282230e7c35e84df151e16dc433409f9ac2071c31282f3014a027a086c5fb0c6615042e48727180e302440140d38c161c9c2c0853b13e231aa02ac72709221b9c3718aa3024a06bc29a84af0cf900f607e84af091d007e09e800880174734004c0090016007c01e81110003086c079818501da0564023805b021e31c4445888d0f7e214402a800103120c0c59d81030aee14ec06940018b3e4b840d593410252347c543800081e7161429d8c7b1b2612a4069c85b07220114517401f8012002c280801f007a04440768185021e0e740ac821b02e23d2c4488743111a214444587bf0fe6016c02385850a7601540bd885b031228bc14381050cca0f341ae80bc80ab043c0c2812703ee034c2e2403d80aa002400582a90b0a14ec01e8e5d092640d40798e2907ae41a4042835504da0cac689855e81e714ec2c2838310b647b40798a2e803f0024005810d003e0446088810a803f007c4da810d151e21b4428886714d226ec4bc8009001614042c2853b026205ec42d893d145e15fc0828e070c4a39a46a380bc82630d4c2638db2821b007c4bc8009001601544dd89b5151e21b4428886714d214042c2853b0ada189481a893d0afe39a46a38115017b3e54427401f8012002c00f80bd021a044629e86010b0a1f0474883d726524d3c1ff410d8012007c005810b8b0a03e45098101998a1202062ca8f03ae219c15f8c71154e1ee43f1401f8436002400580bd09c203144b8897312aa2a3c432886f14c22b7c5508bb1089a3d2c72c83970eb21d1c00f810104c9031610d80bd018a34cc2ac40c5801202f4270800b043603142808a8f10da21944288a61087a3b9c3ac87e90202042c908895f14b631c2085c627206a436c2bf82871cd2139c21a41018a761614064ccc50495031610d8961151e09d4432857714c214fc638862514b614ec2b7861d039a092a05ec00900162a3c4328a61017a1aa415640bd8012002c01ec38f00790156004853d0c02015400585850f823a441eb9069037a0ac443d83bc80db1af454784df10ce21943e48a610dfa3b9c085403d82664cdc3e0401987a61f941e740098016006407689790012145c18382c9124900260048019135a00f4036896701da26ec2bc8d6f10e21d0c436885110ce29a44bc800b0a0202f4098839b1f0e0314210893c818b15e48018287041502f607685790a02045405cc5d50bce0872036c967137625e4036800a80fb0d7c1ea810d02221d12036c0ed0af235bc31288710e86219c53485ab0a822dd449e828700da23c4318839b026e210c4208f87019a23d4110406d81da15e46b78867154e22ac4a982a110e21d0c436879f14d20e647428359031a3ce416b403d803225e40768009007a0c9c28b830705460e0c49291e315fa069c65f403d803226b44dd89790012002c01e80ed137615e46b788710e86219456f886d10a2219c5348979001614040be806d1e8217540768131006210849c9406d82fa150408284a313be114c02a809112a500f607685791ade21c43a1886515be21b43cf886714d2189419080ed0af216ac363854102fa2dd47a0893d050e00c4478826104be3a147c390ef08a2064c3e84031828202e41e9401984360024005803d003206140ac810f006231c4446885100fa0bd403c800d03ee06241818b3b0206174415085410be60864249806c80fb086c00c8185007a00c4004800b00f205640878c7111221d0c4468851073a037c280800d03120a1c1098b3a80f315041f14031803205640c2803d0436002400585010c4a18ac2a080311116223444888510e8601e417a81bf024e2dd42f981890606040c05e89df207608645db8493012a46d203cc7ff0fe615040c2810f073a037c0ac821b16ea00340fb818905420a1c1e68f9906b201e4064830d017a0b445db903a80f31d641a388f51f2a19a2018c185021e0e7446d8625001215040058b7500f207da00cc03d09c2086c004800b003200c44b9896f12aa15e46b7886514c22b7c15686f90df6396422684d1072e1d643a3849112e615e46b7886f154206ec03e82db003e099203ec6490c8e00142f98a6f0902333c032830f0b7204d200fc1d1059242cc7a7801f122609ac4a0403189c200c46e28a3111162a7c6b7847b032e0032018c0c509c21404638843d0df625841cf85790eb235bc3a387e910ce21b44378a6910a22a8417d8031086a39a43338929003e0f04754827e803300f410d80090016189400c854100fa222c54f81011add01f64d3895d1b8a25bc312843d07b604044b78d6f10e21d0c03e80cd21de2dd4499407d9ade219c53481c509da108c5ba91608033189401e84e10012002c03e897312aa15e400c81bb8a822dd403c8264803335bc4328a6110ce1f2426f88db00323ef203ec03d0436002c03e80c591162a7c6b7800d0af2031203ec0090a821894005807d02032dd4006407d89c201f426f88ff15e2040203ec43d001201f43158759028e4e5203ec43d0c4a13842d589610ad235bc42f887104ae1d0c948894d00f30a8403aca1317d6)) (q (ReplayFast.packedGroup 6 0x22243e4800b0012061c6cf807f11161ffc444800b003e00240c3800102ee086c66d8125014a049c00d8edb021d006e783864701fa09441548ccf00350496000800b003e049403f888b024e04a406f407f801600042a0807f030a00240c1817702661bfc58f8397021e0aa410d86f90d7a02e43248647000a03f4646801b86a20d5c24090690b8612e400d413580120a52099c00900160a5203fc00b01be189400f812500fe222c000800b024e04a60ac879d030a34bc0dc87df00a10496093811f84b202c203fc00902ee060c000800b0c4a150405c8127052a01fa05cc6bd0d7e043c750834d09762fe203fc0010016056400481770a8218ac312818500fe0e5c1ce83a10dea043c15480b901f7061c24c8f650ff623b205ccea1069a0e1c2d6407f801205dc10d86fc803f0004005800902ee061c0c281831ffa01fc09a849709aa320c09a84d500fe17cc150821b09261bf41708397021e42cc28e8d17024a0c340d886072019002e34880010012060c0bb85410016007c24489ff0aee16142c3802701721894647811f12ad02e630085c90b8e21ec8cf8e9c803f002c0008009030605dc00f897312de15e405c8c8f026a25042bc8d6f10ca2b7c53087830dfe336c8188397014a064c7a7892a8173007c4b9800902ee18ac312800b12de15e400081830f0634bc0e3892b017244c44a040b99ade21bc40f886515be29843488ffd00fe04d424b844d03663954476401f8002007c4458a9f1c7635bc03c800c803f00243488177025231c400580b90002060c00f912512ba0ab445389070dfe0aa409a8683072e0e7c16d8949151e231c7f78867153e029455382f3038e003449980fb2709007e0008009030605dc2bc8c8f026a0b6c2bc8d6f10da2144726886f103e007c37f8fe907420e7c1e5401f8af235bc43688511c9a219c438874310de207c55384dd1b5a007c16086f3090a4d7a094c00b017200042a08009030605dc3128129027a0b6c2a08625025204f43488133224a23fc4ae8beb1d420aa40368481069a12ec1c380f700ce48f437441339ade219c437881f0c5604dc7e385e9026504f66b788670f921a447fe807f026a125c2f882e109aa06cc239858908bd04de377801f1b5904d67fe84bb09723c6c72241338bce195c0b48510817302e44458a9f08f635bc71d891f02630b2400640b98016269c00080090d8e02e4348817718e225842d5818310021be437f868300fe0e5c16d894d05522a3c4638fef10ce02945348aa705e636d41d881c70bea421a05cc625001600042a086910b5600240c181770d8e200447f8961025235bc05c886d10de174415b879f103e04947f482db0bea34bc119822f0372071c0ee8936825315dc55f800c81733f1c4d3400b8d220004004818302ee002c300848914aa27fc37189470b0e13dc4ad889920d1002e00481771bda26744b68001133204a4433886d10ca29a44288a61001628c42c18ded14c228c41cb82a91a2e241c26883a10af2150415680b9020a0d3402484b90a4904a64cc896d08f638ec7c88919059224c2005c009133a25b400081770c5618944cc85791bda10ac39c87590fda051c2bc8d6f10da21444338a690a8225f45ba893104fa27da000c00902ee00040b886bb00b6011c91d800102b205c4004818716e605da000c691025214ec00089730016222c54f8d6f151e25a42bb857f05b6155c1a5892a8017002405f4001825214ec0058691001201544458a9f1ade2a3c2bb82db0aae04c4000823a82632a1c1c58e128253002c00480cb8d22032c4b9896f051602fa065c69100aa222c54f8d6f1c7611ec00682c9123615e448f405582ee0b942608b7306a620042b38960803f2a9477486911dce17c43f0400b86421a44004818302ee032c35e800b20ce148424b82db151e304c43388650f922984156859111b602fc37b809102cd002e065800902ee1af419086910306002c24b8055024a0b6c547801f1a66304c43288db017e02441d081e0824b0e0c37240558016333420f8054819700240c180cb023f419c0b184bb150d032e0048183001612ec25c90690dca015600584970012174402a8049049241a415182d7201a022417a8c12801700240c1817700162e1c37482db06b241a4547840310ca2984065869105b62a3c4328a61017e05dc00f886710e21d0c56f8a6900aa21a408f8cdb1dea2d3c08689af0e6a23d2086c4d90d76177c1ee874c801700242e88ccd00160152065c999134e2dcc4d240bf82ee39cc65487830df101560bb82db151e219453080bf1845007e1a188af1d5e08a48f8400b80120e0c28c400980120434005801f021e05c402a812500160a7407680090436137c06580df119e18940ad40cb853a03b40c2839d0d76032c6cd85cd031104960058009239a049a030cd7301610156005810f0016002439380ed02e201849aa80df239a049c02a80cb0311034e5528a690f9a2de42a9400b8012043400480d30012002c055893d0a2e0c044d691cd16a2254a005c00901a6002a088c4a315a903164e1886514c228c4438874310ce2a9431686e10f2a03341e681150a9608bc3a6400b801204f41a9800b018a25bc4a0895505b60a7451986851256023c2678968818b031409e81251b2641241ce8110824b0d4c0e382db20920e5c26f88c71b66029414d82f2818b) (ReplayFast.packedGroup 6 0x2c777853b009600d41a984c705b636ca027c04f001502961be83b4809f1aec348800100123bbc29d8035031a0b6c547886710ca2a9c530804b07da1a4402785950df1013e1148b7f2415012e29d8581020244e201ac1a50495002e005803502e2086c0048187093203b426a86bb030a012c0938c83030e135435d85f115e203ea025c009030e126407684d50d760614641804a806b086c053800b02e2002401a80ed0d76037c0048187030a00040528127019e1ff4444844d19b61be447f81db15e218940878397009e0aa4094876f016a02a2067c6bb01a5029607686bb0012061c0c280010096222c3ff87ad19b60a6c05290ab0162162c66284810d1a015c0c0846e814f002c09a404b91fe076c0878397019d002e000800b135a012c05583e88097002c00489a310ce29a45bb804a80ff29a4348810c8097002c0258953000226b40558301226224f2025c00b0096000405585168097000403f800b001225e402580ab0601012e4d18867154a26d44d68ba5056621bc40f8fe910e21d0c53488c70096259c055893d01721d3411f80a710a61d62086c7cd08aa0af481841098fa21d5486c407f801626b400489a312f2000403f835301560c0428b893d2262254c025c86714d236d4067804b075a26244928df10b16015c2b640b98bbe372203fc00b136a25e400080090156145c055893d0602219c4d189ad0d221f3403f9131045101fe14d84db10ce2a944d680ab06022e9449e89890b1601fc4928057021901fe438874310ce29a443689ad0096259c3c0885311d1012e15988710e86219c53486c70642033c1cb8f8702d62a6c842400b8012012c05c800b12da25bc0bc8fcb151e24ac16d807f182e29ea03fc3972165002e05c804b00161a44004807f133212645478105982e041203fc0b90016012c35e869100fe12645478c83020b126435e86fd085a23fc1e1845f0a1a1dec40d88190fe61f24084407f81720024005804b0d7a11ec7c886911262246403f888b0f5a0a6c0e3831105de2aac175407f8d2201fa05cc04b0d7a002c34880010caa0024433886510de1f24530881f15e202e44b6897102f206dc285817f110d02e6432804b0012002c05c899b0193126439d40b98d221af44328a6115e2219c3e480010caa116c3f481b7017221bc40f8499029102e635e869110ca298403fc6f915e2189403f40b78be20492025c001009625bc05b89691f962a3c082892a816f012c654800912da002c000865510ce2194437881f0d2229845788adf14d2113466d8db511c2115444380b70a21012e02580b908f62a3c6b7891b05b615dc02b80c8821b040434640b9801602e402589a50d761a44000886514c223fc0ed86f915e217c44ae83970c4a033c348886514c223fc4ae82a915be04cc66d80b511c1012e000810d08f62a3c6b782f505b615dc1508cc509021a3402b84a900962452086c0b900160024437881f1fd2219456f8a6110ce2a9c53480010caa1b1c08684c1261e02946da8119129604dc34183b1130217d42c5890b126a071c0da8f4e826f298434886f915e217c4031411990ce29a4005810d1b6a219456f8009261e029453084c1055221bc40f8fe910e21d0c55280010d8e42ac0678383126a0e5c1d583ad0afa0c1423080050a9a26040c684ff20b104364338a6910de207c7f4869110ca298447f8adf154a000435d81db0df22bc42f883970c4a1b84027876f021a0b6c08c8133053636ca08cc0b5023104ce4328adf0253336c05282ed0472066a086c6912166033c494857d1b6a04346e4874c824b15ac470410585ea012c16d40cf85520e0c26240b980161a4400080091bda266406786f911162a7c05c40cf8012002c4cd86250c5a01fe00489990d22000403f80b99f2204ac49882f505b6012c4be407f801237b4000886710ca1f345308adf053623fc21586fd08b2256c1cb80a505da238411c80b50a3a066a005c4df09b2002a025c1c709e9006e2ef8acc801700244cd80091bda006c00582db251e36ca005c0090036160c4cc8ded12da1a44000800b0df6222c54f8f91151e24c44be82f51d55002e00484e51bda25b434880010c4a1b84025812b0016219c4388a690e863e1a025c96d060e0c1448c893100ae3582005c80d00121a44363812b10e21d0c0058f1b183a100c25b401b801213946f6896d0d220004363801b003e0b6c4a3812b1b66219c4328871053629a44198a610e86012c27286e10dee1e1c03f401f919a3104269401b801213944cc8ded12da1a44363801b003e0b6c4a3812b1b66219c432829b14d220cc530804b8df60e5c1cf80cf009e203c22a8091096e307200fc009133237b434882a30706007c433886514d21f3453086fb072e305407b851d0a320c34025401f803e25b200dc00909ca37b44b686910dc21bdc3c3801b05b6251c0958db310ce21c4534874300ff11547c3808f057605ba00dc00912da0e0c00d87dd153e007e7c88d6f078e24c200dc383001225b400086c70016041428c897d0b16006c6b78fbd10ce29a47c382f50095002e4b6800b0aee006e2be82711261002e4068d6f1f7a219c5528a69174a1d3425b85df263608ac2a64001801600240008183003608d44ff401b801205dc005818700fe222c3ff801f0002060c2a080b90d7a1afc0878cdb014a006a00fc13300fe)))) (q (q (q (ReplayFast.packedGroup 6 0x126404e835b053a01a403b400b800204ec037800b030e06140198013011605c403a810f053a027404b81ff027605c43608047015216d204ec83901d21f1c40b40978002004c045806f030a01d40878171008e04ec005818702b200cc04b87db1032028404e808b03b240d40f5409d89320d6c03bc3991e3223a403b840e812f04ec360818709321f2414a847080eb000409d806f02e21b04023800b030e12640ac81850066004c04586ed0642025c04e87db103220e40528075050a0f341d4826103fa029c09d81710d82011c2d880a9a06a20d40c487bf11ed029e2d8883510761fcc9918236814b16f40c24075800204ec037818502b2002c0c38321013a206441c80750143061c14a8fe880eb05c4023849900e90276282813a812f04ec0b8804709320d6415c81fb012e2cac41a40978d8216d203fc71f016101d603a8433089e01de3f9840a80eb1b0439b87530f2a1df431480eb0b5e1ebc23b406f800204ec00982db151e219c5348b770086002c037899a808700cc00980010c0219140219035141e39248cf406f8002004c16d800b027638ac2d58db3000200cc009813b05364a3c60d83af0a72124c03b4043806614ec00980010c02191421b8e9c8067000401981850026022c02181d905f2144c0f54043800204ec0058033030e1264009808b00de1c6464884d10086206428584310af6172a037c13b030e126406f818500861e6c3ed8819052a3fbc7b2806f016204c4081406f830e056424c818510720a547b28f830a1a02c4081843301b20b240c4819303c623740ee801d0eb2094c3a4836d0e6d01a6048836f1d2d010e09d8505030d00ce009800b05b6000409d80330a122662019c0010026002c16d808b0276010c38c857b006607e43b2804e80870b6c021808a809f2a3c022c07f10cd010e09d8a8f10ce29a4021857916ee2a3c4338e2b00fd010e39f813a8067142471540138002004c005813b030e12640198185016214ec14a81870b0a216c5178045072207940814033802600cc08780010016061c14a8185009e05c429580b100861c640fc40438312037c09d8499054205645a9825d02060c3402b8be7092622dc04484530fea29a43c088190b81004e0008013213e010c30082a10c8a01a450789e1070610a468d84f880870004009909f056604ec00a8035008601bc5478d6f01e600aa037c86714d22ddc4b6806f1335010e305804280df24c418288710e86219456f886d10a2267418f828713ee0cd40188cfb159100d6150830b1d6d004e000806f0026016401a404f8066000402781e880df002c00984971ffa013e0008033054204ec2f9806909261b744ef8081012e42ac5d6404380021c641048baf00de218a009c00b0066000400980010e32233424b82a1027628645478d6f05ea15dc608846d0af6105a009c13b0026266424c803594320022009c2b3002a04ec004886710e22a943a18013135e266c2bc81b3011200d40c689f2806b0a848da91bb05ae0d64258401382760acc0048867002a0d4c34887cd002605e4199895480270d4c09d88670d221f34437881f10da214455282b3002a004c01a8499066500d65c6899c802725844ad85790f0a004a019c2a100020e0c1d780a10a39004e19a88390eb9002e000834907e2193c43140099c760cbc6b740018012000401a80130016061410d80ed0d7a049c0c386550066043c6f482e0806712641548c1709321af426a842d15e21bf450b87db1032143428580db078a221c0198f410fde0f841e182dc8017004c00482db006a2a3c4338a6900162ddc4d1400b80160024000803500260b6c547804f008605e403a40438d222a3c4328a61085a1af426a8042809f0b6c547869110ca29844b6842d0d7a137c348886514c2010e37c8af10b5616a2009c21b006a004c0768009030e12640c28043021e305c1704043806a004c0048187093203b426a82a107060f843f7881708a6010c04490810205004e0058001009e004c3118516802700d402780090025013e01a8001001617ec004804f12da05e403a8d6f151e15dc052896f0a7a02742ae8557170e106c04940a59f96188c495404f806a002c2d580010caa013c24c8c1709aa1af4348842d15e2018c37c409f893201d626a8c7e809f0024000800b009e0c143118930809f00d45478865009e00d40048a8f10ca298403a858311b501d601a8a8f0002002c2fd8383170e125c072404f89aa0322009c9a30a0e004a01ac0010016009e319801f81f201d2005c01f0012061c005849901da13540b886bb1bb5002e00f80010012002c027810f006a086c81a8026806b101c777401f803e002c00480351346141c6b78a8f0aee0b6c04f8516806b007c00580350932286454780a501e625a2052c6910932135408240358012002c4b680351ade2a3c2bb82db060a027c4984035801200d42c18cf7003d027e29d838c806b007c01a800913461264000800b0c163bbc2c0853b03420b6c60e4035803e0aa4000800b0c16002477785810a7631ac72e81a105b62a3c433886514d2298422784970dd60e141c38a2f11b60e5c249809f0345007e0058001001200d44da8971009e476c260895f06a6195444581d7153e252c547801f060a24d2027c0010096002a01ac04f0069007e00f860b15ba4d0497084bd0d0e1b7c05240358002) (ReplayFast.packedGroup 6 0x2a3c43382c51fe225544af8ef9151e056c54f85e311a90786162895682570aa429e85f908d60fcc77e8251000a3b146468411090200f2052cc8d090100de10d8037014a04ba025d035001d00de01b80fb00963a9c095404b806e03ec4a3800f151e219c162804b12b5027607e8240806f027400780f30b0214ec01b409d951e219c53f824303c2254c609846705760272121c00f0b2a0fd211fc8a910f6393a11dc5d127b9028e01e846b040e278a034c33910ee1edc0514037806e01a2062c037018908e601b8566846f00dc1234083806e13ea000c001010508d601b84c88183000406040a38002028a016c0010059021e000808680f7000403d4225806e0892117c037053108b601b8560845700dc33140ad806e02b2114c0370c09089e01b925884430004733421d806e113210cc037149d084e01b85f0841b00048f3420b806e4722104c001059507fe01b842a83fb00dc77341f980022fa20f8c03711f107ae000827683cb00dc54141e380020e4a0f0c0011d25077e01b851e83bb00dc5ae41db806e3c9a0ebc001088d071600091a08387000491641bf80020cc20dec00104d106ee0008820837300049cf41b780024af20dac0011c6506ce01b92c2836300dc5ef41af806e2d320d3c00124a1068e00092208343000420241978002090a0cac0010985064e0009142831f00048b24183806e46020c0c00116f905fe0008d5482fb00048bc4179806e217a0b7c001062905ae01b8bd482d300dc5594167806e30e20b1c0371961056e01b887882ab00dc71f4151806e275a0a4c0371461051e01b8abc827f00dc37c413d806e1bea09bc001031d04d600089b2826700dc37e413180020552097c00102a104a60008976824b00044a84119800204ba086c0011245041600089b881f700044d040f380022702075c03708e9039e00089aa81cb00dc36740e1806e16c206dc0370da10366000893a81a700044b240d187fa0bf2067c0370f5903260008655098502f601e80b783ce1e8a03ac03d0625018e2e880d70a8218cc2e485c704c6162c75f929501c1013e01b8adf14c2137c156844d15e2018a019c6330a8211042c58e6d0b91003e019800f02b2013c137800d024e037c03a819510f901d6000815108d20612027c001001e037c0a8803302b21794093818500e211a2021c03707dd003e019800f12920b6c000803712de26ac021875b09422d72021c691151e000401b896f134e26ac4338a9f14fe2154658851f1191003e01b8033001e04ec04582db009e010c250857916ba25ca027c03700020cc4027400f8066003c16d807500860034137857912e60dc416480370af2247c04788790a922f5a03ac00f000200cc16d833100e9003e16d800112a200cc4a685e512a6003c6d184a110ce2a9453f8a9d1a0a24fc1ac859b015720142408ce3042e070c8b640a7806e38bc0734039951e21b4428886714d202f46ff80768067000401c81510066061c2558127030a2cb423240a5849a0614050c001006e03b40c38151052a086c068403985b600cc01c8943151e219c53f806f12fa12ac232896880730b6c01b8001006602843488a8f10ce00e409d80590f9a00b40534039806e00cc547886714fe028401c80a5221d00e6000803312ee00044d08a8f10de207c4338a6910ca19546da8001006e26844e08adf14c21a44896803915e202da054c09d16b5029e0008037053a4a3c4b284cb01ae0aec43c40a59fe2035a03aca8f10ce1a4403a40a18002022c4a8894712a62a3c1dd800112a2022c0b68952812f12cc1064091806e0de425a80911e4d01d601b8aa514d21f342918454808700dc021403380ea02c47f88075008e049c06f8033016216940c48185000200dc0c9815117a6275a03ac03300ea025c0378037011604ec2508b5d012e25a204ec0370f99025e390863b00b2162c22e844105ce19ec33984f1048a2c442974077806e2a3c4328adf14c21134394407580ee0b6c04b80750c461d944e188670c6639f400f40979fe201d203bc07500023fc44c3407585b600dc03b80d700ea1a4404b89a5135a3be4547887910ce21941bb837903bd025e03b80d700ea00cc04b809d006e071c189887920960eb48a2409d81ae1d9479d40978066169401b80d7151e21e44338371154a25c432f892a80ef00cc0008083000201dc2d2898680ef00044d5831507be33a203ac953006601d44a48a8f1f960bd44938021128501d6000803712a2252c4a4886710ca29fc5308adf089a250493088f880672e7c019406f8002261a019c001043600cc0c2815101be049c08180ed06e2236417c808f021e01bc2e880470c4618cc4028189045a301424087c314e63e82037cce71a9d00ce037807505b62a3c4338a6923be188c7f8803280eb18cc2a08fe480df0b6c03a8077015601ba03bc2db151e219c53f8a6900ee035c6a78b4f122501de00082db151e4f8c4334075800200dc16d8a8f10ca29844338a7f12a225044a4894b12a6243c9308a4f11f101862a0863300c100ce4bf8001006e261c3b28777006635bc4328adf14c221b43cf886714fe29a44968db91716064c3a6844d24c61d62037c001138226b449e89b50326280a01bc001006d01a626c8a8f1c0a2192022cce301fd010e0228d6e806748fc0f5400b8d223b6a000c0330002089c021800a8027)) (q (ReplayFast.packedGroup 6 0x3a46b441078002029c220858b01762a3c4338a69020e14ec1df939b21e2104c1d980490802237c02ec411095e0172083c0a7151e219c53f8ff101ae474c0ad8cb301d203ae8ad896681d3056c08b8a8f10ce2194530883314fe1a440748369000e1ca4316820101c103a6530869112aa257421e926103e103562098cc502e602f6057809501b902ee2718000816700044af892912ba15f469d40a9951e2a0401d40a7801e029c09d801516b20354676896c814f1a44547886710ca29a453f8a611fe2392c88e859503010246000830b0165023e4b0825512e5019e87d800080a3046c29a403787361882019c4b506d6119a00bc3610d22270c12a886710ca21c40d884b314fe29843a1928718e2010c15583cc80270ff4217400f856600060198127001e000408f400f8066005c076800f00ce003c019801701da04ec0008159025e09340c28127021e0a7416287db07323e8c250809110fa21dc02887bf0f8e023c074903503120a1c1b183d50026140442b40138066049c097810f058a20643ed801701da04ec0008159030a04640f481870136004a00bc00100660564097824d030a049c376821b001e40d40c481f7050e028401b8889112229fc3a181510a6e3e141ea85d101360e5c0af80b7095e005a01bc033030a04bc12686ed0002003c81a80a10a0205640c48287043607dc09381ff03fa1e5401b887d10ee220c3f987b70e863e141ea839702be029c26f84a116ae041c07540a7800200cc0ac8127025e06140fe81ff0f2a00dc43f885110fa1fcc39c87ed0a020aa4054813f09a2005c04d827d0cc9005e154853b014e3c1c07e815d191a005a054c53b00660004312805b014f3a7c0f68d870822022e240800a806700cc17f80330116254c000894d128204943488a8f10ce21940b38a7f14c202960b5804b83fa01da019c03300020414052857f00960362052c03305b6000454788710e86219456f886714d20414094800f014a03cc09d811116ee40d406c82870062029c06980678552019a053ca8f10e21d0c1ad829d07320f5440a8856814b00cc16d8001151e2194530886d0f3e0414094800f0d2207fc0fe875d0f2e40d406c82871b4a1a4416d803300022a3c4328a61020a04a40fe81ff0eba1d2c4338a69169e0072033c3af005a191405d403380ce00cc0534067800204ec033804b014a1a6c49e40a5814e0dc416d8691151e1b2c1dd81dd02b6219c4328871153e12d45538a610e86215402180a880cf04ec053837105b600044e181e510ce125c53f81510ba2019c08e8177232e02dc05e80fd075a029208ec13b05b6270c4338a7f014e04740b1837103ca05442048a9f0d222352033c2db1386219c53f811d02c6029c1b881e502a2102454f869111aa019a08ec001014e0dc416d81e51386219c53f815108122a9c438874310ca298454f869113761dd442a8043096a02a646a839f0151029e007800112e6047416d80a703c6307208ec57f206a24aa053c00105b6270c4338a7f035e25cc0b1803710ca2b7c530886d10a21a4409d89790eea087403b83db014d02ee000808783da021a054c22f04661d6463480ba80a30a741b381da807b001c36c403b8942039201bc16303be06bc39b400b807a081c002400789ca0e9415f4001800e00040058127030a08f40ec82f90c4a18cc31d8df103120144081804701da412c10d83ad1c6e043a005c2db000f001c56d800e800f086c007800b000e40d40cd82a90b02331429d8413075a3172003c00b001e001c01b903500762624058800f27e22194530805f8b2a0ab201dc581206a14ec22083bf082602bc1d6803a8017019c003800f206a017c00585a2813b05fc46d400b8016061486e810e8017149c54780d30016219a033c0a901d9017e4458889153e29fc02f93f1025d017e250921c806712840ee4007806e003c29d8581000e00cc03384af0256078404e4033800e049c0078037016204bc08782c50fb603b42c084410066125c208818503d60e747c2862504f2183a019c0ed025e00cc08188d9030900ce220812f058a22243ed80ed08ba06141ce88ff218e134469e4007801e160429d8037000e047403384af01fa00cc0f08222806703f4257805f001e1104547886714d229fc0e084970916125420881b708ce186c1ac8cd909020bf40d48033080106a62c08291035219e46a58564838303f425785810a7600f4187848121e22d8c2fc819f0065019e2c08df100ce07840e084950822186c1218247000907862c081008383019c10f8581094e089a033cdf10b0214ec22081c10482019a0e0c3b30489019e2208df10b0214ec0e090f1047e2b8c02480f700ce078424741c18406416425381c100e504762c0853b023a12bc07e82490202088e01e82fd092a088a124c17301fa12bc220845d0a620ac420883ad1d8904766f8811d0486087a123c28d0cea14a433b42458a2a1202121c5810a7610fc2538101044e09065718410844f14ec247848d01ee088e8cf91ce83c3129c200411d8a760ecc2c0853b007e088a003c007015303cc4a985a112cd001e00785470caa02a4092893f128245141ce81251df22a3c0ad886710ca21c40d88a6914fe1d0c08e89c7000d047656f8a61024a047477c8227043a1ca43eb862d1a9902a60f080d3053a02a20f0c241151e07844334241a28a) (ReplayFast.packedGroup 6 0x2600080270276005c018807d005e12840d9887d153e0022017c017006201f40138059005e1d94021402f8002005c018802700b20884150807d02760bd40418577005e104c1d983b713a100c6018831d00de09bc013803d851e04ea018c00107ce009e00b8031004e145c03e8035015e014c015803c80a702bc00b802700a600c401a807d0a2e1a4401e857f12560e741b080cb1112305c53f84a11a1a042c49a40cba1b6236c08540af804e005c4aa83051251014e00b8031004e145c006803500fa0bd43488d6f10ce219453f8a6115be06cc250821d00a61b64057405380020a8424081cd05d60bbc7b58d2117d500d64b98305126d009e00080350002005c02982a100620bd40e390b32156055c1dc8267019600940f78027031a2b5c0eb40cb8002005c0298031216642ac0ab83b904ce071c04782f500f24aa418d80cb031a2e5c0cc40538002015c0e390b321563dac6908574804f0004018801705ea0a8475b826f1ade219c02980268187069c0be83d90ac502f624584a707ee0c3a059c039091d00f66b7886710ca298453f8691007902be00082a1002e0bd478780b2813329846ca8148812b35bc54080da807f02f400040318002005c17a82a1015212a402b80990062160480780c313a200fc3648173012900c6000801705ea02a404c84a900fa015c15080cd0eca0a3c6b78867004e18cc01889d1039605cc05782ef14da13ca018c00105423dac25383fd05d6420c01840cd8002015c17a858b08ba035204cc001002e0bd405484a900ae145c1508131019a160408880d311a6029c30d81230132074c07140d380020a8417a8581160a044403e84a900ae1a4487884f50766104c02a873d039e2744057814d060a0d641678293072e03743c1823b0f51033600b80a900fa145c062c055060a25b44b7816d1f9502a6000858d216642ac7b581571e65025604a84f2814b0254000409d81b20c24086408f92360c1c4b7407d82520c1406c405592560eec498404b82da25b2021c027194900e625382de80630bf424681211aed005e00b806f0072005c02180d30e3e04d40258001001e04ec547886515be219c534810516ee21c43a1886d10a200d400a80d9025215fc1438031066a01f467d87590fd21092025c53b1601010e00b803900de000407383e701b22964433800f00022a941f3816f002a152c0734039802e01bc000804b0086005c01c810501e600d406c88bd10ca298404e404b8002010c00b8039020a03cc34880350216036409a88bd10ca29840bf8f4a8087005c01c810501ce368c433869101e621945308aa50192034c72c88710e8621b442881bf00f20364094817f11fe0a1c87783d31f3204e43ca8759019a23d427489f68073005c094803901e6034c3488a8f10ca29842ca8c708073005c037801701e605fc0698129151e219453081ff10ce2a9407380bb1fe205bc09a8f5f018900ce3168148803f1d343eb86e11929005e00780a9151e219c53f801f1f4635a40008039002e012c547886714fe007c25080e50ba20d1401580a5011d007e01c801700962a3c4328a6110ce29fc09b8691006603a407590d700023c3c00f8481039a2b4c152403380962a3c438874310ca298443387b914fe1a4407a8d71031e01548cc86cd00663df41ce83cd008608941e740f58072005c02585d1026e03d400fc00105423c3c00f84811e0e109c80084af0296105207ac04b151e2194530869102ee007c312818081d32d6411440a782622c5c22140a5894a255a02ac5eb0bc226ba025ca8f10ce29a446f8039002e00042c090cf0a05005e00b803916b6009e06b8a7f0095005e2938027027600e413789c310ce29fc4328a610d22015400b896712aa25844ae92610149005e01c826f1386219c53f801712f226ec68789ac802f00e413789c310ce29fc0d9886514c21a4400b92c101b623cc72c811700ed005e01c826f046e005c4d38dc5074625ba00bc5e5002d015609d8053897e0002025c0db232a255a01cc0530072012c09d871f07f22a3a025c053014e2a3c4338a7f1ae2128401c8053151e219453080a710ce29fc0c786911ae212d4025823909a2125c2c2853b00aa03d40e1830e80ab014c0748a8f10ca298443380a714fe35c40c78691096a012c02a85011a0a4b0426681070afe24aa07ac0010ba206ec2af83d7035a069407a804881d3000401a8038814f149c08580388097014c4b3804b12c100e6007800100a600e409d8015065e020a01cc053007203a406b80a7023f0004150830b0b26334c85586c91d9242b40ad40e98072014c03c800d1386219c53f84a1036500e6029803901d2032a01cc05300f2003408f8a8f10ce29fc09280eb151e219c53f80ad01b6045c114850110ca298402584cd06d200e4495404b8d2225540b3804a824b014c0928960823f014c03c800d0ba2324c08f8237024a17942778dc51359049602989bb134e005e4b98569002d047e00081e70a820a84029830d13a22a3c8b18cb910ce0ee453f80af02a606cc1778497039a0b8a08ec5e50345015602a80be81530054054813a814f0034053410180020404610410786d2045c547886514c2219c4198691020e189c7a5832501c1041e01c8934814f128405640538002029c08383e700a50446000853b273503a606b8a8f02b6219c6598a7f01ca))) (q (q (ReplayFast.packedGroup 6 0x5e0018d6f10ce2a940738115066d002e158846b05e2028a001c03d1ade219c53f8003045612846b7886714fe000c115801703060d6400e886514c221b442888330012125c00a800b0d0e12040e6802b005e01942438ccf004233c48b6402f856203ba015c69102ee06d405f80551a0e068c31393b28017002424b80150562002c0138065005600e40e783ab05e500ae2468021081a3ea2013c2b104da02ca010c13700a1002e0bb81b503463c348914003851e005c0048003012a0d6405540038012174405b800301fa0eb46138c8d06b21204005820a803b005c6b7886714fe0072005c4970016031200ec01500120ac40538121012201946b3801d03060d640bd80d2803b071c00482b1014e041c1d68ad6802f005c6b7886714fe08ac250801701ae35bc4338aa514fe08ac04a84b3022e00241908021003a359406b809506e635bc4338a7f154a2194530854b005e2692010c01701ae02546b7886714fe08ac55281d1004202ec0138d648043045c0da912316ce08c492e814a803b24ac4b7801d12e1005e14786231ade219c53f80090a8218cc68480a30262018c07280170411007605c8126802b002415880150042041400e81bf0afe034406c401d80420054004802b003a024c29d806700fa270c4368851038a0474106813502fa180c01d4067a06a0076041802100120ac40338021002a041409480b50d2204ec07981a110ce21b44328aa50f3e298406481fd03fe1d743a5879700ee01f406c8287003a369203bc0090062071c18c402b8106008400482b10056019e08e80f30342137c432823515be07ca015c02b0a76002404182b102fd00ae00a8021020a04a400483210d2200ac08e80f300ce01f403640678042002408e80f309be08d401ac397020d00ae010813b01e60054073810502521a440d0886514c207fc0fe8174804300d42bb8099002a002415880830042019c0b68153206a10642ad83eb0055019e01a8577013200540048057004240d4049855d07ae00aa010c083001a0084137403b80063c1c68a8004806b0a3c00a803b006a15dc080800c806b002404c82b10106015c0be80350676024c24080c3024607340e480d5018e0d0405e4035801205f401d80990276140400a80b7006a019c3ad89790aaa0fa41438867084629fc0aa4067806a00ec3488d6f012a219c4328a6914fe298456f811303be087408c8d6f10ca2b7c530821d10ce29fc0ef809514d2044c43688510132140400483211256049c1418f1d084618ac56440358076026409d8501002a02d44dd8973126e00d46b780ad1df20254433886510e212d41b98a7f14c21d0c03b8753119207fc13d810880770024158806702c6026409d8015004200ec083839707560eb46b780b710ce21945528a7f14c2039424b81811aca27340a441818062022a08ec2b1010600b41d782ed0272239c4229244823307f41b241098f1621aa068c06702c5031608e91228133005408c8009013204240bb8055018a0c7c2bf83bb12e5031606284a10012020c1588d6f0416219c1ac8a6901a202247d040c580ae020c00482b1018a05fe19d84810186073406a818b067e0baa062c00902fa026400a8119021205dc348800d1ade219c4328a7f14c202dc04a8a010346045c062825b12da07f41b98076816f174405b819282fb0eb409c409980ae020c00a80090562058c08381c7059238ec1cb83af10ca02640bb4109875e10e4623813920a5003e007810880030e54000417b8aa20002049c0930001015e02b800082db2c1400041678aae00020b1ceb7000105761f3800082af05ec0004153a72e00020a8c2cd000105361a280008297003c2a7413fa5c2000209cca6f000104ae9ce8000824f003c1bd4125a2d60002091d09b000104868558000820f42cc00040f5801e1f42075d011000103a6740800081c7003c14f40db94d6000206ac2d10001034e16c800081a30b4c00040cd86fe0002065c3810001030e0d28000815f06ac00040a786160002041c30d0001019e18b8000802b002400a805380b200b200ac009002a014c00085810a760a8c1868093160a1834041828880a7000400a853b0b024e6c02980090546019c053860d0125019e000831703560a9c03340a38822028a029c0150012000429d90f10125005600a80af00dd00560578053002a1d94147401580a602bc3b28015001235bc4338aa514d2009c6b2844f092e028a013cd6f10ce219453f8aa50012009c24b80a301ae036c08b84b312fe003c56f8a6100120c8470d823106f6260410e81f0804f35bc4338a7f004e0022017c1ff03e1009e105822b06b211ac017865b0902009a051c02f0902028a00ac053015e1d941478053015e1d9406187651ade219c53f80170029030e1048b3e815f0004004858b00ae104c041c3ad14dd005e0048017005e1202029c00900020c5c2c68cdf2156015c3644043951e2a04115402f800211ac017403b800215dc4e74031800206741574017801211ac32d8017004d00be10b8f530a8a40442fe84ac804f0004004846b182a0e5c1d68235000a13440684017800235bc4338a7f00120d64808820b0896125c2d34015a46608aa004c0170012146c00080170012009c1f384a88013003c013813b002e002403e84a1002a2cb401d40098002002400b82f503560a9c1a580c32681) (ReplayFast.packedGroup 6 0xc000800b01da053c06f400b800200740c2800b002e00041d582510072191c21d8012802f0024000800f0006006c0c48287001a037c00b848b003e1894783816906b203c200fc01709160ac42a08cd51b0e0854045400b80060004007818501da037c2f2818700163f8a00ec0010162002400780010006043c07680df0bca006c0068189030a04dc1ce8d0f06c20a1c43f8883045a21443a1830313ee0f44081843102be086c0508d7b08ba11f200dc00100f202c200ac001000606141b08fb30da9003e004800102b1002600080b1000200247f880470035002600080b100121604088853b21e20124007903503aa104c1d9805d002a352c0118040801f002456d8003000206140608047030e12ac00580e48013003c004801b8006128459680e4801f000403081bc80130004001813b01da061400d821b02060864007801d03120c0c010801f02e2037c0048025004e21f444187f30e863e1c5c582810e99009e001926102d6194c3a640258dc204f444580e3019d00260008021008e003c00d801d03120614081813b01da086406f839f004a21f441487f30aa6113c3ca8191001100960008003027603b40c2802102e2037c93086531191007e000800302e2037c16a839d10fa21fc43b88830fe61e0453087431f0e2e2c00f40218002018200ec13b0b1a02ec0e380a9014e01ac01281f5082201d200dc0010162003c00ac58b08ba020c02b8cc5082605cc01f400f8006000409d8185030e0304255822b001721dc4408a61103e000c0008187095603b414a80a1185a051a004c003096612d439b4003825e00060048015000615dc000800b020a06fc2bf853b01b203a405780db083a059c09280891fa1002e0048053002a00040868129060e002c547886514c200aa005c001000605bc05d806e8003005400084a9151e219c53488df0016000c2bb810080170004001801500120034005813b009a0164254801c80170004001800d002a0c0400580d70952096c0ad804300360d6424b84a1000615dc004800f0a8600bc07e8412801f003c004401b8036000a00ec0030086126c00dc9990afa24c2005c00100060c0400680150952002c547805510de012c2be881f2246449455b4001803a0024057814d01b610740928015003603ac01081b90001008600480af029a036c20e81250562058c0018577033e054200ec01b000609bc01080d7023e000c00a808f0af200744b940218036000c03c826e803740d400d8623017625a401084a1060e010a00dc623017625a401083070086125c9198009002a0ac405381c7064601d2007c48101fe009a005ca8f10ce002473e800a80070024007802d0006003c00483af0c8a01641588086801f0054007810d01e6000c348903501b2027409489c310ce21b4432887114d221445308743005604140fe8287003604d41068f4b17fe39a423f84e7114600c439b401b820a04a400a9035013a0024190869100da006a015c0f300be00aa00ec307123d003e00782f50006005400482b102c612a2007c00f1d4e270a007c01d002a270c4378aa1000621c43a1886515be21b4428886714fe1a4401a8925136a25e40b580331376465c19a800f02c2050444d83d301120a1c09f893c806b000c019813700120ac429d80150676120406181cd1902062c10885710b0a04b401a8411007214bc299844502360c3a01ac003003a270c4328a6100660cec24081cd0a7615c42c28c228067000c015c5810201008600a8914803b270c4338a6911be000c004801b867612040e6812a802f03ac1588c27069e03dc92d400f8eb21e544ea80ad02b612cc27e4003802a000c086800f060e04a2007c0031ade219c5528017001e065200cd3db00f5003e001800f002e041400a810d1ade219456f88710e8604ec073886714d23d040048129003216ac046886d10a21bb41908485003617a433088f1049e0ebc03d401b825204143a680f50eb2135c127839700f5006600a810d02761a4435340178012014c007c01500060434094847b10ce2a9400b81950006039c00a810d025211ec4338aa5002e04d45d28655001e036405c8019022a1d3200cc019000603cc0948015021a11ec4328a61002e04d400e87588033000c00a810d025211ec4328a6103fe03ca007c00301e604a400a810d08f621945308017026a00740738867154a2e94438874310de2a84183800906421a440e880350266006c00787590f621d340b28018801f05840a19279001d00761cf8032802f000c00a810d025211ec4328a6101e61a4400e810503fa00842168759002d00860018015021a039c094830708f6219c436885110ca298400e80210a021a44079810503fa21c43a18a690056036414381ff0eb200c447a89f71f2a0d1a018c16502260f52015c541001203cc348803500620524099862509a201cc20880cd041e224c24185be8043000c0798015021a04a423d886514c20074082800910e21d0c437881f060e0ac407d81f9197a00841cb803501b22b641ac804506a1008634881fd04261e540a483d3050a19743f8401d8b56000c00a810d025211ec43280f300121a4432a801d009e002e05180cd0015007632a80090b56000c00a810d025211ec438874310ca298418380f30d2203ec0fc809f042611ac00e8397184e03ac06583fb1b5500760a48af502f1)) (q (ReplayFast.packedGroup 4 0x40088007021e061400684a10b0a14ec0ab833b0312124c14380090ada193c3288863000a081409c810306060054040808502be13aa004c00b001200040cb400d8012001c00680010022037c038800f0002002c0018007030a037c687802d021d0036006815d04dd004e09d800780060044009800f000203b4575800b0012000400780130022005c81a81890a76001c07c80ed00b6397424080c3039a062c0fd85710aee061459d85b31099005e00580010012004c0078003030a037c076805b0436005c0c4800d050e321c04b816908920e7c0a2837306ea00a200bc00f0026000410d80ed01be041c1cb9248800f0004087800900160004007800300260044076805b04360ca40038f4b0db221f443f80cf106e0cb40704013801600040b840118016000c00480010135002e000800b00fe00040588001000603b400585410b0a042c250856d0c4a0a5a005c00b00260ebc00840138012002c00882b10c8a150400c40118022000405840118012000c000800f021e002c37680df0bca006c00681890b56004c0c28d0f06c23ae444187430022040c1818037073223c2008c00f0002002432280f9003606240c2828708ba020c84c807b072e0f440088beb02be0ba405280dc8027000c0078001001604ec06f8069030d002e00080b1001e) (ReplayFast.packedGroup 0 0x4058800b000e00b40018013001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477944 : (runProg 6 (evenMask 217) (s2477944,get4 s2477944 0) p2477944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h33 h35 h42 h43 h44 h58 h64 h91 h96 h106 h115 h122 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477944 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1019,(R (R Z1901 u69 69) u97 97),Z2784⟩,⟨⟨(R u65 Z409 65),Z3878,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1174,Z2309,(R u57 Z2922 57)⟩,⟨⟨(R Z627 u69 69),Z4009,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,Z2435,(R Z3236 u64 64)⟩,⟨⟨(R u65 Z830 65),(R Z4108 u36 36),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,(R u115 Z2674 115),Z3454⟩⟩,⟨⟨⟨Z187,Z3763,Z187,Z187⟩,(R Z1056 u69 69),Z1952,Z2804⟩,⟨⟨(R Z472 u106 106),(R Z3914 u96 96),(R Z472 u106 106),(R Z472 u106 106)⟩,(R u121 (R u91 Z1246 91) 121),(R u42 Z2335 42),Z3095⟩,⟨⟨(R u70 Z668 70),Z4029,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,Z2469,Z3298⟩,⟨⟨Z876,Z4145,Z876,Z876⟩,Z1544,Z2690,Z3514⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3818,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1095 70),Z2054,Z2840⟩,⟨⟨(R Z552 u44 44),(R Z3954 u96 96),(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1292 u58 58),Z2365,(R u57 Z3122 57)⟩,⟨⟨(R u7 Z703 7),(R Z4050 u96 96),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1457,(R u121 (R u115 Z2525 115) 121),Z3337⟩,⟨⟨(R u115 Z928 115),Z4167,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1592,Z2738,Z3568⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3840,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1130 7),Z2269,(R Z2881 u64 64)⟩,⟨⟨Z578,Z3987,Z578,Z578⟩,(R u91 Z1354 91),(R u43 Z2395 43),Z3204⟩,⟨⟨Z745,Z4086,Z745,Z745⟩,Z1485,(R Z2591 u122 122),Z3388⟩,⟨Z976,Z1836,Z2761,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1034,(R u6 Z1925 6),Z2788⟩,⟨⟨Z421,Z3882,Z421,Z421⟩,Z1186,Z2317,(R u121 Z2943 121)⟩,⟨⟨(R u6 Z638 6),Z4013,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,Z2450,Z3247⟩,⟨⟨(R u65 Z837 65),(R Z4112 u36 36),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1525,(R u115 Z2678 115),Z3470⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3778,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1067 6),(R u71 Z1999 71),Z2810⟩,⟨⟨(R (R (R Z495 u3 3) u9 9) u27 27),Z3926,(R (R (R Z495 u3 3) u9 9) u27 27),(R (R (R Z495 u3 3) u9 9) u27 27)⟩,(R u121 (R u91 Z1255 91) 121),(R u42 Z2340 42),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u70 Z676 70),Z4034,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1433,Z2475,Z3307⟩,⟨⟨Z884,Z4150,Z884,Z884⟩,(R Z1560 u27 27),Z2699,Z3524⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3825,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1102 70),Z2062,(R u115 Z2845 115)⟩,⟨⟨Z557,Z3966,Z557,Z557⟩,Z1306,(R Z2377 u106 106),Z3166⟩,⟨⟨(R u71 Z714 71),Z4056,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1465,Z2554,Z3352⟩,⟨(R u91 Z935 91),Z1601,(R Z2748 u125 125),Z3591⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3860,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1146 71),(R (R Z2273 u106 106) u107 107),(R Z2885 u64 64)⟩,⟨⟨Z596,(R Z3991 u36 36),Z596,Z596⟩,(R u91 Z1365 91),Z2410,(R Z3208 u125 125)⟩,⟨⟨Z755,(R (R Z4090 u36 36) u96 96),Z755,Z755⟩,Z1490,(R u115 Z2627 115),Z3417⟩,⟨Z988,Z1841,Z2766,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3749,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1041,(R u70 Z1940 70),Z2793⟩,⟨⟨(R u42 Z440 42),Z3886,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1202,(R Z2326 u125 125),(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨(R u6 Z648 6),Z4018,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1409 91),(R (R Z2460 u44 44) u64 64),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z858,Z4136,Z858,Z858⟩,(R Z1530 u96 96),(R u115 Z2682 115),Z3495⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3801,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1074 6),Z2011,(R (R Z2832 u39 39) u51 51)⟩,⟨⟨(R u91 Z512 91),Z3936,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u121 Z1261 121),Z2345,(R Z3104 u122 122)⟩,⟨⟨Z686,Z4040,Z686,Z686⟩,Z1442,Z2483,(R Z3315 u96 96)⟩,⟨⟨Z894,Z4159,Z894,Z894⟩,Z1575,(R Z2722 u49 49),Z3545⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3829,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1113 7),(R (R u42 (R (R Z2139 u34 34) u41 41) 42) u44 44),(R u115 Z2850 115)⟩,⟨⟨Z563,Z3976,Z563,Z563⟩,(R Z1317 u122 122),Z2382,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4061,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1477 u125 125),(R (R (R Z2565 u34 34) u49 49) u58 58),Z3375⟩,⟨Z951,(R Z1611 u64 64),Z2753,Z3602⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3864,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1153 71),(R (R Z2297 u37 37) u41 41),Z2896⟩,⟨⟨Z610,Z3999,Z610,Z610⟩,(R (R u91 Z1373 91) u123 123),Z2418,Z3226⟩,⟨⟨Z766,(R Z4097 u96 96),Z766,Z766⟩,Z1494,(R (R u115 (R Z2644 u99 99) 115) u123 123),Z3433⟩,⟨Z999,(R Z1849 u99 99),Z2771,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1051 u69 69),(R u70 Z1947 70),Z2800⟩,⟨⟨Z459,Z3904,Z459,Z459⟩,(R Z1215 u96 96),(R u42 Z2330 42),(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z656,Z4024,Z656,Z656⟩,Z1416,Z2464,Z3292⟩,⟨⟨(R (R Z868 u2 2) u17 17),Z4140,(R (R Z868 u2 2) u17 17),(R (R Z868 u2 2) u17 17)⟩,Z1536,Z2686,Z3505⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3808,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1086 70),Z2039,Z2836⟩,⟨⟨Z530,Z3944,Z530,Z530⟩,Z1274,Z2357,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z695 7),Z4045,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1451,Z2487,Z3328⟩,⟨⟨Z898,Z4163,Z898,Z898⟩,(R Z1584 u96 96),Z2729,Z3560⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3833,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1124 7),(R (R u43 (R Z2193 u41 41) 43) u44 44),Z2863⟩,⟨⟨Z574,Z3981,Z574,Z574⟩,(R Z1321 u122 122),(R u43 Z2388 43),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4081,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,Z2583,Z3382⟩,⟨Z967,(R (R Z1741 u97 97) u106 106),Z2757,Z3614⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3874,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,(R (R Z2302 u37 37) u41 41),Z2909⟩,⟨⟨Z618,Z4005,Z618,Z618⟩,Z1387,(R Z2430 u107 107),(R Z3232 u64 64)⟩,⟨⟨(R Z790 u96 96),(R Z4101 u96 96),(R Z790 u96 96),(R Z790 u96 96)⟩,Z1500,Z2658,Z3441⟩,⟨Z1003,Z1881,Z2780,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1025 u5 5) u17 17),Z1905,Z2785⟩,⟨⟨(R u65 Z411 65),Z3879,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1176,Z2311,(R u57 Z2925 57)⟩,⟨⟨(R Z628 u69 69),Z4010,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1392,Z2437,Z3237⟩,⟨⟨(R u65 Z832 65),(R Z4109 u36 36),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1514,(R u115 Z2675 115),Z3458⟩⟩,⟨⟨⟨Z188,Z3764,Z188,Z188⟩,Z1057,(R u71 Z1988 71),Z2805⟩,⟨⟨(R Z473 u106 106),(R Z3916 u36 36),(R Z473 u106 106),(R Z473 u106 106)⟩,(R u121 Z1249 121),(R u42 Z2336 42),Z3096⟩,⟨⟨(R u70 Z670 70),Z4030,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1429,Z2471,Z3301⟩,⟨⟨Z878,Z4146,Z878,Z878⟩,Z1549,Z2691,Z3515⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3820,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1097 70),Z2059,Z2841⟩,⟨⟨(R Z553 u44 44),(R Z3956 u36 36),(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1293 u58 58),Z2369,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z704 7),(R Z4051 u36 36),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1459,(R u121 (R u115 Z2529 115) 121),Z3339⟩,⟨(R u91 Z929 91),Z1593,Z2742,Z3569⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3854,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1139 71),(R (R Z2270 u106 106) u107 107),Z2882⟩,⟨⟨Z579,Z3988,Z579,Z579⟩,(R u91 Z1356 91),Z2398,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z749,Z4087,Z749,Z749⟩,Z1486,(R Z2592 u122 122),Z3390⟩,⟨Z977,Z1837,Z2762,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3741,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1035,(R (R Z1926 u34 34) u37 37),Z2790⟩,⟨⟨Z433,Z3883,Z433,Z433⟩,Z1190,Z2320,(R u121 Z2944 121)⟩,⟨⟨(R u6 Z642 6),Z4014,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1403 91),(R (R Z2456 u44 44) u64 64),Z3257⟩,⟨⟨Z840,Z4132,Z840,Z840⟩,Z1526,(R u115 Z2679 115),Z3472⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3780,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1069 6),(R u71 Z2000 71),Z2815⟩,⟨⟨Z501,Z3930,Z501,Z501⟩,(R u121 (R u91 Z1257 91) 121),(R u42 Z2341 42),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z677 70),(R Z4035 u96 96),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1434,Z2480,(R Z3312 u96 96)⟩,⟨⟨Z886,Z4151,Z886,Z886⟩,(R u91 Z1571 91),Z2700,Z3530⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3826,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1103 70),(R u121 Z2109 121),Z2846⟩,⟨⟨Z559,Z3970,Z559,Z559⟩,Z1307,(R Z2378 u106 106),Z3168⟩,⟨⟨(R u71 Z717 71),Z4058,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1468,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3353⟩,⟨(R u115 Z937 115),Z1608,(R Z2750 u125 125),Z3593⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3861,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1148 71),(R Z2275 u106 106),Z2887⟩,⟨⟨(R (R Z601 u5 5) u9 9),(R Z3992 u36 36),(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,(R (R u91 Z1370 91) u123 123),Z2411,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z758,(R Z4093 u96 96),Z758,Z758⟩,Z1491,(R u115 Z2633 115),Z3422⟩,⟨Z992,(R Z1846 u99 99),Z2767,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3750,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1043,(R u70 Z1941 70),Z2794⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3898,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,(R Z1210 u96 96),(R Z2327 u125 125),(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨(R u6 Z650 6),(R Z4019 u96 96),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1410 91),(R (R Z2461 u44 44) u64 64),(R Z3261 u125 125)⟩,⟨⟨Z860,Z4137,Z860,Z860⟩,(R Z1531 u96 96),(R u115 Z2683 115),Z3498⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3803,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1076 6),Z2025,(R u115 Z2833 115)⟩,⟨⟨(R Z522 u107 107),Z3938,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1269,(R u42 Z2346 42),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z688 7),Z4041,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1445,Z2484,(R Z3316 u96 96)⟩,⟨⟨Z895,Z4160,Z895,Z895⟩,Z1576,(R (R Z2723 u37 37) u49 49),Z3550⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3830,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1116 7),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z2856⟩,⟨⟨Z566,Z3978,Z566,Z566⟩,(R Z1318 u122 122),(R u43 Z2383 43),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4062,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),(R (R (R Z2566 u34 34) u49 49) u58 58),Z3376⟩,⟨Z960,(R Z1612 u64 64),Z2754,Z3610⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3866,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1155 71),(R Z2299 u41 41),Z2906⟩,⟨⟨Z612,Z4000,Z612,Z612⟩,(R (R u91 Z1374 91) u123 123),Z2422,Z3227⟩,⟨⟨Z772,(R Z4098 u96 96),Z772,Z772⟩,Z1496,(R (R u115 (R Z2645 u99 99) 115) u123 123),Z3434⟩,⟨Z1000,(R Z1850 u99 99),Z2776,Z3710⟩⟩⟩,⟨⟨⟨⟨Z141,Z3760,Z141,Z141⟩,(R Z1053 u69 69),(R u70 Z1949 70),Z2801⟩,⟨⟨Z468,Z3906,Z468,Z468⟩,Z1216,Z2332,(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4025,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,Z2466,Z3293⟩,⟨⟨(R (R Z870 u2 2) u17 17),Z4142,(R (R Z870 u2 2) u17 17),(R (R Z870 u2 2) u17 17)⟩,Z1537,Z2687,Z3509⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3809,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1089 70),Z2042,(R u115 Z2837 115)⟩,⟨⟨Z532,Z3946,Z532,Z532⟩,Z1275,Z2358,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z697 7),Z4046,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1452,(R u121 (R u115 Z2516 115) 121),Z3331⟩,⟨⟨(R (R (R (R Z924 u3 3) u17 17) u27 27) u51 51),Z4164,(R (R (R (R Z924 u3 3) u17 17) u27 27) u51 51),(R (R (R (R Z924 u3 3) u17 17) u27 27) u51 51)⟩,Z1588,Z2730,Z3563⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3835,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1126 7),Z2266,Z2865⟩,⟨⟨Z575,Z3982,Z575,Z575⟩,(R u91 Z1349 91),(R u43 Z2389 43),Z3198⟩,⟨⟨(R u71 Z732 71),Z4082,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1482,Z2586,Z3384⟩,⟨Z972,(R (R Z1743 u97 97) u106 106),Z2758,Z3615⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3875,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1168,Z2303,Z2910⟩,⟨⟨Z619,Z4006,Z619,Z619⟩,Z1388,(R Z2431 u107 107),(R Z3233 u64 64)⟩,⟨⟨(R u65 Z821 65),(R Z4104 u36 36),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1502,Z2660,Z3443⟩,⟨Z1004,Z1886,Z2781,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1027 u5 5) u17 17),(R u6 Z1920 6),Z2786⟩,⟨⟨(R u65 Z412 65),Z3880,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1178,Z2313,(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58)⟩,⟨⟨Z633,Z4011,Z633,Z633⟩,Z1393,Z2439,Z3245⟩,⟨⟨(R u65 Z834 65),(R Z4110 u36 36),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1516,(R u115 Z2676 115),Z3467⟩⟩,⟨⟨⟨Z189,Z3775,Z189,Z189⟩,(R u6 Z1060 6),(R u71 Z1993 71),Z2806⟩,⟨⟨Z474,Z3922,Z474,Z474⟩,(R u121 Z1251 121),Z2337,Z3097⟩,⟨⟨(R u70 Z673 70),Z4031,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1430,Z2472,Z3302⟩,⟨⟨Z880,Z4148,Z880,Z880⟩,Z1550,Z2692,Z3517⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3823,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),Z2060,(R u115 Z2843 115)⟩,⟨⟨Z555,Z3962,Z555,Z555⟩,(R Z1294 u58 58),Z2371,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z706 7),Z4054,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1460,(R u121 Z2532 121),Z3341⟩,⟨(R u115 Z931 115),Z1595,Z2745,Z3570⟩⟩,⟨⟨⟨Z315,Z3858,Z315,Z315⟩,(R u71 Z1142 71),(R (R Z2271 u106 106) u107 107),(R Z2883 u64 64)⟩,⟨⟨Z580,(R Z3989 u96 96),Z580,Z580⟩,(R u91 Z1359 91),(R u43 Z2401 43),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z751,Z4088,Z751,Z751⟩,Z1487,(R Z2593 u122 122),Z3412⟩,⟨Z979,Z1839,Z2764,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3742,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1037,(R u70 Z1935 70),Z2791⟩,⟨⟨(R u42 Z434 42),Z3884,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1193,(R Z2323 u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z644 6),Z4015,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1404 91),(R (R Z2458 u44 44) u64 64),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z845,Z4133,Z845,Z845⟩,(R Z1528 u96 96),(R u115 Z2680 115),Z3489⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3782,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1071 6),(R u71 Z2004 71),Z2821⟩,⟨⟨(R u91 Z503 91),Z3932,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u121 (R u91 Z1258 91) 121),(R u42 Z2342 42),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u70 Z679 70),(R Z4036 u36 36),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1439,Z2481,(R Z3313 u96 96)⟩,⟨⟨Z889,Z4152,Z889,Z889⟩,(R u91 Z1572 91),Z2704,Z3531⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3827,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1105,(R (R (R Z2112 u97 97) u106 106) u107 107),Z2847⟩,⟨⟨Z560,Z3972,Z560,Z560⟩,Z1309,(R Z2380 u106 106),Z3178⟩,⟨⟨(R u71 Z720 71),Z4059,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1471,(R (R Z2563 u49 49) u58 58),Z3372⟩,⟨(R u115 (R u91 Z939 91) 115),(R Z1609 u64 64),(R Z2751 u125 125),Z3596⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3862,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1150 71),Z2276,Z2888⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z3997,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,(R (R u91 Z1371 91) u123 123),Z2412,Z3211⟩,⟨⟨Z760,(R Z4094 u96 96),Z760,Z760⟩,Z1492,(R (R u115 (R Z2641 u99 99) 115) u123 123),Z3425⟩,⟨Z995,(R Z1847 u99 99),Z2768,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1045,(R u70 Z1944 70),Z2796⟩,⟨⟨Z450,Z3901,Z450,Z450⟩,(R Z1213 u96 96),(R Z2328 u125 125),Z3052⟩,⟨⟨(R u6 Z651 6),(R Z4020 u36 36),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1411 91),Z2462,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z863,Z4138,Z863,Z863⟩,(R Z1533 u96 96),Z2684,Z3500⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3805,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R u6 Z1077 6),(R (R Z2033 u36 36) u39 39),Z2834⟩,⟨⟨Z527,Z3941,Z527,Z527⟩,Z1271,(R u42 Z2348 42),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z691 7),Z4043,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1449,Z2485,Z3318⟩,⟨⟨Z896,Z4161,Z896,Z896⟩,(R u91 Z1578 91),(R (R Z2725 u37 37) u49 49),Z3553⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3831,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1118 7),(R (R (R u42 (R (R Z2141 u34 34) u41 41) 42) u44 44) u58 58),Z2859⟩,⟨⟨Z569,Z3979,Z569,Z569⟩,(R Z1319 u122 122),Z2385,(R Z3182 u64 64)⟩,⟨⟨(R u71 Z727 71),(R Z4077 u96 96),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1479 u125 125),Z2570,Z3378⟩,⟨Z963,(R Z1613 u64 64),Z2755,Z3611⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3868,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1156 71),(R Z2300 u37 37),Z2907⟩,⟨⟨Z613,Z4001,Z613,Z613⟩,Z1375,Z2424,Z3229⟩,⟨⟨(R Z786 u96 96),(R Z4099 u96 96),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1497,(R (R u115 (R Z2646 u99 99) 115) u123 123),Z3437⟩,⟨Z1001,Z1851,Z2777,Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3761,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,(R Z1054 u69 69),(R u70 Z1950 70),Z2802⟩,⟨⟨(R Z469 u106 106),Z3908,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u57 Z1223 57),Z2333,(R (R Z3076 u44 44) u58 58)⟩,⟨⟨(R u70 Z664 70),Z4027,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,Z2467,Z3295⟩,⟨⟨Z873,Z4143,Z873,Z873⟩,Z1538,Z2688,Z3510⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3816,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1091 70),Z2043,(R u115 Z2838 115)⟩,⟨⟨(R Z550 u44 44),Z3948,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1277,Z2359,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z700 7),Z4047,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1453,(R u121 Z2519 121),Z3333⟩,⟨⟨Z925,Z4165,Z925,Z925⟩,Z1589,Z2733,Z3564⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3837,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1127 7),Z2267,Z2869⟩,⟨⟨Z576,Z3983,Z576,Z576⟩,(R u91 Z1350 91),Z2392,Z3199⟩,⟨⟨Z735,Z4083,Z735,Z735⟩,Z1483,(R Z2588 u122 122),Z3385⟩,⟨Z973,(R (R Z1744 u97 97) u106 106),Z2759,Z3616⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3876,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1170,Z2306,Z2911⟩,⟨⟨Z622,Z4007,Z622,Z622⟩,Z1389,(R Z2433 u107 107),(R Z3234 u64 64)⟩,⟨⟨(R u65 Z824 65),(R Z4105 u36 36),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1506,Z2662,Z3446⟩,⟨Z1008,Z1892,Z2782,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R u6 Z1921 6),Z2787⟩,⟨⟨Z417,Z3881,Z417,Z417⟩,Z1181,Z2315,(R u121 Z2942 121)⟩,⟨⟨(R u6 Z635 6),Z4012,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1394,Z2444,Z3246⟩,⟨⟨(R u65 Z835 65),(R Z4111 u36 36),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1517,(R u115 Z2677 115),Z3469⟩⟩,⟨⟨⟨Z190,Z3776,Z190,Z190⟩,(R u6 Z1063 6),(R u71 Z1994 71),Z2808⟩,⟨⟨(R u43 Z481 43),Z3924,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u121 Z1252 121),Z2339,Z3098⟩,⟨⟨(R u70 Z674 70),Z4032,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1431,Z2473,Z3304⟩,⟨⟨Z882,Z4149,Z882,Z882⟩,(R Z1555 u27 27),Z2693,Z3519⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3824,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),Z2061,(R u115 Z2844 115)⟩,⟨⟨Z556,Z3964,Z556,Z556⟩,(R Z1295 u58 58),(R Z2376 u106 106),Z3158⟩,⟨⟨Z709,Z4055,Z709,Z709⟩,Z1462,Z2541,Z3351⟩,⟨(R u115 (R u91 Z933 91) 115),Z1599,(R Z2747 u125 125),Z3589⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3859,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1144 71),(R (R Z2272 u106 106) u107 107),(R Z2884 u64 64)⟩,⟨⟨Z590,(R Z3990 u96 96),Z590,Z590⟩,(R u91 Z1360 91),(R Z2406 u39 39),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z752,Z4089,Z752,Z752⟩,Z1488,(R u115 Z2624 115),Z3415⟩,⟨Z986,Z1840,Z2765,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3746,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1039,(R u70 Z1938 70),Z2792⟩,⟨⟨(R u42 Z437 42),Z3885,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1196,(R Z2325 u125 125),(R u57 Z3000 57)⟩,⟨⟨(R u6 Z647 6),Z4016,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1405 91),(R Z2459 u64 64),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z856,Z4135,Z856,Z856⟩,(R Z1529 u96 96),(R u115 Z2681 115),Z3491⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3783,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1073 6),(R Z2005 u99 99),(R (R Z2829 u39 39) u51 51)⟩,⟨⟨(R u91 Z506 91),Z3934,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 Z1260 121),Z2343,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z682,Z4039,Z682,Z682⟩,Z1440,Z2482,(R Z3314 u96 96)⟩,⟨⟨Z892,Z4158,Z892,Z892⟩,(R u91 Z1573 91),(R (R Z2721 u37 37) u49 49),Z3534⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z3828,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,Z1110,(R (R (R u42 (R (R Z2138 u34 34) u41 41) 42) u44 44) u58 58),(R u115 Z2849 115)⟩,⟨⟨Z562,Z3974,Z562,Z562⟩,Z1312,(R Z2381 u106 106),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4060,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1476 u125 125),(R (R Z2564 u34 34) u49 49),Z3373⟩,⟨(R u115 (R u91 Z942 91) 115),(R Z1610 u64 64),(R Z2752 u125 125),Z3598⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3863,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1152 71),Z2280,Z2890⟩,⟨⟨(R (R Z606 u5 5) u9 9),Z3998,(R (R Z606 u5 5) u9 9),(R (R Z606 u5 5) u9 9)⟩,(R (R u91 Z1372 91) u123 123),Z2416,Z3225⟩,⟨⟨Z761,(R Z4095 u96 96),Z761,Z761⟩,Z1493,(R (R u115 Z2642 115) u123 123),Z3427⟩,⟨Z998,(R Z1848 u99 99),Z2770,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3758,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1048,(R u70 Z1946 70),Z2797⟩,⟨⟨Z453,Z3902,Z453,Z453⟩,(R Z1214 u96 96),Z2329,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4023,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,Z2463,Z3291⟩,⟨⟨(R (R Z866 u2 2) u17 17),Z4139,(R (R Z866 u2 2) u17 17),(R (R Z866 u2 2) u17 17)⟩,Z1534,Z2685,Z3501⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3806,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1079,(R (R Z2034 u36 36) u39 39),Z2835⟩,⟨⟨Z528,Z3942,Z528,Z528⟩,Z1272,Z2353,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z694 7),Z4044,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1450,Z2486,Z3320⟩,⟨⟨Z897,Z4162,Z897,Z897⟩,(R u91 Z1579 91),(R (R Z2726 u37 37) u49 49),Z3557⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3832,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1120 7),(R (R u42 (R (R Z2142 u34 34) u41 41) 42) u58 58),Z2862⟩,⟨⟨Z572,Z3980,Z572,Z572⟩,(R Z1320 u122 122),Z2386,(R Z3183 u58 58)⟩,⟨⟨(R u71 Z729 71),(R Z4078 u36 36),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1480 u125 125),Z2579,Z3380⟩,⟨Z964,Z1731,Z2756,Z3613⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3873,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,(R (R Z2301 u37 37) u41 41),Z2908⟩,⟨⟨Z616,Z4002,Z616,Z616⟩,Z1386,(R Z2429 u107 107),Z3231⟩,⟨⟨(R Z789 u96 96),(R Z4100 u96 96),(R Z789 u96 96),(R Z789 u96 96)⟩,Z1499,Z2647,Z3439⟩,⟨Z1002,Z1880,Z2779,Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3762,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,(R Z1055 u69 69),(R u70 Z1951 70),Z2803⟩,⟨⟨(R Z471 u106 106),Z3912,(R Z471 u106 106),(R Z471 u106 106)⟩,(R (R (R Z1237 u9 9) u17 17) u27 27),(R u42 Z2334 42),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4028,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1427 u96 96),Z2468,Z3296⟩,⟨⟨Z875,Z4144,Z875,Z875⟩,Z1543,Z2689,Z3512⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3817,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1093 70),Z2045,(R u115 Z2839 115)⟩,⟨⟨(R Z551 u44 44),Z3952,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1291 u58 58),Z2363,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z701 7),Z4049,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1456,(R u121 Z2523 121),Z3335⟩,⟨⟨(R u91 Z926 91),Z4166,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1590,Z2736,Z3566⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3839,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1129 7),Z2268,(R Z2880 u64 64)⟩,⟨⟨Z577,Z3984,Z577,Z577⟩,(R u91 Z1353 91),(R u43 Z2394 43),Z3200⟩,⟨⟨Z739,Z4085,Z739,Z739⟩,Z1484,(R Z2589 u122 122),Z3386⟩,⟨Z974,(R Z1745 u106 106),Z2760,Z3617⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3877,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1172,Z2307,(R u57 Z2919 57)⟩,⟨⟨Z625,Z4008,Z625,Z625⟩,Z1390,(R Z2434 u107 107),(R Z3235 u64 64)⟩,⟨⟨(R u65 Z828 65),(R Z4106 u36 36),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1512,Z2665,Z3452⟩,⟨Z1013,(R (R Z1900 u69 69) u97 97),Z2783,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477944 ok2477944)
