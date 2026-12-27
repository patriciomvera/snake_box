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
private def s2477938 : Store4 := (node (node (node (node (node (lf 1204357) (lf 94905178124558541550665770) (lf 68726792478821) (lf 15301640209)) (node (lf 10671562903) (lf 140200686117023) (lf 9445818463007429755056) (lf 16913072252)) (node (lf 8338730055520019054755) (lf 1071978771065200842) (lf 141304224686273) (lf 8338730055520019054755)) (node (lf 16040452263) (lf 15772459235) (lf 3408241) (lf 16040452263))) (node (node (lf 7379454313395251101828) (lf 1548349) (lf 139104127639757) (lf 16107372656)) (node (lf 120407060603027) (lf 106115691389089) (lf 8389615675) (lf 131956697071716)) (node (lf 96218610196643) (lf 1558312547454246938) (lf 3178765) (lf 96218610196643)) (node (lf 12550840499) (lf 1062977070778040484) (lf 3473789) (lf 12550840499))) (node (node (lf 1695879) (lf 139101174472891) (lf 69826572574827) (lf 119858847760436)) (node (lf 14832345243) (lf 128107132035269) (lf 140754468831452) (lf 14832345243)) (node (lf 8560118005452542083208) (lf 8389369885) (lf 3424553) (lf 8560118005452542083208)) (node (lf 846777897163456660) (lf 15638241449) (lf 15301910628) (lf 846777897163456660))) (node (node (lf 14161191059) (lf 1564735) (lf 140203773485231) (lf 139650460008506)) (node (lf 8191210140627843104918) (lf 13758980293) (lf 140754602934462) (lf 8191210140627843104918)) (node (lf 11611234469) (lf 1008928926708908190) (lf 3342673) (lf 11611234469)) (node (lf 16711688377) (lf 61030211084331) (lf 2031751) (lf 16711688377)))) (node (node (node (lf 1335443) (lf 105016045559963) (lf 68726792478765) (lf 2031761)) (node (lf 101715631349911) (lf 140200551866543) (lf 1728691) (lf 128657491050586)) (node (lf 125905424130211) (lf 123709085573321) (lf 141303956119745) (lf 125905424130211)) (node (lf 62126769446953) (lf 15772442787) (lf 3359091) (lf 62126769446953))) (node (node (lf 368669) (lf 33539064504365) (lf 132507057823917) (lf 98967321215016)) (node (lf 120409073901723) (lf 141300197728441) (lf 8255266907) (lf 131957099724906)) (node (lf 1384615) (lf 122610245001371) (lf 3326221) (lf 1384615)) (node (lf 1466531) (lf 16040927399) (lf 3408255) (lf 1466531))) (node (node (lf 927837191354318982) (lf 139100906021037) (lf 140203907735787) (lf 131953475846196)) (node (lf 14832345237) (lf 1044949476249731208) (lf 139104060407996) (lf 14832345237)) (node (lf 102816082665643) (lf 139103053766861) (lf 3391797) (lf 102816082665643)) (node (lf 104465954128022) (lf 16712016073) (lf 16912523388) (lf 104465954128022))) (node (node (lf 14161240211) (lf 69823350956079) (lf 1974385) (lf 125357211287616)) (node (lf 123708011454623) (lf 14832771277) (lf 141304359002353) (lf 123708011454623)) (node (lf 15906250925) (lf 123710025212065) (lf 3440987) (lf 15906250925)) (node (lf 106115288703145) (lf 131407546245323) (lf 1245329) (lf 106115288703145)))) (node (node (node (lf 1351813) (lf 105015911276715) (lf 68727060930605) (lf 12080840756)) (node (lf 828750302635278472) (lf 9371810785588751483038) (lf 17181909224) (lf 139652607492186)) (node (lf 125905692598437) (lf 132506252353737) (lf 9482770504547611443392) (lf 125905692598437)) (node (lf 132504104607917) (lf 1603340847951945764) (lf 3252619) (lf 132504104607917))) (node (node (lf 1679517) (lf 68723570860061) (lf 139104127590573) (lf 15033761832)) (node (lf 2214830107) (lf 9445602264933595480224) (lf 1711436586065690716) (lf 16644964464)) (node (lf 1433767) (lf 999920078253801626) (lf 3293455) (lf 1433767)) (node (lf 1482805) (lf 15571108006) (lf 1187973) (lf 1482805))) (node (node (lf 663569) (lf 139101174472885) (lf 16175194319) (lf 105565599039546)) (node (lf 10805829787) (lf 129206509478091) (lf 1720444884832141374) (lf 10805829787)) (node (lf 102816082649251) (lf 1135030266232406172) (lf 3522875) (lf 102816082649251)) (node (lf 1515577) (lf 132506789388489) (lf 12080701492) (lf 1515577))) (node (node (lf 151736094523413) (lf 12953575611) (lf 13577312605488242360368) (lf 138551351017536)) (node (lf 8264866511433774596240) (lf 15906611405) (lf 141304358969569) (lf 8264866511433774596240)) (node (lf 7449600047) (lf 123709890896033) (lf 3391845) (lf 7449600047)) (node (lf 136901614280857) (lf 1071986469458690250) (lf 12080783412) (lf 136901614280857)))) (node (node (node (lf 1368199) (lf 855787295844221082) (lf 132507057873069) (lf 14630977626)) (node (lf 50031738740763) (lf 11806208975238779502624) (lf 140754200363192) (lf 2031840)) (node (lf 8412526037914533249156) (lf 14631461010) (lf 3482023) (lf 8412526037914533249156)) (node (lf 8855301943827497320592) (lf 130307766132933) (lf 3375485) (lf 8855301943827497320592))) (node (node (lf 385041) (lf 68723570810909) (lf 9298240007368015970476) (lf 138549740404776)) (node (lf 6241361941) (lf 112163609419908) (lf 141304224653533) (lf 17047683198)) (node (lf 89464347790445215167578120) (lf 8389369947) (lf 3178785) (lf 89464347790445215167578120)) (node (lf 846777897163571364) (lf 62129454227497) (lf 12483338298) (lf 846777897163571364))) (node (node (lf 1712273) (lf 139100905971869) (lf 17114718443) (lf 128655343566906)) (node (lf 14966579355) (lf 128656686547147) (lf 141304358756543) (lf 14966579355)) (node (lf 837765199746654370) (lf 140202833862863) (lf 3440961) (lf 837765199746654370)) (node (lf 12416622745) (lf 136905372803241) (lf 1835143) (lf 12416622745))) (node (node (lf 99516339658901) (lf 12953575599) (lf 9445818464107210014896) (lf 15302459492)) (node (lf 11476983971) (lf 16040730831) (lf 141304224751857) (lf 11476983971)) (node (lf 11745452199) (lf 9445746397716005126304) (lf 3391851) (lf 11745452199)) (node (lf 9150449853405299277976) (lf 1071985919098699946) (lf 1638545) (lf 9150449853405299277976))))) (node (node (node (node (lf 1335429) (lf 94905178124558541550665754) (lf 59930565189709) (lf 15704342545)) (node (lf 10671546515) (lf 12819325103) (lf 203417839386674) (lf 17047289982)) (node (lf 1351717) (lf 1712209) (lf 141304224555201) (lf 1351717)) (node (lf 16040583343) (lf 15369789603) (lf 3441009) (lf 16040583343))) (node (node (lf 237585) (lf 35738222026805) (lf 139104127639725) (lf 2031768)) (node (lf 120409073885339) (lf 141300197744825) (lf 8523833451) (lf 16644866148)) (node (lf 11342766243) (lf 121510733439131) (lf 3195149) (lf 11342766243)) (node (lf 12148170915) (lf 1044961022799544484) (lf 3539325) (lf 12148170915))) (node (node (lf 1433759) (lf 103916399665325) (lf 69826572574767) (lf 15033860148)) (node (lf 12684894365) (lf 128106595131529) (lf 140754468831420) (lf 12684894365)) (node (lf 8560118009301034123400) (lf 123709890977997) (lf 3457321) (lf 8560118009301034123400)) (node (lf 12819308711) (lf 16712081641) (lf 15704563818) (lf 12819308711))) (node (node (lf 10403111059) (lf 35738356244527) (lf 17114718415) (lf 13423345728)) (node (lf 1318945) (lf 14832738507) (lf 1153061708313116862) (lf 1318945)) (node (lf 12684992683) (lf 1144037465621381278) (lf 3424597) (lf 12684992683)) (node (lf 12416524441) (lf 1630370142700273771) (lf 16912539772) (lf 12416524441)))) (node (node (node (lf 89070240841860) (lf 103916399648939) (lf 68727060930661) (lf 16912449553)) (node (lf 720660063086346376) (lf 140200551866527) (lf 15168323762) (lf 131956025983066)) (node (lf 99517413499043) (lf 132505178595529) (lf 141303419248833) (lf 99517413499043)) (node (lf 132503030849709) (lf 1876069) (lf 3391859) (lf 132503030849709))) (node (node (lf 1207006484530167824) (lf 33539064504349) (lf 139104396091597) (lf 105564391079976)) (node (lf 120409073868947) (lf 141300197695649) (lf 8255266875) (lf 16644915306)) (node (lf 11745419427) (lf 120410684874907) (lf 3162383) (lf 11745419427)) (node (lf 1466515) (lf 16040878247) (lf 3441023) (lf 1466515))) (node (node (lf 139273) (lf 139100906021021) (lf 132507192090831) (lf 16644472884)) (node (lf 14832607389) (lf 127556839309448) (lf 2089087) (lf 14832607389)) (node (lf 129204361732267) (lf 139103053766813) (lf 3424565) (lf 129204361732267)) (node (lf 101167016493206) (lf 16712016041) (lf 17046741118) (lf 101167016493206))) (node (node (lf 7748434236364146507923) (lf 69823350956063) (lf 13577312605488510992432) (lf 128655746220096)) (node (lf 123708011454621) (lf 15906513101) (lf 141304359002337) (lf 123708011454621)) (node (lf 12684992677) (lf 141302345490641) (lf 3539291) (lf 12684992677)) (node (lf 106115288703129) (lf 131407546245291) (lf 11274616849) (lf 106115288703129)))) (node (node (node (lf 1613957) (lf 105015911211163) (lf 132507057873125) (lf 12483493946)) (node (lf 828750302635262088) (lf 1581121) (lf 140754200363192) (lf 15302656100)) (node (lf 125906229502117) (lf 8855446076609906966672) (lf 9482761497348356702400) (lf 125906229502117)) (node (lf 132504104607913) (lf 195720049893412) (lf 3449251) (lf 132504104607913))) (node (node (lf 1679533) (lf 68723839311925) (lf 9298240007368016167116) (lf 128654135607336)) (node (lf 1946378261) (lf 9445602264933327044768) (lf 1711436586065690684) (lf 138554572243056)) (node (lf 1384489) (lf 990912328639266970) (lf 3227925) (lf 1384489)) (node (lf 11363464596172608782372) (lf 15973810342) (lf 1245317) (lf 11363464596172608782372))) (node (node (lf 1187977) (lf 139101174472877) (lf 16175194287) (lf 13423296570)) (node (lf 14966595743) (lf 129207314784459) (lf 14093884496544902529086) (lf 14966595743)) (node (lf 129204361715875) (lf 123710025195727) (lf 3350935) (lf 129204361715875)) (node (lf 35737953542185) (lf 136904835899593) (lf 12483354682) (lf 35737953542185))) (node (node (lf 86321931657363) (lf 106115691405487) (lf 13577312604388730732592) (lf 139650862661696)) (node (lf 11208532131) (lf 8707854109071898132676) (lf 141304358969537) (lf 11208532131)) (node (lf 11879702699) (lf 1153045214564942032) (lf 3424613) (lf 11879702699)) (node (lf 136902151184553) (lf 1071986469458690218) (lf 12482723857) (lf 136902151184553)))) (node (node (node (lf 17716871177) (lf 855787295844155546) (lf 139104127639781) (lf 1835160)) (node (lf 1270064574955225115) (lf 11806208975238511067168) (lf 8523849851) (lf 16913268860)) (node (lf 8412526040113757855876) (lf 22817767444) (lf 3547567) (lf 8412526040113757855876)) (node (lf 1466419) (lf 128108474179749) (lf 3391869) (lf 1466419))) (node (node (lf 148437157003280) (lf 106115557187765) (lf 9298226494919463764140) (lf 139649252048936)) (node (lf 10805813403) (lf 125357748953220) (lf 141304224653501) (lf 139654889193596)) (node (lf 89464347826477860678582280) (lf 68725718605901) (lf 3277089) (lf 89464347826477860678582280)) (node (lf 846777897163571348) (lf 16175145189) (lf 12885991488) (lf 846777897163571348))) (node (node (lf 10134659219) (lf 7084401006900703232156) (lf 16040943823) (lf 131953878499386)) (node (lf 12819095703) (lf 7315529805) (lf 140203773386943) (lf 12819095703)) (node (lf 1053937981860438178) (lf 140202833862815) (lf 3473729) (lf 1053937981860438178)) (node (lf 16711622837) (lf 132506789159081) (lf 15301927012) (lf 16711622837))) (node (node (lf 702645114753925252) (lf 12953575583) (lf 8892402629997261095088) (lf 15705112682)) (node (lf 12013854883) (lf 14966972619) (lf 141304224751841) (lf 12013854883)) (node (lf 12819226795) (lf 1153045214564843680) (lf 3457387) (lf 12819226795)) (node (lf 1531963) (lf 1941613) (lf 14630469649) (lf 1531963))))) (node (node (node (node (lf 1204359) (lf 94905178124558541550600218) (lf 59930565189677) (lf 16107044881)) (node (lf 711652314142883974) (lf 12819325087) (lf 1859795) (lf 15034171482)) (node (lf 29140078370853) (lf 184723389906960) (lf 141303956250849) (lf 29140078370853)) (node (lf 8781505959783715651750) (lf 1925347) (lf 3457393) (lf 8781505959783715651750))) (node (node (lf 368657) (lf 35738222026781) (lf 139104396091621) (lf 16912679036)) (node (lf 102815008776339) (lf 141300197744801) (lf 8523833435) (lf 138553766936676)) (node (lf 11745435815) (lf 121510733373595) (lf 3244301) (lf 11745435815)) (node (lf 12148170899) (lf 1062975421309026468) (lf 3359103) (lf 12148170899))) (node (node (lf 1695903) (lf 103916399665309) (lf 69826438324271) (lf 125356405981236)) (node (lf 14832378013) (lf 127557309112516) (lf 140754468700348) (lf 14832378013)) (node (lf 1400875) (lf 139103322218715) (lf 3195179) (lf 1400875)) (node (lf 12819161239) (lf 16175145161) (lf 16107217008) (lf 12819161239))) (node (node (lf 14161207443) (lf 35738356244511) (lf 17114718383) (lf 119859653066816)) (node (lf 1297054836638056464) (lf 15906480331) (lf 140203706269886) (lf 1297054836638056464)) (node (lf 15906218155) (lf 123710025212113) (lf 3359067) (lf 15906218155)) (node (lf 16711622825) (lf 13355992209000642732074) (lf 17046757502) (lf 16711622825)))) (node (node (node (lf 1122437) (lf 103916399648923) (lf 62129722662957) (lf 17046683665)) (node (lf 828750302635278484) (lf 17114325167) (lf 1040503) (lf 16644784218)) (node (lf 125905692565667) (lf 132506252353743) (lf 9482770506747171700928) (lf 125905692565667)) (node (lf 132503030849705) (lf 195720318353509) (lf 3424627) (lf 132503030849705))) (node (node (lf 1679505) (lf 68723570860085) (lf 139104396091565) (lf 13423149096)) (node (lf 837756402579759250) (lf 9445602264933595545776) (lf 8255135803) (lf 138554169589866)) (node (lf 11745419427) (lf 999920078253867210) (lf 3211535) (lf 11745419427)) (node (lf 12550824099) (lf 15973810402) (lf 3473791) (lf 12550824099))) (node (node (lf 270353) (lf 106115557138605) (lf 132507192090799) (lf 138550545711156)) (node (lf 8117414157133615939732) (lf 127557309112456) (lf 1720444884832141422) (lf 8117414157133615939732)) (node (lf 102815948431523) (lf 139103322218701) (lf 3359035) (lf 102815948431523)) (node (lf 104465954029718) (lf 15638012073) (lf 1245319) (lf 104465954029718))) (node (node (lf 1220629) (lf 69823216705583) (lf 111225344864161882050265136) (lf 131954281152576)) (node (lf 123708011454617) (lf 14832738501) (lf 141304359002305) (lf 123708011454617)) (node (lf 15906218149) (lf 123710025113761) (lf 3318163) (lf 15906218149)) (node (lf 136902151184565) (lf 130307900334251) (lf 11275477032) (lf 136902151184565)))) (node (node (node (lf 1122439) (lf 102816351084699) (lf 139104396091627) (lf 12886147136)) (node (lf 1269787) (lf 11806208975238779568176) (lf 17181909176) (lf 15705309290)) (node (lf 6641602578041397330052) (lf 8855446076609906933904) (lf 3219847) (lf 6641602578041397330052)) (node (lf 7084346957107568115856) (lf 195720318328868) (lf 3187075) (lf 7084346957107568115856))) (node (node (lf 918828892453732484) (lf 68723839311901) (lf 9298240007368016167084) (lf 131952670539816)) (node (lf 6241361947) (lf 9445602263833815416992) (lf 1711436586065559612) (lf 139654083887216)) (node (lf 89462576903014139050622984) (lf 999919527894007962) (lf 3195163) (lf 89462576903014139050622984)) (node (lf 11363464596172608782356) (lf 15973761190) (lf 11275378728) (lf 11363464596172608782356))) (node (node (lf 1319057) (lf 139101174472861) (lf 140203907735759) (lf 119859250413626)) (node (lf 10671579287) (lf 129207314800843) (lf 141304358887647) (lf 10671579287)) (node (lf 129205167055019) (lf 140202833862875) (lf 3375425) (lf 129205167055019)) (node (lf 12953526453) (lf 128108474212521) (lf 12886007872) (lf 12953526453))) (node (node (lf 99516071190675) (lf 106115691405471) (lf 132507192107217) (lf 14631370842)) (node (lf 11476967587) (lf 14027448523) (lf 141304358904033) (lf 11476967587)) (node (lf 12819243183) (lf 1013431976714698912) (lf 3457381) (lf 12819243183)) (node (lf 136902151184537) (lf 1071986469458493610) (lf 12885426193) (lf 136902151184537)))) (node (node (node (lf 110512261243017) (lf 846779546229620890) (lf 130307900350669) (lf 15302066276)) (node (lf 120407194837147) (lf 11806208974138999439392) (lf 8389615723) (lf 17047486590)) (node (lf 1368103) (lf 1794139) (lf 3383707) (lf 1368103)) (node (lf 3959857203) (lf 130307497435301) (lf 3416479) (lf 3959857203))) (node (node (lf 1302663) (lf 106115557187757) (lf 9298240007367613317292) (lf 102266661453876)) (node (lf 10537361557) (lf 125358017388676) (lf 141304224522429) (lf 10537361557)) (node (lf 89464347826477860678565896) (lf 68725718605853) (lf 3309863) (lf 89464347826477860678565896)) (node (lf 828761849185206420) (lf 16712016101) (lf 1638533) (lf 828761849185206420))) (node (node (lf 10403094675) (lf 9298010295745849426076) (lf 16040943791) (lf 16644522042)) (node (lf 14966579351) (lf 7315628109) (lf 140754603065566) (lf 14966579351)) (node (lf 1053944579064430763) (lf 140202699612367) (lf 3522881) (lf 1053944579064430763)) (node (lf 12953526441) (lf 136904835670185) (lf 15704580202) (lf 12953526441))) (node (node (lf 810731505810817156) (lf 17114341567) (lf 9445818464107209818288) (lf 16107765872)) (node (lf 12013887651) (lf 16040714443) (lf 141304224751809) (lf 12013887651)) (node (lf 16040452267) (lf 1153045214430625952) (lf 3285391) (lf 16040452267)) (node (lf 33539064487979) (lf 62129722712165) (lf 1835025) (lf 33539064487979))))) (node (node (node (node (lf 1335431) (lf 94905178115550791936065562) (lf 68726792478797) (lf 2031633)) (node (lf 88520954929301) (lf 17114325179) (lf 1859763) (lf 125358956118106)) (node (lf 55528894308389) (lf 123709085573325) (lf 141303956250817) (lf 55528894308389)) (node (lf 62126769446959) (lf 1859747) (lf 3482023) (lf 62126769446959))) (node (node (lf 630801) (lf 68723839311931) (lf 132507057823949) (lf 17046896766)) (node (lf 120407194820755) (lf 106115557171377) (lf 8523833403) (lf 139653278580836)) (node (lf 11745435815) (lf 122610245066907) (lf 3260685) (lf 11745435815)) (node (lf 1532083) (lf 15638225063) (lf 3383707) (lf 1532083))) (node (node (lf 1695919) (lf 139100906021045) (lf 16175194347) (lf 128654940913716)) (node (lf 12684861589) (lf 114362699776136) (lf 1153060608667254972) (lf 12684861589)) (node (lf 1342130966160048171) (lf 123709890977949) (lf 3375413) (lf 1342130966160048171)) (node (lf 104465954128038) (lf 16175145129) (lf 2031749) (lf 104465954128038))) (node (node (lf 12013756563) (lf 69823350956091) (lf 9372026984762365821102) (lf 15033958464)) (node (lf 123705863954585) (lf 14027432133) (lf 141304359002361) (lf 123705863954585)) (node (lf 11879686309) (lf 141302345490653) (lf 3391835) (lf 11879686309)) (node (lf 16711622809) (lf 1630363545496281130) (lf 1245201) (lf 16711622809)))) (node (node (node (lf 1220741) (lf 103916399583387) (lf 68727060930637) (lf 11275534376)) (node (lf 828746454143238280) (lf 17114325151) (lf 141303956185273) (lf 138553095848026)) (node (lf 125906229436579) (lf 132506252353741) (lf 9482770506746634698944) (lf 125906229436579)) (node (lf 132504104607919) (lf 1603340847951945764) (lf 3473779) (lf 132504104607919))) (node (node (lf 1417373) (lf 68723570860077) (lf 139104127590605) (lf 119858042454056)) (node (lf 981871590655615122) (lf 9445602264933595545760) (lf 2072701) (lf 139653681234026)) (node (lf 1368227) (lf 999920078253867162) (lf 3260687) (lf 1368227)) (node (lf 12550824083) (lf 130857454813350) (lf 3539327) (lf 12550824083))) (node (node (lf 401425) (lf 106115557138589) (lf 17114734831) (lf 139650057355316)) (node (lf 2214846491) (lf 120410416455883) (lf 14093884496544902529086) (lf 2214846491)) (node (lf 129205167038635) (lf 139103322218653) (lf 3391803) (lf 129205167038635)) (node (lf 104465551376534) (lf 136905372803301) (lf 11275395112) (lf 104465551376534))) (node (node (lf 3557007381) (lf 69823216705567) (lf 13577312605488510795824) (lf 16644571200)) (node (lf 7084274890716363292816) (lf 15906480325) (lf 141304358969585) (lf 7084274890716363292816)) (node (lf 15906349229) (lf 141302345474257) (lf 3375461) (lf 15906349229)) (node (lf 136901614280873) (lf 131407411765419) (lf 12080021521) (lf 136901614280873)))) (node (node (node (lf 1237127) (lf 855787295844221098) (lf 132507057873101) (lf 1638552)) (node (lf 50031738724379) (lf 11806208975238779568160) (lf 16712007864) (lf 16107962480)) (node (lf 8412490009117514285188) (lf 14698569875) (lf 3449251) (lf 8412490009117514285188)) (node (lf 8855234388183685070992) (lf 128108474425541) (lf 3219847) (lf 8855234388183685070992))) (node (node (lf 253969) (lf 68723570810925) (lf 8855504637150434525356) (lf 16644374568)) (node (lf 4093911069) (lf 125907840344261) (lf 14020088513050138345532) (lf 16913465468)) (node (lf 89464347826477860678582308) (lf 1810525) (lf 3277083) (lf 89464347826477860678582308)) (node (lf 11363464594523139899412) (lf 1908841) (lf 12080685108) (lf 11363464594523139899412))) (node (node (lf 1450129) (lf 139100905971885) (lf 140203907735727) (lf 15033909306)) (node (lf 12819095707) (lf 119860593524939) (lf 141304358887615) (lf 12819095707)) (node (lf 129205167022243) (lf 123710025195679) (lf 3408193) (lf 129205167022243)) (node (lf 12416622761) (lf 136905372803273) (lf 1638535) (lf 12416622761))) (node (node (lf 99516339626131) (lf 140200686117051) (lf 9445818464107210014928) (lf 1835208)) (node (lf 15235063971) (lf 14966989007) (lf 141304358772929) (lf 15235063971)) (node (lf 16040468655) (lf 1153045214564941984) (lf 3359083) (lf 16040468655)) (node (lf 136901614182553) (lf 1062978719843958954) (lf 1638417) (lf 136901614182553)))) (node (node (node (lf 6198790635083801870468) (lf 855786745484361882) (lf 130307900350637) (lf 15704719466)) (node (lf 102814874558611) (lf 106115691421857) (lf 8389615707) (lf 128658162139236)) (node (lf 19730382887) (lf 190223699640411) (lf 3178761) (lf 19730382887)) (node (lf 1482931) (lf 1062977070778040516) (lf 3441021) (lf 1482931))) (node (node (lf 1433735) (lf 106115557187741) (lf 1957999) (lf 105565196386356)) (node (lf 12684861595) (lf 1026932878649892996) (lf 139104127525053) (lf 12684861595)) (node (lf 128104984289445) (lf 8389369933) (lf 3408169) (lf 128104984289445)) (node (lf 846776247694688404) (lf 15638241481) (lf 1835141) (lf 846776247694688404))) (node (node (lf 12013707411) (lf 9298023808193998979228) (lf 140203773485263) (lf 138550948364346)) (node (lf 14966841503) (lf 14027432139) (lf 140754603065534) (lf 14966841503)) (node (lf 11879686315) (lf 140202699612319) (lf 3547567) (lf 11879686315)) (node (lf 12953526425) (lf 1925227) (lf 16107233392) (lf 12953526425))) (node (node (lf 10268893331) (lf 140200686117039) (lf 9445818464106941382832) (lf 2031816)) (node (lf 15235113123) (lf 16040845519) (lf 141304224686305) (lf 15235113123)) (node (lf 12819226791) (lf 1876195) (lf 3375473) (lf 12819226791)) (node (lf 34638576115755) (lf 68727060930667) (lf 1835153) (lf 34638576115755))))))
set_option maxRecDepth 524288 in
private def p2477938 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d6611984b48eaf0b8415e47558252050a381c2550e051d4e229812d075d1d460ee81c68e9b1d343a7c34d085e13023a6c7110982130c1a7870288770bc401a834f08751d2e17682b88e930bb415e47478cfa18b41dc86788e8b114c23f474386fe0e8a3a0c25509891b5e1a586d68e7f09f4270473d84a206ea39dc18d08fd1ce60b580348e6f0e141d647358e021662183c30705e51cce0d0823b03711cc611682028e5f02ac19a472d83b6125a395c0ab043d1ca621380348a83164c2a0471988561c62393c6bf0a951c4e13887128e4b04a41d74575834e15d2391c46309b91c860bf80488e3f0f0c248471d83da12522a4c59d0a911c6e2ce85708e3310b401a45358b2e14d238bc2a904311c5612382188e27069c0e44543844e12d228cc5190a851c46218803483e70f2c0f984928e1f113c26f459b8b3a166a386c50909211c2e38085468e1307b42494707833e07540e44705887e0eba381c25300691c062d385a48dff0784249454d8a3a153237ec3bd09211bee20d84c28df30dfc1df83b08def067c0ed81ca8deb141424846f3833a08b40d946f189e2125236ac2e30da91bbe1d183a105de10a401a46ed87460e8417782b88dd7055c1fc46e987fa0f92373c12307960ec2372c44707f11b8e20083e28d9716642bbc5a70aed0b4627784dc8417082c34a84a30d3a1b2c16886dd850e139236cc0f907691b460a8821e8d97082c34a849d0d36128c34e85ff09521a1416885d90dba0a2436843ed85ca0cca168c20b0d2a128c34e82d10bb217fc254868508ca1b72168c2d104161a54251869d093a1a6c25486850bfe176436584d707da0bf4198820909891b5617284c08da71224106832e8d97082c34a84a30d3a127434d86d909c10fb6145828900910b4616881af0bb216fc36542d184161a5424e869b09521a141a485ff0b7e0d2c01a82490bb20b4410b8219029a02ac00542d185a2082c34a849d0d3612a434283490bfe16fc1a580350492128c34e85d905121b741f6821d064602ac2ec85bf00161b3e1c3848a8a5b0e0c24543ef88aa13a426e43ed829a084c296833485a3082c34a849d0d3612a434283490bfe16fc1a580350492128c34e83250ae9082e10583ef0d39082e1f6869b04160b440aa8157029e17fc2ec85bf094a1b4c34282d505a614b40058049006a02ac0d7834b0d9d0fbe1f6869b05a2082c1f781550bfe176436a828b00920bec36c84dc8dab0b4410583ed0d360fbc368c6d909bd0fb610582d102aa055c0a785ff0bb216fc24d849f0d3a1a1416a82d30a5a002c024803507da02ac0d7828b01960862367c21901be0cba1f6c2d102aa055c2ff85d90b7e126c24f869d0d0a1b74005821181560cba105c2d102ae17642df820b042212242968685094a1a741f68575850e086225cc5190ae90fb62df85d905a2055c1088069001508461688211042a1b7a108c3ed05a2082c36783350d0a129434e849f0d36084436884b909b91b461f6838507e10fb636783350d0a129422c869c8423084426483eb09c9084610884c907da122a367c20b05a205540ab814f0d9e1a14252849f0d3a1a6c37186e50da21b5426c84c48dab0b440ab820b0bb216fc36a82188dcb0fac26a84c28dc7121c1f684c309b20862368c3f10972137c108848a8d9f17fc2ec85bf06661b7434e849b0d361b3c1a5803484170b440aa81570bfe17642df820f0da21a74105869b093e1a1429683350dbb0d7c1ae804884171b4434e82d1041617fc2df86e10dba1b7e1c2848a8dbb121422c83f08da30b441078157029e17fc2ec85bf0936129434d8685049600d4367c349066614b618b800a85a317fc2df86cf0da21214243821d05a214b434e849b094a1a6c342824b04920ccc36bc349006914b616886cf0da2121c10e821f090a17fc2ec85bf05160a24296804907ea1b8434d849f0d0a0d7419a42d18d9e1b44243821d043e17fc2ec85bf0da61a74145828900920b4416a86de8da31b3c2ec85bf0dba17642ff86d10d3a1b8c29683f907e61b3c2df86e10d36127c34282d500920a2436b46e38da21a7436785d90b7e0a2c36bc6d7043d1b8612586c88dbf1a1424f869b0496092401a46d18d9e17fc2ec85bf0936129434d86850da21b4c36ec21d0daf06b436ac1af00151b4e24d869b04961b5a368c3f70d92092c1a5821d09120cca367c5ff0bb216fc36780bf0da602a405586d10db614b434e849b0dae1a6c36486d48db70fcc1fc816f05ca00d2369c6cf017e17fc2df86850db6127c36946cf8bfe16fc36780ab035e027c3428217093e1b7434d86c9070a0fca367c5ff0bb216fc36886cf0152028c00581ad042e1b741f983f90d920b5434d804909361b7a367c5bf0bb21a14252869d001606b436746df85121a7236ec0d70bfe17642df81830092117c17e869d0daa126c252869b0d0a028c36446db8d0a127c34d86d50bfe16fc05f8249006a0b8c342849f0d36129434e84c10db3139c34c46d78bfe16fc24d84a50d361a1412482d300691b562ff85d90b7e0fdc1fa8389001602ac0528685094a1a74296c46108be0122291c52d0a2b00ac28a85228da71b2434d46d18712002a367c287042d1b3627384dc8d9706b400546c98846108401a46c785aa0d7419646c588161b0e11984b28d8314b401d46bf8a2e167a35ec1290761) (ReplayFast.packedGroup 6 0x132205cc22b017117c62f88005000e15f2423c007009114de00385908a4f078424a409b820a149c29b809a908b0e141e183ac9087120c2cf4837906e1662420c647088219223fbc7f7099d20fe38084d0907b1a5c220869490770e041d0483981f2056209ec04b009e04f241bc19d0b1120d635084410d3d20ce33584410cd920c61e984908e830d2c3a0482f820e0ee41c7482d833a08ac03781b481a7034c158482b800a006240bc3a3073e03cc40b45358a6a15140a3809b040d20a610381470a8a1b02412c37f08262092413c37f104b0eec1d04391820e0e42411c6c90985208617d87e8903f111c1d64105833a041240ec491092a206c0fa83bd0c39206e1de866890330e8c1cf881782da0452114c63710261ac20d9c1890529041611481050365047e08f813a902b04bc08a48138312074c14a4811900e198a407c1f5093120361bf83bd07591e2e1dd878a901709bc136852290131a6433b880787921242402c19d10071fdc2684801833a1fda3ffc48d0d4d1ff626084c504aa1b223fdc19d0ff3120c2b4831e8e17099c2e4870b09a11fde24185aa8feb06742b245c9844617223f9c4a7094a19520a5c14b07e91fc617b82cc8fdf055c39447ed82fa060408047eb825a0ed220cc15708320fca3d9c04705f60fe42e181588ea70f141d6474d8942127432c474b893e127434446a98d521abc20086a68de7036405646a9871a1a9a2eec5dd0d521004350400f8022003c0de45e58346122a2f1c041007a0d8a2f0c4a1093619822efc0dd010907061dc86a280a706ec0e081a3022d008602980208bbb0ffc205869e8bb7127c25086548bb3015c0b4815f07e5175e01880ac8bab00641da45d387e2170c21e45b381ea16ca2e8c1070de5173e0de81bb02d6045a2e6c3c9092d17260ce81d3020e06ca2e2c3d3092d170e1f8816507f116ce0b081148b4f140c3a6400b8b8a002a2cec5bb0b99165e2e485a68b2716fc2ce45918b8e165a2c7c5cb0b2516362e185908b1716f42c7457d8b6e16322b3c5b30b15154e2e0857c809316d42b340158b72154a006c00d002900860068020803f003400f401b8096006a003c0070091001600280488017177c00545cd8baa002a2d3c5e3001516762ec800a8b2f178400545938bca002a2c8c5dd0015163e2eb800a8b1b1744005458b8b9a002a2bec5db0015159e2e7800a8aa7174c005403f807e002a01ec03d0015006600c800a802b005400540418082002a00bc017001500ae2a9802a807715f401d45278afa149a299c5910a6515162cb85448907164c24145658b3a162a2afc59d0acd153e2ce854e8aa3169c2b2452f8abe1542241c58d090514a62c78482807714bc01d402b8a5200aa292c5250055149e293802a8dd70e24375455d862e15723a4c1a90f651c560d087148dcf0e1c3a946e5870a1b92072c04d01c90c1602883048dc70e1c3734595893a1b8a18ac4fd0b290c4e009874a8577004c3a4405980b20c520cbc0130575008600a8020832b0164189407d801e01f203dc00f00f5015e02b819681df015c0ca405580aa03ba00fc015003d021600b80848573004c15c419980ae066208dc01102350af600982bc857f004c15f41178022045a08cc01102310456008811481e3015407847e985c20b623abc0130ead1f9e06583510fcb00cc12f47bd84e21ef23f1c2d5065916962d284ce8fc30b541f847df85aa0e1422d83f08b0f0e141da457b8b0e15ea3eec11d07611f6e1f583a08a97164c2a547d982220e822bcc59d0af11f5e05d82ae8fab036410c4419882e106401a47d3829e085a3e8c16502b502e605c81b48f9f12743e6c3ff09651f2e23c82eb08fd1f2611087ba8f8f126c25945958482130a2b6c5390a571654295803a8a6315b4298803a81f703ec07c82168f8b10fc1d647c3870a0ec22b8c5a508d50e4e2ce857107251f0622d83ac8f7f055c10b40f181a202ec07847bd83ba069c3db47bb88d612cc2cd85808f730adc1cf4729843e085c05f86da886b10a43944433886600cc21a46e9893a1ba23dbc129038d1ed61dc876a8f6704bc0e747b1806200bc21b47af86fe0ec23d6c3870ec91eae31886970d3a195c0c4826705291ea61a6834f00691e9e018803304b51bb637680130745162e2c584828e43006439047a588ae0a2426f47a3851e13823d0c2d906611e7e14381ce8f3b126c258479b831211ca2b1c5930ac51e6622c84dc8ae7164c2b947978946133a3cac1ab01591e4e1bf8791833e122a3c7c4e9089e13723c6c51d09611e2e1bf83ac8f131dfc2d445858b0e16123c3c1a509151e1613384ce8f07002418c478187760e7a3bfc59d0ace0c7a3bec4ed0e7d1dee24e83ff09611576055855c8ef30ff41c746cb8d960f923bbc103071d1dd6250822d0969150e25085428ee70a1c26f451d8a3a16622d2c5a50b4e15fa3b8c73509691dbe0d382188ed3128c3b445f9833e08622d8c27d09bd0b1e1bf848a805b182402c8053005a16c42fc82cd07a60af4163476d83ce12523b5c18908d51da622084cc8a2f0c5c05643958b3e145c2b983948ecf04bc1da4765825e0ec23b1c3450989147628e8565063d157616c83348a37146c2ae46bf8d7e15ca3b0c19f03791d7e27f84c08ebb127420084b28a47148c01d475b879a0eb22c4c51d0b12120a290c5210055)) (q (ReplayFast.packedGroup 6 0x228e055821c914310041c7489f881612e625c838c913b02ac19944b989721684258489b848e068410b489987fa0f8a44ac15707ed09160de81b9018e2252121c243048a00d244bc1a3070606f40dc83a10746031c177889582de00d2118c4b1096a103c118852091270bc406580349123223c1a787a90e320924261488f898a13041258718911b1b2412c84c48dfb0a0427045e988ca09fc26f45df8622142c1be454b878a152a032c0650bbd159e2f48007000a159a03ec06100f9000600086fc84530004114442f800210ba388c0010e21208e00088228c6b000431a482b800220aa20cc00108311fbe00087ee807f000401f403d800200f200bc001002d010600080408033000400c45d58002175221ac00108691ea600087a88e530004394443b800210ea38cc0010e31169e00085a68e07000438146d780021b5a377c0010ddd00d600080348d93000436446e180021b82445c43f07c5222606580c10435221e25284cc910b0b8416b45e38002178a441c0bf015922060b08158840f000410345c18002006401f80410b7f119c1da45bb8002006400b81d5033e072a2dbc42d0985125606080ae84a715cc1c64207887e17520f7c1bb037e07bc08b400f8002003a008c385040d003e2818252800707740e640018006000400885b7001e076c2c8400f801e004600180010b2216fc44080110b82000c0008497092a13ec2dd85969103000c00081e70acd21fe1c2845d0eb121f61c28459076921ee22c84de90f313a426f487781aa021243ac3c30a95003e00785b690e709ec0424871861a11da437c3c9059121b622c84e490d7129426845b989d21382007c5b9001d06660ba819890d3010c0424867831208cc3dd48638966166c2ab485d894212ca429c49d0969213e12381be90870ce424f84b4907f055410f483782aa0a2410f482f84660a52414c15b04391ba622087968b7b0f2c24b44118a0e0f5c24c401388821ba2008c01300221d0c1df85bc846f08dc208481f867e12c240ec4f309bd206e11d8216902305dc02b45b9800600042dc8590816f0a6c05b8294901713ac26e480986aa13823c2c12504f207323acc15507e51c7625387848de3126c3ac43ef86b20fba2e5c5090e3916ee1db80030002142427885050b76172c005849b08161b0c2cf83cb072201222dcc0030002159c0f385bf000600040cf857d092a1bc424b85050b9612340d385b9079602ca402c1070772062442f85590529200e1e4858a8ffb119426f477982fe0ed239cc27709e61382399c40b00151c7e1ee84968e23107c20e80348dfb095c12c80348c6b130c26083a101961ce2315c21902c6087a304c5f9043a05ec3e845ff877211041c685ed8f6a1c6c2c045b583b61bdc0e3805b050a02122aac5ff000e00142c9454b870a207a29ac1db038d07ae0f587328677118c272426d870e1632114c007002d024e0768092840f111c1d740b98a0a1c7a05ac19108f902ce11480b310ba18d42f585b4816708a404d85ed094e201430480b90166155405a81058816167c2b9882e8173129c11684b3081602cc2aa80b583a2207424b8509103502ce136826f0aaa08b4253819d017202d42cf85990a9615342a88701036a04143b486c10a8a051c10380b30a2a0cec29a40b98a4e17d205ac4a7045a12cc1ff840f0eea08bc405826d04de129c0ce80b9016a151c2a688288c13129c40282670a4e19b22f6c2290d62129c0ce88030c0e16d6253819d1086129c3ba822f06820cfc405433b86760c7a114c09b04521bf42da8638830f061c14a45b58c6a18ac27d85b50bda129c0ce82530c111b6e1dc86da8dfb08a404d87110dfa1acc2aa86708e170d3c26246fd8dfa155427d88108aab074c2aa46fd89f6129c336870b0dfa1a82388c2290136149e28485268db7041c3bc46338a12201a114c2290c6d094e3fe834f04a5182640486328bb3014402784708b8f129c1368443099d10be217871084ab04f40838600845308a441686b10aaa19ba129c7fd1046094c3d4422984521ac435b84a70136188c076884f0c12171c26884cd0ed2098421f86ab03be0abc1c282b304aa1b6c0b985d8901315942d487688aab129c1338555101108a6114809a905b074c3374809844606ca114c4a7101213442d7851b0d6e140c337822304512026133866f0a061ada321c3bf0759026e04d8642845f08bc208c4110965200617082be872315cc1c847ab84c60994360409b81361a722c4c3bd074115b60ce84ab0b11026e40484a70d3217f431887ab0d362004283866704ce026c26842978ada039204dc1d3045a06742d585a90b5e152c2cd854f0a3620b43ba8203052e0ce419f80cf0135200640486990f561a6c2538697107e2004267883708821a541c2843f045a129c25983fb08161a4c1f983bd10a520fe34b869910121eac34d84a7033a210c11685fd094e1dd4259833f0682218a3d5c631094e07ec27e84f90cce099c11181d30f56155641f855490cb0e841d283d305711c9e39381b490c710444054861877a125a42fc573071d18ae315826710bb129c402485b83ea173242cc0830391198e13386629027088c409485784ce1342425c84b065921562d983f690a716cc1d04851862e06ac245484f894e2002426c1a90712122a425c0d90665212609883b48173067405c422b8836) (ReplayFast.packedGroup 6 0x25ec02a832d0546065c0ba8183008e0afc16183cd0e9924a649484a709461962494c66109561aba3a6c95f0d711aa624686b8858711f427f836285471364260405582ba256413c805485430a8c150408f80ba24a202ac97b051a010c0cb804707921d343ab8333032e0b0c19682bf04c20edc28686b706c60df405d8055015a236c02e808f03b21aa424689748e9b1d3432f84ab0d5925ee18b803e85430a841be49798086011c1b142bf85820b9c15f49758bba1aa426885ab0b5215cc2cd838d09661afe33482330c891aa6353864f0d6a19cc35486bf0d8925c6141800692d70ffc45d49658bba25d4352415d82ba25ac4b88383073625e400380a901be0cc43f482d312c925e60d6817f12ef054408049758d5a0ff4359495f8d621a8c31b86ab0bfe19ba4aac95512bd25ae0ae896b077e25c24b9c18302f60fca4b8c15d0eae25b4003896f83061faa4afc95f0d7525ae0cb82b907060e6c01882e112d625b606f80d7066125ae00480070e4202b40bd8333091204024b1c28f051a001a494c0bd01591cc60ce8730854b09f4494415d92c60a940ae49698136194a4b3c1d5037105760d4839b0706011c3ef83bf025e0ae4080803302b925961df82b892c70a94022875700120af401880ad06620ccc17f84850ecd25861ae833092bf126c25186ac854b0a941dd82a512b30f140cb42a5854a0ef44ad82a492ab126c24e86ae854b0a944aa82ff12af0e0c3b34955854a0efc1cd8383035a0ae44aa82e10662084c1d48100854b257424282a505fe1d9a288c4c90982090428842a592ae0af417389590d320dcc1ba82a50a1925761c388be92b70f240cb495992b20b3c48b495986620824264495792ae0d74391835d09ae0efc4aac2b905c225524abc35d0e460d7426b8757057a2556173830092a7092c01a4207840e1104136470b81b6035410f45a78a061c2c2d34937800e24da4a8c279056516de12b85b6909f0684427437b86220dea0dec4870379253e1bf83c102121bb24a6c37f07820eba4a5c7570591190e1bf8642929301fc0fc4947851e0d6c27245ed8db60ff42f640d981b2069c10f87d502c6056a4a2c145034e087a43cc45710f1250e1e6893c92830d64405493f851e020c0e7493d88c60eca49dc8cd076122961bf88a4927309c410c4937800a163a49ac27b0e42067c0ea82790452072a499c45108a608a2498c19f03ae1eda3ddc1890f7524be0cf81d7116d23ae1ff88ea925b04c414681c69257118c23282289253144c26e4173822609141d240f185e213f40b982b1055a03140fa803502ca086c10b80f101a206bc1a280ae82e70bc40b480350182222410c8173035a015c20a815a924f1114295424f83be1c4a126c24f049a00d2492c32f065a028c16980349247079c0f2801e8fa709243e94921895612a432a491f851a23f248ec0e7051e0204070442b898a1304215800083fb16ac2d48579090607f41f2491b82a6001a48cc21d01ae02ba11fc23f047a00d248bc4c91123092c12480348ebb13fc44846cb8eba10043654915890a118c1da433b86b20cea489c271038d24460a682169127137c270817d05fe0012016c02d112509160168244912300b4448488f805a223a44bc02d112d003e016800e800300b4000442f805a10ba388c02d0e21208e01688228c6b00b431a4419805a10623f7c02d0fdd001e0168006800b00b40024435805a10d23d4c02d0f511ca60168728887700b421d4719805a1c622d3c02d0b4d1c0e01687028daf00b436b46ef805a1bba00fc02d003d00d601680348d9300b436446e1805a1b8224ac21d042e035c24a490f878a11441d9490d90560eca485c02d0002130c484c16d037d14de0168536848700b41214907870e0122482c3c90589240e01686c907e5211e01688468fab037c3ea49018356002437b81db00b6173a47fc8ff0d76127c34848ff89361294347415987ee0fc40be8158802b00b4003800500290fd61f883f5071205ec0ac488d805a223426048fd88ca139246dc0d511b523ee1ff864691f30eec1d748f786721e7247ac721076923ce0a783f288ab115426e48f181b601aa477c0d5014e23b63a4803c91d71614235415f82be03ba474c71d0e6a22a2473c131075d239645488e38e6a215a470c2e305b1237e19a832d018202b246ec02f06a1236e03180ac845300b4002822891b30ce434248d785be0cd419680c105d20d4216fc2f505be065246ac757066a0cb406082ed06a1234e063825e91a30a3423084de919f00b400380050b2d23360c0882b805a20aa2ffc3fd0bfd02ce26580b2919700b405e8034900b074c40248c988161eea059c1b1016516d60d385b490af129c42b422f894208ba3d9c2ff0f6522ee25088ba90d7123443547eb870e1faa44ac38911291e160ee8784907305e441c488181ea2202136c38504d9094e129859e918f00b400380050b3921de0318876918b00b400280070ba91c8601687209057001c41548c383ce1712460c241098922fe0d6848a917b069c14381c6917708b42594705823a1c1208bc0f5022d22e612384c8916f04a40e548b584fa1d4229ac19f0a6922ce200875d071e088408181b88b4b11042d287b49163105426048af801202b2456c341096922ae0f3849684230c5c10848a98942089c25948a780f606fa452c3c10d79))) (q (q (ReplayFast.packedGroup 6 0x12240538055112a0b0434c85010a6e26441a9837501da188a23ec301091212141d482ff0202083c19842c189121214160847d01f624544bb47c9862e0efc2c580a709920efc15c82e709b60eec1cd83170912121402a889508fa1444280899106a60cc410781010752210223ec489090a11f410f8101064e0ea4272479584661f32090c489090a048236cc157043d06f60d0848a80cb0c4c0324121800e04844bb406580ca065c1e481bc858302a41af879483d70e1c02280430152119c36c821e837b1a640328197079a0f1415e80330062029c45c82bf00aa06f410181a1076e14043e488a7058208ec10b81eb007e056a0f5c1a10476085c10180f503d50b061e683c50a1a1ae4160835312fe01242c68553001617fc2ce497f83420e1c0038151043e0c9c24548a7857a00cc1aa837309ee0cea3e4c0a700aa06f4280820303421f7c44a80190f9104ae003812b12ed1f264bf81cf03b2261a280c0a906ae0cc2032c3bd00c911f610781510f2a25843e4422392f6056a032c39b072e029c02a81bd040622e40d08827077e0f0415c803100660b9c0f588a70a6e14040d081bd072e0f041df82b90066080c1cd803103d6229c23e848b0342088c193821f01f2019223ec3bf04060e6c15c803105ce0e5c1968331044602a44c8830103420ea4080820f08f926461cd8397131d14061df85008a6f0e6c413850d072e029c101837301a20d4c29b898f091525de4bb8006931f1fa43f589748a6f260429b48a7876e122c19d851309be13843fe822308c61f261af80068677080c1aa833b066221b427288fd015210fc0038847119e231c2c6800b02b6062424e83ff0f92085a280c8950b1507ae0d0823b03d6229a0dec1a105c21d5c121839b042e17e43d980ab1196053c0a6850081ef03dc0de498d81661912471c131038d029e05388e312b5261e4c3808481ef03dc2e748e3877a029a404c1bf037207c403d466189e22022328c8e30a8518f62f084b50546198431e86f10ca11fb615187ed0c79262e04082288cc7198c329414b800e052a4c4c82b04520732053c0a70cfd196e32d80b30c91018e031801691f723ec324498781ba035419840d186ae0cc40688378930b04bc00c4983833e075c0dc40a7877e029a4acc2d506a60cb23cac4e50f2a0cc23f6c2330ca11f5e05f87d68fd712243f6897a8fd323143f585d48de7016c00b40a792b2015437987e9090a0c5c15d82bd032e1d5c018803307e20fdc0ac80f91306122422c83cd11da01940538330930702b448d82ff066126061f8817d07ed25f620588ba8fd31fa437944d590da0e143ef887b06be135443e83f302f22312476c6a907a91fa61c287df05760af43ab803307ee212c48d81588de7256402a86f305760af40cb8757006200cc1e68317091212143f4869906aa0d5c1a9897512f61fac09687ed00ca046a3f4c33111b623b405646f380aa1bca3cac2fd0fd11bce15d82bd0eae00c4196833310961bcc031879512f9029e06a80a7039e03e401e4949839e071c4a48016811f023c0df40658912073c0e381d900c925fe0e481c7002e04ac114497d89160e9c0e7496d8262073a160c2c106e525ae083864c90830d4c180472f8e5e0102414c283034e20a23f1c14f07ed1ece0d087b286270c4c15d4761868e00d223ec1bf0372076403d415d8192032c0df405582ba0154189c3bf06250fd60ec8760854708b4113863e82bb0aec02a4067832211f202ac3f5077e0a8c06f806700aa0fd41cb897310ca05742c542a380aa0fd403382a3077e136a3d9c243037d0fd6033815d0eae25b4101803f032e01041e4853685470cb4198848504260fda0a5c0050b15019e02a8067072e25cc0ae82a30f66052c1e980df0bad0a8e02a8067072e25cc0ae814b07a60a8c2c883170fc60012151c0d7007a0c5c197414b89b6052c15c406780aa05743ab896d00ce0a8c1be832d05fe0af401983f485471d5c1518333057a12140a5c03302b1019e0c1814b07e901560ae80551082019a44ec2110a020cb2420c3bf1081219600282fb0405210626d858b04070c5c44e408b8cba1aac35b86b112d6192a033c055077a022c101805500ce210443286a907820f524bac467118921961dd805490830a7c49a406782ba019c18b859080cf01541cb815d00cd2016420864e89b70b8415c43d58cba1ae4059864a840709f4045417f8cbe1aec059864c8117080c045829102fe060c02a83970769088e18b85928117022c02a839709b6080c1ae88f4840701143f4896c817706741118202811701541cd839702ba0a3c0338489062e006400680170a02072c198808f015a00c405f80bb057221940df83d5011607e2033c48b065e0cb4033850180821fa2150c23310090156150805502ba14024afc005001514064ad85008e9b069c24545018eae25b4280829f0baf001429b450184221642150c0550eae05744bd8333015600fa02ac15d00aa0a82161c19f0e790a863ab896d05860a44150819705460df419683c9053d0a8615f875706660cc42448317002e178c00c82a103950b0e3ab850105460b0a280c35d065a0df618b80408587258419883550aa90a8e00285d705790a7e1a9869880ab0afc3ab815d008e010c4bd832d00aa0a8c16183630a06131c14f837c88fb140423e42c3832e0f24021875702ba) (ReplayFast.packedGroup 6 0x3c446048bf852226220c6c18d024a050a1c1c383117d05ee0bd821c8f8f1f1c173c69508021a4a165c2cd05960b9c0ca471f83ca1c7a2f6c6ad0c9a19c435985ed0c7126be26482f311211f661a586d7085e1f621f6c16d023505be0b783ec9327264c41d49a1802e00640e5499584361f8a393c72709690fb621e89ad07d9109e21387b8930f0e040d0810f130d200601781130ddd0e961c0841b10020e9402483a084370c9410d49778cee24fe461861a8f3f20ac11481a70f3d2476315815a91eb230c341484186be0a2c270483b898221042614837907606bc05588368a2f0d7c4d043dd87ba145a469c6d91359223e27c888f06920d2c4488719098501ae0d787d50c56234c03548eb808602a4197833505c61f9c1a8821d01921eec16c815700791f3625084a70d751d3e0d5808483eb07d4208426585d6065205dc265017507f61ff81fc846308bc11845a5888223aa18ac3fd0b490b060d782c081b3037c06c40f181e20c522dbc1ab127d10ae27f85b70f5210aa2d3c5030b4e1d3c381469f88b213c426e838506b2137c06f88f489571d1c34f41fd895607f2118c4a104611eee05587cc8b4b128c2d2479589421eea160c48705811a8624e8794897f068435040d980860362078c4bf01e1242e019890a8c130684304409d86ae0272032c03300c924460d689768d971274365483b88c2265237ec35b0df9019e21680668e631284398476786b6247220cc3870ecd0e261c4841890170d5440547eb890a1faa161c1d5058500b60b7802c809b0134027829c8f4f106c41d4425884a130217ac381083624441d0425b890a1bb2068c345135e1d8c260816f01a21e9c17a825a912f0b941cf4855821e225a24cc4db10a907de0fb84989103260444083f6901f142440749b183b6124a3a0c16b006902f602e80bd00f5145e0fb849685eb02fc06187a106620bd41bc40d18ec60d143a087030daa0bac0688516935f13ec1a287630982000417282eb01a2268a25bc599096d26b6178843c8bcb0e0c2f249ab81e60062459c71b0b3622ca4d4c59f0f8d26760b3816b056115fe2bb857e850309fc14085d6854b0a944a3899d09c9269e27b873e8dfb13dc37e409d8e220fa41a3809c8fc3117c3f0409d813a0cc24d2c2d50b850a9615284e4933313840c189988ba70b542e94733800a001c3998552934700c4178851693430a2c01e895b862e256a4cfc2e30669238619788e1066908062508200933b0a342eb499b851a137a4ccc28f119d195e32b86930d2a10044548666932f03ac1bc499585121fbc01f485d854621724c9c6c906961b842624991829e200a4c7c6c90991261e0ab8100872f06b41cb497f835a0872069c0df01a505ee0bd82188a2f0cb428b833092e308fc13982b091e3002403d47cd835e1f3447880048fdf0e240d687ee92b706bc3e6429b809a013c14d4847800a211a4a9c95b0fa6254a4b5c0010991256e10c8217014625260a7803492731b5c49248ad847222b208bc161022d0dee28580ed06f51f2608388a08b2b15e42ca41fd8b5207f43e448eb8e3a062447585ac926b24d40e44173806605ca488c91102261b5c115491182d6106c1c0810f00020b4c0ac48dd8af616b219fc341067e14823ddc2270f75229e03f8016840308b40ce8200914708fc441423d847a059410b4883834e24e2432c2d90405212e432821088ab0d7422a484184921b5a410c28512e1200e0d788a2900322e408986d68f9b02ac108862b04320cd43b080cb05c60d423e4c59b0f991efe18b803c8f67122410f47a591120d423acc44d0eb11d861a187608db300cc46e46a18bf208740bd815a8d3f167c2b9838d0cf119a633782330c95191624483230c5501963d981a102c201922c8c23f04350c4e0d785e280930c4c024457d83ce261a19dc48d0135085617f8466841b0f2401040a792ca16ac2d485730b360e3435286a10d3e19143ca8668811f220c04740658486085a02ac1eb0d49012602480a7042a0154032889d0da61b3a032c0a700aa012410a88210666083403286cf0675140627787a480ab08540328049014e01542be889d0a0206b4488457d9042212c19d81ad01f6085c0a880ff053e001a19dc8210406200a10ac0a700ca012419d857d06660e141fb8215091515f61e488008ae306b43df4511841e0fda286c1ad0db11406196832f05c2028c01a44d58152087a23ec1af09150e6e1c2874c857b1da42208570853f0bfc1da4065867601240538065057a065c3ab8033079a080c425832d0236164414f812b835a0e1c0954397829a040219dc0a700920e5c3a642c1835a1702024c2ab00910afe18b858a85570ef44ad41eb92d618e2024c39b057a00cc3ab82bf032e0c5c24480a700ca01541e283cd023607ac264824100921444155889500322522155c501062e12142e0898f06a611f2024c2bd006601940cb83cd02360f143ab8317090a029c02a84d5058215f42a985d5001601242c6859d087e17b20f5c39b057a00cc0328197079a046c1e28757057e0c5c0538055067607ac44a859083d70c5c24484850b8207ac4c7869909120d4c420837506e60ea428682ab038d0cee1cd82bd0066065c1e683c50eae029c02a83b70d3212241aa833b09ee138229bc50b06e50e6e18b83bf0b161f241df82b905ce136c1dd839b062e)) (q (ReplayFast.packedGroup 6 0x170215fc8350d4d05b602c816d0ec6208441d851082db0b841e482bf02d90e8e18b803d069725ec0a5416d85c20f2402c83a302da0d2c1d285d4869708444c88005005a21fa170c21b0dae05b623e803c80b305b44478059090a0e1c1c2834b0156084425e83350db2011c16782e0897b02ac2ae821080b305b41e184bd0da2208402c47a18fce1e843e3c0310fc91b460b683c30dae12f40b6888f00b20f0c10d82750da206bc01e43518db20b861a8815b0196200a0b6c16d05c212141c3804101560cd417e80590f4a1eee1d987b38386125a3a0c2d50e810b86170812f07621e961e486768e83116c37543ed829a0872179c37d0e5d0b860b6837d0e9905b617083ed090a0e14179816d015615764cf855c87db016441083ec8da306f447543ed80b21b4413a827304360fb44ba46d18da20fb43a08797862e17023a0c6d107da1d0405585c08e831b4447083ed87da0c5c01e87e887db0f243a080a901560fb23a0c3c9077a0b8402c8335065e0b8c469835112e603243dd803d07d91b4617086d104351b5e18b89c08da302a401e8317037a0cbc19a87e705c60d444e080c9035e0d260bd87ba85c31b5c1e486d1070a05b417083490ab91b5e368837f070a0e1c0b68349057606542ae800d05920b82368c05910421352349c18308cd164e22084a307fa0f8c46e879689ab04244e0874d0912005c2e080191326123c0e54109862e11f202cc059111e256c1e1834b021212f622883ac86970e1c2c94109878604240d686e7000e02a4160c21f01f20ec2084c88f12b60f0c4e04059821207cc4ad82f300b20b0425e834b09aa06b434983b107960f2427e82190646122a349c2bb03e603ec091823f05d2241427ec1970d05135617985c0897b011c36c83bd076212ac4c483a1073e03cc176815b0f4912ae22d880c85e712141c3837f09a90b0608481f312b60b0425e82f3035a06041e583c90d06065c3ec821702fa119a179c2c1021207cc4ad85c08583042441e81f381e213f40f94059842205b402c82f30fd617020cbc68112ca088425587c682370bf420c405985821d04084811b05821a4c219821100b2065a349c2c1097b0ef40c042c18212046c1088830823713f44604109823604242438387008202ac4ad82110c561b5a084c11b02120b041e483ad05f212f415d8904897b046c16083c9075a116c36842c1823604243d98693021212f41a5868112b60b04020848b0646086410f8221028a03e41da843f0d9619ea25ec4bd06971f7c1a588d28da3084436847eb858215f23d9c11b04220bcc368c2c1008215f609784190e92071c17e857c85e7084422d87ef0081046e084811b12b60bcc242838709ab0b8446a88d7001a21ba179c11b05e60f240c0895b10761352179c11b05e6256c3d982c10b82122c3ec83230da2119a3d9c95b10760fb2179c11b107a0bcc3a0c3c903030ec41d6818108cd0bce02c811b021220f4219895b032f0b042e0819709161f6423387b3136e1fac051832b042e0bcc3a0483d92b620c641d87e987da0f2426a45118fde117400344d592761fa21f6c7e9074b11740a5411b8212046c1c2816d06920aec0ca855d120a0b820b6c385070e1214108832d113a0b8416f89048237144408d412d907a1a7208dc16d021208441d283ed07920e0c24485c1025a119c4db87eb042e092444d811a825b0ebc09680f909aa24321f6c3a5042205b40848059070612240cb85c10fb2119c3d989b70fd60cac4d7889b07d91f661da87e901f21352371c12f08321d240e3846703ce21a2210c4410cf905b608483cb02da10842428387070a1b4c1a482bb032a157400682c88da70844196889d001a0b7c16444218842144636b864509160b041a5c34911221b5c1a586c9029e2652210c211074a1b8c2e043a5874a12244a9842105a613242888330874b122c49c86d3084613220b6c16d070a0b842ae834904210b861c3858a82db0f2c0b686d70c8a122c0d681af138105b6108816c84370ec446683ac82db0f2c37189c082130424287895b10620ef41bf88970dd904261de837f02120ec412d816d0c860be410d890504220adc020889101f505b61bf821b02d9096e17e83ac84371b5c322874c82db084419689ab04b504261de837f02da042417083a504350b861de837f05c212f636b864507070b0424542e185c2028c217839f0932132210dc99308361e9c4a784bd0b66086c1fb410986fe1f644a782e10152028c4ba842f02120e7c1c1889c929f106c115839f09330adc448416d877a0dfc4a7816d13860e9424c416d877a0dfc1a486d7057205b24e1c37f04220b84051842f0742225e4d583b085c30cc43d082e1112d126620d87a709320e7a4a7c3bd06fe253c3ec8211138300641d843d985160a243cf41f78a0a0f640fb49bb817a087218ac6bb0d4a1acc3388639062a1ab2090c9bb02f50426021804712f6042409042238ec20b6411149bf807e1cae0d7872a844705441078223066526f60aa87289377200c0d6803e9373073c43b821e8f6726dc3d9832e936f08440a8803e936b0d5c1a9814a924b0e040a7871107ed0b960b6839f05ca00d21d1c761124905b61d1816d073d20ee054895b0a1a00f23b1c4fb068a1d8c41d889105d60dca21ec031005e10f2301c6030a4526ce300852293130bc421c40f189fa) (ReplayFast.packedGroup 6 0xc401e80ac85770e1c01f42b983b20722155c12907650a261c3803c80930e64024418582620612136c465024d088e35586a308021ada10ac76b0afe2262093c1270765081e22782d08407010448641f390b200f20dec1d30c1d065e16a872e801b001400641958772227a0bec35d0e4501661e1805882df116c2e940338dda206408a8033057103be27d849081a313ec06840d987962702053c45d07f1006600c803f13820ecc1c2846680ab002c02a804506be0a2c05488410e7221b433084e70a2e06b410c821f0f4203e429a4055801601541e184ef0a02115402cc44f12190156005816f00aa069c14380a700b202ac077872b04320d74449879f09ce24b441b81db01b1029e14383870e9204bc49588bd075e123c26f405980160a1c0d38059014e0d743cf892d091e1ff202cc00b00b20d7401f879e82df002c27982770e721ff41ae879e82db07c42e640a787920154077800b014e01040a540ef8016029c004831701560844002833508c60b5416786cd06a1029e14488fc80b301544e08485070a0dfc00680410b161b4c15d82c905d2065202ac00b0cc20d54278872307b1002e02a8059070e0e1400580a901be0422005c00b0786029c28386fe814f029c005888f078601641c28387090e01541b189790bc60bdc17f80ab10960ecc10986d9025203bc414802d08f5029e00583c300aa029c4da8453025704c41d940d98f8e1f9c432400b80b20e141c38487001609c40f088e3134202ac109400b81b21e9402c80d9074e0f2c1db837f070a121c02a8353001602ac002812b02f5002e1c3858f091a002a095c0ab000a240409582830f8e1cac3158222825713ec1a288910daa080a005c37f070e09b4483800b0b1e154c2ce818907fa0af206cc059070a0e1c243805501b2011c17f804101561eec10940d981b21c8434983b281b3036448683b3007e05e439540d9842a05f44df40a780aa016409580a706fe0e1c16682c5001a1d5c101405980aa03641e180590152037c3a6848905821b5a084c043007a06bc109405980aa03641e1806b00b2141c084836282d71b9c003410980d60424003816a8213114c0c787450f960db44b840d980aa042405480df01b214343df80550212037c05480d90a1a0d5c189848a8243126c3b884cc81b3042402c80d9008a0b82084c05502121d3418b81210bc61d041b14121864e12241a9816d02420f241a5416d86a6086a084c059021209c40f9410980aa04241e583bd079205b42448317064e1704090829f06a603e427e821c82db257408483bd07920f2c02c816d0b8202ac3418197110505b602c805506a625d413985c1057e1caa084c10900a9016602a8059078601ac0b681ad0dce001c05480df058105b602c83c30dae06f4447805505560f0c084c21b00d70bfc1d6405980aa0164084806b035a1b3c19381210086037c286816c80d7135403540d982121702035c05900aa01ac244832701b2048402180df043e143407c85be8243001c0a8896f043d036603580590dae0f241d1406b92ba06f402c8055040e0edc1e583bd01b2048418a80a900d600f206cc16f00aa036402c836300a905be10383bd07960edc0de805900aa0c1c191812190fe11740aa83f9065205bc090432386ae0c5600288c70be2231449b88cf108e002c21f849b0e66219a183c05506ae01644ba8059057e26fc3498778857f05e40be83b4840f081c02c805506c606f402a82ab81522704035c0dd01be01aa150c4b508161afa109c91d043d081e02c805506ae086a0b5c357000a2702095c36b0921042e0bc817d075d029e1b3849080b3015414f874d025e0df202ac059017201640858385070e121402a80a7097a00fc01e8467121a0f240a540a78ec60104138895a80ab042c1c2837f00b21d8c4b28387090a015425e826d007e00f400585970b1e154c2ce8467040e24342ca83b7079616043b5884680ab01643b1810b070a0dfc4b28955070e121402080ab12b6084419a8261066e0bf43dd83b707960f241d38901014e12e409584b100a904ae2cc87010b4216144b289550a21042e02c812b02160f0c2828451061a11fc23b81690ec20dca085c059025611f43b183830baa042c38683bd055610cc138816b054208fc191416b8c8a1d82085c5d5070606b402c812b08fa1d8c36883bd055610cc0b582130542090c08d81db066206e40dd810b11950a8616783068427016409583830baa05ac36883c9077a0f2c1db81ad08fa1d8c097811b06620e5c13082130202040c053c0a70d76123418a40a78afa0afc4028965014e1ad433982a10c75029e2be880512ca255405388330d86167c2b9855d074915f62be85ed8bda1a922bec96512aa15f435a86730c9e219c31d457d891a029c2674397835a00242be4323835a085c10c814d01460cac183803482d706b43b08323029a08740b5812f072d1b463b283828bab25741c1455d871e1ffa1c1c12b06fa016423e838289731a0c15f848d12ca255425c83148a23157428886728abb123426745118d6a18ec3da86a688fb1d0416a845b134a0df43b0832c825704ac1e187ad025621d41e186d7097a2702170c1ad0012010c13a816d88ce1f62095c2e102da11f4095804308ce106223ec2e102da06b400480f3076a1a4c37143a5899e0afc450867a85c305b43cb816d097a)))) (q (q (q (ReplayFast.packedGroup 6 0xcfe225844d00b10ca627d876c860f068410e42ef850620fa09bc189077204da16bc46300b108f610c823d018200d2108c211007909161bf874307420bbc12242c382ae25fa15ac50b132d09d6220861e83d30e1422c82d710f904fe1c2830681b3116c22e8058810f09d402c405b83d2016c06c8251025224bc1618983010e0ec409f82b481b3121c1c380d90e79016e49789310586016c43941a5862e00f2020c1a5007900fe22086b0807b00f4020803f00b10c1e1f483ac8597114c228805884db1adc09086b883830edc0e083ac84071a1c1dc862e838309b41db820306fe070416580150e8e24f43d983b709ca125c49187f0859709b41db820306fe07042438059128e16dc1478083025207243a3892305950706358867f038204a418385b700b109b61db80470086247c14688e701a20dfc26f84f106b20d6c02c832904da1ac2194c4f5025509b61ac835b00b20edc13681c0863313dc2f4414b803a052a15fc28d051e0afc02c42d790720fe20f7c5510b3105c6266817109a10596103842f069e092c262415d85da18d2032c28f00b10176262834f1045002e1fb83f305fa0b5a002c24703420014005837f0f0e018403d400b8652091c005800500120684123871500ba01940f7400b8342076c0dd800b0b6901ee0ed81ba801706840ed81c5125e06e40dd8117137500160ae84f906520684123800b117205940ed81bb00f602f43d8821d02ae00120b2c165001622e4218841b048e068402a8329017a12fc18c852c82cb213c08780048017057427381a1048e002c24a833f069505760ae805502c9057612384c3098a0bc40ae81a100120d5441180350c1201744854355805e03240f74165848e130c26282f102ba068424a8165006a0d2c06480f503dd0ca60d0824703e206ec03a81b900aa01e4194833f81ea0016020803f007a0012194c1a1048e246444d42e18fe20b2a0aec1a1048e130c26286fb085e10c4060815d021e12fa166c3c10f5d006600c820682970c441ed82cc80b300142eb40198dc20b82002c0050aaa13c4403814a800b052c003800500b20f2400c41cd84fa073202cc0590a0e1bfc1eb814a80b3159c0f38059000e00144d081a7117d0c9e017814f12050aee20f88f28513217c4d44229921e08a2101c38705120aec1014323916e036c49983b2862b0f0c28289b086270f0c3964125824a22d2181c4a3094a1a22179c1ad07d90b8626284230f510b1608383b90816217a145c8d90d35081e26184c104921ea20bec25b05b105ce06e80d082df00d421787b881b301d42dd40d186c200341b140cf801a0d84271408f86fe0efc1cf404989f6130c2608031869a000200ac1e50b790036024800d06aa13c426e843f02fa0cfc10380550d3e034433082c513320e0c191896306d600c44668015000a0ffc24283b101b20edc1e487950c59012602480cf02e61974006845f10161adc1aa804709ba13dc337828b0b46146c27284f50d6209841c2816f0626269431b87611026023c325429782260e82145c8a90a860fec19b87e1090a1b1a0b9c2d508be00341aa86eb05e5033e006804906aa21b4146832880930a2c0be86ab001a13ac35b84f50d620ffc27b866f05160d5423184e504c20a1c32e82271152168c28d8049062a18dc0c48813052a192c0e880cf0d460dfc3c8885506f9033e1ff88a90b3e15cc1dc82e08093003427586b70d5613d435883ff09ee19bc1aa828b08c61394143865d1152168c28d859f0ae6089c13083b7062a18dc0c48813052a192c0e8819f05c21a8c1bf8049011e05cc3b040b1819e02c414b42e187fe0e32152c58506061e6a145c2e10bae0b1400684f70cde13ac35b86ab09ea1ac41ff828b0cba22a42d0857b093a0d5444582a485171aac00684eb0d6e127427a86b107fe0b842eb835501520a2c19385a10af6139421f894507c900c60068355000e00c21c1c00d06aa269c16288c686db0a1c270436b800a001c2c6408f808a0dfc3c8819f10a20df4087811b011d0d7e207881e864f02a400683550f9e1dec1108337064e1224197435d8af20f9a19fc46509b90b860068355123d0b161af87a28257115c4cd400d8d32003422c880d0d320154170812b001a0b14103816f870a21b4194828f05aa1f7c4d1816e801b1a644bb800d02561e8c34c867707920cfc1a8c4850f5a1b5a19fc33f001a04ac14784e486970574404433f89ae04ac006804511de2382006c00d0d320154170812b0e46001c018814b090a0f2410d400d801a0b1434c812b09de135c33b83c9075a121446a88d7120900c600288e111be001401882d8801b1a6402a82e10256138427284ef08c6052c0028007001a0f244e082df067d0b16095869909ce138414786990256139c391878f00aa0b84002882b000e0034162814b07920b7c1d8833f890a237a118c42908f508be117833f0461023e0478960865321b422c8385051e2312193c0a9051608620b0c16102b50c8e147896312bd0ae60cf82b8862b0c1c33f43138252253215cc08105710c1e094894285ef1ac40e0c1c10c6d0ba61bf88f885bf0b7c4a542e1923e04ae1ae835f02561552162c3bd05890b461e48652859f04c42c342c987760b12095c69908ca19dc1e4812a858b0dfc10d42c186fe0ed215fc129127909562f782550bd502b601689088063) (ReplayFast.packedGroup 6 0xf4c02081ed048a044c03b808f120a0bac21c409b8142036c04d82ab0016230c05080db0c4a18cc145848d03ce082c26685a90b361a543bd86968017028405980db0016026e02a82d1091a026a005c0a1001602ce1e9804103da0914089835b00ee023c48284ab04c901de1e981ed10aa0adc12680770069002e05083d301b6216c37f81e10a1205fc389800b10ee1074451409b8136201a050c8c3038606f415580db0166079c0508055091a189406486490c8223ec32381978346048639a88f68193048430a80c90b321c040578618819308cc35088430d11028606d81e705a2028410d8397054612340d940b387a603240e182ab01b6065c16880a1072e12340598641067219420cbc38103860f4c3a681a70f06002c388809f032e0f44142821f07d62032005c38107420e7c2d982b700150aae1ec893e851f0e043d3841b0b660e7c13ac34b07ed05fe19d82d080ef01dc03d40db81b61a72077c1a50915036e077868280c3076c0cf80db00c103be0bf80b9079203bc35d82750e1a113414785e084eb0f2413a409b8a12026a0d9c2670e3a02cc2d786290a3606ca090c66d0d1608cc19c8120854b085c149c28505060162147c05511fd070e0ed85c4803f007c210870d003e10a40f3812d0842082c0e182758e5a193a0e1c429095e123c38f844d11ea189a096c01f0852079c35d83d90d05007e210843f055610fc00f812d090a199a00fc63104ea0a4c2578421003e143c248401f84ea06ac14984af0cee108421f8303003e0b84143828d051e0164321893d038225940e184930cae0b7c26c85a1054a0c02170c677087e1084181801f05c2139213ac421087e04b413a869a857f0afc498427589ce0bbc24981c30765079e0d58421092e079c13a4421879219ec21084290f4910861e4842108f9123e2148682890b09f440e447d87921a0a00cc4fb0031119e22383f28883128c220889888af0f343aa434989ee17a41a4445584d614aa0afc10b02be11ea163c1ad058d01ee0cf807a889b1aec33986a70d6a041431d444b881622a2219c4dd13360d52060c9410182266c02c4061891601842e74429885213c4146828f06aa1c8c02c442989e2051e3fe83488053086c16884cb014210a4205848d013600a4293885c80530b4410d84290866123431483b90bde129c2cc85a30e02153428d85c70a4e0e5c3f68267031209ac14c852b0d8202c42d285390a8a08140728029028d10ce24680b28853132c3ff898c8437132c10d4397899618fc1cb80b2881f0d5426e43ed878e0aaa173c3ed081e0b9a213c10900b1103e25785dd044614143b6418f8a160b2c43882cb00b2063c23c4401881210044d9427984f209ec02c43ef833e24d21f6c61f08021872156c50b049a0abc15680eb032200d2185c3c5061611da031c06301aa00221f3c23310850f6e16583ac87b313ec40340db83b6067c09781c70dee021606d808486a3029424540c986a20e1406443d787921cb2168c2d11156184a1e7c3cf0de90df607681df05650d661ac865f013a00342ed43598cba0ca4309411182221ea2135c26b09a109a62218269099d0d261aa84e0862f0e1c37942ef89ce137a0f4c45903d1068e2468768821300f40844153833e068a057c48d110d02960d48152807b029401e407380e600f202fc05f007901a6034803c80c3018401e4009801202ba042c0090109084627b88d106b106be32080b30ca906ae1d2862082ff230c3134153835600f2003c0070702067c3c98317007a043c097810107d60b02064c851109a00f2003c0070c36106c2098007019222940a9800d02fe1db442d850e82ff00344764153914a001c064800d0d3a12344b440a18d7612340bf409d8f9a178432f4007800e0fa44ab80a0800f028420f80c90702054c00383f910720b02003c0a108b60274003415382a6029a050c03d083e1d8418b89590e220284197835700b20ccc1f483811091032602a80c90e22028c34c835706a601640cbc1ad05dd032638880a30192143416180cb06620b5441040c98e22028c0d6841b0422065c01e802d01920c5c1a4419786fa065a055c0ab007906b60d681ae87a31f0402c424184e2090446084c3076b0bc415782ad018a05a401a41e9870a170c0f440038252000a1d3c3bd11550e96181867c80a70964029421b874a196a06fc0df04350e9624686b487330b2c1d9430383ce1732105c20b001a0154494420b87320c0c1d284e706da0e9c3fe835504150e9e1cc828706050e963a583a50d590c0e18186af09521a42082c1050d8906f630a81bd0c210e96254868e872f1234339412b87860e5a07ec3ef01fa04ac03243a385961cec02c40fd90f20d542dc40c189be037c26e40838182222410c80fd02b5005e04180168733248432c84ad0d1105760ae84c0872f13e4248421589460ee41fe8214871b0f44213423d85e200b411e438381a2137a03fc07f13090dae0c7895086b31cfc37e836a82ef09f43be86fd09be0d640bb8058813f027c01e436b86b20162024c88d00ba00b4024407580ea00f212dc88104b622121b1c7830bc90d861bf8780834701e40ec81ba8083068c020407780ee00f214bc431052d00ce1d8812f00650d561ac835481a30bfc068435b8a121c221aac35b00b10c8e09483c706461eda1a5c88505fa0fca0d7c1af0079)) (q (ReplayFast.packedGroup 6 0x7c0f581d3070a1f7409b4019827e006435d8681015e0f24072412d807a0862072c43f0e6e04b201dc0e5007614ea015c305005615820a0c6811186189209fc4290d35007e00f85ec808322940204119817e018a082c0a5064503c60a081670285034e0ba80198032034c34540198032123406d401988d2006406d813f02fe06ba00cc0190d1e03c4332813f0c5e05743438685034605fc3208105030503c608c8221027e18bc0ae868702fe190408380190d1e036c078868b0406102c14440f1823208fc34280f103520a9c20886748353105c28481a8823306cc08c844701e106ce0788845023106a61e1844708f104660bf864100321a3c34281a3027e18bc0ae86870d160414332850903c21c4c1388119110503c6078817f0c8103c6344868501e2060e05c868a81e3057434380db027e18bc013c6db0ade15dc22040198d0a036c09f80270032060c332827101e1068e06d820b11fe00643f9418388d204fc317815d0d0e1a2400f821482ff0f5c33a417588521a120aec619118619d209fc67507ba1862069c0b90d0903160d0881a808713b426184c50366034c2178431018a09f41da81dd0085034e276815d027e131426182f1086e05a406984ed0366057406885b082c712a43fd864a82bb1c8c14084e0827f13b43cc887b04ee0a0417d81e8806322340188822827b1194160407b835201ea09dc38508b60fe209cc02f0462059c3774135889e1e2a032c28d00c900fe00f803e81af035c05f8209115d00fe01f86aa826710242038084800b001422a40b1800a02c2095c005045d04760028926822b001436040f3800a14aa01dc00500750326002853080570014015409b800a1492049c0050a290216002852080f7072c04281c680db0ce424d809a80a303b42ef404f878a1d140ba870e809b0a440c182ce8073067c09481d7125e0ec418b81ba806f011415240278d1604ac346402585421e72011c523000b00142f586070b7a00142f581e50c0d0046275815d011d002e0d38912800f067c1288966800b181c0028025004e00dc01c8023001626cc0038103009a013c1dc80110c09013e01280270072008c01b8603009e014409e853f0a821c6c2c188a10c1604ac302801f07fa11b2026c1a3036d002e00585f68097267408a4011817217f2005c6071186179a003c607000e182c2fe84fb100e17da003c0070bde17f401280270072008c01b80050c06002c10580110bea013c02880b90c0a007c23785830ae61b6c30083bd101e179a008c23303a6218c026400b807200dc013802307f610041bf8588800f179c30381f10b9a17da002c005000e06d4303835b0bf9001630385fd000e06d418a8605036e00141dc8601038617da002c007062a18142fa81b5000a182c09d804d0536088411382610be601ec45580bd0bf1001e002860b009e00e401b80270046014401280110c0a001c4d9840b077211cc2f780110c0a009401380370072008c00389b3020e0ee40da8385009e012c2c185410fba04e2003c06d0022181400580050c1606d41c2804f00a2024c1d0843f08b20fec003860d0bf611bc2c0859b11ed024e00581b5070a0e8409f83f880db06d439b800b036a0e143ed4011801600444128600802303242f780050c1606d4008811d012601b42fa823301e501b6002860b036a004408e80930a7e01b42f982711106181c02a81e10a0e1c4c08cc7d700c503ce28c855b03a60132064c0c9001617bc01c8037004e008c01288251366058c0da8011107206d4002860b0442004408e80930a7e166c3038055108617ea064c1b5088e0e14372813f07e5024e083804f009604d40e985f50c0e024c2f3400b8bde06d40998039006e009c0118025001626cc08c80f30192004430240c9800a182c0da8385009e014420583b9075e10fc23683910b050126209817e801704cc2d9800b036a0e1440b83b080170e740bf8607070a04cc024800d07ee002c26d4049870a09d2002c0490c0206d4099860701920e1420d839f0f4e001417a825a81931e9c14787c301e606940644049836a181c02481b783a2125a024c607036e01242fe413b836a0e14027804b0ab2156c2a0858502761c142ec41b7836a06dc30283b907160e1409982550a82160c3e285d8836f04ac30341b58c0e068e1e485f6809313ec02440cf82c61ea2059c0db0d71022e00b805880af033c02b86a90165015e2cd84a1045a068c06781b5096a22ec16e800d0d1a0cf403686b1046e145433787ab0b36068c25780cf11761ac420586a3036207ec045838107f6015c2a782010e62051404a83f308be118402c87670c4506d60678057036713dc1a4811308c60a020d1c057089e13d42194113869209fc2074057801a015a067c1a30226166c11680cf10861a42067c0cf0347044c00680db802a036a06fc06b01bd033e2148057895e0a2c2cd877480870ac402b8811008e010c067417f870a119a089c19d094212342b240c987020d42049c1f50bed01b62a485fd0c0e032403685e701260e9c30040938a92166c0d881130bd617442e481d10bea024c106870c82270f2c0fb880f074a102c42e40c9807200dc0138023004a08b40ce81b5036e074443089b3020e00542f540b389421fd2050c87f00b10276471898b0391026e205878c80ef23fc02a809c8083026c05082ab0016) (ReplayFast.packedGroup 6 0x14dc17683608097012c0b681210109012e0d882790006007c28581fb0096021407681df06fa0dac0c8805904ba02043eb80e08097142c381830f069a0dca001c01f0a160fec001811900961c0c1a684c08097142c26387a906d20d94010819105fe09e415840038776007c1fd850b06fe063c06f80e901ba1c1c3a4800300960e8210ac3110079083e1dd818e841b0c340e78378841702a40ed82190912079a104c08500a200f20f7c1cb117105f607b80b282b7056c0f382e302f9075e0d281e8824f0f042298126837f0b2c3c541bb863e07bc4294173848e226c38a80bd037606fc0eb8116812f08042d44023894611141908099012e008a08ec4a307c205cc08e420382ee00f2100c4a90efd07e6321803c83ef032c05f83fd0105051e275814680ab0e1c0cf81d9114e22dc02a41f587760f14173868083e3032c1ff80be80230efc1bf801080ab0dfc02a41ed88d60b6c238406187760182017c02f1249002618e800883d70c743c140b9866602e20f4c32d0171079e19780b8815702ac05c41e5864a02e2051c0a3017102a605480b883c30cac05c41db86ae02e20e7c353017107361a380b883970d1405c41c9868602e20e3c2d50171070e16980b8834b069405c41bd895e060c36241b789520f8a030c41300c100162518004836b0ffc15e41b3894a09aa0d7c48d04d506ae1c283d0824309e409041a9879a0afa0ccc3cd0d7906360d382a482f307541f7417788a20c2a016c02d07690576275817681fb11443a940a7870a029a060c4eb018100ce27480fc803b0074019812902b903c600e83cd01e1058e19880b882bb007405283cd116e03c40c6822882b70cd405c40f18252029422b80f103321eda0a8c4a709a1005600a82f680870054021413d802a058a095c01504d9046600a822281ff005433440fb802a1aa207cc01507a903d600a882c81ab00540fc40d3802a18da068c0150cdd032e00a86aa817f00543584089802a192a042c0150c45020e00a86a280d7005422483850ea619fa031c097010900f600a867e803f005434c401986aa269a006c287034e00644b680150032003402382870256054445386228033069c14380890432088401e800d00c6020c07f81450032007c035843f0dba0d540ae4089834e0034143803d00c6006404180ff091603d406a8915122101ae00a86b70d561b2c35140638426018c069403d802a069c14381cf007a122c1d586dd06aa1a6201ec1a7050e1d240348212803f0a1c0d3801f039e00f407d857506fe01a4245403d834e0a1c00f81cf007a03e40bc820f042500f609a801f007a069c14381c9039e0ea409887730552036a01ec1a7050e007c0e7806b043e1d24098803d00b101ae231837f00d61b7200fc287034e003400f8119042d007e0d3800d050e007c03181790279018e109815b005e018a00fc287034e00340418151003d020e3858082803f00341b180bf06aa269c36e814d034e00341438019117a032c0408089003e0162065c0bf06aa269c00a81a7001a0a1c00c88bd059a07e205fc1a7050e003400c88bd017e1b741b68015089e24ac28980d50e2d02fe06e80d10831020e10b80bf043d007e065801f010600242ba41098e920422096c1ad0259060e00a81830172127c35b40db802a137c06d84e48347005443d80db10d9060e006817f093602ca0bfc0150d6d05d600680b880a700bc03c805280ab121c02a4173813208120b0c0f502c1032e17f82f906e9007e065825e803303e408c80fa802b005400c801e82db0b4432e416787ee0fcc17e82a482bf07540cf81c6817f02fc004415d853e05ca03bc27d09da073406e80768287053c3d44141848e00e209fc15507021ca2095c1a7054a046608c821e8243077c0d3809c822703a416541118a16008426382b50e31021e139808681ef13dc08983190dfa0b5a03dc12f00f503be2e380f30255036e1aa851281a7046410b40b981a61a3205ac4590c8502460cf86de80ef0e0c39f4067886a02d2030c37f0092111c0af4029912208ac08887a6804b0754187830d04f20ab2010c0670f51005605c8025005207c40108487002a01561c3807501ed008600f80250b960082020c339113d008604880410cfa02e4020801f0852036c010806101a601543314061803e10a406d804100da19e2010c0b9008219e400f842901b61234205804d01a6015400a80b9008202443a38025003e0b440108076809b048443540218042076c214804d0066018203bc02503b6067c04884af003e10a403b80db03ce133c47485a9116619aa026c19f009a03bc0978534817300940ed886081230c4c012403381ce02040484025804a00a60208616804b005400f876d0a0a0e9429380330852036c2578025005100ce02083bd06fe22940194041803e10a405c83cf008102e600f80b9095e007c21483d7027e005401480da827f007c3198015003e02e41eb805501a60ce418180250c9204fc3364025803e10a406d805501a60ce425780770a3a009209fc01f0852036c378859f0356183c162861c826f01d42e7401f8cee0c0c30d40198032007c194861681cb129c1f1401f87b2006600c80b90d35006600c813f0d761a040a08055002a0f5c01440198c4a1a0400c83c9101e1a6a00cc0190b5618942a080150d0205b432683c90ce21acc0a086a50c72))) (q (q (ReplayFast.packedGroup 6 0x4a41e381cb09fe130403484750765017620a8447070a0fcc27f88b1019e0172034c4ff039613142608719018608341bc81db074500a605481db03cd00863ae801b803600f401080fb077e0dfc014829702de09640a98084805303c407c40218052006c01e81a7077e0dfc01082c703d622940488819056e2244034821d02f605843e883a081230dfc1df8247052e12fc04f816e80a70efc05286df00571eb40d2402182360082014c01b0702106c06b803d077e023c3d382b7112200a40d685b302cd00860938499011d006e05980fb017a00f400d80d1017e05b4010871d0b5a161401581d10072005407c80d30ed602141fd819f070a024404d81eb026d00ae07d80d10036008405e803d007202fc0b6871d0b5e146c2d6858504ce020c00a80d3031200ac3b54039870a0662010c01b01f602f401e843f070a00842d7851b0072074408c80890eb6024404280530d92240c04d811703d601d41fa4039870a03440b68267017e03ec3ad80f901a6067c0c48295044202140ec80530372045c481402181a205b4133886b087e02f41c2803d0eb603e40cf86df0832069200dc01b004200e40448083007a047c064407981ea02b2015c0b7081a00aa01cc0af017900ae0f6802a8043006c04180bd004216b42c28247017e034401e838501ae0fec3da80d3079a00e200dc083017e03ec05e803d087e110c1c280a7064e1ea400d807901e6047e0788014823303d43ad80d281e70224064c5a90726041c0564079807a02f407d843f017e110c0538385064e1ea400d85ab0ae6020c12380d7131e0fec08c808500f21ddc427401b870a020c05f80d1036621ac06480f304c214f428f814f0eb6022400a80d30312041c0e983930a7e006c08f4021804212940d080fb099e09843e987a9029d02be05780a68043091c0e581ef0042263c1f580a3060d04661db81410029008612381a1039607bc4c78423014600840bd87d5039e016205ec03d01a2032c05980bf010617fc056c0f101a5002612381a10f52072c056800900ea02f206bc1a1048e22e40a181668137072c008812712d6096412b81c302b2026c0ed816311b6035c3a440a7870a072c0a4813d03b6073c19380a700b2092c0518118829f069c123817302a6263a09ec45d08b604f40a6c1db00b100ae01584708293072c1c2813d064e008209ec45d08b60164054816303860fa448b4133894e0d62053c6c9014d00860e580210386224401a800501460b0a010c6eb0041049e0e584c882370b1c0d281a70396059421784bb0146086441081cf0236058a05ec8f1017a1822002c1a5000902ee21f83ec813312b404c80ba823b098c0c340f181e20212088c11101520cfa078c1e301e104660d6817a806f046c09d4009829a0bcc01b800880c712a41ef80010a5215ec0db402580c6085408c816d0f5210b40e5833709fe120423b8191087e034426580fb004904663d4842d09fe081a089c23b002221fc0438059015217e2088c0a3071202aa086c14f0fc6021c0f2859081bf260444a8059034a076c0f440b9838e00bc44a804680230e1422d8010814f0fc40e180348137016448d80a680e7028c16180730199025e0938058808f012c0d28033838e073c0f44011838e0fc2001c0a3017100061fd801f000607dc0f8817f000200f41bf8011077e0602000c00303ee07c40bf801f07f6011c01e803306fe1be41df808f114a04bc1d082b702c20294000816d0e9a2244034821c800303ec0fd83fb01f20a5c00087a9099100ce01e800303ee07c40bf801f07f60042010c1cb03ad001605581e68007000c0658021030604640bf837f077600cc0028801021a03fc04b81a5067206ea04bc021023201c61bf8350800b008408c878b089e02cc038802102320eec0bf87ad000a0692038c02102320dfc1dd8033114a0ec43c98814806700841fd88270231001619c8004804703442e4854701f615b2010c3fb00421d7c00f4021803e0fec010802309fe080a012c4a304ce025c269402380420464228878a8043008400f802300660d54227811902620ba2011c0cb003e000c0688021004612a41b28367066e0fec05980fb000a1ea401280df02da099c10085a909a610fc23b8063878a00f2002c0cb0952000c068800502fd008e19b81750396012c05980fb00e1008600f80230166019422780208047008c031817f03060cdc00180d1003e032c002804b0006034424680cb030605fc002807182fe132c328816d034e0a4c31580a900b205240c5818d044204ac21f8184800b12340dd823502661e240b8800480c70cdc00f80cb006613fc0e5816501f605b4215813c80470cdc00180d1003e032c08c80830066072c3d48403080a02cc07d84a9004a037c0b68267040206742d484d307c2008c2b4856b0ac614bc0388205023a018a038c225013614cc038831a81bf066c1498249042e05340a48426804b12a43fc402189ea138a001c003003e142c0108377004a0fec00f850b0042131c08c80e9041d00860128003003e037c010837102260442010c01f01be1ea40c880250a160ac4010827881bf009400f850b07f6046401083bb031e09e407482af01bb077c042404b8392073401a40258006007c012830d0a6e0094010c01f061a142c1fd8451004207d423b40258006007c1fd804b01120944012824d0232) (ReplayFast.packedGroup 6 0xee0bc8002806f0ae40014033930e000a016c931000500ae1218002805308ec0014023821e000a008c1d90005003e00881c70036027c037800f008d006e22d81c70b85004e0098002803301d40014017839e0532008c00303aa067c008827902f2057c471812f0115004e04080750119003e02281cf115e058a004c1c70601000e01580890012000c02e4009801202cc0078033001e00240598175000602fc018802b01fe0344044816d033a015c2ab811d108600642cc854d01322294069818900760a72007c009016605d400180bf006200ac06880890106102c0de85a10af6006c01180cb036e10fc0e04009800602fc018802b01fe034404484cb01f6003c45280d301f2062400f80090b5216bc2cd851b00820f9c417829d07f607c413080e30026076c00b40098056034401880ff0996000c00788a5003e02fc069818901f603e40448009013a045401485990b46154428d882f053a098401b8339016200b201bc1a7009200da00bc1a706fe010c06c80a901c2143400b404986fe000c21f803f00870aec09f87ef009600d60d280268067069c143800708b200ac001813f014d00ae015802f81ee007a015c0fb001e00bc024802b087e07e2017c03d001e00bc02183bf06fe069c138805b006604c408589b8806709c40d383bf0f5a01aa017c00f003e012401a823f006602e40098087005e082a019c035047e107c388804b01d6028c06680730065012600780438006229407c403583920e0420e81c30172037a019c2c300fa017c0bd8026805700c419c80b3006e026c2d482210abe220c04a802c8053010c04880630125009e014803300b100961378150800b0ce401285990aa200b2001c003026a003a001c0fb001e00140018027114a03540d383bb0f5a0dfc1ed828503e5009e0018005001e007c01e83bb114a0dfc188806107b602041428108800700140598003004e034442b816c804f16a42cd8031067218f2002c01f001e021428580ed03be06fc022827b010201dc157808d0322031c09080268007007c007837f0776001400181db015a00ac05540058112003c00f803d02da021401880570b5202cc028885701a1000e1dd82cb000600ac00281cd009610d405b80bd00b100ae1dd802a800b000c16483bb039e02ba001c2cb07760dfc1888005016a000a002c0fd0175000e18882cb07760dfc002838d009204e401a80a30006019c0f34005812e243c0e78123000902f60c5847906de11ea05dc16b034902de1dd837f061a073c01580af016b04e402540af86fe079c0f480a309b60b92033c1cf05b10146188850b06f601440ed81cd00960b2c03340ad834e0e04209811101721d6414980590c56143402581a5005100be017804a815702a40ad4049809216cc412406b8156084a011c06b070a1164011400d8156220a003c0070019029e00380da8143001c0d1409f800e10f2004c009035d027600482688137001c095409180120d7a03fc009032901be00389ac80c70024456404f80122322021c009046d010600486c2806f00242664031800e05fa016c0090641009e003825c804b0024258402180120f9200ec0090905004e00880a0801f007c00780130036005401e80f701e1006e0038009010605fc00780bf002601040ba401381f6003c009803d002a02240788083017e005401e801b0b321ef40b680390ada032a00dc00702fe06f44be816d0f7a0342009c007010605fc00780bf0816022400980d104a606f2009c007010605fc00780bf081602241298007016605fc20588f7000e00240bf840b12fa12cc0b6822104e2069c00e801b042e15bc06581450aee004a00ec00702fe1ef400d80d30f92032a00dc39b034a15c40ab80371041003e007801e8033002411c834100de1c9a007c00f003200f2007c03d0a9603ec04480850002032c00d803d000e00240e8817f001e034c07a8051003a0cdc0b6822d0ada12da00dc0cb000202240418085007a052c003817f01f6034c00d816d003a03440038009020e05fc1ca86c2803b142c02881df024209c40168176803715b42a385d0803313d4227806b078a0c44027847f08ee0d540b4843b06e5003e00e83c50a16064c09481dd00ee0e62004c183000f007c00d85a7003e003c0108043001205b400d8503006202cc01f8019002a032c0008083000e040c1c7856f0aee0392010c01f0856003e00d801f001e008404180890036007c0be80bf0032034c01380ca8043006c00f800f00c602cc065801b003e009410440198036008400c80fa8043008400d81dd0209010e00d82510085008600f801b0a06008407b808901660774120812902da04cc0ce803d0072029401f875104c21fda03bc0e904f60aca00cc4ed04fa01dc00c815d0dfa04943c2837d0e9d01de00d81dd0efa04a403b402f870204340e3802e80f309e404e405b83be093c03f800a8043006c281805a8013006c28188c1069e006c007850300120082034c0b50079006e00d806380c6007a018c031069e2232031c0c1028e118c032405d80f200f2011c3b70e4a005200dc01b003d008612384c28037006c02e802102da032c0348091033a006c07d802301061e2c21f80628047067405980d104ce128c01187f70176034a048c01b08560222034c16d003613fc05980cb004a1094041842b011201a401180d280d3)) (q (ReplayFast.packedGroup 4 0xe00180690062003c0598009000600441fd841d009a00140158261012a1dba008c00f0012000c16381eb007a002443f8003077e023c0d582b7050a00ac096400f801200cc0014009800601a40b6803d006202940598003070a0efc029833901f6194406880dd075a116c01d40038006003c1438008801f004c001801f042200240d68459070a006a004c031008605b40018083003e0844068844b044e168c28d80850086004c22c80a50072034c10880d10312004449680a104c20a6443e841901c6071400c808c800700f40218031000602cc03680828007003c00180d1003e009c1418293002e116c1848008804f004c02180310072034c0c480150106009c0e48035087e03640278221041500d601381c9035a0e1439487ef02aa00d2001c00f0006007a007c043006202cc041804500da003a022c043006205b405980830816034407d88e4801f004c1c280a501ba007c007803b84f201e401d88e300f6022a01cc0390079010e05f8013810a00f400f83c5002201143d683db01ce004a019c071034a04bc0194027805606b43b782170146252200dc9bd0141000e1c28043035a011c0018027047a012c00d8086808f00a40d28157058615c40f0813b010d010e13981550085000e0898002808b01540014043818a000a020c1a90005) (q (ReplayFast.packedGroup 3 0x16401b80848003004c002800b0002020c1298043000600c4002800901a2020c225800702d9002e00a80410079002601780058062000400280430166065c001801300860014000800d114a034c1bf8009014a02cc01f82c7034a008c0978101028a0ec41db800b01a21dac1ae858080170374005400d802600140218031001a034405980fb001e034c00a81890369003e021800501f602cc041802d04c2164a006c0310086020c00487bd01a6003419c807e801b0374004800b025e00a4006400982da004c00180430062001400080b3007e03ec0fe80250dd203bc2cf85a1003a15ec0ff8020800b000c06540018002) (ReplayFast.packedGroup 0 0x7a001400083bf06fe0eb4231846500ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477938 : (runProg 6 (evenMask 217) (s2477938,get4 s2477938 0) p2477938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  intro h33 h35 h42 h43 h44 h58 h64 h91 h106 h115 h122 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u47 := (R u44 (R u43 (R u35 Z2175 35) 43) 44)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u44 (R u43 (R u42 Z2224 42) 43) 44)
  have u60 := (R u44 (R u43 (R u42 Z2226 42) 43) 44)
  have u12 := (R u44 (R u43 (R u42 Z2227 42) 43) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477938 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1450,Z2758,Z4001⟩,⟨(R u91 Z506 91),Z1570,Z2911,(R Z4111 u36 36)⟩,⟨Z840,(R Z2005 u99 99),Z3305,Z840⟩,⟨(R u71 Z1155 71),(R u121 Z2519 121),Z3827,(R u71 Z1155 71)⟩⟩,⟨⟨Z190,Z1481,Z2787,(R Z4028 u12 12)⟩,⟨Z613,Z1619,(R u57 Z3112 57),Z4149⟩,⟨Z925,(R (R Z2300 u37 37) u47 47),Z3372,Z925⟩,⟨(R u121 Z1249 121),(R Z2589 u122 122),Z3877,(R u121 Z1249 121)⟩⟩,⟨⟨(R u71 Z310 71),Z1511,Z2808,Z4054⟩,⟨(R u70 Z668 70),Z1837,(R (R Z3205 u122 122) u125 125),(R u70 Z668 70)⟩,⟨Z1001,(R u42 Z2348 42),Z3510,Z1001⟩,⟨(R Z1321 u122 122),(R u115 Z2677 115),Z3926,(R Z1321 u122 122)⟩⟩,⟨⟨(R u65 Z403 65),Z1534,Z2847,Z4089⟩,⟨Z735,(R u70 Z1938 70),(R (R Z3260 u123 123) u125 125),Z735⟩,⟨(R u70 Z1089 70),(R Z2430 u107 107),Z3696,(R u70 Z1089 70)⟩,⟨(R u91 Z1408 91),Z2704,(R Z3974 u60 60),(R u91 Z1408 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1457,Z2762,(R Z4010 u60 60)⟩,⟨Z559,Z1575,(R u121 Z2944 121),Z4135⟩,⟨Z875,Z2042,Z3309,Z875⟩,⟨Z1181,(R u121 Z2532 121),Z3833,Z1181⟩⟩,⟨⟨(R u6 Z261 6),Z1486,Z2792,Z4032⟩,⟨Z622,Z1626,(R u57 Z3122 57),Z4158⟩,⟨(R u115 (R u91 Z933 91) 115),Z2317,Z3380,(R u115 (R u91 Z933 91) 115)⟩,⟨(R u121 (R u91 Z1257 91) 121),(R u115 Z2627 115),Z3882,(R u121 (R u91 Z1257 91) 121)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1516,Z2834,Z4059⟩,⟨(R u70 Z677 70),(R Z1848 u99 99),(R (R Z3209 u122 122) u125 125),(R u70 Z677 70)⟩,⟨Z1032,Z2363,Z3564,Z1032⟩,⟨(R (R u91 Z1371 91) u123 123),(R u115 Z2681 115),Z3936,(R (R u91 Z1371 91) u123 123)⟩⟩,⟨⟨(R u65 Z412 65),Z1543,Z2859,Z4095⟩,⟨Z775,(R u70 Z1946 70),Z3292,Z775⟩,⟨(R u70 Z1099 70),Z2465,Z3737,(R u70 Z1099 70)⟩,⟨Z1412,Z2729,(R Z3980 u12 12),Z1412⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1465,Z2768,(R Z4016 u12 12)⟩,⟨(R Z578 u108 108),Z1584,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4139⟩,⟨Z884,Z2054,Z3315,Z884⟩,⟨Z1204,(R (R Z2564 u34 34) u49 49),Z3854,Z1204⟩⟩,⟨⟨(R u70 Z278 70),Z1491,Z2797,(R Z4040 u48 48)⟩,⟨(R u6 Z635 6),Z1637,(R (R Z3179 u58 58) u64 64),(R Z4162 u60 60)⟩,⟨(R u115 (R u91 Z942 91) 115),(R Z2326 u125 125),Z3388,(R u115 (R u91 Z942 91) 115)⟩,⟨Z1269,(R (R u115 (R Z2644 u99 99) 115) u123 123),Z3902,Z1269⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1520,(R u115 Z2838 115),Z4077⟩,⟨(R u71 Z714 71),Z1881,(R (R Z3234 u47 47) u64 64),(R u71 Z714 71)⟩,⟨Z1041,(R Z2381 u106 106),Z3596,Z1041⟩,⟨Z1375,Z2685,Z3948,Z1375⟩⟩,⟨⟨(R (R (R Z442 u2 2) u9 9) u12 12),(R u91 Z1561 91),(R Z2884 u64 64),Z4100⟩,⟨Z787,(R u70 Z1951 70),Z3296,Z787⟩,⟨(R u7 Z1130 7),Z2476,Z3776,(R u7 Z1130 7)⟩,⟨Z1417,(R Z2747 u125 125),Z3984,Z1417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1477 u125 125),Z2783,(R Z4023 u12 12)⟩,⟨Z596,(R Z1611 u64 64),(R (R Z3104 u108 108) u122 122),(R (R Z4144 u48 48) u60 60)⟩,⟨Z895,(R (R (R Z2112 u97 97) u106 106) u107 107),Z3335,Z895⟩,⟨Z1213,Z2579,Z3873,Z1213⟩⟩,⟨⟨(R u7 Z286 7),Z1500,Z2803,Z4046⟩,⟨(R u6 Z651 6),(R (R Z1741 u97 97) u106 106),Z3198,(R Z4166 u60 60)⟩,⟨Z974,(R u42 Z2335 42),Z3469,Z974⟩,⟨(R Z1317 u122 122),Z2660,Z3912,(R Z1317 u122 122)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1526,(R u115 Z2843 115),Z4085⟩,⟨(R u71 Z727 71),(R (R Z1901 u69 69) u97 97),Z3247,(R u71 Z727 71)⟩,⟨(R Z1051 u69 69),Z2416,Z3616,(R Z1051 u69 69)⟩,⟨(R u91 Z1404 91),Z2691,(R Z3964 u48 48),(R u91 Z1404 91)⟩⟩,⟨⟨Z459,(R u91 Z1565 91),Z2907,(R Z4106 u36 36)⟩,⟨(R u65 Z830 65),(R u71 Z1994 71),Z3301,(R u65 Z830 65)⟩,⟨(R u71 Z1148 71),Z2485,Z3803,(R u71 Z1148 71)⟩,⟨Z1427,(R Z2752 u125 125),(R Z3992 u36 36),Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1451,Z2759,Z4005⟩,⟨(R u91 Z512 91),(R u91 Z1571 91),(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58),(R Z4112 u36 36)⟩,⟨Z845,Z2011,Z3306,Z845⟩,⟨(R u71 Z1156 71),(R u121 Z2523 121),Z3828,(R u71 Z1156 71)⟩⟩,⟨⟨(R u6 Z255 6),Z1482,Z2788,(R (R Z4029 u12 12) u60 60)⟩,⟨Z616,Z1620,(R u57 Z3116 57),(R Z4150 u60 60)⟩,⟨(R u115 Z928 115),Z2309,Z3373,(R u115 Z928 115)⟩,⟨(R u121 Z1251 121),(R Z2591 u122 122),Z3879,(R u121 Z1251 121)⟩⟩,⟨⟨(R u71 Z311 71),Z1512,Z2815,(R Z4055 u48 48)⟩,⟨(R u70 Z673 70),Z1841,(R (R Z3206 u122 122) u125 125),(R u70 Z673 70)⟩,⟨Z1002,Z2357,Z3512,Z1002⟩,⟨(R u91 Z1353 91),(R u115 Z2678 115),Z3930,(R u91 Z1353 91)⟩⟩,⟨⟨(R u65 Z405 65),Z1536,(R u115 Z2849 115),(R Z4090 u36 36)⟩,⟨Z739,(R u70 Z1940 70),(R Z3261 u125 125),Z739⟩,⟨(R u70 Z1091 70),(R Z2433 u107 107),Z3710,(R u70 Z1091 70)⟩,⟨(R u91 Z1409 91),(R (R Z2721 u37 37) u49 49),Z3976,(R u91 Z1409 91)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z1459,Z2764,Z4011⟩,⟨(R Z575 u108 108),Z1576,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4136⟩,⟨Z876,Z2043,Z3310,Z876⟩,⟨Z1193,Z2541,Z3835,Z1193⟩⟩,⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z1487,Z2793,Z4035⟩,⟨Z625,Z1632,(R u57 Z3123 57),(R Z4159 u60 60)⟩,⟨(R u91 Z935 91),Z2320,Z3382,(R u91 Z935 91)⟩,⟨(R u121 (R u91 Z1258 91) 121),(R u115 Z2633 115),Z3883,(R u121 (R u91 Z1258 91) 121)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1517,Z2835,(R Z4060 u60 60)⟩,⟨(R u70 Z679 70),(R (R Z1849 u99 99) u108 108),Z3211,(R u70 Z679 70)⟩,⟨Z1034,Z2365,Z3566,Z1034⟩,⟨(R (R u91 Z1372 91) u123 123),(R u115 Z2682 115),Z3938,(R (R u91 Z1372 91) u123 123)⟩⟩,⟨⟨Z417,Z1544,(R Z2881 u64 64),Z4097⟩,⟨Z781,(R u70 Z1947 70),Z3293,Z781⟩,⟨(R u70 Z1100 70),Z2469,Z3741,(R u70 Z1100 70)⟩,⟨Z1413,Z2730,Z3981,Z1413⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1468,Z2780,(R Z4018 u12 12)⟩,⟨(R Z579 u108 108),Z1587,(R (R Z3100 u122 122) u123 123),(R Z4140 u48 48)⟩,⟨Z889,Z2061,Z3316,Z889⟩,⟨Z1207,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3861,Z1207⟩⟩,⟨⟨(R u70 Z279 70),Z1494,Z2800,Z4043⟩,⟨(R u6 Z638 6),Z1638,(R (R Z3180 u58 58) u64 64),Z4163⟩,⟨Z951,(R Z2327 u125 125),Z3415,Z951⟩,⟨(R Z1291 u58 58),(R (R u115 (R Z2645 u99 99) 115) u123 123),(R Z3904 u12 12),(R Z1291 u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1522,(R u115 Z2839 115),(R Z4078 u36 36)⟩,⟨(R u71 Z721 71),Z1886,(R Z3237 u47 47),(R u71 Z721 71)⟩,⟨Z1043,Z2410,Z3613,Z1043⟩,⟨Z1386,Z2687,Z3952,Z1386⟩⟩,⟨⟨Z448,Z1562,(R Z2885 u64 64),Z4101⟩,⟨(R u65 Z821 65),Z1952,Z3297,(R u65 Z821 65)⟩,⟨(R u71 Z1139 71),(R Z2482 u108 108),Z3778,(R u71 Z1139 71)⟩,⟨Z1419,(R Z2748 u125 125),Z3987,Z1419⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u12 12) u36 36),(R Z1478 u125 125),Z2784,(R (R Z4024 u12 12) u48 48)⟩,⟨(R (R Z602 u5 5) u9 9),(R Z1612 u64 64),(R u57 Z3106 57),(R Z4145 u48 48)⟩,⟨Z897,(R (R u42 (R (R Z2142 u34 34) u41 41) 42) u58 58),Z3339,Z897⟩,⟨Z1216,Z2583,Z3874,Z1216⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z1508,Z2804,Z4047⟩,⟨(R u70 Z661 70),(R (R Z1743 u97 97) u106 106),Z3199,Z4167⟩,⟨Z976,Z2337,Z3472,Z976⟩,⟨(R Z1318 u122 122),(R u115 Z2674 115),Z3914,(R Z1318 u122 122)⟩⟩,⟨⟨(R u65 Z396 65),Z1528,(R u115 Z2844 115),Z4086⟩,⟨(R u71 Z729 71),(R u6 Z1921 6),Z3257,(R u71 Z729 71)⟩,⟨(R Z1053 u69 69),Z2418,Z3617,(R Z1053 u69 69)⟩,⟨(R u91 Z1405 91),Z2692,Z3966,(R u91 Z1405 91)⟩⟩,⟨⟨(R Z469 u106 106),(R u91 Z1566 91),Z2908,(R Z4108 u36 36)⟩,⟨(R u65 Z832 65),(R u71 Z1999 71),Z3302,(R u65 Z832 65)⟩,⟨(R u71 Z1150 71),(R Z2486 u108 108),Z3806,(R u71 Z1150 71)⟩,⟨Z1428,Z2753,Z3997,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1452,Z2760,Z4007⟩,⟨(R Z522 u107 107),(R u91 Z1572 91),(R u121 Z2942 121),(R Z4132 u48 48)⟩,⟨Z856,(R (R (R Z2033 u36 36) u39 39) u48 48),Z3307,Z856⟩,⟨Z1158,(R u121 (R u115 Z2525 115) 121),Z3829,Z1158⟩⟩,⟨⟨(R u6 Z256 6),Z1484,Z2790,(R Z4030 u12 12)⟩,⟨Z618,Z1623,(R u57 Z3117 57),Z4151⟩,⟨(R u91 Z929 91),Z2311,Z3375,(R u91 Z929 91)⟩,⟨(R u121 Z1252 121),(R Z2592 u122 122),Z3880,(R u121 Z1252 121)⟩⟩,⟨⟨(R u71 Z312 71),Z1513,Z2821,Z4056⟩,⟨(R u70 Z674 70),(R (R Z1846 u99 99) u108 108),(R (R Z3207 u122 122) u125 125),(R u70 Z674 70)⟩,⟨Z1004,Z2358,Z3519,Z1004⟩,⟨(R u91 Z1365 91),(R u115 Z2679 115),Z3932,(R u91 Z1365 91)⟩⟩,⟨⟨(R u65 Z409 65),Z1537,(R u115 Z2850 115),Z4093⟩,⟨(R (R Z761 u12 12) u48 48),(R u70 Z1941 70),(R (R Z3263 u123 123) u125 125),(R (R Z761 u12 12) u48 48)⟩,⟨(R u70 Z1093 70),Z2463,Z3733,(R u70 Z1093 70)⟩,⟨(R u91 Z1410 91),(R Z2722 u49 49),Z3978,(R u91 Z1410 91)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1460,Z2766,Z4013⟩,⟨(R Z576 u108 108),(R u91 Z1578 91),(R u57 (R u43 Z3011 43) 57),(R Z4137 u60 60)⟩,⟨Z878,Z2045,Z3312,Z878⟩,⟨Z1196,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3837,Z1196⟩⟩,⟨⟨(R u70 Z273 70),Z1488,Z2794,(R Z4036 u36 36)⟩,⟨(R Z627 u69 69),Z1635,(R u57 Z3124 57),Z4160⟩,⟨(R u115 Z937 115),(R Z2323 u125 125),Z3384,(R u115 Z937 115)⟩,⟨(R u121 Z1260 121),(R (R u115 (R Z2641 u99 99) 115) u123 123),Z3884,(R u121 Z1260 121)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1518,Z2836,Z4061⟩,⟨Z682,(R (R Z1850 u99 99) u108 108),(R (R Z3232 u47 47) u64 64),Z682⟩,⟨Z1035,Z2369,Z3589,Z1035⟩,⟨(R (R u91 Z1373 91) u123 123),(R u115 Z2683 115),(R Z3944 u12 12),(R (R u91 Z1373 91) u123 123)⟩⟩,⟨⟨Z421,Z1549,Z2882,Z4098⟩,⟨Z784,(R u70 Z1949 70),Z3294,Z784⟩,⟨(R u70 Z1102 70),Z2470,Z3756,(R u70 Z1102 70)⟩,⟨Z1414,Z2733,Z3982,Z1414⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1471,Z2781,(R Z4019 u12 12)⟩,⟨Z580,(R Z1609 u64 64),(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z4142 u48 48)⟩,⟨Z892,Z2062,Z3320,Z892⟩,⟨Z1210,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3866,Z1210⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1497,Z2801,Z4044⟩,⟨(R u6 Z642 6),Z1639,(R (R Z3181 u58 58) u64 64),Z4164⟩,⟨Z972,(R Z2328 u125 125),Z3443,Z972⟩,⟨(R Z1292 u58 58),(R (R u115 (R Z2646 u99 99) 115) u123 123),Z3906,(R Z1292 u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1523,Z2840,Z4081⟩,⟨(R u71 Z723 71),Z1892,Z3245,(R u71 Z723 71)⟩,⟨Z1045,Z2411,Z3614,Z1045⟩,⟨(R u91 Z1402 91),Z2689,Z3954,(R u91 Z1402 91)⟩⟩,⟨⟨Z450,Z1563,Z2888,(R Z4104 u36 36)⟩,⟨(R u65 Z824 65),(R u71 Z1988 71),Z3298,(R u65 Z824 65)⟩,⟨(R u71 Z1144 71),(R Z2483 u108 108),Z3780,(R u71 Z1144 71)⟩,⟨Z1420,(R Z2750 u125 125),Z3989,Z1420⟩⟩⟩,⟨⟨⟨Z187,(R Z1479 u125 125),Z2785,(R Z4025 u12 12)⟩,⟨Z610,(R Z1613 u64 64),(R u57 Z3110 57),(R Z4146 u48 48)⟩,⟨Z898,Z2276,Z3341,Z898⟩,⟨(R u57 Z1223 57),Z2586,Z3875,(R u57 Z1223 57)⟩⟩,⟨⟨(R u71 Z308 71),Z1509,Z2805,Z4049⟩,⟨(R u70 Z664 70),(R (R Z1744 u97 97) u106 106),Z3200,(R u70 Z664 70)⟩,⟨Z977,Z2339,Z3505,Z977⟩,⟨(R Z1319 u122 122),(R u115 Z2675 115),(R Z3916 u36 36),(R Z1319 u122 122)⟩⟩,⟨⟨(R u65 Z399 65),Z1532,(R u115 Z2845 115),(R Z4087 u60 60)⟩,⟨(R u71 Z730 71),(R u6 Z1925 6),(R (R Z3258 u123 123) u125 125),(R u71 Z730 71)⟩,⟨(R Z1054 u69 69),Z2422,Z3619,(R Z1054 u69 69)⟩,⟨(R u91 Z1406 91),Z2693,Z3970,(R u91 Z1406 91)⟩⟩,⟨⟨(R Z471 u106 106),(R u91 Z1567 91),Z2909,(R Z4109 u36 36)⟩,⟨(R u65 Z835 65),(R u71 Z2000 71),Z3303,(R u65 Z835 65)⟩,⟨(R u71 Z1152 71),(R Z2487 u108 108),Z3823,(R u71 Z1152 71)⟩,⟨Z1433,Z2754,(R Z3999 u48 48),Z1433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1453,Z2761,(R Z4009 u60 60)⟩,⟨Z554,(R u91 Z1573 91),(R u121 Z2943 121),Z4133⟩,⟨Z860,Z2039,Z3308,Z860⟩,⟨Z1172,(R u121 (R u115 Z2529 115) 121),Z3830,Z1172⟩⟩,⟨⟨(R u6 Z257 6),Z1485,Z2791,(R Z4031 u12 12)⟩,⟨Z619,Z1624,(R u57 Z3118 57),Z4152⟩,⟨(R u115 Z931 115),Z2315,Z3376,(R u115 Z931 115)⟩,⟨(R u121 (R u91 Z1255 91) 121),(R u115 Z2624 115),Z3881,(R u121 (R u91 Z1255 91) 121)⟩⟩,⟨⟨(R u71 Z313 71),Z1514,(R u115 Z2833 115),Z4058⟩,⟨(R u70 Z676 70),(R (R Z1847 u99 99) u108 108),(R Z3208 u125 125),(R u70 Z676 70)⟩,⟨(R (R Z1027 u5 5) u17 17),Z2359,Z3563,(R (R Z1027 u5 5) u17 17)⟩,⟨(R (R u91 Z1370 91) u123 123),(R u115 Z2680 115),(R Z3934 u60 60),(R (R u91 Z1370 91) u123 123)⟩⟩,⟨⟨(R u65 Z411 65),Z1538,Z2856,(R Z4094 u48 48)⟩,⟨Z772,(R u70 Z1944 70),Z3291,Z772⟩,⟨(R u70 Z1095 70),Z2464,Z3735,(R u70 Z1095 70)⟩,⟨(R u91 Z1411 91),(R (R Z2723 u37 37) u49 49),(R Z3979 u12 12),(R u91 Z1411 91)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1462,Z2767,(R Z4015 u12 12)⟩,⟨(R Z577 u108 108),(R u91 Z1579 91),Z3096,Z4138⟩,⟨Z880,Z2051,Z3314,Z880⟩,⟨Z1198,(R (R Z2563 u49 49) u58 58),Z3839,Z1198⟩⟩,⟨⟨(R u70 Z277 70),Z1490,Z2796,Z4039⟩,⟨(R Z628 u69 69),Z1636,Z3158,Z4161⟩,⟨(R u115 (R u91 Z939 91) 115),(R Z2325 u125 125),Z3386,(R u115 (R u91 Z939 91) 115)⟩,⟨(R u121 Z1261 121),(R (R u115 Z2642 115) u123 123),Z3886,(R u121 Z1261 121)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1519,(R u115 Z2837 115),Z4062⟩,⟨(R u7 Z688 7),Z1880,(R Z3233 u64 64),(R u7 Z688 7)⟩,⟨Z1039,Z2371,Z3591,Z1039⟩,⟨(R (R u91 Z1374 91) u123 123),Z2684,Z3946,(R (R u91 Z1374 91) u123 123)⟩⟩,⟨⟨(R u42 Z440 42),Z1550,(R Z2883 u64 64),(R Z4099 u60 60)⟩,⟨Z786,(R u70 Z1950 70),Z3295,Z786⟩,⟨(R u70 Z1103 70),Z2475,Z3775,(R u70 Z1103 70)⟩,⟨Z1416,Z2742,Z3983,Z1416⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1476 u125 125),Z2782,(R (R Z4020 u12 12) u36 36)⟩,⟨Z590,(R Z1610 u64 64),(R (R (R Z3102 u108 108) u122 122) u123 123),(R Z4143 u48 48)⟩,⟨Z894,(R u121 Z2109 121),Z3333,Z894⟩,⟨Z1212,Z2570,Z3868,Z1212⟩⟩,⟨⟨(R u7 Z285 7),Z1499,Z2802,(R Z4045 u60 60)⟩,⟨(R u6 Z647 6),Z1731,(R Z3183 u58 58),(R Z4165 u60 60)⟩,⟨Z973,Z2329,Z3446,Z973⟩,⟨(R Z1294 u58 58),Z2647,Z3908,(R Z1294 u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1525,Z2841,(R Z4082 u48 48)⟩,⟨(R u71 Z726 71),(R (R Z1900 u69 69) u97 97),Z3246,(R u71 Z726 71)⟩,⟨Z1048,Z2412,Z3615,Z1048⟩,⟨(R u91 Z1403 91),Z2690,(R Z3956 u36 36),(R u91 Z1403 91)⟩⟩,⟨⟨Z453,Z1564,Z2906,(R (R Z4105 u36 36) u48 48)⟩,⟨(R u65 Z828 65),(R u71 Z1993 71),Z3300,(R u65 Z828 65)⟩,⟨(R u71 Z1146 71),(R Z2484 u108 108),Z3801,(R u71 Z1146 71)⟩,⟨Z1421,(R Z2751 u125 125),(R Z3991 u36 36),Z1421⟩⟩⟩,⟨⟨⟨Z188,(R Z1480 u125 125),Z2786,(R Z4027 u12 12)⟩,⟨Z612,Z1616,(R u57 Z3111 57),Z4148⟩,⟨(R (R (R (R Z924 u3 3) u17 17) u27 27) u51 51),(R (R (R Z2297 u37 37) u41 41) u47 47),Z3351,(R (R (R (R Z924 u3 3) u17 17) u27 27) u51 51)⟩,⟨(R u121 (R u91 Z1246 91) 121),(R Z2588 u122 122),Z3876,(R u121 (R u91 Z1246 91) 121)⟩⟩,⟨⟨(R u71 Z309 71),Z1510,Z2806,Z4050⟩,⟨(R u70 Z667 70),(R Z1745 u106 106),Z3204,(R u70 Z667 70)⟩,⟨Z990,(R u42 Z2346 42),Z3509,Z990⟩,⟨(R Z1320 u122 122),(R u115 Z2676 115),(R Z3924 u48 48),(R Z1320 u122 122)⟩⟩,⟨⟨(R u65 Z402 65),Z1533,Z2846,Z4088⟩,⟨(R u71 Z732 71),(R u70 Z1935 70),(R (R Z3259 u123 123) u125 125),(R u71 Z732 71)⟩,⟨(R u70 Z1086 70),Z2424,Z3620,(R u70 Z1086 70)⟩,⟨(R u91 Z1407 91),Z2700,Z3972,(R u91 Z1407 91)⟩⟩,⟨⟨(R u91 Z503 91),Z1569,Z2910,(R (R Z4110 u36 36) u60 60)⟩,⟨(R u65 Z837 65),(R u71 Z2004 71),Z3304,(R u65 Z837 65)⟩,⟨(R u71 Z1153 71),(R u121 (R u115 Z2516 115) 121),Z3826,(R u71 Z1153 71)⟩,⟨Z1439,Z2755,(R Z4000 u48 48),Z1439⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477938 ok2477938)
