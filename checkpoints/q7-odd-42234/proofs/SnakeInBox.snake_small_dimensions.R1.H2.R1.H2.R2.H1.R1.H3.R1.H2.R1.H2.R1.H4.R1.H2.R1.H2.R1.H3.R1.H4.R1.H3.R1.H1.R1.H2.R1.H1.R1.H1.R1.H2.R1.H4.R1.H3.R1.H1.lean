import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131407411994799) (lf 286725) (lf 286725)) (node (lf 1008894837687255184) (lf 3440993) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 851282596235411612) (lf 16644784218) (lf 851282596235411612) (lf 851282596235411612)) (lf 12765696389844770185290)) (node (node (lf 1302663) (lf 17114718431) (lf 1302663) (lf 1302663)) (node (lf 57727649128485) (lf 1187845) (lf 57727649128485) (lf 57727649128485)) (lf 14295802051) (lf 140202833862875)) (node (node (lf 47832447049751) (lf 3473689) (lf 47832447049751) (lf 47832447049751)) (node (lf 11745452199) (lf 16107233392) (lf 11745452199) (lf 11745452199)) (lf 1679437) (lf 130307497435301)) (node (node (lf 981871590655615122) (lf 3211577) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954168982) (lf 16107044904) (lf 104465954168982) (lf 104465954168982)) (lf 1794243) (lf 130857723322538))) (node (node (node (lf 73733) (lf 62129454063665) (lf 73733) (lf 73733)) (node (lf 29139809902627) (lf 3539303) (lf 29139809902627) (lf 29139809902627)) (node (lf 69823216672815) (lf 128658296356966) (lf 69823216672815) (lf 69823216672815)) (lf 53332555817037)) (node (node (lf 1204243) (lf 138555110064352) (lf 1204243) (lf 1204243)) (node (lf 58827831861283) (lf 14362386518) (lf 58827831861283) (lf 58827831861283)) (lf 15503777987) (lf 9371950412022486253726)) (node (node (lf 1253401) (lf 3178785) (lf 1253401) (lf 1253401)) (node (lf 91882494582086001678942224) (lf 12483436602) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14027432133) (lf 128108608413863)) (node (node (lf 10537361557) (lf 3547567) (lf 10537361557) (lf 10537361557)) (node (lf 101717107974297) (lf 139650057355316) (lf 101717107974297) (lf 101717107974297)) (lf 14832804037) (lf 139104396091627))) (node (node (node (lf 1630343) (lf 1007715) (lf 1630343) (lf 1630343)) (node (lf 810742502000967812) (lf 3375473) (lf 810742502000967812) (lf 810742502000967812)) (lf 4228358177) (lf 139103053766813)) (node (node (lf 46730922074131) (lf 3178761) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703019) (lf 2064517) (lf 3288703019) (lf 3288703019)) (lf 15638077637) (lf 12986944727638820388896)) (node (node (lf 101715094446217) (lf 3424553) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339638579221) (lf 16107315312) (lf 31339638579221) (lf 31339638579221)) (lf 7449731143) (lf 136904835916005)) (node (node (lf 6375596059) (lf 3260747) (lf 6375596059) (lf 6375596059)) (node (lf 34638576115739) (lf 123157785346106) (lf 34638576115739) (lf 34638576115739)) (lf 14564384919) (lf 9298240007368016167084))) (node (node (node (lf 1679505) (lf 8255266875) (lf 1679505) (lf 1679505)) (node (lf 88859811120685952352403462) (lf 3187075) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6644392003) (lf 53332690034767)) (node (node (lf 117110136316053) (lf 3326223) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906349229) (lf 12483354682) (lf 15906349229) (lf 15906349229)) (lf 12175256455500821782594) (lf 7181459491)) (node (node (lf 50029859659795) (lf 3522863) (lf 50029859659795) (lf 50029859659795)) (node (lf 103366442524820) (lf 126454038577176) (lf 103366442524820) (lf 103366442524820)) (lf 12396644407632502292496) (lf 59930564976683)) (node (node (lf 2214846493) (lf 3408215) (lf 2214846493) (lf 2214846493)) (node (lf 1548349) (lf 16913170516) (lf 1548349) (lf 1548349)) (lf 136903762043033) (lf 61030076833839)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773452463) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644080675) (lf 3539297) (lf 6644080675) (lf 6644080675)) (node (lf 1135011022027194524) (lf 126458870415456) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 12765696388745191309338)) (node (node (lf 1695903) (lf 17114833145) (lf 1695903) (lf 1695903)) (node (lf 89464347790445215167578120) (lf 10201636888) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 15369609413) (lf 122610245099727)) (node (node (lf 87421443301523) (lf 3195163) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 2064519) (lf 16040452263) (lf 16040452263)) (lf 7315497035) (lf 129757741613220)) (node (node (lf 2214830107) (lf 3506491) (lf 2214830107) (lf 2214830107)) (node (lf 1515577) (lf 100067638165556) (lf 1515577) (lf 1515577)) (lf 51133264076821) (lf 1941613))) (node (node (node (lf 1122437) (lf 13577312605488510795824) (lf 1122437) (lf 1122437)) (node (lf 55528894275619) (lf 3359083) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015911309471) (lf 139653412798566) (lf 105015911309471) (lf 105015911309471)) (lf 53332555767885)) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 129204361732267) (lf 15033475168) (lf 129204361732267) (lf 129204361732267)) (lf 127007486173379) (lf 53332690018385)) (node (node (lf 48930482233353) (lf 3391779) (lf 48930482233353) (lf 48930482233353)) (node (lf 3691421747) (lf 14362484822) (lf 3691421747) (lf 3691421747)) (lf 15906480325) (lf 127558852591782)) (node (node (lf 12684894365) (lf 3178821) (lf 12684894365) (lf 12684894365)) (node (lf 101717040857240) (lf 119858981978166) (lf 101717040857240) (lf 101717040857240)) (lf 121510330671253) (lf 130307900350669))) (node (node (node (lf 684626317392527492) (lf 7852564565) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1368103) (lf 3482023) (lf 1368103) (lf 1368103)) (lf 11806195463340117327904) (lf 139103322218701)) (node (node (lf 29139004497941) (lf 3326217) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703013) (lf 1187847) (lf 3288703013) (lf 3288703013)) (lf 1044953874766020804) (lf 15101305041)) (node (node (lf 7969714099905612644488) (lf 3162411) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 64325524299813) (lf 2064529) (lf 64325524299813) (lf 64325524299813)) (lf 14966989007) (lf 16712016103)) (node (node (lf 10805829787) (lf 3178833) (lf 10805829787) (lf 10805829787)) (node (lf 94905178115550791936065562) (lf 131953878499386) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 999917878962077846) (lf 1957999))) (node (node (node (lf 1679517) (lf 16980484285) (lf 1679517) (lf 1679517)) (node (lf 127005875364007) (lf 3416479) (lf 127005875364007) (lf 127005875364007)) (lf 1614019) (lf 69825498701911)) (node (node (lf 7822230218758660702340) (lf 3178773) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719399) (lf 14362402902) (lf 3288719399) (lf 3288719399)) (lf 120410416455883) (lf 59930430971973)) (node (node (lf 10404368998033204142098) (lf 3375413) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772796951) (lf 16912678936) (lf 31339772796951) (lf 31339772796951)) (lf 16174948559) (lf 58830516477995)) (node (node (lf 6509830175) (lf 3539287) (lf 6509830175) (lf 6509830175)) (node (lf 33539064504365) (lf 125358687682646) (lf 33539064504365) (lf 33539064504365)) (lf 16711885013) (lf 69826438291503)))) (node (node (node (node (lf 1204359) (lf 9372026984762365821102) (lf 1204359) (lf 1204359)) (node (lf 3422904355) (lf 3457381) (lf 3422904355) (lf 3422904355)) (node (lf 4228341791) (lf 16913268832) (lf 4228341791) (lf 4228341791)) (lf 14832853147)) (node (node (lf 139273) (lf 17114800353) (lf 139273) (lf 139273)) (node (lf 1400875) (lf 12080685108) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 140202699612319)) (node (node (lf 118209782161559) (lf 3440925) (lf 118209782161559) (lf 118209782161559)) (node (lf 26941189365801) (lf 10201735192) (lf 26941189365801) (lf 26941189365801)) (lf 6241755205) (lf 61029808136231)) (node (node (lf 2214830101) (lf 3309887) (lf 2214830101) (lf 2214830101)) (node (lf 3825655849) (lf 119858847760436) (lf 3825655849) (lf 3825655849)) (lf 12544308438262711230532) (lf 59930565189709))) (node (node (node (lf 1105927) (lf 132507192107217) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 3506539) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551833775) (lf 139653681234026) (lf 140200551833775) (lf 140200551833775)) (lf 123709890978005)) (node (node (lf 10134659219) (lf 3326211) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 15436128358) (lf 102816082649251) (lf 102816082649251)) (lf 14027382981) (lf 53332555800609)) (node (node (lf 84628054252200188107194376) (lf 3227941) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3959873587) (lf 15033573472) (lf 3959873587) (lf 3959873587)) (lf 5436465227) (lf 62129454243941)) (node (node (lf 8117414157133615939732) (lf 3342661) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1531963) (lf 128655075131446) (lf 1531963) (lf 1531963)) (lf 52232775720983) (lf 139104396091621))) (node (node (node (lf 368645) (lf 16712016057) (lf 368645) (lf 368645)) (node (lf 56628003282983) (lf 3391859) (lf 56628003282983) (lf 56628003282983)) (lf 1441185969377509408) (lf 9298167940976811344076)) (node (node (lf 83417800140907063963435012) (lf 3260685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315365933) (lf 10201653272) (lf 7315365933) (lf 7315365933)) (lf 1044953874766020744) (lf 6913040483)) (node (node (lf 7969822190145161560200) (lf 3309867) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 93091568007182266614972436) (lf 98966247473176) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 16040714443) (lf 16712081641)) (node (node (lf 10671579287) (lf 3342673) (lf 10671579287) (lf 10671579287)) (node (lf 103916399583387) (lf 117661971955796) (lf 103916399583387) (lf 103916399583387)) (lf 53332287348761) (lf 62129856929839))) (node (node (node (lf 385041) (lf 2089087) (lf 385041) (lf 385041)) (node (lf 1035927981531652230) (lf 3441023) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1613893) (lf 52232909938767)) (node (node (lf 30238247673875) (lf 3326229) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228243499) (lf 15033491552) (lf 4228243499) (lf 4228243499)) (lf 129207314784459) (lf 107598678076773038304280612)) (node (node (lf 102815008792731) (lf 3506485) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437233557518980268054) (lf 12482723880) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8855446076609906966672) (lf 109412288176133265261412394)) (node (node (lf 87046200935750735069642768) (lf 3473755) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11658617006051033448476) (lf 16644751446) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 15101272217) (lf 132507192090831)))) (node (node (node (node (lf 1597587) (lf 62129856946225) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 3408231) (lf 11476967587) (lf 11476967587)) (node (lf 8523341879) (lf 131956697071716) (lf 8523341879) (lf 8523341879)) (lf 14698504347)) (node (node (lf 1187977) (lf 16712081633) (lf 1187977) (lf 1187977)) (node (lf 58826892337187) (lf 12483338298) (lf 58826892337187) (lf 58826892337187)) (lf 56630687948871) (lf 8265145767599913156766)) (node (node (lf 6715326495144419672198) (lf 3408159) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3288703017) (lf 12080783412) (lf 3288703017) (lf 3288703017)) (lf 14027432139) (lf 13208337187768711561254)) (node (node (lf 6241361941) (lf 3440961) (lf 6241361941) (lf 6241361941)) (node (lf 3825639449) (lf 128654940913716) (lf 3825639449) (lf 3825639449)) (lf 12544308438262509764628) (lf 13429734148749316948012))) (node (node (node (lf 581639) (lf 8892402629997261095088) (lf 581639) (lf 581639)) (node (lf 99517413499043) (lf 3309933) (lf 99517413499043) (lf 99517413499043)) (node (lf 1144019321196298398) (lf 2064632) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 121510733455565)) (node (node (lf 1237139) (lf 3482023) (lf 1237139) (lf 1237139)) (node (lf 837765199746654370) (lf 16107217008) (lf 837765199746654370) (lf 837765199746654370)) (lf 14564335815) (lf 106389051217826615441096736)) (node (node (lf 119307280507029) (lf 3227943) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959840787) (lf 15436226662) (lf 3959840787) (lf 3959840787)) (lf 5302214727) (lf 1621353597059760168)) (node (node (lf 4228128799) (lf 3342663) (lf 4228128799) (lf 4228128799)) (node (lf 33539064487979) (lf 139650191573046) (lf 33539064487979) (lf 33539064487979)) (lf 1540282755513507862) (lf 139104396091565))) (node (node (node (lf 630829) (lf 8523833451) (lf 630829) (lf 630829)) (node (lf 56628540137507) (lf 3539315) (lf 56628540137507) (lf 56628540137507)) (lf 5033730115) (lf 9298154428528259072156)) (node (node (lf 99516339626131) (lf 3211535) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218155) (lf 12080701492) (lf 15906218155) (lf 15906218155)) (lf 58829979623499) (lf 7181492323)) (node (node (lf 32437539397651) (lf 3457325) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916265447573) (lf 117657945423896) (lf 103916265447573) (lf 103916265447573)) (lf 8781650092566125297862) (lf 67627415085163)) (node (node (lf 14966579351) (lf 3473749) (lf 14966579351) (lf 14966579351)) (node (lf 104466222637210) (lf 126458065109076) (lf 104466222637210) (lf 104466222637210)) (lf 15101272279) (lf 69826572574799))) (node (node (node (lf 9961593105864873607174) (lf 1720444884831944766) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57727112241189) (lf 57349) (lf 57727112241189) (lf 57727112241189)) (lf 55531042086981) (lf 69825364451359)) (node (node (lf 47832447000599) (lf 3277079) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449600047) (lf 15436144742) (lf 7449600047) (lf 7449600047)) (lf 981897982156300482) (lf 107598678076773038304034852)) (node (node (lf 102815008776339) (lf 3424567) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091735) (lf 15033172008) (lf 105015777091735) (lf 105015777091735)) (lf 1745043) (lf 131407546245291)) (node (node (lf 123705863938201) (lf 3342685) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021037) (lf 125358956118106) (lf 139100906021037) (lf 139100906021037)) (lf 1794139) (lf 132507192058031))))) (node (node (node (node (node (lf 286739) (lf 140203773485263) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 3473761) (lf 1335331) (lf 1335331)) (node (lf 1135011022429913260) (lf 16913219674) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 12765570287955624935450)) (node (node (lf 1433735) (lf 17114718399) (lf 1433735) (lf 1433735)) (node (lf 57727112224777) (lf 1089553) (lf 57727112224777) (lf 57727112224777)) (lf 15369543875) (lf 123710025195679)) (node (node (lf 84022336846697872777953286) (lf 3490073) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 2031623) (lf 12819226795) (lf 12819226795)) (lf 5436448843) (lf 129757943210180)) (node (node (lf 981886983818403986) (lf 3359035) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101167352037526) (lf 2031656) (lf 101167352037526) (lf 101167352037526)) (lf 1794195) (lf 1071986469458493610))) (node (node (node (lf 172037) (lf 13577312605488510992464) (lf 172037) (lf 172037)) (node (lf 55528088969251) (lf 3211625) (lf 55528088969251) (lf 55528088969251)) (node (lf 69823216672799) (lf 131956831289446) (lf 69823216672799) (lf 69823216672799)) (lf 53332555816989)) (node (node (lf 1543675923) (lf 3162371) (lf 1543675923) (lf 1543675923)) (node (lf 10994520702001000833058) (lf 14630469637) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14430101703) (lf 1843297)) (node (node (lf 18143619768341) (lf 3211553) (lf 18143619768341) (lf 18143619768341)) (node (lf 97318457409680) (lf 14227767313) (lf 97318457409680) (lf 97318457409680)) (lf 14832771277) (lf 131407143297191)) (node (node (lf 12684861595) (lf 3391811) (lf 12684861595) (lf 12684861595)) (node (lf 136901614297269) (lf 102266795671606) (lf 136901614297269) (lf 136901614297269)) (lf 14832803989) (lf 132507057873101))) (node (node (node (lf 1122313) (lf 1007667) (lf 1122313) (lf 1122313)) (node (lf 1026915284114751620) (lf 3408241) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 4228325409) (lf 123709890928845)) (node (node (lf 29139004465171) (lf 3211529) (lf 29139004465171) (lf 29139004465171)) (node (lf 3020251173) (lf 17046683653) (lf 3020251173) (lf 3020251173)) (lf 15638143173) (lf 15101321437)) (node (node (lf 119307280490633) (lf 3457321) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538661834789) (lf 2031633) (lf 33538661834789) (lf 33538661834789)) (lf 7449862223) (lf 15638257893)) (node (node (lf 4228112407) (lf 3342667) (lf 4228112407) (lf 4228112407)) (node (lf 94905178124558541550665770) (lf 125356808634426) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14967038151) (lf 8855504637150434525356))) (node (node (node (lf 1286277) (lf 8255135803) (lf 1286277) (lf 1286277)) (node (lf 100617059360931) (lf 3195259) (lf 100617059360931) (lf 100617059360931)) (lf 11880144576919061954627) (lf 69825498701915)) (node (node (lf 117110136348821) (lf 3358995) (lf 117110136348821) (lf 117110136348821)) (node (lf 8707709976289488486564) (lf 14227767303) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175328513094859710530) (lf 1876069)) (node (node (lf 50031738740763) (lf 3178801) (lf 50031738740763) (lf 50031738740763)) (node (lf 101167217803412) (lf 128653061865496) (lf 101167217803412) (lf 101167217803412)) (lf 12396716465226540220432) (lf 61030076801099)) (node (node (lf 53328528793629) (lf 3424599) (lf 53328528793629) (lf 53328528793629)) (node (lf 4094124085) (lf 139652204838996) (lf 4094124085) (lf 4094124085)) (lf 15101272277) (lf 69826438324303)))) (node (node (node (node (lf 1204357) (lf 9372026984762366017742) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 3375461) (lf 2886000675) (lf 2886000675)) (node (lf 1564735) (lf 128657893703776) (lf 1564735) (lf 1564735)) (lf 12765696389844702937114)) (node (node (lf 1695919) (lf 17114833137) (lf 1695919) (lf 1695919)) (node (lf 89464347826474012186542088) (lf 327685) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15369674949) (lf 140202699612375)) (node (node (lf 100615582834835) (lf 3244315) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 17046683655) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 1062977070777794724)) (node (node (lf 1946378261) (lf 3522875) (lf 1946378261) (lf 1946378261)) (node (lf 3825655861) (lf 102266661453876) (lf 3825655861) (lf 3825655861)) (lf 48933972254741) (lf 62129722712165))) (node (node (node (lf 1220741) (lf 13577312605488242360368) (lf 1220741) (lf 1220741)) (node (lf 29140078370853) (lf 3391851) (lf 29140078370853) (lf 29140078370853)) (node (lf 140200551866551) (lf 131957099724906) (lf 140200551866551) (lf 140200551866551)) (lf 53332555767837)) (node (node (lf 3422740499) (lf 3227907) (lf 3422740499) (lf 3422740499)) (node (lf 102815948431523) (lf 15301640197) (lf 102815948431523) (lf 102815948431523)) (lf 127008023044291) (lf 53332690018337)) (node (node (lf 84628054252200188107210772) (lf 3522851) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3959857203) (lf 14630469649) (lf 3959857203) (lf 3959857203)) (lf 15906611405) (lf 1071984270166769830)) (node (node (lf 12684861589) (lf 3195205) (lf 12684861589) (lf 12684861589)) (node (lf 136351858475188) (lf 123157516910646) (lf 136351858475188) (lf 136351858475188)) (lf 990910679573102740) (lf 130307900350637))) (node (node (node (lf 237585) (lf 7852564533) (lf 237585) (lf 237585)) (node (lf 30239321546787) (lf 3506545) (lf 30239321546787) (lf 30239321546787)) (lf 1441185969646010416) (lf 139103322218653)) (node (node (lf 46731190542357) (lf 3178765) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315267629) (lf 1105937) (lf 7315267629) (lf 7315267629)) (lf 972891882010476680) (lf 15101304993)) (node (node (lf 7969822190145161576596) (lf 3195179) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93089501971846011145191444) (lf 17046683665) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16040730831) (lf 136905372803301)) (node (node (lf 10805829783) (lf 3211601) (lf 10805829783) (lf 10805829783)) (node (lf 94905178124557991190806554) (lf 16644522042) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1777753) (lf 62129856929895))) (node (node (node (lf 1679533) (lf 16980353213) (lf 1679533) (lf 1679533)) (node (lf 819750800901554310) (lf 3359103) (lf 819750800901554310) (lf 819750800901554310)) (lf 13624729795) (lf 53332690001951)) (node (node (lf 7822230220957683957892) (lf 3195157) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228259887) (lf 14630469639) (lf 4228259887) (lf 4228259887)) (lf 129206509478091) (lf 64328745918501)) (node (node (lf 10404369013426501156891) (lf 3391797) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 93694038668630720082395158) (lf 139648178307096) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15101206733) (lf 109412288176133265261609034)) (node (node (lf 53328528777241) (lf 3359067) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064504349) (lf 126458199326806) (lf 33539064504349) (lf 33539064504349)) (lf 14564368537) (lf 110621361574202983892762670)))) (node (node (node (node (lf 1335431) (lf 9372026984762097385646) (lf 1335431) (lf 1335431)) (node (lf 6644129827) (lf 3506533) (lf 6644129827) (lf 6644129827)) (node (lf 8523341883) (lf 139653010145376) (lf 8523341883) (lf 8523341883)) (lf 121510733373595)) (node (node (lf 270353) (lf 16980582641) (lf 270353) (lf 270353)) (node (lf 32438747504683) (lf 12214255621) (lf 32438747504683) (lf 32438747504683)) (lf 47834057990211) (lf 140202699579599)) (node (node (lf 100615985488019) (lf 3490077) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288719401) (lf 327697) (lf 3288719401) (lf 3288719401)) (lf 7315497029) (lf 13208364209916567371846)) (node (node (lf 4093911069) (lf 3350935) (lf 4093911069) (lf 4093911069)) (node (lf 3825655833) (lf 123157382692916) (lf 3825655833) (lf 3825655833)) (lf 12544200349672429617172) (lf 59930565189677))) (node (node (node (lf 73735) (lf 16175194345) (lf 73735) (lf 73735)) (node (lf 88253503491431971867082756) (lf 3539307) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551833759) (lf 16644964464) (lf 140200551833759) (lf 140200551833759)) (lf 123709890977997)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 15704342533) (lf 129204361715875) (lf 129204361715875)) (lf 14564253893) (lf 53332555735073)) (node (node (lf 88520954929301) (lf 3309861) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691405347) (lf 15301640209) (lf 3691405347) (lf 3691405347)) (lf 5436465223) (lf 57731273498665)) (node (node (lf 1302559) (lf 3162439) (lf 1302559) (lf 1302559)) (node (lf 34638710399027) (lf 131953610063926) (lf 34638710399027) (lf 34638710399027)) (lf 52232641372183) (lf 132507057823949))) (node (node (node (lf 630789) (lf 16711884985) (lf 630789) (lf 630789)) (node (lf 56628540153895) (lf 3424627) (lf 56628540153895) (lf 56628540153895)) (lf 1441184869865881632) (lf 8265136760400524181660)) (node (node (lf 83418980732527781374738436) (lf 3293453) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 90673421238059478307651620) (lf 327687) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1044953874766004360) (lf 7181475939)) (node (node (lf 1269787) (lf 3375405) (lf 1269787) (lf 1269787)) (node (lf 93091568025196665124454420) (lf 100065759117336) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14966972615) (lf 1117024664621465828)) (node (node (lf 12819095707) (lf 3375445) (lf 12819095707) (lf 12819095707)) (node (lf 105015911211163) (lf 119860995244116) (lf 105015911211163) (lf 105015911211163)) (lf 53332287332377) (lf 69826572574823))) (node (node (node (lf 647185) (lf 69827243532351) (lf 647185) (lf 647185)) (node (lf 26940786663461) (lf 3473791) (lf 26940786663461) (lf 26940786663461)) (lf 46734412128323) (lf 69825364451415)) (node (node (lf 47830433718291) (lf 3162391) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468971) (lf 15301640199) (lf 7449468971) (lf 7449468971)) (lf 129206509461699) (lf 107598382910851810972958756)) (node (node (lf 120407194837147) (lf 3522869) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835849238) (lf 14227767336) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1761493) (lf 109412288167125515646877738)) (node (node (lf 88521357631641) (lf 3490139) (lf 88521357631641) (lf 88521357631641)) (node (lf 103916399665325) (lf 16913186902) (lf 103916399665325) (lf 103916399665325)) (lf 136904298930329) (lf 132507192090799)))) (node (node (node (node (lf 1597603) (lf 62129856913457) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 3424615) (lf 11476983971) (lf 11476983971)) (node (lf 8523341871) (lf 16644866148) (lf 8523341871) (lf 8523341871)) (lf 999920078253801626)) (node (node (lf 1319057) (lf 139654890193120) (lf 1319057) (lf 1319057)) (node (lf 58827831877675) (lf 14227767301) (lf 58827831877675) (lf 58827831877675)) (lf 12027664488512300269574) (lf 9371954918371161194654)) (node (node (lf 7895918115861830975622) (lf 3440927) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695672361) (lf 12214255633) (lf 62125695672361) (lf 62125695672361)) (lf 13758980293) (lf 13208364209916567142438)) (node (node (lf 6241624093) (lf 3473729) (lf 6241624093) (lf 6241624093)) (node (lf 31339638497305) (lf 131953475846196) (lf 31339638497305) (lf 31339638497305)) (lf 14832836821) (lf 13429720636300764741676))) (node (node (node (lf 1122439) (lf 1007733) (lf 1122439) (lf 1122439)) (node (lf 125905692565667) (lf 3342701) (lf 125905692565667) (lf 125905692565667)) (node (lf 1144019321196232862) (lf 17047683198) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 139103053766869)) (node (node (lf 1269907) (lf 3514795) (lf 1269907) (lf 1269907)) (node (lf 1053937981860438178) (lf 2031621) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15638077639) (lf 12986944728738600517664)) (node (node (lf 101715094462601) (lf 3309863) (lf 101715094462601) (lf 101715094462601)) (node (lf 92484965266054652776169490) (lf 15704342545) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6375989323) (lf 1621357445551800360)) (node (node (lf 6375612447) (lf 3162443) (lf 6375612447) (lf 6375612447)) (node (lf 33539064422427) (lf 116560715481146) (lf 33539064422427) (lf 33539064422427)) (lf 1540279456911376406) (lf 139104127590605))) (node (node (node (lf 9887797121271134814212) (lf 8523833435) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 56628540203047) (lf 3252619) (lf 56628540203047) (lf 56628540203047)) (lf 6644342851) (lf 9298167940976408625308)) (node (node (lf 117110136283283) (lf 3244303) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686309) (lf 12214255623) (lf 11879686309) (lf 11879686309)) (lf 58829174300739) (lf 6913024067)) (node (node (lf 50029725442067) (lf 3522861) (lf 50029725442067) (lf 50029725442067)) (node (lf 101716973625493) (lf 119856968712216) (lf 101716973625493) (lf 101716973625493)) (lf 1712209) (lf 61030211084363)) (node (node (lf 14966841503) (lf 3490133) (lf 14966841503) (lf 14966841503)) (node (lf 855787295844155546) (lf 128657088397396) (lf 855787295844155546) (lf 855787295844155546)) (lf 136904298930391) (lf 69826572574767))) (node (node (node (lf 1302673) (lf 14093884496544365527102) (lf 1302673) (lf 1302673)) (node (lf 31339370061863) (lf 1105925) (lf 31339370061863) (lf 31339370061863)) (lf 11953868503918561476612) (lf 69825364418639)) (node (node (lf 30238650327059) (lf 3375385) (lf 30238650327059) (lf 30238650327059)) (node (lf 91277957943850287122169894) (lf 15704342535) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1053955576194228418) (lf 130307766132933)) (node (node (lf 120409073901723) (lf 3473719) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107859607) (lf 15301640232) (lf 101717107859607) (lf 101717107859607)) (lf 1794263) (lf 130307900137643)) (node (node (lf 725166411895472272) (lf 3318163) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 139100906021021) (lf 126458467762266) (lf 139100906021021) (lf 139100906021021)) (lf 51133398212635) (lf 140203907735759))))) (node (node (node (node (node (lf 548883) (lf 140203773485231) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 3490145) (lf 2617548835) (lf 2617548835)) (node (lf 1135011022429913244) (lf 139652607492186) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 12765696389844770185242)) (node (node (lf 1695879) (lf 17114587327) (lf 1695879) (lf 1695879)) (node (lf 89462576903014139050622984) (lf 1187973) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125907840311491) (lf 123710025162959)) (node (node (lf 84023517438318590189256710) (lf 3522841) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452267) (lf 2031751) (lf 16040452267) (lf 16040452267)) (lf 5167996997) (lf 129757943210148)) (node (node (lf 981886983952621714) (lf 3391803) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 855785096552431766) (lf 2064424) (lf 855785096552431766) (lf 855785096552431766)) (lf 981902380739608722) (lf 129758144315562))) (node (node (node (lf 303109) (lf 13577312605488510992432) (lf 303109) (lf 303109)) (node (lf 29140078338083) (lf 3309929) (lf 29140078338083) (lf 29140078338083)) (node (lf 96114251522628260181950494) (lf 16644882534) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 51133398294605)) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 10994736874783114616866) (lf 14630821978) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15503843527) (lf 53332690051153)) (node (node (lf 13745439023113) (lf 3277089) (lf 13745439023113) (lf 13745439023113)) (node (lf 131953275027600) (lf 14228267092) (lf 131953275027600) (lf 131953275027600)) (lf 15906513101) (lf 130857454854342)) (node (node (lf 14832345243) (lf 3424579) (lf 14832345243) (lf 14832345243)) (node (lf 136901614297241) (lf 116560447045686) (lf 136901614297241) (lf 136901614297241)) (lf 14295802005) (lf 132507057873069))) (node (node (node (lf 9739988966106397196292) (lf 811059) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1026919682161262724) (lf 3441009) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 4228259873) (lf 139103322218709)) (node (node (lf 46731190509587) (lf 3227913) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009387) (lf 17046741118) (lf 4094009387) (lf 4094009387)) (lf 15637979273) (lf 15101321425)) (node (node (lf 119309428007061) (lf 3506473) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538661834773) (lf 2031761) (lf 33538661834773) (lf 33538661834773)) (lf 14027448523) (lf 136905372803303)) (node (node (lf 6375858207) (lf 3391821) (lf 6375858207) (lf 6375858207)) (node (lf 94905178124558541550665754) (lf 126456320278586) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14430036119) (lf 9298240007368015970476))) (node (node (node (lf 1679493) (lf 13946306040904549089338) (lf 1679493) (lf 1679493)) (node (lf 127005338427555) (lf 3219847) (lf 127005338427555) (lf 127005338427555)) (lf 13356277955) (lf 53332690034719)) (node (node (lf 6641530511650192507012) (lf 3391763) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1433647) (lf 14228185172) (lf 1433647) (lf 1433647)) (lf 12175328519692063703115) (lf 59930162520101)) (node (node (lf 50031738707987) (lf 3227955) (lf 50031738707987) (lf 50031738707987)) (node (lf 103366241058964) (lf 131951596797976) (lf 103366241058964) (lf 103366241058964)) (lf 14027448525) (lf 61030076801067)) (node (node (lf 2214846489) (lf 3473751) (lf 2214846489) (lf 2214846489)) (node (lf 4094124077) (lf 119861129461846) (lf 4094124077) (lf 4094124077)) (lf 136904298930389) (lf 69826438324271)))) (node (node (node (node (lf 1335429) (lf 9372026984762366017710) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 3391845) (lf 3422871587) (lf 3422871587)) (node (lf 4228341815) (lf 131956428636256) (lf 4228341815) (lf 4228341815)) (lf 122610379350219)) (node (node (lf 927837191354318982) (lf 17114833121) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 89464347826477860678582280) (lf 1089576) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125908377247941) (lf 122610245099679)) (node (node (lf 100615985504407) (lf 3277083) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651750) (lf 17046757502) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241787981) (lf 1892455)) (node (node (lf 4093878299) (lf 3195197) (lf 4093878299) (lf 4093878299)) (node (lf 31339772813353) (lf 116560312827956) (lf 31339772813353) (lf 31339772813353)) (lf 51132995510293) (lf 62129722712141))) (node (node (node (lf 1351813) (lf 13577312604388730732592) (lf 1351813) (lf 1351813)) (node (lf 55528357437477) (lf 3441003) (lf 55528357437477) (lf 55528357437477)) (node (lf 140200551866543) (lf 16644915306) (lf 140200551866543) (lf 140200551866543)) (lf 12839366271999406604316)) (node (node (lf 3422773267) (lf 3260675) (lf 3422773267) (lf 3422773267)) (node (lf 129204227498147) (lf 15301910628) (lf 129204227498147) (lf 129204227498147)) (lf 127008023109831) (lf 53332689952801)) (node (node (lf 84628054252196339615170568) (lf 3178789) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3557187619) (lf 14630920282) (lf 3557187619) (lf 3557187619)) (lf 8707854109071898132676) (lf 130857387475110)) (node (node (lf 14832345237) (lf 3227973) (lf 14832345237) (lf 14832345237)) (node (lf 136351858475160) (lf 125356540198966) (lf 136351858475160) (lf 136351858475160)) (lf 1761367) (lf 139104127639757))) (node (node (node (lf 368657) (lf 7852433461) (lf 368657) (lf 368657)) (node (lf 56627600613411) (lf 3539313) (lf 56627600613411) (lf 56627600613411)) (lf 1441185969646010400) (lf 139103053717709)) (node (node (lf 46732801155093) (lf 3195149) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009381) (lf 1187975) (lf 4094009381) (lf 4094009381)) (lf 1044949476048404616) (lf 15101206689)) (node (node (lf 7969822186296669536392) (lf 3244331) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 93091568025198314593337380) (lf 17046839422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 13893198023) (lf 16175145189)) (node (node (lf 12819112095) (lf 3244369) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559979) (lf 16912957498) (lf 105016045559979) (lf 105016045559979)) (lf 53332287348821) (lf 69826572574827))) (node (node (node (lf 918828892453732484) (lf 139104127525053) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1035923583015338118) (lf 3383707) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1630403) (lf 69825498701903)) (node (node (lf 1237015) (lf 3227925) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 14630838362) (lf 7449485359) (lf 7449485359)) (lf 120410282221763) (lf 59930162274341)) (node (node (lf 10404369013426501148690) (lf 3424565) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11437260579666835947558) (lf 12080021544) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16174948557) (lf 109412288176133265261609002)) (node (node (lf 6509830173) (lf 3391835) (lf 6509830173) (lf 6509830173)) (node (lf 4094074925) (lf 128657222615126) (lf 4094074925) (lf 4094074925)) (lf 136903762026649) (lf 132507192090855)))) (node (node (node (node (lf 1597575) (lf 1974385) (lf 1597575) (lf 1597575)) (node (lf 87650737709102135901454371) (lf 3539301) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4228309039) (lf 126459138850916) (lf 4228309039) (lf 4228309039)) (lf 14967070923)) (node (node (lf 401425) (lf 16980582625) (lf 401425) (lf 401425)) (node (lf 58827026571307) (lf 12214902838) (lf 58827026571307) (lf 58827026571307)) (lf 56630151012419) (lf 140202699579551)) (node (node (lf 118209782145171) (lf 3522845) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695688745) (lf 1187880) (lf 62125695688745) (lf 62125695688745)) (lf 7315628109) (lf 13208364209916567371814)) (node (node (lf 6241394717) (lf 3375425) (lf 6241394717) (lf 6241394717)) (node (lf 31339772715033) (lf 125356405981236) (lf 31339772715033) (lf 31339772715033)) (lf 12544308438262711230484) (lf 62129722662989))) (node (node (node (lf 188423) (lf 16175177961) (lf 188423) (lf 188423)) (node (lf 88255274378863047984037892) (lf 3178861) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 860289795624386718) (lf 16913399920) (lf 860289795624386718) (lf 860289795624386718)) (lf 139103322218715)) (node (node (lf 1220755) (lf 3416479) (lf 1220755) (lf 1220755)) (node (lf 129205167055019) (lf 15704563818) (lf 129205167055019) (lf 129205167055019)) (lf 15637995717) (lf 53332287299617)) (node (node (lf 84122774184073) (lf 3162407) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691405331) (lf 15302008932) (lf 3691405331) (lf 3691405331)) (lf 6376005711) (lf 62129454243881)) (node (node (lf 2214846491) (lf 3211591) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399019) (lf 16644489270) (lf 34638710399019) (lf 34638710399019)) (lf 1540282755513507910) (lf 132507057823917))) (node (node (node (lf 368669) (lf 136904835801273) (lf 368669) (lf 368669)) (node (lf 30239724199971) (lf 3473779) (lf 30239724199971) (lf 30239724199971)) (lf 1597507) (lf 9298167940976811344028)) (node (node (lf 83418980840616371454885892) (lf 3326221) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11611234469) (lf 1105960) (lf 11611234469) (lf 11611234469)) (lf 1663051) (lf 6778806339)) (node (node (lf 17044376608787) (lf 3391789) (lf 17044376608787) (lf 17044376608787)) (node (lf 93091568025198314593222676) (lf 102264782405656) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 16040714439) (lf 1925227)) (node (node (lf 14966579355) (lf 3391829) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844155546) (lf 123159530176596) (lf 855787295844155546) (lf 855787295844155546)) (lf 14564384981) (lf 62129856897103))) (node (node (node (lf 385055) (lf 1720444884832075870) (lf 385055) (lf 385055)) (node (lf 31338833174565) (lf 3506559) (lf 31338833174565) (lf 31338833174565)) (lf 55530505150531) (lf 52232909938719)) (node (node (lf 30238650343447) (lf 3211543) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243495) (lf 15301927012) (lf 4228243495) (lf 4228243495)) (lf 129207314800843) (lf 107598678058756990325784612)) (node (node (lf 102814874558611) (lf 3359031) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579116744491030) (lf 14362001448) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1794261) (lf 109412288176132714901618730)) (node (node (lf 123705863954589) (lf 3539291) (lf 123705863954589) (lf 123705863954589)) (node (lf 103916399665309) (lf 139652339056726) (lf 103916399665309) (lf 103916399665309)) (lf 16711884953) (lf 140203907735783)))) (node (node (node (node (lf 873787397950718084) (lf 62129856716849) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 93469629776035) (lf 3457383) (lf 93469629776035) (lf 93469629776035)) (node (lf 8523341855) (lf 16913301604) (lf 8523341855) (lf 8523341855)) (lf 1810525)) (node (node (lf 1450129) (lf 139654890127584) (lf 1450129) (lf 1450129)) (node (lf 58827026554915) (lf 14228168788) (lf 58827026554915) (lf 58827026554915)) (lf 12027736546106338197510) (lf 9371954918371161129118)) (node (node (lf 7896026202252887867526) (lf 3490079) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7583703085) (lf 12215001142) (lf 7583703085) (lf 7583703085)) (lf 14832738507) (lf 13208364209366475784230)) (node (node (lf 85837127663781805736280084) (lf 3506497) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3825541145) (lf 16644472884) (lf 3825541145) (lf 3825541145)) (lf 14564368581) (lf 13429734148748914294828))) (node (node (node (lf 1237127) (lf 958563) (lf 1237127) (lf 1237127)) (node (lf 125906229436579) (lf 3285391) (lf 125906229436579) (lf 125906229436579)) (node (lf 1144019320927797406) (lf 17047715966) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 121510733455517)) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 2031749) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15638143175) (lf 12986944728738600452128)) (node (node (lf 88520954912905) (lf 3375401) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 15704662122) (lf 1482805) (lf 1482805)) (lf 7449731147) (lf 1621357445551783976)) (node (node (lf 2080595991) (lf 3195211) (lf 2080595991) (lf 2080595991)) (node (lf 67624059232299) (lf 117660227125306) (lf 67624059232299) (lf 67624059232299)) (lf 12617996333166656798742) (lf 139104127590573))) (node (node (node (lf 1286289) (lf 8523833403) (lf 1286289) (lf 1286289)) (node (lf 88858040197222780681601030) (lf 3449251) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5033746499) (lf 1826911)) (node (node (lf 99516339658901) (lf 3260687) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992677) (lf 12214919222) (lf 12684992677) (lf 12684992677)) (lf 58829979639883) (lf 6913024035)) (node (node (lf 50031738724379) (lf 3440943) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996881045) (lf 123155503644696) (lf 103915996881045) (lf 103915996881045)) (lf 62128917192783) (lf 59930565173323)) (node (node (lf 8191210140627843104918) (lf 3539285) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103366643761306) (lf 131955623329876) (lf 103366643761306) (lf 103366643761306)) (lf 16711885015) (lf 69826438324327))) (node (node (node (lf 1433745) (lf 1720444884026638398) (lf 1433745) (lf 1433745)) (node (lf 26940786663433) (lf 1089543) (lf 26940786663433) (lf 26940786663433)) (lf 11953940561512599404548) (lf 69825364418591)) (node (node (lf 47830836371475) (lf 3408153) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702695) (lf 15704580202) (lf 11879702695) (lf 11879702695)) (lf 1053962173263995074) (lf 130307766132901)) (node (node (lf 120409073868947) (lf 3506487) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 15435874344) (lf 105015642742935) (lf 105015642742935)) (lf 1761475) (lf 131407411765419)) (node (node (lf 1008894837821505680) (lf 3375457) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 139100905971885) (lf 128657491050586) (lf 139100905971885) (lf 139100905971885)) (lf 52232909840411) (lf 140203773485287))))) (node (node (node (node (node (lf 548899) (lf 140203773452495) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 3514795) (lf 2885984291) (lf 2885984291)) (node (lf 1135011022429847708) (lf 125359358771296) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 104576584825608357357895706)) (node (node (lf 1433759) (lf 140203706269886) (lf 1433759) (lf 1433759)) (node (lf 89464347826477860678582308) (lf 10200743941) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14295867589) (lf 123710025162911)) (node (node (lf 84023517546408279781031942) (lf 3162395) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226791) (lf 2064391) (lf 12819226791) (lf 12819226791)) (lf 6241755211) (lf 127558718357668)) (node (node (lf 1286173) (lf 3440955) (lf 1286173) (lf 1286173)) (node (lf 104465886920854) (lf 17046683688) (lf 104465886920854) (lf 104465886920854)) (lf 1744981) (lf 130857655943338))) (node (node (node (lf 565253) (lf 111225344864161882050265136) (lf 565253) (lf 565253)) (node (lf 55528357404707) (lf 3342697) (lf 55528357404707) (lf 55528357404707)) (node (lf 105015911309487) (lf 16913317990) (lf 105015911309487) (lf 105015911309487)) (lf 51133398294557)) (node (node (lf 3422724115) (lf 3195139) (lf 3422724115) (lf 3422724115)) (node (lf 10994736881380318609451) (lf 15033171973) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15503909063) (lf 53332690051105)) (node (node (lf 31337759301653) (lf 3359011) (lf 31337759301653) (lf 31337759301653)) (node (lf 131953275011216) (lf 14362001425) (lf 131953275011216) (lf 131953275011216)) (lf 14832738501) (lf 130857454854310)) (node (node (lf 10805813397) (lf 3490115) (lf 10805813397) (lf 10805813397)) (node (lf 136901614280857) (lf 117659958689846) (lf 136901614280857) (lf 136901614280857)) (lf 121510599237829) (lf 139104127639781))) (node (node (node (lf 9740061023700435124228) (lf 1666398940121808946) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1026919682631049348) (lf 3457393) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 4094042145) (lf 123709890928797)) (node (node (lf 46732801122323) (lf 3293449) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234859) (lf 139271) (lf 7315234859) (lf 7315234859)) (lf 15638143185) (lf 15101321377)) (node (node (lf 6789122479188201341064) (lf 3522857) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 29140480991253) (lf 2064401) (lf 29140480991253) (lf 29140480991253)) (lf 14027448519) (lf 16175145191)) (node (node (lf 86441664369572614550798358) (lf 3440973) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94905178124558541550600218) (lf 128655343566906) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 122609976533143) (lf 9298240007367613317292))) (node (node (node (lf 1417373) (lf 16980484317) (lf 1417373) (lf 1417373)) (node (lf 127005875298467) (lf 3342715) (lf 127005875298467) (lf 127005875298467)) (lf 13624713411) (lf 53332690001999)) (node (node (lf 7822122132367603810436) (lf 3424531) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719403) (lf 14362001415) (lf 3288719403) (lf 3288719403)) (lf 12175328519692063694914) (lf 55531981545509)) (node (node (lf 10404224882845128286226) (lf 3277107) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 16644243480) (lf 1499191) (lf 1499191)) (lf 15101206735) (lf 61030076604459)) (node (node (lf 53328528793625) (lf 3490135) (lf 53328528793625) (lf 53328528793625)) (node (lf 4094124061) (lf 123159664394326) (lf 4094124061) (lf 4094124061)) (lf 123709622493337) (lf 69826438291535)))) (node (node (node (node (lf 1597573) (lf 8855513644349823500462) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 3424613) (lf 6644097059) (lf 6644097059)) (node (lf 4228341807) (lf 16644833376) (lf 4228341807) (lf 4228341807)) (lf 14832853195)) (node (node (lf 1187857) (lf 17114800369) (lf 1187857) (lf 1187857)) (node (lf 89464347826477860678565896) (lf 12080021509) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8412670172895966150788) (lf 140202699612367)) (node (node (lf 118208171548823) (lf 3391773) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 10200743953) (lf 1450033) (lf 1450033)) (lf 7315529805) (lf 61029808365639)) (node (node (lf 6241361947) (lf 3277117) (lf 6241361947) (lf 6241361947)) (node (lf 31339772813337) (lf 117659824472116) (lf 31339772813337) (lf 31339772813337)) (lf 64327672045589) (lf 62129722712109))) (node (node (node (lf 1613957) (lf 16175194349) (lf 1613957) (lf 1613957)) (node (lf 55528894308389) (lf 3457387) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551866527) (lf 16913350762) (lf 140200551866527) (lf 140200551866527)) (lf 12839352759550854397980)) (node (node (lf 10109040946669330530323) (lf 3293443) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 129205167038635) (lf 15435874309) (lf 129205167038635) (lf 129205167038635)) (lf 8486466157489704943750) (lf 53332555800657)) (node (node (lf 84628054252200188107210760) (lf 3195173) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3557187603) (lf 15033171985) (lf 3557187603) (lf 3557187603)) (lf 1695823) (lf 1908841)) (node (node (lf 14832607389) (lf 3293509) (lf 14832607389) (lf 14832607389)) (node (lf 136351858458776) (lf 126456051843126) (lf 136351858458776) (lf 136351858458776)) (lf 52232775721031) (lf 139104127639725))) (node (node (node (lf 630801) (lf 16712016089) (lf 630801) (lf 630801)) (node (lf 30239724216359) (lf 3359091) (lf 30239724216359) (lf 30239724216359)) (lf 1441185969645944864) (lf 139103053717661)) (node (node (lf 46732801187861) (lf 3244301) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234853) (lf 10200743943) (lf 7315234853) (lf 7315234853)) (lf 1044953874094915720) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576584) (lf 3260715) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 93091568025198314593337364) (lf 10200875032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14966972619) (lf 16712016101)) (node (node (lf 14966595743) (lf 3293521) (lf 14966595743) (lf 14966595743)) (node (lf 105016045559963) (lf 139650460008506) (lf 105016045559963) (lf 105016045559963)) (lf 48934106603545) (lf 62129856929871))) (node (node (node (lf 253969) (lf 139104060407996) (lf 253969) (lf 253969)) (node (lf 1035927981061849222) (lf 3408255) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1663171) (lf 69825498701855)) (node (node (lf 17044108140563) (lf 3277077) (lf 17044108140563) (lf 17044108140563)) (node (lf 3154468903) (lf 15033171975) (lf 3154468903) (lf 3154468903)) (lf 129206375243971) (lf 107598678076773038304280644)) (node (node (lf 87421711769747) (lf 3473717) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437260579666835947542) (lf 12214255656) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16175079633) (lf 109411845445267746617638954)) (node (node (lf 6509830169) (lf 3440987) (lf 6509830169) (lf 6509830169)) (node (lf 4094074909) (lf 131955757547606) (lf 4094074909) (lf 4094074909)) (lf 16711950553) (lf 140203907735787)))) (node (node (node (node (lf 1335443) (lf 62129856946257) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 3359079) (lf 11208532131) (lf 11208532131)) (node (lf 4228309023) (lf 128658162139236) (lf 4228309023) (lf 4228309023)) (lf 14967070875)) (node (node (lf 663569) (lf 16980517089) (lf 663569) (lf 663569)) (node (lf 32438613270563) (lf 12482723845) (lf 32438613270563) (lf 32438613270563)) (lf 56630687883331) (lf 9371954918371161194702)) (node (node (lf 118209782210711) (lf 3359007) (lf 118209782210711) (lf 118209782210711)) (node (lf 7583703087) (lf 12080021521) (lf 7583703087) (lf 7583703087)) (lf 100344827939109294114947140) (lf 108202919607636519910162470)) (node (node (lf 4093878293) (lf 3408193) (lf 4093878293) (lf 4093878293)) (node (lf 3825639465) (lf 126455917625396) (lf 3825639465) (lf 3825639465)) (lf 12544308436063486509076) (lf 62129722662957))) (node (node (node (lf 319495) (lf 16175177937) (lf 319495) (lf 319495)) (node (lf 88255274414894044026257412) (lf 3195245) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1144019321196298414) (lf 139654083887216) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 123709890977949)) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (node (lf 129205167022243) (lf 16107044869) (lf 129205167022243) (lf 129205167022243)) (lf 13356277897) (lf 12986944728738600517712)) (node (node (lf 101715094462613) (lf 3211559) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840803) (lf 15435874321) (lf 3959840803) (lf 3959840803)) (lf 7449747535) (lf 62129454227497)) (node (node (lf 2214846487) (lf 3227975) (lf 2214846487) (lf 2214846487)) (node (lf 34638710399003) (lf 16912924726) (lf 34638710399003) (lf 34638710399003)) (lf 12617996333166656798742) (lf 139104396091597))) (node (node (node (lf 630813) (lf 136904768684216) (lf 630813) (lf 630813)) (node (lf 56628003266595) (lf 3506547) (lf 56628003266595) (lf 56628003266595)) (lf 4765294659) (lf 9298167940976811278492)) (node (node (lf 99516071190675) (lf 3162383) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992683) (lf 12080021511) (lf 12684992683) (lf 12684992683)) (lf 50032947060803) (lf 6778806307)) (node (node (lf 50029859676187) (lf 3440941) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916265447589) (lf 116558433779736) (lf 103916265447589) (lf 103916265447589)) (lf 16040845519) (lf 61030211084387)) (node (node (lf 12819095703) (lf 3424597) (lf 12819095703) (lf 12819095703)) (node (lf 104466222637226) (lf 125358553464916) (lf 104466222637226) (lf 104466222637226)) (lf 136903762043093) (lf 62129856897071))) (node (node (node (lf 647215) (lf 1720444884832075838) (lf 647215) (lf 647215)) (node (lf 22542605918217) (lf 3539327) (lf 22542605918217) (lf 22542605918217)) (lf 55531042021443) (lf 69825364451407)) (node (node (lf 47830836387863) (lf 3227927) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468967) (lf 15435874311) (lf 7449468967) (lf 7449468967)) (lf 129207314768067) (lf 107598678076771388835266596)) (node (node (lf 120409073885339) (lf 3408183) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091751) (lf 14630469672) (lf 105015777091751) (lf 105015777091751)) (lf 1745091) (lf 131407546245323)) (node (node (lf 123705863954585) (lf 3178845) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100906021045) (lf 123159932829786) (lf 139100906021045) (lf 139100906021045)) (lf 9150593986187843240088) (lf 132507192058063)))) (node (node (node (node (lf 1089541) (lf 62129722499121) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 3506535) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 139653278580836) (lf 69823216705591) (lf 69823216705591)) (lf 53332555817045)) (node (node (lf 1712273) (lf 139654621692128) (lf 1712273) (lf 1712273)) (node (lf 58827831894059) (lf 14362001413) (lf 58827831894059) (lf 58827831894059)) (lf 14430036163) (lf 9371954918370892693662)) (node (node (lf 7896026205551422750854) (lf 3522847) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7583703081) (lf 12482723857) (lf 7583703081) (lf 7583703081)) (lf 15906480331) (lf 131407277777063)) (node (node (lf 10805813403) (lf 3522881) (lf 10805813403) (lf 10805813403)) (node (lf 11511025036863824265240) (lf 16912908340) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 14564368533) (lf 132507057873125))) (node (node (node (lf 1368199) (lf 958515) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 3342703) (lf 125906229502117) (lf 125906229502117)) (lf 4228358193) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 3383707) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 2064389) (lf 1417261) (lf 1417261)) (lf 15637995657) (lf 12986944728738332016672)) (node (node (lf 101715631349909) (lf 3408169) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339638579237) (lf 16107044881) (lf 31339638579237) (lf 31339638579237)) (lf 6375989319) (lf 132506789404901)) (node (node (lf 4228112411) (lf 3244363) (lf 4228112411) (lf 4228112411)) (node (lf 34638576115755) (lf 119859250413626) (lf 34638576115755) (lf 34638576115755)) (lf 1540282755446259734) (lf 9298240007368016167116))) (node (node (node (lf 1417361) (lf 8255266907) (lf 1417361) (lf 1417361)) (node (lf 88859811084653856798556166) (lf 3162491) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6644359235) (lf 53332690034775)) (node (node (lf 117108525703317) (lf 3293455) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218149) (lf 12482723847) (lf 15906218149) (lf 15906218149)) (lf 58829979607107) (lf 7181459523)) (node (node (lf 32437673615379) (lf 3457327) (lf 32437673615379) (lf 32437673615379)) (node (lf 103366442524836) (lf 125354526933016) (lf 103366442524836) (lf 103366442524836)) (lf 62128917192781) (lf 67627280850987)) (node (node (lf 1318945) (lf 3359063) (lf 1318945) (lf 1318945)) (node (lf 104466155389082) (lf 16644735060) (lf 104466155389082) (lf 104466155389082)) (lf 14564384921) (lf 61030076833871))) (node (node (node (lf 1695889) (lf 14093884496544365527102) (lf 1695889) (lf 1695889)) (node (lf 26940786647049) (lf 139269) (lf 26940786647049) (lf 26940786647049)) (lf 13758931139) (lf 123710025195727)) (node (node (lf 47832446984211) (lf 3424537) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040468655) (lf 16107044871) (lf 16040468655) (lf 16040468655)) (lf 1053962173398212802) (lf 128108474179749)) (node (node (lf 837756402579759250) (lf 3522871) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104465954168998) (lf 15704342568) (lf 104465954168998) (lf 104465954168998)) (lf 1761427) (lf 130857723322570)) (node (node (lf 1008894837821472912) (lf 3408225) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 139100905971869) (lf 131956025983066) (lf 139100905971869) (lf 139100905971869)) (lf 67626341195803) (lf 131407411994831))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x355620c88789aa732dc2da4cf994ba278a660c901150e17d46608901150e3534650ccf912022a1c1d380ed01c205341d3885701c213142d58ca1157d318e63185b49aa329b44ef4cc19aa233040768d4f1a97347c4808a87074e03b46a588570bda17cc54d8aa719ce31bc6974d5192022a1c1d380ed0b96215c6a7c749197a2a2c557824904a632ac5494d4d874e215a6a3c02500421cd46a34d4b881610646798a929a8f0c7c1474d19994a282a660ca9f1a32240454383a70bc2215c0768cc1152632ac68bc249197b1cbc3a78749197a345a692c72f0e8a1d2c53fca7f155d330668c8901150e0e9c2f088570e5e00940108d030e9e1d246608a8a9a33240454383a70bc2215c2b98cf9953621243a78aaa99830a2c65ecaaf1a8e2aaa480c901157529fe69c8aaa931b29944c648e18a6a3462459c07911662382480ca7f01da330407c8a931202210c41d80250046008467c8a8f07320d444b588b511fa32f267cca7b003e32ac1d18abf11122b0c42e885b152e2a8c1fb835f19eb085c6334a7990fa114440e86be9203352c53f80ed198203e407b89009287197c3024901997e2a4c480885303de0084011813111f622fc5358381081634bc68f490183de00840118131120222e44a188ff116e280447d88bf14d62a4c0128cf5151e349455f889311122adc561866910f21afc43a841b087e15743e98a7919f133d6012802119560e8c1248cf510ad33066a58cc09a4334842c949d593aa29a44ff4d4b873a2a2a69dc7e710e9330654f8a7f19822a6c69d8cbe9a930e8c42b4d3b804e008c01081ef026223f445a89d50b26187c69d4cc18ae62a7a65eccc1026129fe53f8cbc9a8f34b469c4d4582fa0f7a6a1c7b300d9251e45e8946928329744a04d41998a282a69fc1db060e10ea682cd05128134f6336887c9a7715ec5514d39804e00946614d3789161c0a688c7b71a2134d63e98d338da21c4a37cc6d10e311bce379883d0df134c621583d89a5f19a443c4a7f8ba229fa696cd13127d34ae25387249a5321d4693ccc513f934960128023004204c41a58d1511f9348e183808c9a43275c36088b71401347e5618d1d91122afa637cc6f14d5346e68a89969a3314dc43a4d17804a008467ac72f19e93456534896a9a2729a45064d118f7201b2687c36d1a1b314449e4903940e240a685c7dd0e3934264ba8d0794da2652681c2491952340a65eccbd153d241e53089069a0b29744cc4d03955e094c5454cbd95762afc44a8aa70ba632f2680c1db087933fe43c854310ed2426532890899fb16d42a0887499f71f6443a4cf9850a2a2a67bc3f707b133d61458a8a94ff2a9c53f8aba99e70e8c1c04cf19172250a677c84712d229b45274ced8f7a01b2675c7410e4933a66628968990f0a2c6438a6a99cf009c011859699cb129c2e44ce38e82215a670c02500460ca41a8836d19bf31444b44cdd916a286266dc66310f125ce45e897299b322ec4ed4cd78b2e33565088a4913b1334e1a88cd193b6333e5038970999b29a44ea4ccb8bba215a664c6f5198f31d44b74cc594da29aa661c6d10de933060f78cbf954e29fe44a8abe94f329fc0008a79127301e413088db06ab296c49c434b869620fc1aa4983917e260a65ec573153532ee3a6848b09a532e624c85b50a861c4a65bc9e314ba29c265ac4a70e5126de52d89b6996719c424c85b4996316d4657c4910e5132b630e860099570e8c1c14ca9894e1d243944ca7921a253e51e894e994b29b450b4ca38da21bc2650c0e1074e21ac1b04c9f85ce0a8a64ec4590a0a138423e89bb14c226a264dc7070e0a14a43da806c992715546494c99901215540464c97856e1e1a64ac6d30f161db2514ca6d1451324e185808c99231b4c3ba4c8f84920872646c38b0e62210418f8253045e1c54645c2871913285c643ca6d127932161c3837f074a046a641ca451049320608080ff18bd31fe5ae80cd172531f64bd8c7b9492287262fc25904b6311e6238008989b317c6058c1110b2313263cc0bd0b2931de248855898eb22e45084c7381f20dba638c25306d9318e63789de98bf2aa45788c5f056e319c6314c6f917e274a62ac00904623152633c5830b020072630c63f00d9317e63383dd15e22cc46308c1318e2317c3c08aa918dd31c66308c1318ce10bc1ef4c6f982231b61fd8c4a98c3319c5988aa9182231b41ee8c1107f63182636c78518960fec1ee4c6796622bc45548c670346318c0bd8c6918be304c6308c1118961e12634c7810f0e0b8428f806c98cf319c0be8c6298cf303c5548af116620f5c0e98c670f021e1c28f8c69003a31b40bb84f500da023416f8307043931b65fb885b18d7304c4448c1098d32cc457884f709e62fdc046885b085a304a633c1d316622bc4554830b011a200c2a88c130f0a216c6088bf702ee312a632c21f0439318e5fb8c1110b631366268c1298c32cc4554885b18222fdc1fc84f100d9317e40288030119233602d81f1119a299449148d991b222a602d88a9119931763e5871498b7229406388a39146002262cc4f70f09315e0048c5580b6228c53088ca98a729844514c5194da25d2627c8d714c22722626c889181d312e3d787ad00d9312620f8876988f01e44538a6511b1311646c80789887119c3bf4c41983630943988c32987f2f7c5f885cd181d) (ReplayFast.packedGroup 6 0x1c4a723c85910ed391605b83d89c871f2c59e4d4780ba01846a386531b3e19626a3cd47168939062da87131c7b31ec4f24e2d813e0264566807f09a2134c24084ae9be338bc4cd4d479a8e15cc5944da18e6234d46ec88789a8f38b45a4864516622cb44448b4d0cc6216c4498b4110d6368404f809b0132187471e8a7114de29ac52e8a6914da278c4f689950c0a054c6f88e41092216fc2da80ed0ba22c440a7814910a2351a720c09f0136026426584d10b522c5418f845110a205446fc4e3d965a216c6978dbb1be138b65a4864516622cb44448b4d0cc6216c4498b411c5a368471e8389013e026c04c84cb0b52054458a839d162138f659a84911c7a2ce439887d31a6a38fe6ec88749c7b0e2471dc74910ad38e65888e079c0e2c62716ce2d169138de3a087269c571d3c7154e358fa62d026f8c40b082637c2716cb450e9e38b2719ca731c6320ac717ca49148d38b66d0805d00c222543298e2b8916027c04c84d2999f276c667834e9c3b104c43b4da19b423872714c78b1c45389e07c83931b6e10646e7836e9c4b005c00d85849c471b4c3784e2186de32041b648db91b601e270fc73f0e05387602e80610ca617a45a24e1b9a4e1aea70cc6c1140b281c5024e07813602641d385ed1c0d385e0f78db70d7638566a889fc9c27210c1b64c538012314c4904e118fa621d2707cdd90e3538364118e0b94d638265368a409c0f03840a84e05928e0a3a701c09b01320444700c3a5029d37fe3e586d90e2537f6194834c9bf7250450043ab875603841d64df983de2c426fbc84b045e328a6cecd9d168137d611786f49be721d443e885d081637c61ec8b209b5f21646d74def994a274a6f6c09f013237ae25387490bba13426f4c3a71622379e2e98de583de1aea6f1c0cd06a13786129871499bb094c423871519ba29426efc4191aaa37761b68ddb94e225e652e89789bb329c46ebca5d1435375653a8cd90b21374e1a8858b0de9374605e85989b9f279c503897c9b9b27845348a509b97027c04c807f159a018454284af091e13326e4c6351691371e63185949b8b08bc1a54cc38e5e124404f80990e9e132c59a8471045e330a6e1c31f0519370624884ca9b7f22343294dbd909a35aa6ddc07b00ba36e605d81809b6f03e42dc4db39b660d3a6dac31f104936ce6a889689b6322245a44daf8f9a21d26d6c58302fd36ae4498b489b53366c5a44da787c221ba0f3c1e70d7d3696133872c9b47099c3944da18bde2d126cfc895168936764498b4499b7104c66d4d9b91262d024cfca77089a22f645e899e9b331f743894d9786620dba6cac3a306bd364e3ee87149b231f2438a4d8f881a0dba6c6c78910dd362e12987189b131b4c3c884790ddd25d64ba8a6d11f5361e4308331108d36161f0835e9b07124426648a794ca229a6c0c1ef08a535fe0f688d991b201e26bec4910b7535ee16682c908a535e6194836e9aef1dd43b6850909c135d60f4841708a135ce064834e9ae303342cb4d6f83de1afa6b6c3e30899232e465805a9ad703342ca4cd7865e228a452ccd70ddd228e45288a29ad333642ca4d67819a0d3a6b2c29b05421814300815d02ca137c26c8c569ac7104c43d49bb94c226ea202c4670a36123a201c40500ce100a1bdc21706f60d8a6b0c6d10da630943f68c2c9abf149429087029abb1fe413287269a3f12b468f4d5b8a4e123a6accbe90e622faa2ebcbf50bae2f8a6abc663180131863208c609a9f1294392496b9ab225aa6a5c2490515351e2d484d29a4b216c6aa4d1f8fee1c9268ec2670705338632f86ba994312443964a11891616aa45fc24906d922ee20f8d2e9173106443b48b784921c9a45ac8bb14250a2645a8d57157622dc45a8389107603b4650872f051122d655d88b71086210441d8027004a008c45f872f11722a3c1a8896b116a25ba45ccabb116e20ec45f80ed1a9d22d645a88b9127e284469286f5156e2aac3a08aaf1a8e2a2a45fc8bf1943347c55d48bf957622dc421883b12022a1c0128023074e0e945478a9315160d444b488bf14d634745618419157e338444a824904a62a9c55787290e4e1f2443e8669094e2a7a506c249070522de45b8abb141a352c6508d579aae2a3a650c84f1941283645b8a0d1aaf0e5c5454d4b8712347e4808a87198317d442b4cbd8bc2215a506ca8f116e2aec1c48cbd0e5e03b4144c025004233045498cab04921d4455b8a8b063e0a2449f88b5141a29fe397874f0e9229fa660c391151532f64808a8710ae172c2f08d4b153d22de55d8cc1151e24045438cbd109a212c54d8aab157e17b44498889112a2adc5618aa70ae62a7c65f8669004a00841d2885115262a2c6818419063e29ac53888bf116e24f44ca8a4113c6351c1428451155e0924658872709161ad43e487031a2f1e244144cbf8e9e215a65ecabb197a32fc4808a870bea347c5498d5710ae03b468b83829ab329a449f4d1f99822a3c012802306520d444b488bf14d6340c68f4d5799822a3c4808a87004a008c1d2885115262a2c194835112d222fc5358d1d1586106467088770492094c3e48727155d340e3348d54997b2aec54f8d5712022a1c2f080ed10ae32f41248d0307062a4a6abc901150e3304547802500460e94549832906a225c445d89db197e009c0118573153615ec2cc861f1545)) (q (ReplayFast.packedGroup 6 0x22c400448af915e0022456c8ad001122ae45580089acb21846b24e59909639624ebc84913ad36ae3688daa990300d46404c5f806e317a716c5e91c59358e42e8d629177217445d4d0b8db2342a743c7311d0d39e60208e789dbf1d0c21c4df78e6637da6c4c8491b1132660208c98820b00d40824321812a0c820f8c09303e1034e01180d281ab008c06a4c4990ba312211bc025046d08ce0128232846b009411a4107806a041a081c0350205097e01b825e84bb00dc12e4261806e098224dc0390935127601c849c88fb009c23e4c9d804e327223dc02708f5158604b8560808b00840224563812e158a023c021008d034601180d09c071d3c6654d5b8bc2380a2b8c02f1ab512be02084ae8647027c2b840e580560392074c02b01d1039e01580e681d700ac075409d813a0c8a192c09d06490c9e04e832683f7026c0fd41ff813607fa024c03b0091080604d8200993f0b0464f4c938082324a08cc03d0231046e01e811a823b00f408e4271807e09c2135c03f04d5047e01e811e848f00b412341fd813607f2137c03f04dd09b601f826c891f00bc2474243805a090a122c02d0489090601682409bd3146c6f44405805e101276ec1ef0732113276dc1af0cb63b6603584089daf12b43964ed59c1621da769c4f50efd3b4627a87ff0efd3b3e27a8558945f2924517496d94ba25b2766c9fd0d7528ae5348a2a9d9712243854ec98f521dfc28d87029d8f07541ec4ec58f461e940364ec3855e0f5a46bc8d700f13b0616c82ba9d7f0be417b836c9d7b19bc43c4ebb84320f5a469c05b13f6234a75cc6730b69291e5238a49140516f619480f9071e0dc46e785bc914f229c00449af93f626ba4d6ca5b13593ade17582e906d93ad615a83d69d67272c4d5ca6513553ac63c58bda9d5f086c1eb4ead85760f5a755c7c91d5312443924ea79c162092752c0f916ad3a8e65b8db69d430b541eb4e9f84b21b7438a4e9d8ad61b3a74dc7dd10e9313e62780789d330adc1eb4e9789061c0a74ac4711d2712447044e9188e238262ad84ca942f382450b4e8f8ab61342746c4890e053a2e1ef83d7034631a26a1c07911ae23023e0c7a70f011ed63da8d428f7f1efc03587c0936729844d94e898de21bcc36a847a9d0f1b443e987149437297450d87149d0b1cdc6da4e838662107c1e24e8184ce0e1a683c06900ce1f0a21cc4a50e5110de21c8087086d277e68389de9cff19f443c4e499086211472488769cfb1c6c50eca1b143a29745248a7112f6384c43b4e7b96f230346098bc1063e104c2254db987ae0f742148db89cf310a46494e778c9e19340364e758c92192c0364e738cce1afc29985b49ce301a403584009cdf0e940888e71029e12fc7374e71834e07f40e683809cdf17241c08383110a34fa736c1db087539ae2e685909cd30d8c1af81ab01cd399e1c88e658662398e206836c94a329444234d23807e348a730c74b0e15397e195832917453976426884b17ad39661178df31bed3936582808c9bf3186c23784fa9b9b1b443698c209b0f361c6e68db69a5b34b414548d794c2235a6f9ccc7069937a623384fa9b571c4c68c86ee9987211c6e685b498cf051c5a24a6b80f2040c46e8a3d11f1278e195834c93af164466a86f4916b03b42dd486d88560e1a0a3cd47169218ec59289e3166a21246d58b4110da2ce44f18b350e621b444eb8e4d1a8e2d2431d8b250c6a2cc42e6807d150a01fc030861d116a2c644448b4d102619a43e98e41028e37046d7848f167a219c62148b5966a2c9445a89db91122d3245ac7310da2173404f80990cd21f4c72084911b8213442388591162a276c45a8cc293c7275c726886d0b5a027c04c8acd00fe319a4ebcb4911121874726886d1692351c31a8b310c762c946d58df90b9a01f403f8b4d102619a44358867109e37a45388a6b1cb22974536847113ae278c4fe85930bea16e435d8123162137a64368b391b562d043e98d47169218d45988e4d0cd237cc309877e828f173404d809914e229ac52e8a6d13ae278c4fe85950b721aec6f480bd024603b40a38b109bf32d042e68b39167a1f2c4448b4d10b219a443a8a6b14da27f435d85f51bf1396e1948c729c5b1d447164e4f8f12372618f882c9b83027c04c8dc099eb1cc43774c8586b61c1a633c74f09a6134424184ae90db2d244448e4f1a8e2d245428acd18ce183c308886d164233d431d80610b02123c2c18dc91662393459285cd0e9216b403d8b4d0cd2217472c88bb10f22c7420582671909396604f809914e229744f18d839b0616d2436c2b70f0a21b41ee4cf599ea37243a48e4f1a8e01745428acd00c238ac592865b109a1e9c58c8705047a319a67ace4f0e9237245988d471c9a2a14566861d169218ec3d38b250e061c142e684710b22274c53689df1cb21ff45a686690b6a124467a87289cb333d43934e2b8bd238aa6e4cdc91a8d395e52e89d69c9f1d247278b3d169239346a3809f013218d431d8b31164a17344448893169a2d043e688590cd221d472aca7114ba278c729c5b51ca312442684e4f9c9e2d22507ca5d141d393e4498e4d1a8e213c31a8b310b962cf403e807f168222245a688110cd21f3442c872510ea12446a94e4d965215ec6a348ff94ba23fa724ce4914e5392e18f84509beb1b443998df492ff26844bf4e4998f6) (ReplayFast.packedGroup 6 0xa944a788ee9f272cdc57b88d89f231d4461b4f8f94da2a945b583a517713e3636f89a69f1709441268c469f131c1c38182df04813e1e5c18f6718653e1618f844a9f071d0c6124f8182220e027bfc28f051a08141304f7d863e29b27bdc2531b253de618f882a9eef008c01283509e7f17345388a751cae33e479f895c9eeb281435b4f7398661f346164f71930e27bc6b283c29edf32dc43a4f6d917a29da7b5c33107220db27b4c74b0e093d9e18f839708953d961a783c51dba11340c480a5036a05a40698f6391da242a7b0c41f06dd3d7e36c87dd1ebb269c7adca6f10e93d6647480d29eaf36dc5d94f558bd613227a9c94911461b7c1524f5181be16aa7a7c78f11513d361988f26923f08b41f283190536247a7a5c0ed07013d260b28c569e8f229c47a81029e8b23b44674f43812e024c35f4f2f934a181479786009e83301c5f4865f17f12cb659680150022004c4f34f3f940a16d479586b69e7b0c7c5334f3b88fa3ce600489b09e57117c29985950b22031c2858f2a9e6f25fc1b64ecd9aa207bc7664f358656269a799c9a1145235943b64f2f8b6a16e479781bd134e059c1968f319156242a48fc793123d3cbe36886d71e493cb642e886318093cae23e89a91366228c36e849c9e533b94793c9a714dd3c9601c8539093a00244dc4f238c5211e42c84f2189c622ac4df4f1f8da2269a78ecb910cbe2e3a78dce5713dd33a62098ac119d221e278cc90918893c5e62289bd09c53c567898ee895830f8c5604f1390ba216c5df4f1190ba3ba2787cf0f1e222fdc3398be69e23198c3348be49e1f304c5fa865f18093c36198836c9e170aa43c14f098d261a5400a4f078a92154c2684f05856e3a2a781c55f0aba2362780c1d503013bfe24687089dfb0c14184821c9df709943964ef9856e3b143c04ef78116153c3c38a7b05713bd63a387249de707bc35e4ef18aa612ba6c9c6d91b253ba67748eef882621e2776cee5176636bc5d84eeb8f961daa774cd5517453b9e36986ee9dcb107c43c4d8b983e2e1c6148bb90da2362a771c55710263b86043869e8d3700b401583628d2f1a6c04486969cb30214040869e9a6b20cc41a877e961b076408d4b09908616e4582cdcf06e12c0639b8c1a95fb2be45b78393169d2be61ce839116a52b5600b8ad4897b1c9c25e872c95eb303c5f885d116cd2bc6034817e95db010401f872c95d31dfc53d87c695cb2ed4527821b06fd29a610c8a6895c32d441d28b8895bb1cc45be4ad9975a0e945af4ad581b62b461b18361159b0b741214acb8bd238ea560c32b072e08bc1a64aa5881a0e442254a858bd232fa53dc77f05b21e1a536c1ef073a114a534c2d50481299e198840d0722094c1b68a659a12112a531c39104a60a3402285d11b6d29861168ca294bf1af4523882c94bb1ccc72c4a5b8e6234d200ecab9003929665508a5a94af2a7452c4a55952a295a529cac114a929465548a52949f2af45284a49958a293a51ecab5149128de5488a3c940f2a2451b49fb9562281a4f9caad13f527b654689f293d72a644f649e7954a27aa4e7ca8513cd264e54189ce807700a401d403194fa00c2046c01f132501260148048808b024402240478122011a022c0330089011e0198046802b0054046401380260232008c01101190076580801c94b72ba400e4a5995ca007252bcadd00392956584801c94a72bc400e4a51960a0072527cb0d0039292657e801c947b2b6400e4a3795a20072503caf9003927ee57a801c93e72b5400e49ed95c200724f5caed0039279e566801c939f2b2c00e408381060072040c08100390106020801c807f00fc00e403b80760072018c0310039264e53d801c810b021400e403d807a007202dc99300b500264c980089193264c46448f1932623c203cc9fb00f122be4fd88ae938f27ec4e748c793f6231a468ca3d11a122c651e88b0915b28f445649c1947a2702495ca5b125522ae52d88aa9263296c49848f794b623da476ca5b11d9231652d88c490cb299443249c594ca28da4deca651379252e532894a925f299449748eb94ca23aa4b2ca6112c925265308948926b298449a48f394c223ca4aeca5d12b9255652e895491bb297446e49a794d2294228bca690a2d118e5348462923b29a448e421594d208520ceca69033902be53480ae934b29a44f6498594d226124adca6d12b524565368914922329b448848d594da23524d0ca6d13d524a64d0892885a7268416949179342245a0e3c9a1038d23964d088e4931726844c54905934224124a9ca0712a5244e503891291c7281c47149a3940e27ca4b3ca0713cd0bee52482fa923f292448f486594c621924b2ca5f10c925865338864908f2964423495f94ae211a4aeca53108d256e527884692b329544234517938a145a4abc9c70a2d118e4d1846292ab26942314953934e118a19dc967067524ae4b2833a85f7257c17d492992c20bea493c95d05f50b4e4ad82d2923f2564169491d92aa0b4a48dc95305a524664ab82d2842b24a410a49179256085248ac9270429071e48f81c6922724740e34911922e071a487c919038d239e48d81c6833b243c0ce48e5922a0672471c9130339237e488819c815f239405748dd91ce02ba46ac8e3015d01e646f807891a3237403c405b91aa016a467c8cf00b522c6468805a8013))) (q (q (ReplayFast.packedGroup 6 0x5741e1838b1bbe278c1a782ef04160b0c837494f8bda0e9471d8cbf16fa3c7c5bd43eb85020fac4a78be1113a3d4c33186691fe6300a7a9c397082641045b483e3157e2d1c583885d065633a443c8c1d14e229bc53b874b12da25e44c288bd07d23f0c4f1834f078a0f0c2258221014a0c4c1398f531e1a3cfc5db8bf320fb0e9465e507b8b9a16d27ddc74f0e0d336e3a48d2a929f21741958893129e336c20983e3072e0c7c2258999132e26544b68985198a0d3c4f183e9078a21e443b8cff031608840e086630fb61f345758b2b1f763112838c3a51c75336e42e832b17ba2ffc57f8ab7167e336c331861f08260f8c5378ce9130a269460c83c31aca18041488c2b09aa1e9c3c2494f8bf241c45388a6f14ee261445e9075129d41e64da849aa0ef04442f0814e9c7717d471d4e0182221784700494f92da21741958bdd15fe2adc20983e3072e3f24225834f13c60f141e183e906260294110894f203141c62fc885d065641c4777866f08260f8c1cb831f10ee112c3ed87cd1332265c4b6898507d20d3c4f183c5078602940c58221194d41c642e84131a5e15ec5f743eb90ba0cac2c3857507d62c1c55f8c030cc6104c1f1839710f229c45378a7712da261445e89e3069e0fa41e183c520ce112c110815d02ca0c4c8375053934227f21f5c5870502224c1f5905314e229bc53b896d117a41c483ac4131ecf0f8c7b350738da22572838c98510ba0cac57f8ab708260f8c1cb844d08960d3c4f183c507860fa40f68313014a0884837c0d311d225244518f8d0549414e42e841310f215cc7874cdb90ba336c5ff43eb850241a41f5504f8a8e0c8a1f5c39b1126104c42e832b10f221dc67f86630cde2bac5958bff07c6419c82987db133223444b6890d07d60d3c05f8168a07b1e7c3814281981e2e0c1cb82809fb71c247d8ca690f093e5653487049aaf18ac188c0cf0b290a06140903d17be2d0c5818abb18722e0c53789a514e225b442e832b1f863e546ab8c010c3e269c300860509aa05940b1831119d230b460d87a70f0a1dfc53487051066227a7cad03d05022f7c5c1885d0bf23f6a7b2c55f0d6d0a06827903d1eca2e0c61c8c0120d241bc612839710ba2d0c581858714ee22f4537898514e2375c4b6832b07d2104c1f18fc91f620f141e1844b13c60d3c03b815d02ca0884140827301a6364c7ca506f970629c44b6885d113e0f8c1cb8ce913c6306c10f906d8e7e1ec438250658c464192835cc2d0da6306a834ca77117a419e20983e31db93d9681e85870bf22e0c42e83971ec941960ae8604a0c71814283860aa0c326943054ca18492328282fc8d11249417635f850d0d75416e134872ca0b313543bf505784c60dfa82ac1a101660392829c32b07c63b741e29051930a265a827c663209b15d4600504b84a6309281ed03d181d41263a18d2aa07b40f46ab8eeea08f187c60050458f4e21ba821c94b054935ce3d3870887d70cac1f58d72a0830cac7f6503da07a3bbe42e8eeea07f15ec61f503d8cd240ee2bd8bf09ec30cc47b0503983de113281bcb19002200540098a36a06b122c3834ac789c6270c02d8ac7001140ce0de80a902d140c60e28667188940be36887330de940b600989eca057004c5275029930a0f127a2cf4501a5409e05185b8a04b1f74612502380460084480812ca04304440a6501f93c60fa480ec22118ad406e05485b8a0330cac7e1834f018e05a280bc0c70b29405663d895899fb19ec67e50138a8216d2808c67b1aa634ea7eec66d1fb9401e46b90071889403e5cd87d3172d40365cc87cd1735402e1248e36a0131d1c695500791963f844535005937a3112801c6d70daa229a800c6690b713ffe60687cd18153ff67d18f989ff711c43834ff991ae311446d88ab11963e8c7f04ff784360ae27fac8ab037a242c0b44ff38af62fca7f8c0ff11453fbe462824d008a0a2a7f6c3e31f993fae2068bb89fd3333c2ca4fe792b6282c3784fe58122025414742ed85da0bdc1434fe391ae31144658fa308f2164a7f0c4730b213f7e23887089fbb238435b4fdb94e225b41f48fc306563ddc53b88bd14de261420983e31f92112c1e283c313c60d3c1898207018e05a4581894f92162434455894f1fa20a926adcb1d1622356c5944ca782d2329c1524fd998321f3460b4fd78da62fb27a9c62911963d4c4ae43e987d208ac4f14fd58bba134a7e9c82510460c547814fd18dbe25727e7ce2f13b13f360668edd1a360d3a7e5c2ad0f013f261f18fc783d211327e2c0f9169d3f0e19583eb1f83033c1a74fbf802a004401f4fbd8eda14243ba4fbb9212252c15283c9014a05a27dcc7ab0e113ede39f87049f6b1e542af88229f630cac20983e31f613ece11786f29ecb29dc45e8a6f130a29c44b6832b08260f8c7b24fb1869e0f142258edd089a02940c4831301a623b446d4faf84a6377a790c61f14e229bc53a8e5712ba269450285910daa1b5c36986050c021adc23c81650a623c827d6c7430e0d3eae3f687249f53262c53b4fa798121f4c6064fa59cae11c42cb4fa38c5618a44544fa18fa631227cfce570b21334e0668cd31f310c462308a6f134a29dc6b286e109b213743ae88a71146232c62283e904560c441694f9d88e23e6e3a087069f33174c6b54f9787120e941b78b6e8f331e6402d8a3a9f2b) (ReplayFast.packedGroup 6 0x257a860c3170895359e1cc8d6685e73e1c42e832b14be430444a8b07168e30d420983e3072e0bca862c413212d430e39b8e28a1833e1c52f8895186a42661cb90989c5308bc71450bf90ea36bc3e98c209f0f3e1c5c150bd93921582179c2f3212d42ee63a8958a173025c04a882a99db1eec67650b79fca08bc59950b5941e1bc2859c7a7005a00bc38450b1805600bc54e86450b5542be01c80350b7542b646b90ab91820112854c6d9134d429e2b090a580b62742851c60b0c0205940ae862518ad428662d88caa13f11e43ca8fb2a1371b4c3c586ee9f0f2174195839721363e1c619509d8c4a164284dc3971866426642e8413212e3db443c4f8788262c0c5a18f8707c60bce4cc8997132a25b44c28cc507d2278c1e282f30785425e1f18f849f0f0f8c7c350898e8a215a81cc27508953c7e67c8e570b72048c2ca4a5f94be2e845c98b9f2112224c5cd8f1f0cc619a45c8857b171d3c7e5b68b931e3e40e284ac1030b7141ee30e8da69e3f0e245c98413063e217443c8a77117a42445a88a731c5e29bc4c28a711bae283c58b8ad7151e17d471d90411e3e2e5c5ca87d320ee36843688fb51d0e3a1441582750f2e40bc22b907b03d2113c1f388cb11460ce44ae507b8aba09447818f8b07ce056419c83c4a073104c42e887914ee22f45b6831f08a207a422583e507ce42445a88a731c5e29c467c8941162e2b5c5479039212a2e3483d882b0abe3c0c45488c3008a0a34127825115c238ec5cb507b96a221743978735172e38ec57083311bbe09243948ca9092241ec5c75095863e2c5c56b8a8f212a20ac2af8f031152230c022828d049e09445708acb172d425618f885d162e2b5c54787350e6e2e5c5ca8acb1f762b843c483311bbe20a41278f02a0732c5c56b8a8f16da1f6c3ec9039188a253c5ca88a90e6e424e3ca882ca1230e74846c1ef08a1422652f8b9ca103094c786507f8f2e209283bc6dd049a1c5281cc7c90f9a1f4c5cc8b97206b1e9c3a18f950f0126ae4d588a9045a3a227f9c41320713eee3a18d369f1f1d3c81a4a5f85022e1c5a58b0b1586304c61e9089112630dc1f18397063e297c7dd8c1f045e2b0439b896f1a2a38bc6788997051e0a1c5528a6d08a63e3c225804305ea2ee45b581df03da1ab483b882d17ea1e543cb88a920613eee6098b87112630dc18f83e32122304c52f8b87112630dc18f839707c60cac7dd908d133225e47cb8be30b9a3fcc5fa8b6b0e9e380c1d28bb9081a299c7868c29049232d27ddcb87072e0f8c4f1821f1826297c4498c3716962c2c5618f9717c6424c4cc899520fe395c195834f018e3f0c4f1821f07d22184840859108e23eea849cb87063e423252fcb87112630dc18f839707c6297c60f822f15821cdc4b78d1519e2265c1438aa51f1e112c1248bb92117102c1bf4f9d918a233a52fcb87112630dc18f83e32122297c5f18b87112630dc18f839707c60cac7f98b6b1f3a17348468bf51332380c4bc83a5177210341b68a67049232a46144f9d970e0e5c1f189e3043e297c5f18893186e3e7483fcc310f4e40627cecb87072e3f0c1f1832b069e278c110821f018e0fa418f88612126422c5a58b0b158641fc4ad8a010db2395c6148f9d0b21424e4308b87072e0f8c195834f018e3f0c1f48b4b16162b0c840908b932a423252fcb87112630dc18f83e32122422c5c38893186e0c7c1cb83e306560d3c05e85751e5a3014849861d10ce42344cb8995134a41942c38b4b16162b0c52f508da11a2e1a52fc39707c6278c110821f06560d3c18f89a112b61814300816508c21c1480f88ad0e5e157c28488ef14be07bc06950938b962842845cb87112630dc18f83e32116424668a89972119422e5c3839707c6278c10f908b2031423e45e8a08a1170f8c5c38587112630dc18f8b4d158a1e243dd87a70f7a15cc618806d17ea061c8458995211b29b47c7904116d5422e1f1832b072e0d3c6a8902710c2278c110831f16962c2c561895b0b6a1b7c36c8491203e22b4614855f11de33ac06987c914da37c44145089850230ea843c6b703761b02842c55f0a26208a840d0810dc2256a841c74d0e0941fe84086b70abe41fa840c62920ff233c4ad906f8dbe22aa82fc1ed03321aea73dc0a302090fae3688c2885030a041f58e7b1821410e82f81f0a08317d465f4e7b96f22cbc577885d06560ec44498c0d08260f8c1cb8e7b1332265c4ca896d130a33141f489e3078a0f0c43c82f399fe21dc11081c105e631143e69042a0331d3c3824ff38736359a7cbc5730aea3c3a78fc72f10ad253e04b8f0287d70a041f58b85129e2dcc78f86630cd23fcc5bb4f218732410278fc3e308262b4c5458b1310ba0cac43c8a7114de29dc4bc8985134a22f41e283c320ce0a445a78f1f16ee187c0b2816312ba18046b2821309aa11845bf88a711ea1e143d38b7b1e421b442e68b7d020a3e5c71d4f1f90ba104c43c8a77117a419c19583e314de26141e183c514e22b4c54585f91e3e3fce2bd8b749ea705340a781a703f93c7e67c896d07c60cac2e685b5203616e44ae845f037a084c45388ab11ea242c081838b2031253e1f5894f0cc615d45bb494f8b0e0fac140841315a62a2c42e832b10f229c45378a7712da22f48338b4f0aea2ddc78f894f16dd3c7e195885d07c6104c4c283c502ca)) (q (ReplayFast.packedGroup 6 0x45de40f84529ad744845624a959ad62a4454a800f001a002c8bb833113d6294c015802d23030fdc1b251779ad62a4454a802b001e0034005802d22ee10344f5836507ee294a8bbd18122ed462e2e78db6a30335ac54883890d3545de6b58a910056003c006800b005a45dc4bc8999157a0d8c1b283a707c227b4503844d08960c7c0f79179957222645545177801e00340058a4f152a0db4124836f1ad62a44015800f001a002c0168363074e27b4503825301f22ac46548a589ad72a548ca8ac5083246048bb8d6b14ee22f48cb4d6ba30235ac544802900562a54194917915420e2c8ca8ac5083245dc1b780ed0292077c8c2918b155219a45418a7d001e003400f800b1a0621f441d885b1d7e465c4f38999133a15d44b68cf9140a2a742e68e730d7631144f691a31f4545de8c091a522f22a848c58aa9232a2b143348a95083235ac5448063005600a4007800d001625f44bc8967133229c4681885b13ce15d454e85cd0b7203b40a481df22ee07f28d2d1a7039a35ac54480290056075c8d251a7a31645e46b58a8900c600ac014800b03fa047c8d2d1810291465e54a918b1ad62a24194838b00c600ac014836f01da465c0a451a387da08ac1a651a1885a0f5a8cfc3ed069a4676164844aa32f077c0fe81cd22ef07248bb51819ad62a242fa8abca2f335ac544800f001a002c8cb9179232a2b128bbca950716003c006800b089a35b41f09176a2f335ac544918b22f2043c2b98a9d1552002c007800d005200ac0a4857b13ce187c0ef884d03662a54194838b14fa007c20c885b0cc635545388a6f14ee25b44bc895d134a22f47e0836f06da083c30086051ada11840548f3102cd45e68ca8ac5001e0034005918110b645e28c0cd6b233a002c006800f152a4654562841923162aa403181fd1ad62a24194838b005600a40a480ed06de25e4538918110f14676544800f001a002c8cb519b856a0f7a8cad19522e9466629f8712a32f1784527519591122af279bc84704a63cda8c9c3010f01464615a8786a31f0c2c21e518d856a10b41ef518b801e00340058a53112a461a8c4c2bb07b9461e007800d0016293a8c2c3290716105c080836ea03b08ac80e4fc1909a0fbc7e0517f83be05226b6c38b081a35b28bec7cd1c8d45de1ec89ea9ad7003c006800b1ad6293a86ac477115535ae007800d0016294c54a838b22e62aa4005800f001a35ac52c8573153a213486a83291f9a0fbc1f68889158a224c00e85d3019a07bc8bb80f501e245f48bf91838d7646063319178a2ff213454a832907162a0c53e801f140227f45048e5712da25e466288bd06a20db469e8451040a0c5c803517d801e0034005917b8c3e45e62bd89e6a1ab435454a5177a2e62aa4005800f001a35ac52c8573153a174c06681ef152a0ca41c5812b11f631441b790d5883244726b5d17315522a54194800f001a002c2e88d6b14ae15d44f3865f1c4e44726b5ca9501f217440f7832907162a0c00f884d019a04ac47e88fb199a34546288d511ad60d3c1b790d30b7216ec314862b07da43528bac00f001a002c5294ccf819a173c6678d6aa2e7002c006800f228145c6135872ca2df1f8c46b516d91c215828b5c9a911820114066847aa2d302940b34423884603d41b751678cc6216c43c86050816054c1ec498f9162263a858c00f001a002c52b85e5216145961b78cdf069d458e22c84e0a2c326dc24e515f820216e2714c7371c5145763e586d919b9456e205865d110d3f262088fc89a7b1f6469e51598fb219ec43e419388a2064c22551578a1614342c85155a2a611340ca81910b29454e0cd81970b2945463c48da6a29f1f2443e514d862e3afc412514b856a1e028a4c41906d9387642e8e1ca28f16341a850098fda40228a2c2491951450e39487f904d5450644a8a52a27f224c529513d8daa1b5c451513b999e164a89cc31f050d40860158029204144de42786cea26b0c7c5524db3909a173c0668db31b6d44ce2e78e26a26308bc39b831f21da2664225512f90b6377a896c151029a072c0fe512b8f421dfa032c02f00520194894c4cf209e134a893c5cd03de35ac892c9d50d75448e005800d001e44864448a52a23f1d24393511d91122b1288dc47908ee315a88cc6691e21388e1188e22a22f1eac3d4806ca22b0e9c889c0e106c144462dd8e3d0e31443e3a884d2a21b11b4885c547095d442624b8499188d441e1fe83ff00d944164bf8846a207102c1ec51018b9e35c287fc5cf019a333c2cb50fd8ade1342232c465095d43ee50c8714a1f30f6416b83dea1ef0bbc10582a2a1eb0f641ee83031d8143ce39b86d30f9a1bbc878ce852177344c5214e2990961b4c85d8e28935715844d589caa1df0dbc869841711ad43b6507896d0de243ae422834c9ac7358c7058e84a1d30e8c1d08af4a1cf10ac1eb50e58a0a11ea871d0bb0ddd43866268bc094a32cc4009801114a1437e36b832d12b931561148c54a1bb1b5c19689a6a1b70e8c1bf50d5807222a486a50d98d26201c44350d783a2046286ac53f038b071462250d386de0bd41b850d1817e0cbc1a74c5d8db23172867c013002a00f2866c6771a75432e3f68726a19300ac01785aaa12b19dc43a42a5840e0b0c1524209841208d27c3c90513d11626063858921290bce52f8f8705e622545c250c799b2) (q (ReplayFast.packedGroup 6 0x172c54a8aa90ba22a241d2802a803f2a54007800d00161a6c00f8a99151100be400914a803f2a5434d800f001a002c8d8800b001e003400f80631562294c527800b001e003452b90b1112617a43a48064805b074408d40298ce636ba00fc0cd005a2ab419e812100c62ac434d8f9b005e00a4007800d0016007c1f6885512de34547178cf1132e27b41d7831914da2aa42f7874909a6156c2b78a830039007e34d833d02420ebc42980cd005a2ab47cd8a8d045e018c558869b067a04841d7800f001600343a4801f148624fc017802909a6156c541913f15712a0e0168aad045e018c5588f9b063e1cdc415828714fb1f2445b401f805a2ab44258a83003e333468a835106960fbc2cb8479237121561f68231069516ce32f85b480c7003c006800b230e16cc03191951551018e005800f001a16cc52b857513ce00b455689ed0d362a548c383a3146e08bc1d28a0700c62a843998f9b150629f40178029003e07bc32f8a91196642cc2da80f301ee124424b8f8b10aa17a450084cf12821d44143831f00392a46005800f001a16cc52b857513ce018c550865f152a1a6c8c383a5140e07bc67c8a010d76187442990c88b67003c005800d152a1a6c8c383a5140e0e8c51b8063154200b455689ed0e661b447cd80cd15222a7447e89e113fe286455481ef025621542d9865d0cd21c4c56287c9212e221a42ac69b005e00a42da86bf0922156c2658855099946f66228627115145ee07b917aa377058c20881c6a2f719d42dc4a9d801e0034005869b152a46fc54e4d6b863208b41434a9d8d360ebc2f78f9b001e003400589ed146e281c0668a9114861a6c1d7802d155a1ccc54e801d063e45ec2ad882b0fa635aa8bdc02f005245e642884d2953b00bc014856f221d018e2bd806295330e945274a91805a2ab4117884b1a2634546fb902f06960d4416883ef2375018e007800d001627b44f38063153200b455686d1152200b4556884b15392a468e08a90953b218c0168aad15820cac67740638016003c00689e7005a2ab44f68733152a018c205842b158a216c8e08a37109608bc54e8ca314162af466288790cc645ce8b98aa8953b0034005800f146e216c4f6869b1f362a548c383a50ae6281c54e80cd22f629bc43c88770cc61f4c8bc517b805a2ab4117884b0da22a0c00f8d13199a34544d3902f0b2a0d2c28984770c4e0fb48bd51b1a37e2a42031c00b00c61c348d88181001e00344f3802d155a1a6c54a91c1146e212c8de897119b22af41d28573140e2a74066859514a6187c44a8aa8a383002c007800d0d362a548dfc3a3149d46f6007800d001627b434d8f9b005a2ab454a822f230e0e942b98a07153a03341a583e107b146ee0168aad1506007c28991b988ee45ee8bd88caa3632a540068087022e46c28dac117070d464e33d8d3aa30709b41849192a2f729f400f832f065a228a34dc00f001a002c34d8a4ea283156c2664a0d81da2832896c6730b71448e0f7812a8d37003c006800b0d364504554469b8d36448c5625097805a2ab44248a95081610ac7908a988d371a8c34d8a890bea00ae031802b005244b234dd17b154219a484b8a9d001e00340058a531126007434d8a37005a2ab44248f9b019a07bc893862b23061afc8da812b1f0e40028dac00f001600342ad86690d3628dc54a8f9b005a2ab4017802901da03dc1c08383081609248da899919f2375c2da8e8709222ac43a484cca36b07bc53e801f1dba11441f68317129d460e84b8a9d22f62a84334800d0016003c34d8a37005a2ab442491270c5607bc0668a531126007454a8f9b150629f400f8a0113fa282472b88ff198a22f409580ed01ee0e042058edd08a234f41f683171fc545ee007800d0016294c449801d0d3628dc54a9097153a3e6c8108a07019a07bc8bd8a01141223fc45e812b01da0e042058451063e2a328bdc00f001600348108a0703de45ec8c151b3908621d28bdc00b001a003c84b917b1539460e007800d0016460a84bd1872366425c55451b3801a002c0078587232b42c45295097801e00340059187232a2b1484b8a070ae62a840f786690aea279c8d986bb0c3a17a486451b3952a28044fe8cf9198a16e488e91af81da102c1c051758836107446c511d90b619cc43c50b38cbe16e284bc063005600a42f68151029a43240e586cb03f9408654a85e120413e6e006800b001e0e2434d8a37072e27b2730c4910bde133a55ac8030d1e221a016c02f005a2af48ba8ab515721ec47304ab5805a00bc8da870b0f1245d48598ab5001e002c0068abd1f3627ec3e589ed0e6a0c7c412800d0016003c55e91b3146e0e5c7cd911d081645d48598ab513f61f2c54a8a41149a331445e909713d610ac56291af10ed46de183826c9f3700bc0168f9aa23b45d48598ab5157a00bc007800d001600b44fd87cb236a1c2c3c491b70492003c005800d13f61f2c4f6831f0e6a20945228dd71b2644728dbc815001a002c00791b3146e2a541bf838707120e940768a0713da0c7c39a8825148a23fc8db889500c946de2e585ef0bd22aa454e81ef019a04aa8dac74f157946ce54a802b005a0e8c1b151b184da0e1a8d7c00f001a002c42c8a3d2166294a8d6c7cb104946a617a91a8a3570834102834ca3530ba422551a79b9e16ea8d2c335134d465e36085350ac5) (ReplayFast.packedGroup 6 0x37066cf8b310cd226343718ac9011e01f403d8a8100fe161c80085cd01da46546e08cab0bea40dc58891270732404c07986290d363e6a927cb45131a0d9c6cf8b310b5a356c0f7924f14ea2814929cd9f166201f403d807f0af615cc5968b250cc6174c928c61f0d75491603e807b00fe4912927c07d00f601fc922887698cf2c546338b48a00317348004d9d842e090a633cd9d168a29dc45e8a731c5e319c03e807b00fe493c590925107c20fdc81b8893072e3e145a0525190de224c3c48e851681493e4c688711b3e2cc49278d9d14ee22f444983a316820c7c8488e3b1621493e6cf807d00f601fc81b924b9096297a6cecd9f166201f403d807f10ee21f442d866924962cb24c6cb1d162a367450e8b39131a2d126cdc797119528761c884190da21ccc1298a1d0e2926365a48d9d163a2c541c884191b3e2cc4927898d1076381c43b8b1114ee07bc45e8451063e366a927c7371b353b565388cf90b7126365a488931682367458e84191b3e2cc44c68995198a21f43348ded1651263658a831f1b3a2d246338b1d072210646cf8b311592023c0c98451089607a41f0886f0f12209476a8a4514822104421885d141e25e466286f1229234f4116822f049e0fc44c68c449b3b2d2458a8b45249a2ce44498b410e6e3672703c8491096381c592524d8fa6366a6cecb491b3e2cc458e8b15072236745a28a77117a29cc7178c6708322b24540889316820c7c3ed92152122064c228844b1b922c440f4894f07da48dc58c4d9d9b3a2ce403d807d00fe367c5988b1d1a4a2cb45a487c910e210f45a2889316821f3459e924f249a2174590925123f5493e5a4889300fa21c403d843d00fe40dc42582f31642493c3c09251856e491a927c07d10d2480c88f524d80f601f403f8d9f166234945968d03249715ec5944d9d96921f4c6ce52498f9a3b5676a8e84a48f160c2c089ce9a4b198c692524590b615ec5964a79883227a467c88bd140229c453c52439c4e36dc421924199f229c46814d9f9b3e2d2291fc01702fd48f643c81c30b7148ee8cf88d8a4730e9442b5237874e38ea858c317216148d60768cf2a46710f4918c21b07bd48be3e487cd167a1e045349018a02703dc33e85b88a87150c8094cfd9aa2331467e522d847a0d92915c41d038d48a65388874a44f15fc0738364a44b14d42a18822a447087c6515221883231ca90fc31f08a548766628c5110f2210c6395177a2ee1afa90dc363016239a290cc2cb0895485e20c8b4ca42b1e2440c886f07c2112a909c17d07b942968528562a423272c2b1520f917a3df2906c3e10695482e0f78e1aa4131cd46da52079bb221da902cf272239480e757826a862b10843ed8315049e24a219dc8ad0675047e0a8814f0162047a900c8ab0386236a6e0c0610b6a3704234848ea3ff1bd44228350a3fb134423284d2a3f70fdc1eb51f98f161daa8fbcba3179e3dec5e351f5870646dc1c051f38032039a8f8c40d06622a94828d051078547be15b8784a3cf0d8c1af81ab23cd47b61af91eb87e60fd403651e986c60d7c3828707035614a48f3c2e100d928fe4598a3ea3cb35442da51e3874e01228f0c049099936f62e78dbca3bf18148eec9a314e9476e2c1858114a9476629581af00d9475e4d2884910b6180430288790a7a06fc052818b05f2234446d8c45121a22ac8018167066e269a8eac83d10761e3426c876aa3a7283c4b690eb0de9474614f87749e67217c79951cf963a004c008801514a947365e68e63176d472e01380250de5472639387250942099c02051c7a34a0ccc45551c581b6038c0c051c38b9a21340679195238327542ca49c189c6270448651bf81722c32503cb11002600540088a06a3730ca41c5836ca363157c3148a8ca32b07b431586baa30f0dfc1c1917383ae046a886c4d3221a133a8a9c0b501d143ae41e90eaa22f2fbc7b38bbca20f42041b6836f04a603e45b050cf96da2e5c5c48b9b1e7a2e2a840cbeb21022ef2864c363016a39a2858c31d11b1425e22b85b48017002c88350218016433a676c00b19d93ff600591169f7f002c7df4ef980163be2782c00b1e09020e00580829cb3002c72c40818016020201ec00b007902160058084807f002c01f404180160102576c00b15d939de0058e768f6b002c3da4e75801639d2745c00b1d153b160058ec49cd3002c7344d1180163442630c00b18c1326e0058c9a80db002c0364c69801631a2625c00b189531b60058c6c9f37023c5408c55819a07bc42a81311ffa230c0234ac5835e06941ed4abd90b62ae633988749563146c27c4aad834605fa554c2d505712a860d28180838b14d40e24a95952a293a54ec24306c92a5600589cf18960ffc3d087ad0f5e1e9c54a8a9984860d7a54ac00b07fe010401d808504860d94071848f112a214c19184ca952319f420e887c951b19a435b4a8988f211dc62a469b8da2018c01581bb0d352a0e2dd853f0b7100ae6518a6100551a6e7c58c45050e0b2c45441bb84a20bb438a406581ee16e40dd812a80c708b4015c22318ad007e2cb822f001e11dc1a8834b108a0cbc8a986f111560b44467400f84520cb41a8400d81f204aa005c00f001a002c527802b003e45cc54a800f001a002c2e985cd151229641d290208057007c007800d0016295c52985cb219219142b98aa1157a))))) (q (q (q (ReplayFast.packedGroup 6 0x51c047809f0132274c4b485971bc60d2c238832b07c2017438384cd1642411400b801b043212bc87388112391017e6cf8b31131a2cd45a48b4511262d0403f807d00f6018481b8e2b164a213404d9253162233146a8888910a62d3433492772002449c59e80ed0c3e49d4596870500be0e0a4edc31f1a2a2a0202fc217248d017604d807f00fa01ec030903707c62c845a483e1131a2cd402f805d248e351c6dc90450575023e04d807f00fa01ec0309037131a2cd410f87050e0e49b4238848b16822c944ed808f068e0d0c5a2807f00fa01ec0309037109a367c598925316222c542e9831f139e2a064cb8a6c93b701fc03e807b00c240dc4c68b350e0e122c592884d013611c46cf8b3112e233645a292531622174c6b8408f8136263459a821f0e0e122c592870524ea2cf49368b4108e21e245a2807f00fa01ec03090371f8221346cf8b311592023c540925316222c542e981ef019a468c18f89cf11fa265c521812b026242440e182831fa637243e88f0281372d1458e8b49131a2cd404f809911262d0404d821f0e0a49d459e89db162217d42688491162a0c7c9018b390e6a390c50b8dfea40701844c68b351c562c7404d821f0e0a49d46cf8b49112601fc03e807b206e2c94426888910d210f452f88111642480c3935217825639f648289dc93b7263459a8b1d1cfa2d244498b411c562c9403f807d00f6018481b838b1b3e2cc490b89db1651485e090898d166a01841d48e0281372d2404d8a711b3e2cc44c68b3511262d040308b1524b62ce46f68b2911122d3420c866924ee21f459e9275245d026e03f807d00f6018481b898d166a38ac592884d06520e2c04d809912da25e41a88de3017a2c442fa814901da222490b836ea4b7224c5a0831f00fe01f403d8061206e0ca41c5873504a60a1c444893d169a31448a44e7d9b3e2cc44c68b351692224c5a08e2b164a01fc03e807b00c240dc1c5809f0132172c2e684d1165212442538b3911122c545a6873504a610649268e7ca4a7263459a8a79874a41024e7cccd0b2d01865a28b1500c24a14929839116390186945898d166a017c02e8061168a38ac53c8e03074e273c11e87052506489a53ccb45250e4a14929928b013e0264594925b09a22d242fa8a7916214a1e9429253131a2cd46f69286a517263459a92898e9e2d12943cb2925124104943528996520e9c943cb11169229e64c68b351c562c9458e92851b3e2cc44498b4113b7276c07c81ef0cd229e48005285931a2cd46cf8b31168a38ac59285cd0ba62ca458883a71c05390e3c492751c862092929c98d166a367c5988e2b07462c9458a8e0320822ca458881ef24aa494c5008a0919f222f45a4889311122d045a6831f200246bc8485283a4da49d443487c4a4ab005c11e8e68a4a7367c598807d00f601fc9299254a503198c35d4a0d91fe25040978a0d051537f61c58dfca4ff106412991b89aff07a46bf4d4d8bc2353293ec2170e5149ee53483d6a4a7367c598807d00f601fc32f9252a4f311bc27c52778cd236ba93ac98d166a1e9c5a4527388560dfa938ccb71a5d49be08883a10705039600b80e4a4db263459a87b1169149ae734921b002e47d2934c66d1a75499e20c91b8931b26345a68db19b622d12932c2190485263e1fb886e87e3263c1f85263856e1e02930c0e106c9497e66685909b2f005c0754321881a365a175c44d08a60bac190525d917a424292bc01724ad496e03f925988da12ba92bc2171cd1273e2bf857d139d493e19483709f3726943004a3f8dae081437847eb947e1faa71ac7d9105538b64b4834c9633376443e498d968a2c649278b45131a2ca458c8dcb8f92336a4c6c5ad168a2c643e4898d1b9638b43a485792391372e6cf8b311f362c44334898d16322d143e4807d00f601fc59288491b960e8c81b91270c3e2d24596924d16721d242c191c89b972c946cf8b311f362c440f785ad131a2c645a28e350f921b8c92b807b16721f4c5a087511b96006400d811b23e9495e6cf8b310cd201f403d807f0e921c94393849104ce16d467c8a0124ab1aec30f9253a48e2cb27cdc98d168a3e6c8388b389f372d147cd8b189c6b367c59892530b5a17442e68b11164a0e945658e2d967238b471a5253965237b4927cb391f3749345a44e0785960b442294dbb8a2a143c3604da99186011258ccb4516322c5439b8da896332c645a24d5b8da21c5258ccd9f16622c642098b21131a102c1b386e31592023c03e807b150201fc6dd8b251092381c5388a75141e395c4b68cf9140a356c33485cd200203b46798381206e0e241d28b11162a449c0668629003d381e6cf8b3100fa01ec03f8f9b165249142bd8e069f3721c46cf8b3100fa01ec02f807f0cd221d45a4885b10b22cb459e9247056e0f7c8fd86190f0a325c3d0881304ce38e6123821c9ab7367c5988b291ab607bc9294dbb8ae636ea703cb2d1b83198c43a4dbb931a01ec2ba85790aee36ec4e783df04360dfc1c38c67874a046a58cc98d1b3e2cc4371807b18ce2ce43688b45249e2ca4334887d14e229d453b8a0f1cae23fc4a0896d19f2375c50288bd0e261c542488499092e09246e088491096381c5928b19074632ac56a811a9b83367c5948b390da22cc404f80991b822c9471685e91682132c2388b150dea0c7c11790911c71) (ReplayFast.packedGroup 6 0x2fbc972cb7525c70c7c84850c58ae62fc42ba8be5218a2e3c1d383a316b22e9c5ba92e3112a2f9a971cd2514ee22f48488893063e2fba970cff31eda3492862c5730aea2fc41c4887117ca218c449889517de3c3c43c8a77117a43145ba4cef9582212c3688ceea5bf012426542b38566004a96ec23907fa0d9277fd2dd07fa0ffc77f52dd86ca4b642d18ced10dd4b6e1ee81d303014b660718364a5af1d0c04d52d58e1212342d092d390de4b461fd83f900d94b3e1fd8ceca59b136446c4eff80da33b477f52cb992e1e0463682e12593147c3e343ab86be0eac1b252c7900e221c2a9872ca4330b4490c519d859a4672962c3910666092c8a452c3830201b40e983f905560f5a8ecc3d324b5411e8238c0e80bb01748ec51e380ba478a8f3c05d23cd47b602e91eca3c301748f051e980ba47a2005c05d001533b602e8cec9ffb01747fe4ef980ba3be2782c05d1e09004e02e801280230174008401580ba0052737c05d1cdd39de02e8e768f6b01743da4e7980ba39e273ac05d1ce93a2e02e8e8a9d8b01747624d1180ba3442630c05d18c1326602e8c989937017464d404980ba0122649c05d192501b602e806c98d301746344c4b80ba312a636c05d18d94b061ee83d71543074c55052bf9806447461e52bd80ba01f400880150026010439552bb8f421e0a31cc05d0c7a18e403652b98352444a95bc1a3030143461cc90d0a56b0b7c1b2502b80ba00548154e4d80ba1a3c3488e4ca567229c454832d1a8d4ac602e8e770f894abe20c8c36a55b2eac1298c08a55720fc954c41906dd4a9e2bf8118a3d701748f550a5835e101a82fc6b720be4292952c05d0e92133426485f500914a8e02e8c4b0f014a8602e83fb07f20f3c0368c6109e2186a816c05d002a40b294fc05d00161ec4746501780ba0e0c39490170e4d4a7621683d7060a221a763c1db1d8d34b6696902ea5370e3412987330da2212c11786f514162854628894712e60db4143843f06994a66184826aa52f0174321864700d93c8618f909116d20e9c39b844b07c2064c5a38b07157e1b44129911306be2f8410f8849050e24fc49e8d13194a314465186f50e320db43ca879708ae233c4218f20a52b005c65583a301622b42949c87d252337646ad4b198fa62c64743528f883221f2946d2852517160c944c58114a54a1e42186691c4d4a1661e928390b6300a93ac7850efe0c1415c526d863a41fa4f5c05d0026004400a89ea91d7040c06888eb11e9496e18182b8a4a7153423584f889e7006c27982ba822b04541c3524d8032046a923c809110d44260e89108a48b069c0fd522f8e7e1c9a913c7430e4d45a60bb83dc8383182430081c122d10dd620f833106e904260848080a44307a44a7520385221db28ffc2690e4d47e64d38a6f10fd471e16e83d6a3471f7450e515d97160cc45c451318b9a197c35b4d8f8716363a893cbc3045e2dc2891c38b072e2dba32dc0670cb5442605b817ea04301740089020a1e71b4487950ff8da233d2879c7130e661cc45c050ed8a8a146419150e590be405680a8dfea1bf174c0f791251681437606683992245435e1ef821b04d943362e68cc3108e126424b897f1c41430e21783e31799428e1c585cd065203e406681ef18e625d4095509f80ba004c00a801114a5419626784d10a42123a80bc1d719253fde1178cd29f8711c42674fbf861201f602e807c9e13017434a8f09002600448e7803f007a0e1a797c84b1e5d3e6643190a29f271cd48ae4f1f90963c7a674c84b19d13e2e3c590f29dcb21c47724281867a0a027afc573244d3cae1c992209b670ca46d94e5b871e396a5a4c7931691203642590c2901701740d0806c8cab202c045880c8ca3194403486549357025c4d54f25907a3caa790c845238d162606685889e3f0e5c89842f390e20bca674c85d19d13c4642591fe80c700940314a89804a2a22781c84d224d3bde01c91089ddb173c78f4ee5867a0bca669c84d19a50a0643882809d0721647af4e53806e3e2a722c85d1dd9390e424925e999f21346674e2b909643b2711c84d21fd36ce1c78db29bdb21347904de3955e3e4a6d8c3b11e21367e36991f89b3321346f14d4f8b9e45ea6a3c3972345348e42590de969b1cdc84f4b499096388a5a2c84b21b92d064268f98967b218c8324a618e66298259cc45d1e492cd642f8f8c9663155c77b4b298db23662592c7dd1c8d003e425800e838b025c0e24b2190b6433258ec84d202d2c564268fc2962321747724ac190962b02564c85d1d052aa63fe872c9503116487249cf86023fda4c6c2191551051e05b90d6813f01740098011002a27ea04dcd4f011d00b605b802c81330f641c381d11c8a046a047c05d002200540098aec80ff0174691407d80263efa03dcbe1187a40045f9405d931a2cd4944805c80c30904384405d80fe01f403d8061206e026c02e8399168a494c588405d81362d2403f807d00f6018481b898d166a367c598809f01322d147159253164a2c4442685d3019a36c45a6805d165217746f6857b248a134c59c8b2d08e24934331805f939e3d6a02ecdb1169a263459a8b451c562c946cf8b310136494c58885d3013e026402e8d510cd2017c729405d931a2cd45a28e2b164a16b403f807d00f6018481b809b24a62c440668d9f1662174c4268b491126)) (q (ReplayFast.packedGroup 6 0x1b4c6a053c58ff64ef29e1c84918354f069e0885d10b22f1a9e0cbcf10c230c29c5c0b327154efe5e68861185d4ef62c0858301054ed69da8c1ca777297c5e653b9979a2e7c5608b84a76701a40358406a6fb212c37a50cfa76630723fdc5750ff6433c9be86ff275e4edc009817b03b6186c6f482b70f021d0c3a68812a76f0c1c9d8c2b104394ebe216842f00254df686787fb003611c4247840500d647bc25a937d03b6004c03f82b1085a4ec43a893af273e30f460e8c2f170a3e2c61a53b58dde4ece617878b18694ec60ed8013056201fc61c93af931e38e29bed1ef08161cbc9a8861b273e05ec1e9801300fe0c2c2168427043a3bec10f8c3d26d64eb437a8a0b185e4df461353ad96f6305460b8bad164a4e8e6ec8f7aa72f308c7c58c20a6932f6c5d28bd717ba2f645b987cd1439433e3fd84c1096a1314261847127461bfc3a184890e9e1d349cb8de92752004c9a481db2752004c0eb85c9219e227a9d5c85d17994d3e43c887726be1f4c9bb50cfa752004c0e681d708164e54138821d055a01b4450886f00160f840d590cf02924d3c4268bdea69f30fc9a78ccd17be35c45b353a986160c0c3c053a585e62e729d1c7fb096a006c238848f080a4e640349397043e005c397801302fe0c2c30d877f0cba4e8c2bd8efb0d3e4ea444a939f274e4dac2058c3d10f229c450793a4a75330e444b8752a74f409461e53a58dea30729d1c01702fe4e86442861aa73f30744248be0a73b22f4971539b96de4b8c5a95397a72e4e660ed81d30c354e5e009807f060608729cac4330862004a3fdc5750ff54e4e11c806ca71706840bf537d998a2c929a9cc3d185e4b9c61347fb8ff6022c04493530dfe4df427484f52032130c262843b27164e464468c38a71f2df45e28f67172d49161af8365074249129c5c017081630e4437800b086a4bac10e837d06ee4e349c58bdea71b05340a781a701d54e2e5e58c0f16ce4e266f68b9ca70f1b6438a538597922e6c6068ded16c94e0e5ed86d917b14ab69568b78a7032f745cd8d7116c94dfe5ed92e717b14df63fd8089011610ec9a986ff0ff6022400b934d02fe068c4379359a03230e29a9c7fb0116022400d8017091e1014034817f08764d36347861aa04b216461747fb8aea1fea44dd02518591fee9ac875126b21d349ac801b0e5e123c202806b23de1d1c3fd93530cfe4d34123898f11354d369be865d079a08741248c3b185a4dcc61247fb8d1e1fec9a6537d90de226a9acc57526b14dee60e8c27170a2edc5cf929b86524a6a9bccc3d17e619a4608535da6ba2fa29bbcc090cd22faa9afcc3717de19a46065359a6be1d3c9ac5371985230245f58b7d18422d8493b936f9eda4b8a9b6cc3718464b9c6155359a6be4d6400d840b08e21cbc247840500d614848f784c3098a12d43a4865526ce1974344867f26d635044c7886f048e0f841e6821d04924db49b7937126eb305c60a937390b24b9a9b8cb1917b22df46108b97109a3e2a9b7cc23185630643ee9292a6db30dc5c38c1f1f223c7c5d04d41986a30f45f98c2f183a2f84608878b10921bbc6a09276a6d7373460b86d918294da66098be30b9a2fd29b3d1ef26cb19542ac536397e219a460753619a821bba9afd35926a619fc44f5353a6a630e29aec669180d4d6e4c78c38a6b31a3c9a98c390e9e15d400d868f080a220c9a65357a6ae4d645ab85d117a94d662e685cf16b94d5e5f38bd10ba62d629aac8bd14294d4e9a884e925a54d4630d83cf10dd1c86390821ca69f25dc5da8b671cb62fc29a6c575091e148425a8558a6970fec03653498d060734367534798be0db29a2c01120554d0e3c087a31d8a45a68f59168a683075c0e883dea67f0c1c21e428b845e0e5c145533d8e9a34da99dca2b14314ce612887e10e294c7e009931ea02b1b6480a48a5909222927c8c789183e1014247877f0a4230c4268878b1f214cde19c895aa66b1ff4443533393221092910d22108a13d260ae8f48a6630c1c135532f8d2a1a4c03e532d82160eba995c2671d020dfc994c10d075d171e406878b21e104561348387022a171c77d532787de114a48cc96d12314c9630f8b40a64737b45b04385886604341c244ab822e4bfa08ad1b5070e045497f84ab007946d621991b4a6433efc39444ab89561cb298fc011002a292298ec55703b60c2c0094c658522319298dc8010ffe408298cc931119d4c5e08b84331d0215f42bf8080a62b13dc93a5203a4060f5a989c0150022004c52c531187ce253a987c8d7261b2304023530ba04210c47df8886a613200c44353079cd2039c982c06704854c0e11e8362a60309a4218837ea5ff201c4049020a5fb128c2e452fb8856221a694cd290d7945be3f2916ea5f303741b052f78a5201b297ac97912ba1b6c71052f38f0e29ec4e749fb8b02160c4fd52f18896346c1a652ef874a0122761c3f91d854bb6430885f177d4bae16b82bca5d335d44a752e78fba38fc6c950c5882615cc8628bf2a22f1ea43a08ceb0e4e494c10d8786a18b15cc5f885e9218a15cc438857517ca218c1d88bf111262254787887914e229dc50788bd25ce2e3c88b8b74a5cf15cc5f8889317de215c39785790aee29649738b59222a0384005886b10d20d8c2d5821f043208f4238851b17d21e14379878b17d94b9e44a8be71126) (ReplayFast.packedGroup 6 0xe5c426832b1c462d9c08681dd03be114c4cc8e5712da375c2cb8591162a1c5406386290db6407aa49cb571efa2dcaa48cbd5172635c45ae548f97e22f7c2e78b66a91b487c5be548b96ea487c5f7477d8efa0ab430d817300d9522634880870112221c3a1880ea90f3ddc5475081977a2e9c2069080a3b73cf48ed548584c60e1aa41c331198552066058c5d1811412e77e93bc82ff3d0c597411fa09630e4a1785750b06123c260840500d2130c08f946f113e05fc25a904b0ff651843a9547fa63208caa3ec40d176551ce2068ba482ff30e4a1785830aea1304202848f00d2130c08f946f0102412c44f8087011210143fd84710e5e1a4430d888703a2203c740817f18654f4641286c7863e2dea0bfcbcb183630b45ef8bb510c21b4c3c593c327a1047e2ba848f00d601a42028583187250bc08f877f0f0a51b493a411f987215d4202942f0b06123c034817f0c36131426184b510de412c3fd947d0d021b1c33f8e710ea615ec32e85830aea51e49f78fbf277a3bf48df8357023e51caa3ed04b113e30e42ba8405285e160c247806902fe186c25a904b0d1e2204a3c8752a8f70cc45da5479811e3bec576547784b651d607f8ef6a8e72f2c61d8bf117be2ed45b38331226551c6058803ca8df1a0ca2f546d82fe0acc2ab861aa8d71dfc1828784a8d351a43e98bb316222f22a34cbc516222eba785c8051e15519e5f08b9f1ae22da2a32c0871025518e40282a90f01518699a8ed10d22220455487810602023aa2fc61b0d9e07240bf545da7422e72a2dc5511bd1412e82594598aea101469a54579836212c5ce545588322e8a9b1d3631875514e7d483c2a8a30acc3c0544f855a1e12996c38706fe4cb401e544d9bb238729c5d38b06c9457672f915ca0971fec3979431278215d42bd8571091e10140348747187221bc44b8e71289e186c61d944d0492412c8dfc38706fe0e848df544fa7824424a278c3b289a412e5c1904b1769513e9e08387049230eca26cc2d181e30945f8866925cd512e5f68c0b286a34baa24c38106fe00f41319020a88f107c5d254459eda3fcaa21c4970b6951066ec887ea87f303c5b385d317bd50f620f8bb4a8772f3420f8bb6a873104c5e1543788262f32a1ac413178d50ce1178b9ea863222c61c542f8c7615c23fdc5810ff5406680c87d30f9a308280ccc230fba30aa6f7c429084e427a3fdcdef0ff61bfc80c47fb8ff6149ca16c575091d46262139188a1372f7c9e193d9183630b484d8c32a82b0abc3c24def8b0237ba7ebcfd717d137be3fd94091bdd3b3e34788031d9d37be3fd85710e9a37bca0a542ba7520abca12c7810f0a13d4409542183ae40829facc3b185a2e0c6128c3327ea2ed26f7c7fb0ae21d3437f8def085a0c942c18c3918c20fe417194018556293a6f7d4010e9e1fec6f7940128425092a14c60d0efe155c4095427a75630f2a12c74d113d508e68492e2a84318d461c4def9bde1fec30788830efd4f765e78be327ba2e82a0fcc1317c62e8486f8b6aa83b18dc0364def8b0237baa0dcbbb17c63b945c6513b86ca0d7c1d080e687372f7c5e58b8316ce2e74066839b065644eaa0cc1ad035e0d926f7d401091637baa0bcbbd01f22d526f7d4010dfe1fec39784c3203213143a1874d1bde505661c93898c6a227a9accbdf282a4e926f7d0190c3a11c42bd935918c218d461f9389282e02f45ef8c2d170630945da8c330b2637bc9e454178b062f7c5e58c2d170630945da8c33149e21841988f9325ba50564268b9ca71318d43208c610a4e10cc0fe8583271203ac073800b27bf0e841af538988164f7c5ef8bcb181e293c5b392dd2711504e1988f92a8230e841b1540f979a2e7ca06c3e32809502e3a8889ca81318ec61c540787c250165e68bb7184e30d479e8b84a8071cb49b554018aea1fec2c08570a7ff022c21d53d9942633642c88bdea7a30cc4871539796fa4e5c60a4af19a264ed23fdd3d90ff62bc49e8904507f20fec1e6806d0a361e129fdd1eb06c94fb63a8874910251fee9fd87fb0b021d3c9f653fd8b0602029fdc7fb27b215d4202939927f64f1c2028015091e01ac93a53fb86161dfa9eccaf127b24f449fcc86f27ef0fe41fd848900d94fd69e493f39bb22c929f8cbe1109a2e7a8fbcbc523ee2dc29f7c811011d4e965e593a518754fb62c18a4ea7d34fa45e653eb979a30f49f4cee5173d40368068ba0a7cf2f143e98bc8a1032e9c8408b74a7c730346048c0b17564f245bc53d9a7c61fec9ec93bd08754f965e58b9d06560f12811d023150d4f6644293d8a7c702246f49398a7c30cac1f183c4a7bf05241bc8150a7bb213452f53d98ff64f642c08583277a020421a53db811610d29eccaf10dfe1fec21985810b0600fc01d803d27ae0e0c30d938b02fe068c0cf901906ca130c0a483ae95e315d457853d79bd2119c04253d5a24e2e2a9e9cc1d10962e7a9e2c0b702354d4661787dd184d2bc63fd840515e24f449a88885278a22549e953c595e210149e893c527aa4d444429399113e19fc9a253d595e210149e89351110a1fec44b93d38b0215ec2c18e58a7a31fec94553cf802200729e6c58314a54f2e01e91f4a793094c62e53a187162ed2578c40527321fec9e2843b080a4e649e38af127414f1e2c0858301092bc600a801115e2123a6a0cc1d185e))) (q (q (ReplayFast.packedGroup 6 0x2ec2a2cd3491f22212480c937126ae4dac42c945904924ab410e94c9052221d45388a6f1cae28ac64a9380a8b321649ab92e70e2a532450c8ccd292150ce60f8b8717424a6c5dc5371a6e230a2914c583146e00fc04189f3010a02044fd89ed06fe350694d91ce898315ec2ba872127ae4eb43a884710e5e35049eb8583275a15d439087490ea2294c247806b1c8a091c03484b5080a130408f87fb28da102491453d78e4215d49d6848f00d601a43a4811f1c8a1fec23888890b06294c42884091d5e49cc9bd53ad8e9e1c829b8cc23269a4dc29bfcc37170e2ee49b3c3291f2548a61ec8eaf0c2e4d9c9d84ab59dfa203a390c57b0aea3914238872f275a1c8461c886f07c22ad44459459112e30ec5c18bdf18362e746128c2d26c608bc1cb93c30fba21648e99228956b1c849d68752947b50cc5c247218aea4eb4247806b096a10142608583023e39143a38247187221bc51e889f26fe51b42c193ef27ae19fc3904a3d8aea123c0358e45048e1d1c25a84050b06047c3fd9461156a28dc4f98aed003a27b451e87c90b8d52a61948e28a7df020c042808127dd41be83788daa9334abc5d9534d88322eba90bc0f9242d1c869a6861b0ab20f44390534d8e3e155c10e83d10c352ad655a934d1d5e4b1c9d8534da69a0f7c10e86170e3e221a9d6c11f09124b4c61c53979856487c5bf50bf856e0f7a750d1eb1d424fea722c5751c893e465d684192759391608f87fb1c8a149c2b891eb0e9e0f640be8f90828b0d940a2835e9c8b047c3fd8e450b06263c238872f272e42fc3a8874914a647bc9b590cf273e52a255ac17b0d222ad2a40c21f0de5468e5f58b7517da468c5d3546d82f61a0c30d53978e9e42fa9a6c3d105622ad49a69396a8774ef415d542d8f9a2eca9d8d3b100254f5ea3c904b27dd4e5e3488012a6ff47bc527535ba3de02148fbc77f28d6204a85fd35b023d3e4637f848923d64fec1eb83d92802202a722c51b080a47ac37f83d707b24fec0be880b055e0aac9eb411f916a50eca17886f023e39c4a16411f8aea50ec45a942f023e21bc1ff800b0a360ff41f0889511262144427877d0ff611c439784b5098a1d247c8874929721cbc2bd946d27824dac9a4937f10924e5c85f8e4514e2375c4ae91f706622dbc5d88f8b17654dfea1c93aca17f4d7ca648bc116f23cf45d54f9199e6436c07691090492367430d949906c6197477180bd25e64f049b5936d1f2240649bf90bf14e233e46eb87152902533e8008bea9f2311c460f8be326d23e4445254cd94be5224a4a8bc316e22e2c3e685c6a9974cb408d54c9a6be19a45f48b751f162fb2770c08b1dc1531e040909ea98b30f4a61cc27183a30d45c28bb729831f4c50e54bf84d20dfaa2fd47123e950ee2ba88b50efa4e7ca2f943b277551b6a35877f24ea1e142c193ed011251b2a1dd45f023e22d43a48751091e01a420285710efa1feca1d885107024cb4884861b0cfe160ca24545f823e1d443be889d023e22d43a48751098613043be87fb0ae21014247806b00d24ecc19394b10486086410b80170f0a51bca2f86550cfe0c3484f54bd9bb646e2a5dcbb31ece2dbaa5ccbcf185230dc5c38f3d177150ee61e915d179a309c61a8b85173e2edca1d82530fa631241c68ddca81b50345e654b7a80e0d92a5acb6d1bc22e22a59cb6d1cce2e22a58c58307351df608f94b10e921df2a58c889023d1df62ba877ca95f30545be8ac1172d52b65db8e67295710341c8897913323c823bec11f08e21cbc45a848f080a1d443be4cc98b9a275a3bed39f179a1df46138c1d170a2e7c368822f19922b023bec06b273e160c3be824304321e149b590cf2953309c61a8b85185e4ed418f87cb294b344c5218824916b1d3c08f477d80d24ecc1cdc36506be0e9c073411f823e1df461c863b0e9a1d0c26286350c823184261861d0dfe11c4397857b187e2aec5818b43179630946198b83181e2f7c5f8831f294a2ed4a538b9d109a0cac1cb83e3073639ac4e989dd1aa225cc45e89e3069e114c7b38fc9044202f406381df081e3bdc45a8148a94f0ff4a4e54a5863e094c1c8840d1cce25dc4bd897d12f233346788c7b12ce26642c8828d1aea424441e804519721c5446087d711ad528e45e8f66a9431f4c70e4e6784a6399aa4fc10d204140ae040902aa93b160c89d53599eda38723bec11f0efa30e4437848b09121d340059358a93749bc5b354999f0249aaa1ec37f026e0e1a80fc879286a1f74a2d4e459c8a407c5e353f5979650f49fa54978b06388aa4acbc91dca2e6aa44cbc71dca2e6205bc0b700793fae7f58bcea8b7104c5e2532d83b2074430d501f9b5e2f224f5ce1d17991df608f8c39111a222c43787fb0aea15ec2c1877d13d62ab455a865d0d1e220425a9479203d476e5f58db716c1407e61f83e10912002c5e58c2d170630945ef8c33173a218479e86d9109a0cac5da89a713c2388c07685b917e1388e1c3807d290a00fa55ac88728b6186a4f5c3e1023e1bfc3fd8ab50e86122400589eb0efe185444349eb8b06412c7df801313d6027c816801d265a476a3bec11f187222342c1888b0ff61a44a448081110e4cd42bd87c9010e15d461f886f07c21bfc3fd84710e5e1224005877d0f0a087430c824904e22aec5818b4317962e0c6078c2517e22f7c6198b9d063e) (ReplayFast.packedGroup 6 0x1f7443a8a75140a29c472b8a7316862c0c55d881519d2247c5ce8897181e3a848ca88b1119e23bc7418339115611dc24a859703ce0342750cc0f29362f7a6fac57517962e0c60d8bdf184a30b43ee86d116862c0c55d8a1d1c3a2ed45388a7314ee283c4b68dd7123e22f46c48ac12536364c99c8b9d0a7e092444b8c0f26c619bc9378c4516ce22a41ce83e71fe52d262ba8c25106630b43ee885918722e0c9c4872f1d424b9c43a824904a2094c1268a7114ea2ed4507896d1bae281494d8bdf18363624a6a8b8316862c0c55d8815112e303ca808b9d1bea08bc1cb8b4908ee40fc8ca905f11961634a925501981e2f7c5a18b031576263c30e8c61057e417ca4dcc3f0ba6526a82fd1950d6e22a42998fcb9396550a750d549187120ce2ba8bdf2712309461c9549098254e45c18c1b1d422f2c6748eef173a29c453a8897001654d44bc8a05181e187463088331cce3f2c5da905f1bce2d9a82fc3a106c20d7c06b82d52a013a8661c9389098254e4aa08b9d2a92205444b8c0f1d424d2c213842929ce4d12750cb83072e306c11794d517be30945a18abb176a4f5c7508253065228748dc84790fce25dc4be8d15140a0d446a3858d0b16417aaa0c00b2a6a318441982af1f963164aa05549912e15ec9b141e780b622a44e881e6aa8f1f9c24c871283cf31142b181e6aa8b10a42139344aa8731142b181e90d7955069098a4eaa7f01141475531a3d654c2a9ec093012a1142816c011205954ee2998712aa731e84278856d0c7e14b2a9bc56d0a594d2ea988ec3269554d6005886eaa6727242b1553187b20f5c0bb952ca1c32174870552f84a21fa46ad552d855e01b2a95c6330a5954a601c80370e31549e278852c9f8f22a41f88fc71889499616a9264a2c707b4360453b8a76458aa92ccd706a1548e1f7844caa43033ca8fc3ef069507ee0e4819f03f554764d8847aaa3303b41c154f19846364c6155389a71230ea9fad5192a394e2661c811f0e9a53c49fa87a70e12309461987d317062f2c61987a727123874209951914ee528c5ce551d847e3184822551b9dee1c4aa8cc2dd0f4e08f400584f124e94fd6a788bcb0e9a30cc9fa9019082638745398a771c5e22f4a8b8b9d186630e408f872f17060c7c412882b0f12156c9c483e10016112c227863f0a5a0e241ce81df09da1c245b3889f047a0d742f8814b0216293aa8bcf671705545611f951398c221baa88ce1d17154fd63a694f10e5e4fd29c4d38910dd543e5e48c491765543604486831bf153c661c94f119da0fec0bb874d0f4e40643c48c25185a216436c83dd07b20a44205876d164a542e5178a72aa1303cc77b5507821600f2a82c6fd0f52479aa81c6db0e254896912853f148a375c5945425a30653fc1319424aa03316452754ff8436460aa7ec29b1195047e37d811ea9f7186c3bd83dca9f321e443a94990fa64d32a7bcc7b18b94f5e9eb8c3aa9e3130461c94f10e1253bca7b858129ca318482283fb00da13c42c1935aa9cb0b74a1594e5208953de41994f394d21e02a78cc3b185a309461c84c10e121d3432a872f113e2e0ca778a69173a18d443783fb07f20c9c1cb806d048253cc2b58217176a14b427494f129eb10a42138012a9e7094c7bd832918fa4522a78c3df061a05ec00954ef931e08fc63054eda3de0adc10e84f50f020c2440954eb985e37fc61a514b8fe6452aa74d3a91d695076319941ca38f471c12054e789ea1fc43bf491584420cb412689148cb701ac32d5461a83244eaa17c3d907ba0c0c15d54098e12160411e8a4e916b3abc45a53c585ba102294dcc25165230b2260c11f0e9213023becdf11b9113062608c390efa1604a174ea1984a2e0c94d8c1a9beb30945c18c1b1bea2e7208fc4c10a4e047c3be8581091d22d6a30826c8efb1df424188b495e3104c7f547fb96ea2fac5f68ba704a64e1a3bec74f0ff6130461c863d98c218e630890f88c63020c40745a7a3d60e6a240cb7304a62e9208fc11f0efa5024260852729d615cc3fd88510c6218ec31c85a90c7a169c2388ea1098a43e40bd81fd02a24f141c0937a823f2bc4240811e95e3130429394eb0ae618c4a74863b0c7216a43fd84710e5e3a849e994e726d64e9c61e8af114de4de49b854eb8e9e5022a74c7512811539e31c94e5a82a184c87c54e3808200f42e454e197ba2e6c4269494a9bf30a45c38c3117722f3c9e48c7d1ccd53765c08c231766094c9b654db96e62f6c5eb85c7171938c67188a028efb12043be54cda7ba5334a6cce5d171a21245ca546186025182a6bc1e918894a6e94d8bb4a9ab4f0c5ef5409a81213062c084c0a9a70e94a6554d18aae20426d9cbdd17de2ecc6d98b64a7172ab49c5501fa03e21d2a64cb8d045e2dcaa30c2fd05c5516643c93ad1b5e52629ebc41917694eb66aa8bb0a6a74e9c9a943d187a21e129b8d01910e948a620c8bb09d4f05ec1ef4e459b5e1f347534d418aa6155c3964721a762099400944c385560872260c11f1c8a1fec23885750b061c843a493ad080a13048f7946b146e00fc01e89f3010a02044fd89ed070e3502260d3ad0aea123c0358e450e42091c3a884c5098601a420287490b0615ec3fd84710e5e4f5c2608851112a48a4a2c932d07024e349b8545981d607f40a8811b07024dc69b894331f2251645cc8b7f2536)) (q (ReplayFast.packedGroup 6 0x2e945498b1b15b621743e984131c3a19a42e692931c8229c453a824d092e33e44ae8a05200202ac8ca8c56952b224c2c18581295a2a543d68c4b10d2479c1b0821701ba461aaeccbc9186e2adc57f8b3f17ba2e0460c935f181a2fbc42e88490da23bbc2e695d914e229d45078e5719f225745028f23200216d40559195295a125c3c4802a877f0efc61355fd863e4bc2afdc3a3282249aa91ac40b24690efe556874f077d57e6522882a94cb29948dc55f5a04200449c655bd94be2e2a1dfc575077d329e1148ca6877f57d455683bf2b7a15ec44890ada7a61cbc5e68b07168e30d460e8be1170a30445f98b9f147a1b442e6832b15820e5c18f83e312de25a468a92f119e231ec6a889970822103c1478cb914da42b2afbc40f206157d6ade83bf27a64faaa70d4e1186d57ce61a87d3187957c660c87d3183d51960449464abdf2f345f08c3d18222da45cf95eda86e37b2ac1d58316d157ae29587c6abd32fbc5ee8ccf16c9579e5158eeaabcb40643e58c30877f15d4556874f077d543e1d1950ea79f004c9e7550f823e541438485830b0208f49e553a398562e045d993a32a1d578e6558cf30492102c9f98c5cabc300f465543bf8af60efaaefd47115a10efe55683bf11223074ade8c35187a4eac5c295df219e30bca1b9248abbf56f461a8c3d0fa630745568b852a9e530c5398e2f1d0a1e24a5655dba04232aaa56d4251956436c0eb93b5a75210ea1dfd39f2b7a1cbc5e68be1170a52b49df8c35185e1f2c8678c1d0da22d1c5838abf063e36d45228a43149a283c6eb895d145622f49da8d890de2356c19c876d08ee09d401583bf032552b66088c1d2b7a30d45e68aad0e5e2e14aed94ad0b06160452995dd0112200c27a8ed32b0a562aaeec3a3272a33cc86d9449042e043493555db8da2304461a8c3d26f24eac3e9887514e233e46eb807b1d0e3784076824919562edaabbc0112aed57665c08bb32af225dc73355d7843e02f41b155d59a12399aae9c96712bd574610b803ea88f511c5dd55cf97ea1f745f655cd97b61f745f155bd8ea22ab2abecbcd06622eda556cc39155a2e0a80acbf1184a1f2c43086d916862c0c55d832b072e21349c5901512ba256c2088499148a25a446b8db5162a0fa4a04c78d11952ab6abe8c332b7a079c18f95cd179630b44308c250db2047c39785830aea16045278bdf2b762ab444395c31906569415e938b173a08f4a04821d0f760ddc8f3538b865621347b388bd108d320e6128bb52af631f49e44aadab7a047c2c08583149e56ec630857517be3094abe8c332b9a30b43e58bcb10c21b6439795912b9e15449c5861b173a2ab4195884d10de25743c48c82ab9f564408f95bb18c2203c77e86fd047a21bc7388aad1bf15736ade811f179655f46198c2503ce30e43d38ed30e124fd45ce83e3170629a479e8c590f021e145da880509e215ec9a284af086622342ba85832ac6293c96f82172b9704341c355c99f462c72ae3cc610c1e1ebca27550190c20cac4238959131628bc9f08eeb02a65402ae2c0cf2add570e2058886ab832094adfca29148156f6abe8752a2cb03fc0639164a7b34f64ab355bb8f7a08ec38455b9979236d45b855b78aa213eaad6c86f19da1bf4ad655b5984656ce5d98e67170156c66108bb11cce2dfaad7cced10de1c2416e8400ab5b06841b255ab981607bc5b146318b0616049e38630ab5330345ee8b9b21ba2d92ad3cbe917de367c5f587cb17dd568e5eb95a317b14f6e04493daab4b10c444355a38f96367aad0c4f11b59567e2068c72994f112c22682e7036a329aacecbab174a2e245a08b52ab3754d4278877eab332e543688b96ab2f31843078a7aab2b0f8c5cd55938742046a9c5c5830aa24f1c30d823d271556460448087101d563e7fe87770c6e563a769c8031da5563e0b9861aa5bf17dc96f50318db61b744538ef7206216d2775c6d91dd5563627a8a7aab1713d45745589892e3202ac3cc6905ae101aabcd57917655616034852b1b59560e5f08bf31b7a2e7aabdd57b184956065dd84811e1a2e92abfd3a90f022634384557da862079aabdce67176954e64309538aaf30cc44d35577802600544f955758f924beaab9c42d1e0a020a174cc7b1c5e1f5c6ad82e91049421e3eb8817210e3112ab8c2af24263164524556f818e2a22ab6c1b703e155ae53889791e5555a64cf8b24aacf1b446518a890ddd559646489b0aac743b4191854b0efd484e15792129eb7217479a8f5aaac30a4464a4f3590ba3cd2aafc41b129d55765158c94a71313c496841e7a712079c3a9555b9456367aaacc4710de5555e27484ed095d55564988232aaa7156c415462d80b627e43165551856e0872aa7cc3529422f32aa6c1a703520d820f3c1e718754cde99b88a2aa971e8c7505549848608646fa5543906a21baaa0c30307b154e6195895aaa4b1304296550189aa186a6d6cdad0c353cde1988f36a937269c4bb836c94a300545285315802e039a74dc8591d354b9e5e0832b17254a6e7778b8aa2d30d1c2cb505f80364c5281fc7f300253a8627891ee9beb20cc5a4c4f10f0920ce8b4806c83cf20d49c4872f187220cc5a48df50aea079a674c39d1fe5079e6168859184a1f7443a8a711bae4a6c5078b8325ce094c5da824d04a209245e58c1b17be53546c48bdf10b2) (q (ReplayFast.packedGroup 6 0x4f840548ff4ac8f2f345cf93f117c22fcc6088b47160e2afc556888f186a589442b964b2c8d59267f4844b018e5922b25c3e3065617340f780cd073237b46b38fe90822103c4b489711a2a354450289971ce6114c622831d1f4559260b483171e31591e2fa8b68ac8b1f5c622564392f2257436c95b0a8d751ac4c68784ac832f545e88be3171a2d5c20990672c7f3db4697563d874e4102b1dc3a320825882b1cc94f0d813fee10f8ffaac6f4f6c4435635839a07fab19c40d16a558aeacf8b5c9f3f18747cf5623a1462e2a684cd092b3d513661e8c352be6513452d4f4b984e30743688bcd1e964e7c5569623187a2264aa78a6f1e6a17bc5cf962b10ad588e4488f4aab3f0cc41c9959eabab12442ad84c89e97588c9cf8bcd184e2f846088c351e9658945cf83a3074e2edc5c28b69081a57549715625986a30445e683e3243e2da41d29404a43f0f8c195838903de03341a78d15132e487c5c24f4b983a2f845e69623273e2ab442b85cb0bea2da47a596252c6658845db5633872610341988c27182207bc61a8b47157e2fcc63980f912ee25f44bc8ccd12062664791812f1e4211348aa9631808e0f947ce4f4b979a2e7c1f1832b18222f849cf8ded019a0e64205840d069e2edc4b889031e964372b17c3470b29588e4479622ac5b0cc48828e66ac570e8ca6156238af6588c613939f179a307461e93790da24eac7778a7114de257479a8331173e0e8c5db5623ac463042b14c331134e25dc7955623ac52588c5568bcd17c230f4a1b8b9f1bda32f45b45629984e588c9cf8bcd183a30f49bc8b9f0da2589e7778f3514dd588e61396232c4b2ab46655623a73e17e45e68abf160e2d1c5f08c1d187a2fcc9bc94370da24eac2e68eef14e229bc53a8e5719f225744c28a051e4601ec2da8331066e0ce48ca80ed092e12645db8cf3195622b44558307121a233c21d903307ca06cc1e3829311b558862c18581230e5744734561f81660684073561d970e3d845b74c7998f20d82b0dcef70b6958665f993791e062da2af4cb690662389a556c575077d15065de8bd117ce37b45ac43bf955a0efc4448540ab2b2e045e48b9b2b2a0e5c19595e8ac2f2fa45c78b750b8e2fb2b0acb950f162e62b08cb951d0a2db29c2d38517b9569e1d1926a8a832ab43a78540952b047c1d185830b024f2c11e925526061c2406e8cec8a832ab41df8895155a569c2a0875127464f7454a8a5f16e22e8caec960ba9825382ad3d5a706ce150455683bf0e5e15ec44a8e5d9cba2a548ba95d994be2f1272ec81517862e5460f8e5d1dc945d640a86d1152a5764ade8a5f27ba2a5c58f8bbd15be2dc49ea8bc10fa619a42e6831f1c82125c24c960b22ea0f8443787892b7242ec6fb5175863e0e5c33487d32c2218ac3149174ac230c7c1cb86690fa61b4466491c308f245d6b088a5d25e21e5c8ba561190860cbc1968875115629c446787971c55582e1cb85cd0cd218746308cc91e06470c15f8479119e231447b8045051e24fc49e8ccd198a354458e8a9102064002afdd2e716f22e4c7148c0aabb32054a0d55a78a822ab43a894e0a9e3431c2c853a397862e5460f8e5d05012a564258849171915069d18a95155a0efc44a88930e5e15045e28bd9185230545d78b7d10ba0cc420f857b185230244248b3715ee2abc5f59377269e17345388a751cae250467c895d140a3c8c8008db70daa1b5c07f88a711860c7c1c89195008a018c14753a3955a0efc449854118452a562a08c1518522ab41df889318462f141d1889516fa15ec54a9377184240643c58d628a832ab41df88930e5e5764a7893a3112a15ec2a053a3986e40649d154f1abb22ab41df88950af653c4ad1c8932bca0e8c9b593c10e5e5844b0595a315862c2c5a58c1f170e4da45f18c13186258343c58849043e3a14afd835f148a02f40058a0f1cae25742ca88a50a020ce431584770055568e44985f507464dac3978e1d14e229bc5398cf91bae28ac71787130e2a12441248cab01da584cad18b7316f240045ba55a381da1cbc18f8db510561e242ad84c1099604d41b0886b001614b426a878b2b46569c8008c06ac272f6c5f690011815582eb08926b043e582ab08cbbd179e2f0c5b88bc1178e19a4b07c31f0f163912b05d60b170e2dcc5bd8b7f1c3a21243c58a71141e328ab05d3c12c16307ca1c8c0716be4dbc70e560bac1a104cb058c0b0f164922b06cbe3186221243c58e852176328ab05c4131c3a29cc53b8e2f117a36d4971878b16c553c655683bf2bb2224c3978bc9186e2f7480c8e1d14e233e46eb94f1049232ac2bd80ed17de4004b04c8951819576655683bf11261cbc2bd8851112a576454a85418a822f3cb03cbc316e253045d14541ac0a1504b038b7310922deab03d5ff10922f8ca608ba4ac0b301c6098b7929822eaa2a0c72f1e9a57fc2a096030fa6580450e8ba6ac070c7c5618b0b177252e4733839107ca0f9c4bd89791c5e0ba44cc92e9a5d23722b00c7d30cd2358a7a6cb8716f62dbc42e87d31c3a1b447a64541abfe15045fa94c1174d57fe60f935d175a52b642e833104a6362e1c88dde8a831e2439786d10f2e1e54a5682531cce3cf41c8840d12ee25ec4be897907c20f9c6898c7b140a26644378a7f1d0e54a46c58de12a7a187445493690a82421aa56c6d11772) (ReplayFast.packedGroup 6 0x4e143c48ced0eda1904148829f0542540477b95c30e3a323c3185385955a1c12991c84d186630945a18b031882306c3c59566a3b70bcc8ed8bcaa41b106c3f4887ca3b70bcc2f9888b0bf2461e61f8abb160630945ef8c0f17e22e7461d9363109a0cac1f1885d08263bbc5388a6f14ea33e44ae8985140a400436d86dd27ca4654819901b1e6145d63f0825b270d41ce3348e9a9eb71e7ca7345f398720bce2f988950af62ab48ba9665155a17cc17991752c623d6cb2a965726ae461cb309073178a2f045de8b5517461f4c3348ea3251d41ce9ab885d15e241cc9a79377175e29c467c91daa0e71f4c42e93571c3a2bc453889792cd648345d38be906622124839520d8fa6387453b88bd14ea28145388a732cbe25e4b158cf9215e375c4bc87d310ba19a480091b10c563d0c2da82890932125cac481ef2b3e404c0798bad10921b44398895d066e3bdc455831705d2233c168844ea30f4d5c6068bc9156e2bfc6118bdd17de2d949af8c1910ba1b440f78eef109229c453a8e5719f225745028f230b6a0cdc19c86bf1ce6125c4539210a2eb3d6cb2a85f305e6595c55691750f4e1c0c3828489043e558c6b885f529c229a43c087850f92154423284d1008629e49c78a5f17822ef45b88ba30cd20c7c9478cc52bb256f41cb8735127a0a3a6b8c7a70e061224ab18705043e11c49c28d7110ba461cb20900f0fa6104c9918c089ae34d5c5dd8bc1177a2d545c58669019a0e644268d7121be277430e8973241a41128c3c7a70e061c1410f848308e24e8c2c195d1230e4bbc4298a6909a21f042aa8464a7472174b2093571c3a2bc453885411cae25b467c9673109a35c45a983e31bf945d67ad96550be6595ca6c93a329c2297caec8b710e62582c8ba5385a70a2f227adcaad0be60bcc7ad96312cca537ab18c7a727ea1c12a6fd65516d63d6cb2b8c3726d2304c5f18bf5183e598442481ef16962b0c5e78feb1772567c1c980f912ee25f44bc8ccd12062664791812f22aa113497196309eb759549ee42f38af63d6c556965b05e53ea62098e1d1f524f82a59c8cf1bc6124c45542f3955a3d6cb3282f2a28330a4a6f8735170d0bce2f988952cae59542fc915d22820bcc5dd8b8b109a3882179d6570bf259542f98895228252cc5ec8b97109a0bcaa59c5f3112a59542fc96572282406470e8a7122ba52cc9e096490db259be9c7895cac93406470e8a7112f256c2a59cbdd18564d7c5cd884d1d0545068ae93c117ea2f8c6148bcf15862c2c5a58c3118264da461b8feb17722e8436c838b109a0f8c8669539108e199c33589d3132a262c8aa8d6d078a1a9cb244f5b8af617cc44a9657155a4d5cb3794b32cc23d6c5dd8bc1177a2f245aa8bc7171619a493b81ef109a03341cc8a7114ea395c47f8cf9140a35c409885b50d7e11c4021849122813d6ea5985f3112a3d6c20985409eb7595c2f9889529664e14b2a93c12c8240647ad93c108264d3c53b88bd2ce159d64268f34ace3297c4268b9325c62db27adcb6116ba2d445b18669109a1b647ad54b3acde59542f988952cae5984a59566f8be62254b2b96552ce259bc5e75671acaa17cc44a93c12cae2bc4b38934f14e229dc67c88bd1eae59d45f39677a5ca2d62b3ad6552cae17cc44a93c115e259c49a78a7119f23d5c53b88bd2cea22549cd8baaaceb25e4acf8b611cce2d3a765c8691d96002ab39cb9316a22e2407c90009eaf4d5c5f78b6526be3d5ab38d35717ea2f8c6148ac316162dac6188c13186e2ee40f786d90662567c1c9897712fa25e44d3890312ce28144cc800d1b6e1134228858f019619ac1f283172c7155e660c88492af159be9ab8bc1177a2f245aa8ba3178e19a47519276acdb476c5d7566b97a22d5cacf8ba49c432f145e08e21177959a628f87c2accf21242ca5665874e3302b31c23f0e0959861d19620acbf387453a8a0514e2375c67c89792cbe58aeb158baaacbf19a48008a8d1e861aec2da82890aba07bcac4cb6116a62d7c39895891ab559769ab8bd517a22d5c5ed8669241649daa59cbe3179e2e8442694b2acb70e94660538588264e12a59cbf515862c2c5a58b6b1742304cb258c36a71f4e3c5dd884d17154e3e5788e1d14e229dc4bc88bd271e596c42694b2acb72e348919580abff57fc5bd5659983e1cc4a6f5349a6922f8ab2bc8930be544ce5dd8bc1177a2f3c5aa8ba30cd244cab2ac8890be515062a08b8e9fdb2e945c48bab1fda2d4a752cea517a117ce2bd85f2ac4b4fc45f09625173d593628f8702ac7708f48f44ffb8a4e1c0a710cbc70cd23a0a2f9caad1c422f346138ffb112230f444c95f31c3a29c44bc9239176e0e8c2f99620a473399c5c24ffb9c423fec5e68b9f27e222441798c3c9ff722647104ff5819a173c72b896d1ae23fec1a545f38be648e27a5c38b07262d42710cf4b179a309c5f08c1117e61734b268c3d26f250dc7778a7112f233e42da849709323fd47108bb69feb3fd4b1d8f4a9c432d1c5838abf066244cc7108b6907124102b26cff51e96223cb26565384a659464bd964f99e20a1ab26cc3518222fcc5e6963b176e591c206959f12f226649718b84ac8f58f45b44ff597c22fcc6138c11160e2afc5e68f4b0dc617e49f88b9f0656591c61e9379275650dc7778a7114de3cfc67c895d130a18ac03d86db0dba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35448c291b90b6a405612c8ef69ae3084c6078bdf17e22f2c4a98169184a17e419e91871872222c6198e4d0d221a3c61f832b109a19744af89670b7203b46b89015185a1e9cb2a905f8b06518c82f8a4ea02b2f7c6128bcb05ca2e0c39a90149ae30cac4268b0316862aec5da93a1081a43324a9c21317be303c5f88bcb02d217e419e91871872222c619865d238639341728c3f183631046b888612646254a6b8cbcb07c60cac5f8884d184a2c0c5a18abb067a25744af895b1986261c66c8967141612642dc9621188a10440de93e4842705a41098d711c422254a2d55e7983e1e9c618545b8d0220f444c8ee518793cc63688c1c9ae3084c6b88e21912a2f326b8c213112a05a410986810cba59945f0421382d219742fc8e21108221146b88af718122f645578beb178a1734af383e3111230a4a2d8eef238629c45378cf9130a40042da83c50786117c80d903304263cc2af3cd71184d3ce623e80f31e71397e6e78e5a9ae3579c36c86d1107a197419e960b2c4a2ef45e08bcf17862f1c2e696731792397c3a78a791ae22f32b38c7a7162a589e4c68780ac4b579c41e833d14bd582e52f8bbaabcf2224447967b179a582c368833d2c4a410460e4e2182d238845ec884d178a1974a3a9627185151d64448c26a15b2dac6db8bb89cbb1354af34e2182d2197419e9671215a2ef45e48bbb178217347109133179e397c1b383a520822f245e68bc30e62397272fc7d3163e2a5c72f8ba308320e2c9478a7112f233e48c2836d06de16d412d825928e944ce4448bcc9c432f045dd865d177a2f248e185cd109a2f3458f8a9715be0cf45aa90df0c5222245e787d322660d9c5b88735063e390424b8e5d0e9e35c47108bc7065a0cbc72288ab0f1e233a899ce5f226542b60b496712cfa213419e8a5f2ce242b4b40540591122fca856d0ad11120cf4b129040a15b0cf4a028889074a42b4660540587c62224a02568182d259c4b3e88892c1559fe1cc8b52ac17304455f8b4717e630d4583960b16d159f632e8bdd2cf62f8c2098eef14ee22f47b38b72acf722245f056798f962f6ab38d6712ce7224c5e6567182d2598432e888f112659964269627187959864498be0acbf2c74ab356578a4a0c8ab2ac013272a5212b25c497198517ce517895882d305a41798bdf109a0cf42f98897111a4e92b24ca6f1c3959064468c3aac57213446588cf114624c4063834f06a60e5c11a562988224f826abc84d1aad58864268f232c3622a47d18310ac371e5c1188ca282d30bcc5e5833d02d131564268c54803f213400f4f2187223c82b05c84d2c9500ae399802aabef2174b145165909a45929a7c871269d4c2e08b930aa4931e2c9244fcd909a3f32961c0172585481642d9204abcb15ecb1041158862045294fc74d253d57663d79414ab7b1cd49e45101909a4402958c81525614d1e1b7810101fe4d1a34dc7330d3531561cc8c549f8f54f47e351d78046475a00fcce7003d538604994e09e7f213479f402ba39600aa4d5d1cb13553f4e85c8fd29ee3217c7b84ff5909a3fd2ab3c84b2acd563e42589a6a94f019ca53545990e25162a37d46d28dd439636c90e4a49321649244fcd87323f32792c0391e4939be2fa8e6e9d13472c7444c79907e31e2532c38b14c93fa64268fe8a9234d5ca485467a7e2519a961d2c3030534b63998d2ca0231264808551b8b9a546a7d4c85d1f510ba639882e8822b202408a52cb856e4b2a784c6931e11470e31591c2a3a7212c8e951b18b9a46c29d1c6dd2745359e4268d66ab131a0cac7552f8e6654ba791c8491e45525e2c09496a6731b6499c50dd8ba64372898c61f22614a1e2e892869b1f0ca46c7511987624462ab9c8052ae54ac638695e4922b1b7448a4af18a564ac2558c3b115e114ee282853a89e7022c279446788ce2ac202ec2e100b955be45488cb188a4e8c4515539a10a11f2a80c6ad08a14e1e7f188db044e22aa8edc093012a114a58ac7a70e0905a68ed85f305e630fc55685f915762c0c5a18c2517be303c5f88b9d109a0cac1f18b152a02546c9c388410da21b6c36e8c1b0f4e1c14381821f08e20d344b489711a2a260c6a88cd9132e165c7e480c7115a24340b495f727c9546e42680cf0c563fa2a80d3231739539e2c08a4ea9c307a4356961aa9bf19ac9ecc1e90d754e8e3eb938f84ae1c529c3c75518660f8c1958bdf109a2fc46128b43157617e44a987a70e0a1c0c10f847109060d344b789711a2a33c463d8cd9132e165c7e480c70b06293c101821917061e0439a81bb0f92546a4a9cc3307c60cac5ef884d17e230945a18b031576310460d8953018e0d3c4b7896912e2345463a8c7b1aa233644cb8cb90b2e3f249c38ca30f2e25547f1538784621bb41748fe292a70f8c426895312de25a44b88d1518ea31ec6a88cd9132e559c65c8f231f921e5c46588d712ab1f5c8d4871492a70f8c195884d069e278c11882292ade254c3ca862927b1254e1f188cb115226ec451849712aa26647e48953143e1c6438991a9270b1f54622495392ce254c2da866709c9255624b8cf91bae255465c84e4962b0bcc5ce8b1526470e5c5c14b1585e62f7c5f88b9d065630b4430884d184a1b644ac8c7b2a7225a4505895d145a266461987cb181e0f8c2fc918716862aec7e4834f162a278c063821f2646) (ReplayFast.packedGroup 6 0x4016630886710d60d7c932823918b2517a5a4c36306c2499400588691691254e5f8866b0cce3104a6a8c1b18662f7c6128b0316862aec2fc8c2d0f961e2c586909b08ee2e0c4a98e8512b2291419c8dd71ca63172586c78b184a1f2c5f8866b0cce2c0c5a18abb0c561a944118a451486283c72b8dd712ba28ac67a86f118ba0ce464a84770b1a0bbc9c349538f161f2c63a8a2f05d240144a9438597962ed4198884712fe55ec5c1422793d605a45ce8bdf179630fc61c888b1882535460d8c33181e30945818b4315762fc41138bb5070a1516442868f0d223934b1283a10b062c34a4b438582d227ac6128bcb181e30fc5ce8bdf1872222c6208bf115762d0c5818c33183653541138bb5295a0efc1c283a116ce17dc0248b83063e16048328491095e16d42aa89e92b8649721c2cbb529aa15141c2861d1d9e3d1c43783612967312c06e95e49e8f0ffcad0800a9d9f10cc1c0810d2bc90e165e5833706722ed4a6a8b0315762f7c7678c790b2a0ffc00583fd10d602f427883631b5a36741c295e49d9f274c6668d5113fe16e42da94df0d76125c0f78f468a8b257c6618967092216e4076838307020c1c219888300fa3b3c2a292f2a95b2f7c5f88b43160630cc60d94d5185a59945c142278662257c4ac964b198633644b38a0518ea31ec24c8f230b72465408080ff190255bc6ad87970fae328c1138ef6a70730fc60783a116ce17dc02481ef09a6156c36050ada46a21e2582cbb9170e2dac8568253072a03e4582501f8e6a2e12736ce570b2927ae179865d02d227ac80f8af718122f645578b3717d62f145cb85cd1b16308ca3a8ee1185239b47778a7114ea29dc4bc8cf9140a22f480085b523624654076845f19e62ebc07f8b7d258a44d445583e5119d49c636b913d1156232c48583e520662b2280fc9eb02d21b4436c901f17162f0c5e3874f2c622f3280fc9eb0db21b44422883d10820bcc32e816924e252b47708e6d29662274a7e874f2c624e0c5f68c0b1862407c5388cf9200203b46799642a9fb3b84736865d17ae2fa460f8c071dde29c467c900101da33ccaff54b3907a297aa56d46311120bcc348868f0cba2fcc7988be1295a0e8c2c18581289201fc21895daa95b30442e68bb72caa591aa31c889173d49c636882f30cba223c7708e6d1dc6224c5f08c1d0e962fcca31883d108a21049388c13175652b45bc52719562173455f8b47160e30f45db8b851dde40441c89187a5ea29c2771c893173d27ae179865d02d227ac57b8c0917b22abc59b8beb178a2e5c2e68d8b184651d47708c291cda104c7778a7114ea29dc4bc8cf9140a22f480085b5236246540768cf3175e040407f8b7d07224b1489a8f0d07ca093ca594d8b9126309a4f5c2f30cba05a46c58bbd17162eec5e08ee32ce62f248998ee1179e39b43e990db19e60924076900113ca33e463d8a711d0e1c5443a89eb17861cbcb1893c09dc72ef45dd8bc10b9a2c7c54b82f30cba2e8cb398bc922662f3c3e9841910fa29c467c8dd7200216d424c849719022dc439a87149b170bcc32e8169230e49c4b058ee11cda362c7718b8f17ea2fbc1d190db19e6104c77787d3049207648108a711632375c5f487150e5e58ec9e34ee385e6582c7708e6d24e23b8c32e94fd2c060e8c86d8cf304da005c10d837b161a037409c8857113a2a5495195a2ac072e845c98a5f16da104c94d94d914ee29e445e9601a5c62d42a7ecb9b181a30dc679885d082634bca14c0ed1e9b29c467c90009b1705a48c392712c160bcc32e8d8b17ea2e9c42e94f914e225e47338b749b1705a48c3960b05e619747a68c1317562de4956885d0662362a7a6c16905e6461c938960b2cde5a0c558865d0bf217347a6874f2c624f04a149141256253e48088a7114de29d453b897919f228ac50288bd2b62400485785b502fe46c4144849729fa58f457e9347273553f619c83371156228c4df919529fa35daa14cc372b66376ca7c4f4d82d20bcc8c392712c1659bcb418ab11dc63b8432e95ff2d0a21247a696592c021e24a1456018e625804b015429a852566ab2cd6592562492450e8bb0ad0b30dc42e94f92af229bab37c65d1742403c5cd915d10ba4a6cb378a70ad0749c444e960b9112582ab40c0f31ca559f65af965517595996398878b0f9621842e68e411b6a125c5228a4b141e25745028d890de20ce48ca8062acab36dc6e7959eac170bcc348868f24e21974b058b9f213e0e8c2189625a0ae4ef2474c8e901a1582e5f98c11168e2c1c84f8c35176e17341728b851a871cd418f8e67072225ec4be897919e231ec4b389991972298c6ba8d42a4e30bcc44788931dc239b45cf960b19e603b45f98c11187a50dc03d885d24e1582e32e8c3d28a32edc5c28db11bb6399a8c3c2f30cba05a45c6967b1dc22f8c7778a7117c2224c736918717ae1d3ca2894638746436cb1d826ca8a325e4b1e966aa30f3b847368bdd17c6104c32e8b19230e092486d518797c6104c5ee865d20bf120458c4d718e623a1450b8de092a7367c6c484e082d3084c0b489530d0230ec5e58bdf109a30e444b8ee492a7084c61289530db230b43688c1b179605a419e85f9230e1a3c3488e4d100a417c61c495384262f2c0b4833d0bf2461c34786911c9a30e44a98d7110c230b4402905f8f4e514482f545b98a2)) (q (ReplayFast.packedGroup 6 0x435c9598b651766230c1d28045070609241455111877a40fca6c8bd117b22a6c5918ae317aa2f5c5f18bdd0e6219a43e98b7329920e5c18f90f10f2e442c4cc8a4514e220ac548920d129e07b4993510b8fa643c43cb8795063e0e5c39886d1141e25046eb937d0376296caa3907708ae11ec4d489b111ae228c02d841d065e0fbc97850f1a1e237da86bc32908320e2c9a3503f91123c2a819c1ef0b9a537c4a780cb242e165262ace5711fe25b462a5015862e2092802c039006a00dc8884f0b973e0ef444e83bd02be0ec42fc8bf31822309c5f08abf160e2d1c60e8c350b9a1b443988f47185e433c78587cb145a29147da8d19904a208c18e83170aba401433591c31c82234c02d849712a2270c270876f054643dc00187151a32559a802c55d0f961cc436885cd188a253c4a589bd019e470c6ab88a50a76274c3b78ca521ee31727a3cc591cba427c794c42f1d9d3c2e5078c1d186a30bc4068b849cbb39740be918c9d9f05ec85f858127f9397640282b52ae613dc3c34c5989ea200c64b93c696931b442e687311c8212645008a4514e246c49068a9111ae49b446548e78cb657aa1dec893173e2d2444794d902be30f460e83bd204a13d43f88c9725190ef65f08c1117e64de48e18c270da217345a38b07157e30f4297815f0bf20ef462c86290b0633049a88c2f10ea3a0c5388a6f065a0cbc67c8a2b11cd330627a87f10b02325c0424b49973e057c4478b491dc21a7c0ea81d903b6320ca6c8c3d184e307436883bd204a42fc9464c83a1ae0e1a5a4cb9f111e53640af8bf3187a30446138be1183a4de46418843204a33045db85810b06294ca7a8f05169242fa660d1c30b9a2d1c5838abf102a10641c58cc10c3a18a42c1858114a6080c15b8d43133229c4906887d0f921f9c77c878102ee53ec1f09165089a516c0f489692475350e1c5897919f246148dc836f28ee16d2660c38b083217346608a0114e21adca6f920d10fa1f9c46b89c90ac6455c4e98c5128b600149a34cc19cae25e467c8b1d230a46e42da825b2029320e5f08c1117e64de48e18c270da230f40af83bd18b2160c6418a7120e630bc58692889907160c5f086290da22fcc2e68b47160e2afc72b896d19f2348c4ae807b0b6a0cbc07684971146232c2c08a5329ea0e041c483a510aa1634a334c59982258641d289ea969305ec81f4b0d90f221d420587c91e0927ae3a88cc092eb57141a648e78b6a125c45589bf119e13843c9876a877b2fcc6088c2717c22edc55f8b07168e4de420c838b06524332179c4f7056e02020f3c1e71c41089e1c8914883cf079c1de8895184e089c1d183be844f0bcc32e9451044d1a0691c8bb6877f17bc65f43bd877a225461343bd912a2fcc1798681077e3cc41de43bf90ba30f21ded39f05e61a0432e86a31132089c7778a7114e625747178339066e2afc5838c1d186a57cca2687310932125c4538b8513960c7c742829390561e542b0422785e61a0461e41e7912a2e7a0b4c85d06623ca20afc9eb02d22e745e58c2502be079c11386d10db2306c61696311871089e5ce8bf11876079c9b18c2517be217461f84131dde29bc5388cf90b6a303c8008a75140a465453b88bd1cae17e461c8227113e1ec4382929f2a29089e24b898517be2c0c5a18abb1836535479189a706720cdc45188ab1196242c1f29033078e0b04149844f03d23bda0afc9eb02d22e74612815f0da21b6460d8c2d1872047e3d393f52c62047c384415f93d630fc6078169173a2f2c6128b0316862aec5f88bdf0bf230e44458c33044e0ef45c183bf0cba3934442888105ca58941d08b6702be30b43d389532b35057e39a88610f96057c72080f701e6126424b8c451dee26f41509077267635da1dfc9eb02d22e745e58c3f1872222c11383bd17060efcb188c2d10c2239c1d08049074217dc616888b186630944ba8b0d06ae21bc380910c961b1f2c39a8ecb10de0d943c4961f1b6a186c72e8a4292eb1904630886b047e5272473d63b23ea579408594e682bf1f2c18f87351c8216e424b89e519f238bc63d8a011b6a20ac99c9077232a143c3c788cb129e228c0f4841102be239a1decc0f18662fc45e58c2516062d0c5da83bd155a197472682e51a862e0a1decbcb2c6230b45c18c250e6a320a113c9eb17be2f2c61f8c391116303c5f88c1b1882089c4308c2d077a1974333866b161a30cc5e58c2516062d0c55d8bb5170655ec79e897712f60f9c1f28ccd18f63c8c6f088a92c8915160f783932b3e25d400643bd93d630e41138169173a2f2c4308c2d077a1514586c9eb02d22e744458c4116920e842fb804918b10ef64f58bf1179630fc61c888b1866303c11383bd1705254e3068c6110ce3c2a1decbb5081a30945818b43063e55ec79e8d4304a625ec1de87d705f5089e4f58169173a2f2c61c888b18825354113865d077e0e144a983a10bee01245868c5998b218742c083bf1d9d316602489eb0bee0efc60d8c0f02d22e745f88bdf18b21604767d065095e02242a685471b5a134c034848e98b30124320886710d6527410f92651992316423890652216134a586cb831882535460d8c0f186630fc6128bdf185a1f2c3c58b0d1d0a426c5258471140a4e0a4a9c9eb02d22e746078c3f1116535432e83851796254c5a4cb49200a3b3c7a394b310dd) (ReplayFast.packedGroup 6 0x173467c8e5726f2560ca33873da12e18a439e847d135e2892888cee3222248ea993c251188944461de884d15c233e44bc8e5700ca17346739327207f444481f53538e9640f2993c3bd19f217348578e57109a339c5708dd711fe0194371932711262d949c095a926be2e046de80f3212e41dc99dc6291e754c9e67c8e57168e30d403d937916d2519c5c2874b01ee03cc2da909708e21264729903d26a54a7e6eb907712f2094c8c2871b2372105477b526d82ee0f7a92ec17b19053b8e7718b9aa477303490bc893182144464498b3f186e4d7c2da8499092e29e486b8bb2a07f33e44bc8b47187a4de42da8a790932125c86b8bb695c322244fcc88f18690ef60328bd9077a2b844cc8a4514e240fc5ea83bd16e61cd44fc8a79174a59ec5f190d18cd24a3a4fccbd516e60c7c415855f1b6a2e3437185f9292659ec1f683ef13f22f8a570c3bd15c22f6481fc7d31fc759ec5f14ae1877a2b845ec873516e520861cc81ef0d7e2084229845107da0fbc785c41d2abd2b86032815f17b20ef44b6967b17c62f843a78bd50cd2375c67c8979171a2c8c54d86e30bf22dcc1cb831f20ee2b847f18a7916ae4d5c785883d0e2a1c4c80985b904a254227f1cb73072e2e942408f8786524522785cbd50cd22c8c54d8b5703de3c2c1f68e3107de27e2718c55f1c624172785d0d108a6265466291e51522483477b4ae1863e36d47228a4117b633143d3887d0e06102c244934a93f32c8c54d88d300b628e44fc879b0c5e1d54b2e4a59904a37c422943bdacc22f72032c3bd207e019458b8ad7151e2e5c5c78b8d17262e54acc8b9b17421cc42e6900f0cd2390452c8a01232a2d2252cc497093217343988a8f162e33e46eb90011d0e03b41248c8117120e0c5b68ae12a5e41dc809950880cb0ef481f8f0b29b2057c8888065183e30545558af316662fa4603935d2be230645bd8735063e31545228a71104a49dc43e8789182e102c9a585811d42296262ac31f0e6a0e5c8e185cd1cae25b467c8dd70b6a41dc24b8c5514e629d453b8e2f140a22f441588252362335c90c8e071a8e106c19794e099af234c4658a3911461e6c1978e8298ab12642e68a91241a21d477b8c4510862c746a38fa294b3160c4f949658e62173433486d11c82125c24c8a0f1cae33e46eb961b169a58846ab90012a5e41dc4678c4510cb03f445541eb83d61aea145ca71148a280443286be80cb0ef40328bef17d640fc5fa87d30e622f9c8888f0b29b2057c1458999148a29c4b0b8b75072e0c7c878882b0f1216043cc840b2a0221f23ccd34b1d42160c52c428b97de2fac5fa87d30e622b9c5938a9f141e25044b68dd72c362dd41cb822f063e2d3483b902f051e11dca9088a91196230c4518045065e3662032d111207e53640af828b0f3230245be8737063e08bc1cb8c290cd2470c2e68b3715ee2abc4b28999140229c48d89277184231543ed87d919ae3e1c3788a0b142628546a88cd91206251c4b9828f242e0114066806510aa3f8a90bcb7d072e2cdc57b8aaf1182230c46b88a903d20fb4a464f878f2e205c6f18d3983d21afa66bcc2910822c344fd4c5594e2291439b831f0cd22a4443e882b1b6a106c627c797129d259639b831f045e0e5c5078e57128225b467c8b4d003e0a3c2da80c7019a011446088c3227a4acc22b937c90cb21f4222882a8f330a2c88883bd207e53640af87310f3231345538aef165e304c3e98b79063e43c43ca879710ca2914538882b15224d3c8c985610836313a432c22f072e1b44507894112da2574691902f051e0cbc23b88a3119645aca8f479985161cc43689111207e3c2ca6c815f0b9a40144b287990cd21f4c8e18865140205fc5a4496599ce335469c48658e62283c4a08d3910ca2c4c1cb90b690cb375c743824919f2400407689790e62173436886690fa6390424b849921ae219462a8b6f169e0e941c14865872e0c7c7c347998da21cc42e69005076217e45618b4b170e0e5c18f8f871332280452287990eaa2594333866b19ae1f5c6228865242e1e543cb88171f46458e8b188a8a42f0c7c1cb85cd0e621b446fb8dc91416284c35286ad12b6336422983450b29335e18f83970e6243c441587890d5a114c22883e1081621bc74c957118c125961cb831f1f0e280411786d10e62173480291c312ca1f5c3ea8cd71bee2d34b0d88171152535c35f4cd7941628546a889470b6a1c441434965a3860e5c18f8f87148a08bc36887310b9a40148788fb5105639043cb855d092e22a446588c312ca335c49f89e1143206ec14785b9188a03dc0224cd7934e2d1466b4f87845e1b4439885cd200a283c72b894112da2d3400f9621051e03346d44d198b9a43747c385b88f3329c452286d10e62173480292b121721e64334927723862acc5a447998e62291495890b91f6a28b436885cd200a2b0c618878b1a310a2e888903f1e160ef4a6c815f17020e5c606935f2386173459f8ab7186e308c90b8999140229c48398c2b24724d3c43e8843051648643cc850f0a2a2a32145c733045e0e5c2e68df714ba282c5098a1507da354466c894712e616d47918d990e2222a46d4828aa473102c9a585810f5a3a842c1801ca42f1ccc11783970b9a1b4459f8aff156e283c72b894112da25e467c8dd726fa3c8c00f90012a8e11dc06380cd01da))) (q (q (ReplayFast.packedGroup 6 0x2edc194838b135e25e467c91851166258497a895d0e1e40c407f85ba935f2e7c6178c4d176e31ac1c58e5d160e2d1c55f93f1133228045228ccf135e2e1418f8ae10cba221c205842f08a2427c3568e4f1da52b862e694df23861adc5708e1987da253a667c999173e0e2c1948b07168e2afc9f889af170a0c7c1298d75188a3e8c6a3822b2c9e25ba635c0f92146456c68c4c4d8856160c2c08f0514a52c160af806502d628dc3e495f3187a4d443cf8f5b22961dfc3c0909f0b060bca51bc89311122c1461b8a3720312c164448893256228de3d388890e9e2c54381848929ca0a2e968951282d705ac5388a45051631ac6088a9102be31348c98aef165e21dc20d88d71392224c6068b790e6a36d418f882b0a1e45b245ac3ef11511d7e87c82ba85170a2c4448b9f00ca0a2c44493f102d60ef445a89af0dc62afc5c28b47160e27e41c58329148a26646da831f1aea20ac51b875f199e2b823afc55f063e094c19483ed07de234c4a78a39082a1e6c493875f1f252b862ae855f07160c7c6ba83292a36112c20a88d71e72253a51bc62b0d66381c718894e916b0194145888902d629144cc88b5135f407c4fc48b582be22245c28bb718b61d3c5b489f9063e36d4536878907c23e54873428b82d629c4032815f05162e84334907310fa2e7c5cc840b0f4e160c9a585811d4228da145c3bd02d629c4032815f116a2b845388c5b187a26bc5c28735051526be334887510fa409461a8bb716d2102c3cf8f5b2296346484f80ed24b90a2e5388a4514023e1c61e8a45217217345388a01133219a4548920d23620a2c8e18abf170a2c1c5b4855d2162253c1f68a6c916b05ac53883bd00ca057c70c88b521a22e1c39a8a7121a22e1c18f8b0b15860e2c1948367109a17345228a01133236d441589af16d62c140f786a51c62381c81949af948a0c7c4158db50f1226641c58d750e9e0484381847109124b444378c61135e0afc3568e3108a60fbc4a749af948a0c7c415855f1b6a42e4129838b109a17348e189af1cd6274c4ec8ca518a233c48428e9f249e3fc451249af8f1228044cc861d0d6621bc1f09176916b17345008999116a1cd45c389af15162b4c5a78669104122d65388a45140226647c390050cd22e1c5dc8b6b25c636d418f8a6d08161e241f083d907ae21bc0168a6918c222d41c35005948a42e42e68a011332470c802839903de346478186bf20ba00d414480f70c3a1574858882522a2114a802ca71148a2d3c5b58db520e621f4145878916c6102c2ad8ec32696318424495269f0f42e442685cd0dc604844d7873d072e36d418f866920e62a4443a920d236220ac8e1884110861574802807911ae28e43cd80511e73351c4b58a249c63105418b84509c33224c61b935f20e621f491c8c2a98b729e45db4ae1987a4de494742839b7a4404079933a82d70ef4032828315c205ac5d08c5b0e6a2db262dcb93151e2b5c58b8dd712f21b8c5b68c5b16a229e45c494b50722094c422914898b7375c83b831f0b9a33e433485b5092e126480089411cae07bc1ce80f3202638c47298f3b0e2a0a3441e81250b2d05ae141816b0e6a2de4141816b0e6a0ef44268ae119f225e447f8e5700ca1b8c2e68ce7170e2c4c33485b50932125c86b89af222203341cc81ef1b7a440409886291e711cf653c8bb882d70ef45708dd712f20194842816b18262de483b8c5b0dc629e439e4c5b96f20e5c5d592ad1f0d1cf61cb8b2f15de2a9c426896d1cae2d74a488dbd0a223cec23e832f1362351c7e0805a82d70ef41418ae100ca057c1d885f90dc64c348888cf90b9a42bc72b884d19ce355c6eb9085128205ac4d78e19207e0e5c18f90770c521cf45128c5b0b2d421624b9502944b2304465804504560a3a39ecdd712da1b8c39e847d144a26c41978d4700b540fe53c8b1a9c33375c4d79077063e0e5c67c85cd215e395c4268ce712821b8c2c88b1d0e7a289470c88a3115a013c0f488c111f20114081828d1506394a0b5ccf90b9a42bc72b884d19ce355c6eb89790dc60ca41c591851d3e4214314816b0b2e031c81f929f04a645245a5503f86522e1c589903ea10b1b8c986911119f217348578e57109a339c6eb8591163a1cf4512804f0abe421494f8a4b170e2814546530d99f217348578e57109a339c6eb88ff019a0e640f78dbd21ba4404098862901e61cf479c90771e75444672b8cf90b9a42bc4268ce716d62c3c5a7866918a940fe33484191a8505ae6eb8e9f0e7a163423e8f3b135203fc46e890702d53ce6023956508f92b8657094629c33228c4d48f3b2a72157c70c8a4a9dc74c340974ae180ca222414183bd203e30445a38abf12f21b8c5c2839715c229e45db929f04a603fc9274ae19bae41dc2e68b07157e23fc72b8b692b06519c86e86290e7a3ce2512c6e31e7641dc74f89af94f22dba39ec49708b61c4a141cee315c2444491d8065077a1cf44268cf912f2395c2e68ce7207e33e42e690af1cae2134673839712da23fc37189af11262d949c095a926be03340f78dbd01e6425c14149af99f217348578e57109a339c1cb896d11fe01ec9bc8b692b06519c0799097019a07bc141c62908fa04c44d4828311460cb46cc473da476213467c89791cae1734673903f0b9a213467c8e570dc626bc4498b6527024d7c39e8dbc935f) (ReplayFast.packedGroup 6 0x47b4935868f09d2184409c92fb10ae152ca92503f80ca057c660842b19e603b41d19273049227e429d888915a209b405880870612046c97d81390cba215c3978c35211a40fc613508d8b9a304281fc5b913ca53dc61750338f9630ba7cac3351155330644e8cc10a7627e49b5815f00ca0fdc81f8f932066263c7ca8789185230dc5dc8b87256235c2819c0170c82318411c839a9f2b14ec660806502be0fdc81f8f9513f24d247c988490036005c9b5898f0f12341c1cd821f04720864419966923f614a4292840b273210f4819808b14e212bc50786f10e5e13242fa91e0a07f3304032815f07ee27e432a853b07460d7c1b095e50472086410b8c61106647ec1ee8cab131e147c20594f50c2e03b409c85252062215c2ac90050e5e12442dd89e519f231ec538903f185230dc6ff8c30a07f40647c3935d21e64dda660ccc1113940ce3348f86a0632f5c5ee8be317b649245b950259aa2331480c8e472c2540162e69369180e3034605924916f133062c1815f00ca0fdc4fc853b198205dc1cd824305be3fc6308898e9f2b3024b028c0c9f27305460c8c1f16f61cd47c84f87a03221f2660d42f07ba01ac03392650b4d27e60af806513f233047a3c2b71e8e4d0c3f8801302f60f74aa591ea822710a40898cf29983160c6604f5b984e307461e8b85143a2eda660c15f13f2224c6604f478fe60ad49a14cc18b02330404194c693f3057c4fc88891e8d27e629d815f00ca27e444e8f39856e005c1fb91fb07ba05dc625839b285655224fcc15f00ca4a2c4d7c9af07ee3ce48c0835f074e27e279cc24305be50ac76149f9ac3e33dc2c093bd13f126be2c18581007e578229dc53b111e26ba769c7b31d1928de3e58a36935f057c032853b135e0a642c1928b047a1d3c6354c4d80d23132635c7050e0e14a42d38c4d80ce1f124d7c2991cba26bc138928b153f08f4aa849af8746543c626453b82be019414c853b153e1d2c6358d6f135e006c11e8c9b00d250641fa817710660f64158843d011213ec9cc49af9ade26bc6674d6f80ce08fc64d4ccfa3d601b40bb942e935f1ecc4d7870298d71d2c1d18c4dac760e8c2c191f50b0200f254fc15f00ca0a6444e4a95863e391251bc7352b7a162650b8db48a77057c03282990a7616243a593530f3e452c382823d135e54c42c089f9a7fa10f24d7c48527991626032815f053216249454799874e1c3e8f591ed06c208fc06e806c8b1308f415b94ed0f561ea4419453b8746160c2c0889d0e9658ec9e5429987ee222414582990a76219c32094ef296114ee1fb898f19da1eec3de8177106633dc87a82b1087a076c0448df885330a2c1fb83a3152a58ec1af94ef19da05dc87a428b8f4e53bc0b5c70909821c12032c16b280a05ac5f9816b17ea01945e88b8f109a2fac5738b27153e057c1d88893146e0a6420c832907160a2c5f686d910b22c945388a6f14ee25b44bc8fd11456469445e8fc12372467c12d82591156253446782a31f790f6e30983da853305ac032889317de057c5f58a3717ea2e3c5f38ba712c20a641458bed0a760c5c20d8b2514ee22f453c8b590732423229dcbd1174e14ec336866f15ce2c9c46d88f70b12395c47f8b1d020e43741de45898cde224c5f78ae7153e26645228b75072e1cd418f882510561e3c356894f07de522a29dce9b14ea281435d81ef077b29e45ac428b8f4e160414587992856318214ccba712c2224c5f78bf517ce2fac5e88ae7164e2a7c0af85f90c3a18a4315828b17da21641de82990cde19b435286a7216214ec622841b164a29cc53b8e2f117a20a48a8844e8a771a9c3528e570db221345938a9f0bf226f47d183ed0f1e20a45218a4d145622f4775845312ba14ec1a0859685332a7c5938ae717a22f9c3158629174e3a6c2c4870f14e629dc85882991c5e22f420d89fb072e2dd24b0ca7926ad1c3e20e8e9b14ee22f453c967685333a6c5378a2b077a375c42c86d90c5618a462288db216226f47d183550f1e3914775876d0e6a138422e829904ba1c722c4ce9b14ea28145f3855d14f22d649ab8d6e877b18ac3148a4514e23a6c592866f0cda1a9420d8c4521623e8c3c7882885171e9c2c090450b064e249ad416b80ca0ef40b58b9728ea057c6148589184e1f2444990190f4e1dfc3c084f1055e0a2a2c4cc09184e30a44498c230e1e162432a87a70b02160c9ad860f09e24b4a387c669238621342e68b3715ee2abc868841906520e2c5388a7314ea29dc72b896d12f233e47178a05117a46148dc836f0b6a46c48cf80ff119e1c3c12a8317115627ec22b8e6a8e1f2cdc55788cf0b6a2bdc6f1894f092639cc35b88ab13f6111c8d545898cd2470c42685cd166e2bdc55786e3175e1c3c610885924ee29c45398a7514ee395c67c8e2f140a22f480091b113f225848588589083626bc7358b05963a3cfc570d097065a3cea4d7c9af13f71874225845107c21acc68b886e935f0e5c5be496181ee26ba2c4c5cd0b6a213459b8af711b616244db89611cd527e673981ef135f29e45b045898b9a16d44268b3715ee236c47b89b70b12165c4b0d09709391c3e3d38781056e27ea0b5c06502be05ac51b8c1102be01940b58a37077a1c3c582486d80fa408443691ce8e1f27e45838b47157e2e7c43885cd27e21f241d885f90f961f5c3ea8c2f189a)) (q (ReplayFast.packedGroup 6 0x4ce2bd80650266084c0f3413380ca226403281fb026611fc14c88950c710a66032889505320bcc3bd91eb0f8e019c90985a68ef718cc278946d231e10f4181878685330a6417987ab283a20cc15a877b28da10f2179d3a9285637d421e941d0b060bcca36447f826607ec23f949107ee531223fc13303f6019444a847f0c71320e61187bf185522e69048b7e8f7f1b643b64639a74e309c61e8c35170a2edc61788b91bb256f223fc2992a6104ce0fd80650bde22541d193f3197e11fc2058def0ace04cc261cc3d183a30d45c29249185d04ce032867f0746160427a85832bca4f1c9ad82b7293a0d7c1ee8361042e184465581330d9d11fe03285ef0746215c65f889506fe0e04a4891eb07e618cc2b58d9d24360d8c0858133226e19fc84f94490c7211fc27687bf2a5507ee26181fb0816019444a8a53984e30f461a8bb7173e49fc5c295f321aa0ca44bd873504a631ec38a88411981130e0fd8065098622545298c8319ea45b2641c429084e427c2c084f51906160c9e3837726b60adc76a821c94a7019426188950bde01240fd84270852102c3a783bf06ee294c6138c3d186a30bc84f8b850ace1cd426884912295294e2c08583221a427c52984f5056e087438091ee898701940fd8427085229e41d28895213e320c2614cf5a19e40646334c8389ea4f1c64b8f390f921e24633cc27183a30d45cf90f1170918de1948f2686f71b4466a8cf483f707ec1bd8065112a53120fdc37b00ca07ec31b88950c7245b480c86390d97480c60e4639810e022c15a858107be05f47114637874a22541c0905702164a220fdc5ef0c6e22549f9909f0cfe159c2c1811b19060e1c0bb81fb04da3abc20486390d9d18de1d2889506fe0e049f9826d1d5e042c63381771bba5094261cc1d187a4064901437b80ca1d3c44a837b0b063a2a1bdc63700ca22543a7837b24da09c4365909f0b06130a936c583112a4fcc2f7811b1906525c0fd86110c2e159c367437b80ca22541bd4d45989a3772365c74f0bde1a0c0bd8583023a077436586cd2a1a51b4244955709910dee767909f0cfe0dea31bc065112a1d3c2f794510c6e3514745817d21f250ec1ef4e8ba9620ac41eb83df24da05dc6ee87049a8b022c15a8e8b061251a46a294b0a8d351a474c54b19f12120c0414e8b856a3a2aa34d26d276118de53c82710e9e17bc44a9451213e19fc2c184c306f713d41bd863728d25072261d4b12966531c24184890e02130c04254c7a4f61c1aa59d27b0e0952c6a5887070e0631349e254b189061224042926d0e0a130e26187c4a4db29a493693c4a95b094c3e98cc0a8a31a0c76781f728a218e4a0e543b856250eaa4ed1eb079e017428f861aa9230f641eb817702fa49941cd45a785be169aa45c3df28ef160c1588581010551a61578ffd0f09518ea2d87030a3e01b29bfcc3126fe2e821bdc5810b064d6c1bd861a98cf0f7c158821b1906319c1bf545fa03221da711d4491c460e94016545b8e0e0b7c38148b9a03222e2a28c17b28da1b3c28c950ca7e705ec043842919060f7c87c858307b20434a0e858129960204179821b2a1a436c0348408a79b3074613903f18694f2e03480670f8d4e5e1848786a713375c6f04d9995662bec59d88d895e72aac5798b3311b114ae29587c4871f0e3c6cc46818d022f329c3c4831f114e0eaa083dca4ff309c5cf8b8524fe2eda9c0d20b10f14dde6ec8d92a693224c61e534383de2da2290c4d1099e1484191533bab6a2f2282fd44720be2f5a986cbad1cce2dea50ecb71178628745d152f597822f545ae8b9307c6359a94fd4691b62515443e525d9af22e3291cccab00fe33ca901cc2f173e30d42e38b84a32744446105177a9b62f728b6cc29183e30dc5c38c3125621cc42e3960d1742087cad3515b8f1221a4901514ba7e62ca2888cc2316fa43ce3c58e84a1ab0e2c1c88b6ca18f2e245d88bb30b8e2dba857c86f0a5a4b42812d615173535e61c58d789fef2eb45d8878b17653e1e7c3934d1f0e3a6c9144a9597622ecc54a8b6e80cb15ec0324f5b85ba091a79cc2b7284a47bc3c0837f09ea0c2c4094ed585be091a6eec2e10811356601e803f070533066ee887693f3431c5a049afa4ca0f5a495cb871fee2daa19dced51d350a6614c833a86f705dc7fe433b8f5213c49e391f685331ea475040658676501419d8bf306762fac1bd8bed2b9e2fd45e8815f00ca224c14c8bef17d2356442491a30f160fdc42c86d90746578c1af80ed043e1bc45058a29204a3254205829123f50dee19d806502be0dec5f9453b9cae25742c88335066643521bdc893051626bc14588931e710cee1bd889317c20dec447853b06f6224c4fc833b187a4d447ad433b80ca0dec44989f90a764e7c0af83b1184e0d9c2fc8c1126d60cf42e6892b274e2afc61e9379160e30bc9a88e8320e629c45378cf9145640042da876d0156125c108833a9257304460e936b067a4e9c55f8c3d26f22d1c6179351202221d474187930f2229c45378a7519f228ac50290010b6a46540558497119e232c49589bb042235da1bdccc111122f84660888906f630d2846d5ab272d0dee1bd89f90a76330444490cf26d63074613903f976e30bc3e58d7117090dee4fc853b02be019466088890f7e0e8c215927319e640fc00b801b0436085c1bd95dd07be) (q (ReplayFast.packedGroup 6 0xbfa14cd26507b900f601e81fb05321d1444985530ebe357400986830d1a05ec0ed81d907be42fc7408faa9cb3486c734475f83f6434414c472188322eda2d3c5b5174d154e2a985570e490a6601e81fb05321c8430b85a7010e076c85f88110e92388a390c7210b0600f42c0857b112a3962390c299007a07ec30b928b0b4e021c0ed83df217e086c408911e8b4f004c15883df0e9200fa17fc75f07bd0bf617f82fd0e4d15b618083050e4d0a6601e81fb1a82022c04493c70c2e099c919403d807a22640fd803d0ada0a642d387410e4222547a38fff0816130a802d61717dd3ffe133885106fd3d1e0fd803d0ada225439085a70e824a222d3c2990036005c0fd803d0ada1c840458089112a10e41338217087a3abc94485a71a8a1c1279ccf3917b93b3e2b3848e992730dc5c38e85183d1c8680293c68adb15b444c803c8c670abc3d287808adb07ec3a48c930ada07ec3198ecf0e42021c0bd881107ba086c3934ecf842e08643938db307ad18ce0fd803d192615b482585ef10ae005c44a8ecf273e3d1c8f583f506ae478c319856b0e4251bc6f484d29e8f0f841c480171eb61c8404388111c4647242058ffe9d9f00f42f7801b002e22540fd85a71a8a1c14381823b278a12c4a0e81a90d9d324e2b68c9303f53a867ec8c1e8adb07ec3a481fb007a225414c856d056e00fc214817b07ba0f847678f4721f2527475091eaa1f34e7c20585ef10ae0e247ffcc35176e2e145cf8c1d147a0ca4afe4f4783f615b401f81cd2b1217bc8f787050e06183c10b86cf09621ca2767c2b70ada00fc0bd83dd039a325c39287272596183c10b87070bde37e625886ce8adb3b3c7ff4299807a2254945403d83f600f43a2916d1aba0a6404490f885333d1c0fd803d0e8a45b46ae88930532102c1d8803f29ea05ec2bd92a1269637e48f583f3293a14042b6809d259e1c8c41c52cf87c20cf410187270f924b3a6fcc01707ba08641cd8069283237e29a5c33d04061d141d887250e521f2410d83dd07c247ac28092cf987a4e9c43b8a7114ea29dc67c8a05117a4de46088bf3157e2d1c5838be1176e2e1403d921b232a16d41c8844b01fe0c4c18c8fc71196124c45152a1a2da0a64a7a803d112607ec3a2803f0af605ec7a38edb07ba3eae10d872909223eac90dd27f17c13eae61e93a71cd13b6e76d8df91db301a476c4f47a2da00f444981fb0e8a0a642058f470fda3eac8028727092253d4124857b243549fe60885cd17e5486e5f98c1117c217349bc8bb7173e16d46e791b89beb37d4603516d83f600f4868c74500fd401627a87ff192d00f614c900503f600f40458089087a099c8b650a3a146186a863c5510a9a3692851c63f18c24b44155c2ab07b940169e3803d807a22727fbcf85170d324e2c0858327dd1d663a481fa80ff16042c19202807f1dec03f8c930e4d00f60fd8749053207ec01e803f1b661c9c03f817b0eb136ce18588108eb307ec14c803d0af600fc825849129ea102c124821b07ba0f841fb92d10c7e084c30d84d50eb230dc5d08bb924da2e1a3acd4d92062486c6d98e3b07121d647fb88590da6428c204900d0f9a0ca45f7935f200a330a204c8590811428ea1690c69fef49fc5d847599fee4094868927f06521d643ab949a9b6736cc85187cd10b21e2c36984098ed6542c723403fa542571c15b886f07ba05dc625403d8b064b3c2c093bd007a00fc040843d10a20e0a14cc57b053207ec3a284090112022c87cc7f7013539a69bc8c1117e62edc92085b48813224c2c181fb0e8a4d2c6ae8e2300261fb40bd90f907b20f7c10c821b081201a40d78df88813102486d8e69074e4d6e08e820103b939a64f58e68a697160c0fd8745259f1604901c03f00821ca28b6c7490871123e25292a487a3307461a8bb7170a52a45cf42998af60f440458089053207ec3a484a50136152c24793c7003615c495250a397b6302c5f6922917622e648518b62891f0f440fd808b01121d2404d854b0ffe1f2421c8249094a0a642c18581010a480c75783e1254a11c4247852922da263c944cc3d176e1064261516da9b24a248b68c36a513486c863927f0da62164944832917363e2c5b65289934e25dc86a9148a4ff49fc5cc521b975a484c90d50d1a04a3fdc194921b24fe1b4c42c878b134e2fbc6068a6f21a149fe615922916fe49b618f8a64a4374d7460b90d510b2377a54acba7175619a454a5213972a0ca45d6520384ce3694740837f0aa2534a8b6cba118622e1c89bc5c7183d18f600980410c790f461e8889ca0971ca4392830910213ffe7828801002518f6990947887a318f41e84f398f9a2f6a753cfff18253a2e20c8cc087a30a640fd858307a21d242c093ef1c462044a3b904b07ae0fe48fd82469c471c9c132821b1d4e4af26facbe9183e31ac5d64db3a6be36cc5cd4c6b8cd231aa6f7c6d319850f469a587ad09e221bc1e8861a99eb1ebc4374c6b9aa643423bdc7291f7e1c9214cc2991139169e3a08c6b047a4fba14cc1fb0e820a64044808b0872129496b854b254a12249e392d11d5d11fe2a8854d0e490f6ea6392cf0e050a660fd874107b60a2c14c43db8e820bce31e821302ee33b49fc870285331e9c58a829910d629a41ed878485331e9c82293f70e05084e30d8df90a3659320fdc133112201920f3cf4b2cfd) (ReplayFast.packedGroup 6 0x160491394d51c52222c61f8c0f0d1e2f2c61985830cce19ac1728b031686236c4628c45011620241839227183610c45da8abb0606102c0438083007e1cbc5c1831f072239344cb8a4308a2064c35690930ef539361c8831f16062aec6668f231bde26644a08979043a567c10f953e9bdf45543bdd53d216222a41f2844a8d230f94454468f981e38a42d68617248e10c4183888b10123ffc2ba8c3f244e53545e58c33176a306c347849115521cac61694030e5e21843c594ec8d1f491c2188bb51ffe2f2c1988809060e222c9138c1b186615d4a6a830305ca16d44f289e919f238bc45e8a01232a1a3c61694d70f021cbc4338e4f17051a3e4308dee8d170c7ca9f46178d1e1a4430b909f11121a2a3afc7410ef51a2e72686178d1615d430b875f11124ef490d8f6aa77b15d40fd880504d2447a980c03514d53dae30b875f0aea07ec444888f1cba1a2c32e8c3517e62f345db8b85081a34247b584910b6a27a445e8f67246e2e7a7b5c57503f61a4434787590ef51d7e2ba868b0c2e39743af815e92a71e9c58a84c10e111d7ea188c390c2e2014619875f0e5e15b45c187810f4e2c023afc5750d162fc461986171cba2f2c6078c3f100a19743af826908621cb4913849118362e0c8df8b9d158247944b4475f8aea2f7c3458e5d179619745da875f13fa29044ca9195170639745e5880505ca254c727c40d16062aec18f8f67226a0e446ba8b9d07ca566c4a78e4e8ebf35446288bf1176a16d42068491155209247b58b828c2f185c447875e9c5315d45ef475fa862185e30b875f117f222461a475f8d16185c2ba81fb1c5222fc346865d0ebe4c0491b935722664ef45f4873716e94ef66c387372cf9361e5a7965516dd1d7e9de967b1b0e5364397865d0ebe4d5c83894fc8ebf20243af4d8797861cdc5b848bf8c2e38a42ba868d03f61a2c32e88bf17ba30345f78c2b18322f242e688490da6539498092371766361c5b254e5985630643698b9b170208bc560896f18ea222486786f0917f185c45f93bd911230ba45fd4e50aea185c34681fb0d1622fc9de86170aea07ec345868d29ca22fc980833d0cba48dca8694052cfa2bf440482e529de1e2c369884910c210341989655194225645a78a87159e2d744cc8a45123e0c7c6ba81932a0554365e08a97163e2ef45e18b7117463b6c5aa8afd10921b4c3c5831f13c227a467c81ef1c2e344c45e8a0108a6417431586f1059a0fc2650c97919f20db465085b4aa07253c6e448bf901222fc3a491ff29fb53ec43094fd171e2fa45ba8ba707c61e2c2068f1ea9fb1734afd8c06a9f72f042e68bbc917f5364404865d0e9244cc3afd1ff22ba53dc20688bf171e2fa45ba83e30ebd22fe2068861117e1b4c3938b950d8e09241f18a64a9ef2eb45c4942b16dd22fe20690d51986211c248897f117e1caaa77c889176d53962ba967b0c2d4ef691b93569c5315d471481faa6030e8c98046178d1615d4a728c331c52306c30b8737170538a640493bc8c2f15d43458e290c2e2f2c6168c3318361e2c3698bdf27862fc44308c0f187e1974a768bb504d210c48df54ed96862c0c198895f12b6438c4b38a05141652bc23b85b9232a1bc407f806317055126a248bc0a77b489c13293bc9c5315d43458e2929cb185c0af54db8f961b64720849709322d0c55d89e1143216e462e80ed04923204936c387176938a64048617185a30cc5ce8bcb10c20cac1f18e291836489c1248269176a2e0c206926c9c5338a45c14617885a185aa45cc0b180e2e4c4068b788c2f185ca4554d7810e022c01f9334a9a755544a654c98862521285bcb17216e2c4aa63cc19180e2d7c5bd86c714d936065e08d8116a9531660e902f17093cc66138f310e2515162a28b66a967159c2a686cf027a132aa58c74328b551de11e8708a34351dc8d0477183de0e4c006476f8ede1dc29e4cb6116a64f245a752b5aa6a002c95a54af8a22142c35b54a9985e1b4c60e51e18ea64782794cf292689527611f8fb8a9371b6cb25549787420e02a48c23b0e0951e6676806d10de0b74382546fab7e208a3b7c8410edd37a623f8de90e063134a31546d986630b460d94699706171c5ce5451986a36d45c246fbab3e2eda260c6fb09814ee668a93b9183951267328baaa877201c9a2542d941e1bc41178b9c9a1330445db8bf3170a2f346848b68a8572b04663880ca84b30d45db90d5260d4fce0f6844c87e74fec1f982d507b911ae2358724a7df30d49e6cc11176e2fcc5c28bcd16d24f162068d099a124b8a9a5c8072c6d4c1e9e98b85183a2f345cf831f259f08bc1f1832b25e111962328520a59700b41c352bd872e2d3a950ca1724114a2e867936b279948cea578bc4a2db1ffcac550f988fe11ac3bd4f47a60e2b4276dcbbd17762e8c8c58b549c4720043c3468d83f600f471180890d2210bc0bd9335112222242c1868d07b20f7c2bd8edb04360fd486d923726b51a360bd842f0d19388e0fd8749007a3d1c34781fb1c46160c87c4e2380264ebc4048e22a1f300f47a3868f03f643e444092bca1f3202404184a10e493d1e01e81fb1ffe160c3a48f46a1a355340fe4fff885a491a7a3c1fb1e8e00f4009880701353eae5ea949317b93d1e01e81fb24063d1c01f924700293d1e40384a90e4939a64bc8d788ebf1e2c78f468d810e))))) (q (q (q (ReplayFast.packedGroup 6 0x286478f4a4f87da112a4d6c52f0aea057c6128bf1187e33345158a4f135a279463d8f1fab7a2e0a4d6cc25181e1a3c4c887cb07621b642ba8bdf181e2d0c5818abb0bf23c7c4bd8e2f18f63d3c62e9175210a236c4598079188a26b44e189511f4643dc6bb883b20a254e42c84f1f973a1f2c36c8f1f107620fc7f8836d04a62e0a7f8cb43160617e4205841523f633dc8ad88b3052205f44c789c31aee318422a94009e3f2e741d8857517be303c5a18b031576414460d8ff108163c7c0c3862b19da16544c780bd18c208fc8c04f1f8f96467419a83331e3e28846eb88bd148a3d3c4988ff90f1a0c5c1f8844aa33b1f2c9a3836d000a001c842825b1ff2375c5228f4e9fe333dc0bb8ced1fe141463e586d90f1635c45c14a4f984a2644666852f184a1f2c5f8857517be303c5a18b03157630fc52789e513d238bc63d897f1e9e37fc8ba8e9f230a3bdcae48c44949f2fc42ba8bdf199a30fc607852f184a2c0c5c182532b7a31f46ab884d0f9631748dc8dd7148a293a1f4c80f07d24d12452c49911493d3e18e878f10493c7e8428c5f18b9293e85c8ce70d1e105462289310f1a3d3a498d0b919ce2094411915721610fa6217888685e7096c6ad4279911630cc13c82f30c2e15d42128c0f17be2fc46168bcb1e3e24c45ce832b07c62e0c1cb951b20560fa49a2880725ad0fa65ce8b83072e15d45ef884d0b0610cc44387c926560fa43978a4ea0570f8c1958861081e0a7c8288f66949f4e1c52743e983660c7c1f18b03157640ac4cc899b12da38bc1f49165929e20aa815c31f14da2d9c0868e8129cd3c7e5e58c0f0c2e109460d8f1f173a393c5c1902b268a201c2528da5278d457e3c588610fa20a7c6da95bf1929424e0658594a0570c7c3c588610866221c3e48db51486293451588bd192a21b45b392e3076a29b27e9cf2319aa36227e3c0fd11b93c7e5e5942b170524c613c858305e610942c08931278e40aa498c57504ce08f410e94a7057921b608694968ecb00e401a85bb15cd09e64458c33176a37bc61682f3179621845da840d06622fc42ba8bdf181e2d0c5818617084a222c9a5886d268a30fc13c833d064a2e0c18f8765126229145218a4d12f2261445e8e6306de112c228824901da0f840ef9227110607740a98173079633b4148886f18c208fc1714931979624c43a1807f047a087438287bd0579393641588290e5e1e243818705091208fc726493197060c7c5da840d049209ac10b8f0d12ee25e4666899908964b8c4fd83e116ce0d9405e80dd1e3e164a3b2c31f081a10949a281b30dc61f243e887cf244e236c124826b118a24c4786820312f625e4678899908964b8c1f28237008a0a1213ccc2d17962184206833116862c0c55d81b3173a21341f18b832a36459418f8f67271629948f892f113361b7c370829b0eca09e471788a31f8d0c6e3c7831b10493f1ea048fd29507235c45180ff15053c7e6768fde90db222c619857529aa0bcc30b934b0e1a30fc2128abb16062d0c607934517be2fc46168bb518362f2c0d983310da61e2c430895f19b23c8c4368def87222e0a436c33110c22574516895f12ce336442388bd12fe10341b7886d01fe1db43b5829f05422ce46f788a58cce16d2436c331081a3afc2a18dee85e7185c21282f306ce4bec215880710da05ec67b83df05fe086c740932924e50bce21282f3085e229444192d6914b0bcc21784252876222c61988a505e615d42128bdf29aa393c7e38c1b067a10bc20583b1187e2aec5818b43181e4d146168bb5170614bc369878b07223a145228a4d141e395c45e8d890de245548ce8f1e9f8f306c45294691859229644588a518653c7e7e383f10626112a452c61705e610bc2ba842508162f7ca6a8c3f1c9e2aec5818c0f268a30b45da8c1b17061f44369878b07220c7c78f83f7067a129429783b10e5a09ac10d821721260f748c08559017a156c2b288a5105a202c23c8a45149a0afc72b88bd22aa3f1a78fcb83063e2ed41c88b0315762e74a168f1f133229141f683ef25d1424e30c84e925a20f7281dd0b108a13dae3b88b5685e7185c44388071ed61d0c1794f6b8c2e221c3e4888b084a50ec0bd8cf728d939766198e4f96022e0a212c57b0aea10940fd88090c2e491c183868d244e22244478431081630d46848e3b246e0e249834425884a40ea726cc612a6938a65e0840d17551a3e335915e884b30e444585ad0d1e15d4212815e9bdf339c6f78c448d5b0dfcac98386884b38a434785750b5a30fc043808b0c2e303c6128c330d5a3efc182842513231cd45c144259c9a2e746128e5d185a1f2c5a18b0307620b944388e4f0cd6199c03c88d713222e0c18f83971ed6265c50c8a432b7a20ac21295009ed72e745c18397063e21345a18b0315760ec44388ccd1a2a355c7b58bb5084a49cc87383af07c24b44090844b0a0226644a08a249ed70c7c3e583292b7a351c6eb894f2bf1393e2168e4d173a397461686d90f962d0c5818abb07620b944388e4129b6470c24c8d1517060c7c1cb8e4f00f231144c89093176a1094873838707c203b47b5844aa127213419495bd1a8e287c4a78fa31ee9393e1cb831f03d2393c5da90e7070e0f8407684531ed7277c2dc4e4fa30a31f4ade4e4d87ee4682356c42d110d1a3e2ba85ad1012185c92383071ffe) (ReplayFast.packedGroup 6 0x511c538897908320dca1eac3f507a9539e73e8130a50321dc5388a751cae28142c98bd316ae07bc94054e58e8a3a5aa6dc899242d52ee9428c3d2be621d2a53c1a9039207f2734cd55083239a453854979756198c5d4546da5a20f62a34d3830879511e70e945510ed50ee5c98bab083235e2a16c85910b62ff2949d373286a4a4aa12c0f90ba242ca6cdc7951b35502611f806ca80759545dc54018f624cf29fec21f0695240e4b68e5717c6359c1958bcf007a3014992890283d7188c0f54fc78a661abc67c86230c423254775820b058211742fd88a9119e253c4da88ab0936409c7e342c99946209451f82c904e651fa823d04717bd4fe65eb8bf90c3e301a9f7c57d2ba20d7a9e7cc031822187c5f053c78c3e437a97ec68525f94efe68a89a7168a0d2c19793bd91460fbc46553618dc2269a7e1c4911f852a6661a936118560e9432f85ad0bf21b8c2fa8889186e216c54c8a711cae4e5c5ee8e251092187c2e693b98b2a02f45685397a22a03849c8c86b00164e2e24385aa953321e4777887508162f243e48f051d860fdc54c536197024e5c2fa83a51a26215c3978c350da64e449b086f10de621242388bdd222a038443585aaa6c34e5c2fa83a510ae1cbc61a88890dc6269442f938b0da6087c116835f26c214040055397a72e4e6645f8c36a72f1d549cb538b8c46197c9c5539790b6197c537923726e14e461d186e30eaa433c3c887930cbe217c36989a511124d84311938b967a18145e4815307ee0f749c3d26506bd4d861d1885f156e2cfc3aa88cb119e48dc61b865f156e2bfc59f937120324db46118a7114ee092412682511bae0dfc1c19547210a102c07688d7115607a40b081c6a6971cbc2fa8d48a65b575c2cb503197c6511c818532b88fe13ea994c9cf272d07660ec869894d722cc4dc85b90b6a29ac002849ca61f29bc77752e98942120c2664ce180da33b4746469f97c22fcc601861f19c11a6634c82790d3d4ae66198c2518ba30b290fd21f0b2949762528565099948865ff8c0d21662fba90fc61f18050c4e189840f2121469e3a18702a2eb3e3c11e8a498aee15e4524415181c60e9c2f692b902a1322e1c8825319163782481cc130cd7225461e466797722dac1c981ef01f22d2c5858893186e45d48b68bcf2b3e59544be89790cce19ac4818999025e38c4971930ea3430d848f680e305be01b28bacfeb22db15d401e50c3905e21ba249c25f126e24ec45380790cce124c2da50a384f22efa821c88111060772768c2490e3906de0dc81b706dd37a618f81930cb53746369878b26c236ba170c89f04f309e444882e09a1300549e74c65900a5692047d3350862023a532cdd106c5239e8428e528cb707c42284617863e093c8218450886b22dc1b6442588e21cbc38542e1a72209e62ba8617084a09e40fd8c650ffa0b84675865b011e15ec21a465b8aea12940fd443584f20b842ba868d111e428c21a963d27dd10d613c82e10aea07ec3a08c650ffa1a3430b93350e4e109421a8249111e428c2058c35176e2e145cf831f21862992170c57504f21a34212861703f6319499a87fd2146223c68484350b02102c3a487270cb64e649fe84f10b06086c10b87810f8e019c170839b0d1a509232dc65b11ce273c3c04d09a66a023c21984f51da256148b64c658af615d413c81fb214634243a0888f1bd21a342128c6514f2160c8e4880722ea10cc03f8e8104ce4cb486d837f0c3a56549f88be118222f345b4921f173d31962ba827903f6428c4478d090e8201fc34693bf179a30d45db93cd170a0cc4206923707220c7c9f88b9f07c6299497891f1049231928bac741013632643af4d098af609e4851857503f6223c3a48d090f92220c03f917504ce436c36551758aea09e434690a3111e07ec8ba923727dd45d613c90a3111e45d468446fb97e61bec5b451758f921b2a684c2790aea07ec3a4888f22ea428c3468617110e102c2198727049230d48d092371a1146869dc8977132e46848d394bb1711469e86a8f0ca3432e8c8dc8b8aa33b50641cd5175a2ea09e42ba81fb084a220c3a4809aa2eb09e42ba81fb084a185c443880700220054009913b8e92480a851c88904f121865f38bab18162d74603833110c2567c42486d3220941465e88bbb174a3a948d3966a9fe3259c2dd4f639ec60342794c98527c109e62bd827895071cfc39249ada4ba2e922a2c4710b2513065ec8d3317ad09e62ba8279135a057c3fe84c109ea56343c389cf094a1cb2260c279135a185c2ba815f181e30fc2128c39011e2ed499a934503a6073420587fd17962fc44458a83186613c426085451e522e722a2c00b2b2e566c62581b1017a03742a24f299fe23ca2260c4c118353fc668a8ac117053ca64cb951692eb333468a89750b210bce3eb82f298b3086c135408fa66a1ff4219808e9507565c9cc44c18f4e55fc2609670935b09e42128c591e511ab663d8de08c63233c46588ab150603fc869427984f230e21f4c23d00fd09e62ba8425135a09e40af861725f6222cac8842b0d5a2e741f4854b0aa21f247f88631214605dc3088ced27f242ba7f8cc33185a306c2e38b829e3f064c91046ad87ee47ec67b817702fa1ab489d821b1bdf0b5415d49ad935a222c61949ad976a37bc30b842504f215d40af881507d230945da8c2d135a)) (q (ReplayFast.packedGroup 6 0x17247a9869c8d8b1b141df4dd381f24a1c92090009a13197c70b463d9baa34920a6c14d1a124d140a7c0150026004489f414d902a4d142e58013002a0044020803b029a21447a98520829b00540098011029a356452a414d802a004c00893450c7a2a144f98acb013e40b41c8831f04a60534503814f29824c7a0a7c63d268a22442b98a510ba24c4a0a6c63d268a172c00a8013002200ec810814f029a077c0d380e103fa40dc4488329263e452420c89ed92f22664228463da68a172c00980150022010401d902114ae27b498985cd0b9e294450390fd003a18f40a795f503be48e491b91cf03f62244816831f165a4c7c1c8867310b610646aa8f6d08a118f60098011002a00ec02085cb268a295c4f693130b9a294487e801d0b9e281c31e8389074a0e9c8e79037205a2134194831f29c61d3c3a489f3013e08bc12986d1050e24fc6898d151ba5538e9a28013002a004452b89ed2626173c50383a5239e0e9c81b8329205a0e2401d80410b96173452890652a0607ec04f8b2d04a644bc448931ea25f19cc89750fd8ea243f24f6d34513da342444c80150b96004400993450af6538c447869c93db00542e5801100264d14020803b102a27b4a8f88510a41547e4f680150b960044009934529c6010401d86c590a21b1426849eda68a27b47a9c895213d27b600a85cb0022004c01d902114a2174c7a98a068c7b4d1431e809f00260054008951f003a1cd44f6551f80260054008951f0c7a027c4f9873313d9547e2e58013002a0044020872f007613442b78a51099e18f4810848b111e07ec52b869d0b9a1724989463d8e5e0054008863caa37019c15792a2aa2f35d47188e1908a53796a8b9203007a57bc0fd8de51139480e9018c10aa2f30442b98e9d8d462fcc5b485d1251919662ec8ce4835f06bc32c46438c863a72a8ac4a708d24192a89c5210a9613428e6d57d239942861cb831f045e10646aa83291bbe29c4978824b141e25b44ae83ed07de2d341a886d52141475e30f91758cc6437a868c85b23ae21d2566cacd074645d2700c3a71c023e040e690d0aa1f300c4448c04aa1b129c6f58cdb0a96412aa81cceb25334a6439455018e0253f602484d28b53149c1b294190b52194aa72cbbd16aa0f54943897914e234ba7d7c33129fa5394a8085cf16e63ebc5ec550196c23ebc5a754fd96ea3ebc5f554e58662389c6c38faf16c1536e5dc8bf517c62dac5e785cf2ca9515670191e31fa9505e05e80e10b2a2f8a3efc4dd0fbe1daa9d6cb2b04f22d2a9d5c6690cbe2ee413c8ba8831b07b40c684529eeb3dd453a53a7975e2ee43e9866310b621d232bc0670cad2bb643c88751dd24eb420587c91e0a15dc2bc8aeca11350945af4acd959a1774844469187ce1a42566c88f112622649bc8acc9e8f30f43318c02959b2b344498f472111490e929877e9e8f17745f94acda46e044c4498acb0e8a42242e5888f1e8e2264921939f16d230445db8be103de1aec5008e5719f216542da80bd09220d8c1b08da31599490e2d68b6924863042970cbab16ba567c5e0528d96d2490c5db4f47a51a0e8c565923711324a341d188932bca4f3a058cad101623d1a921cc3d26f2490a946c88f251a224c44c92e121120e241d394db16d22e145db8573187a07bc20c937917e648742e880f9250e34bc4ca88fb14e21144097897904fa0dca970c5e9251b223c8ba5217974a2d5c5f18bbb25c22f4a430c861178145d64498de58e8a37946a688991d1a45d4901d3cf16d22edc5f08c3d180607bc2e986631c3634928bac57b1bc9450e91b8b589bcb224c6f2923716d137966f2868d11264a1444c93cf1e1e536c090935703de1aec4fe8cc522862fd46aa8ba6a28704849ab8e17176d44666db8cf914e244726f2c8931bc93fae5f4884917a13daeb2a8ba503de59545dc8ba92232187c70d4de5a46e3a346f28b689d1b22646084de58b4e2fcc61e8be1275619a46978a7119f2462c5db4d5d8cd2354c6974ce987ba0f5c0e9918e9563102c1eb85a79fd62ac4a2a43d59e1a505c1b9426988322ea2089c113047a3edc134882f150509a62488899022608f47db87b30f3e1ec43a2963b074e0e8c1c48c9b1aba223c41793a7245e092410d904904d2038c8ba836527f63e5c1f08ee914e229dc4bc88bd19d25122134c70708e24b5c61e8c1126ae09a401e93fb02e24f3c78780bd07aa102c43c8a7114ea395c47f8cf9140a164c2d38f6b1add09a65e68ab104d23c345db426992f229c49bc8ee882271d14089801904d24724089882f29c909a60898745094209a26b7cb591bca2f9a43dcab11e1909a68a18a8282271d146b781130f6a3a3403641139132224c3a292030b0653f44478f0f251a02e405a826915061ca490b95010f921fe413583a3022633cc1b0840b2c7a0f8461e887b14ee22f46744e5983de2d5a674cb69170a33a45e642699132224c3a292030af253f4447928d09225434a818723013609a472c8c3caa1b124444c88930e8a480c2bc858329fa223c787928d017602e405a80872c7a4d5ca86826b19e6102c61e887914e233e42da8bf2aa1b2264b1e935711264f3c328888f1e1e1d143938cab105e3edc38184b329b642241ab81b103be2edc35d89fd198a355461e55038e4e10e43fc8010aa032a0c3fb875ea9fb1d142bf9202a9db) (ReplayFast.packedGroup 6 0x2b547c9929f2032468c5388a1d12f2375cad995b10e621e2c9e4959f15292b568a08c3685330a642bc8ad49e53022c21e4ad595aa0a6405a8fda9d5b21f4794887895ab2b543868ead0532005c4498889112a0aec1fb8f53009240dc84f938307b240b43d3801704da02d405c836119562144429843d0e060224232509f9d5a3d4c44a82bb07ee012414c8175016633b41b0898f10a2214c32985230a4e134a81bc57f053140b61fb83dd285e019c8164ad5853215fc56a502d80d60b64329898e9fb73ab414c8017112a0fdc54e806b00ce194c95a4ad595aa3f6a810c3a306c13f6e15d8b591d5a2f944498bef112a2f9c4448f0f05320fdc7a98b7526ae2f4430f80bb1ade0f64504840b27392b5656a8f538af20a6256ac3f705322b5405a836095ab0fdc15d889511120a647568f0f1ea6028444983b107462b5420580bb19ed3d4e6098c0516d617442bc8be3016a187c1b08e1707462ee2756c88922d92b569ab8ad517ee2d7488c8baa95ab2b545ad8bd31ba62ea2708c5d11c2d2b5642d911d14e229bc53a8a7719f2269450288bd0b6a2b545ab8bdd1ab34b8c5b94ad5a32a187c89894df0c0a1804299816708ba4584485429985760fdc56a8e111ab20d7c1b0961f053135667088ad50d1a35644c7889311120aec1fb83a323c621444298ead06ca0e6cb0f8d0707ba4e0c3bc82b704d61c9c6ea857d08d24432794c85b0fa62ffa756c3f705be499412191fb07ba33a4677801b03a601a4683843d0f0e022c27c4e1187ee3ab41b088531c213ab66ac898f0f7a1e9c1fb8ad50d1a1e244498889112a0aec05e961f07ba0f64a1782910816006c92a823d0436214438384710b0a32a474b8ead180a30dc6188b8710be4ac43df95bf121d3ab6a168c83a03221dc5378a73145638bc3df88b919053a5e5b08c2917f62f64604901910b6174c30f92809c230aec1fb80491ab2263c1b0918110a208f43808dd508da133a56acd59131e0fdc56a8ced0f76038c8d0918110a6380638085aa95ab38046ac898f11260fdc70885e915aa01b43e180e3056e2a7256ac2bb0a5214942ba804922f22b52708cd59131e224c444889507ee47ec1ee81d31c220d842ba91c49c230f740e983a323c621444298ce9087a4cfc04596570ae61c9c8fe4e019ab2263c03382d90aea33ba6acc88905760fdc4338e012582356473b82d50b460d926acd19d04320b546ea8e11035a35641b088511d2d3846073806d06c22a7429388510e05380631d803c9ab3019c0d68a9c85770fdc1d3836101ba444c34680d719de0d7c10c82d51112356470080870576312c6ea806d0112224c277877f102617d467192649c0306049c1843d07b13756042808301020042677c3f719dd356644483f7074e0d8406b80dd22261a341af83671c02356439e92649ab30fdc1d3836101ba0d7c889868d01ae380444a88891d5a3c3c6ea8d5924c938061fb91fb07ba10a40c04d5987ee0e9c1b080d701ba444c346835f0e1e08f411f8ced1ab2263c242851d0e061d048fa810d03020f648c4840b229e1dfa6ead63d14e638bc44a83a707ee444c346888906be0d8406b8ead1e1e224c06e8e0121c230346038dd50c3a263c3c48c4b1d4e3a145bc4dd58d1a2fdc53789a51ba938061fb83a706c2035c756889322261a347008bff17de2a6460c4e0194e2395c1d383f722261a3444a836101ae3ab44448f0f017a3844794885b1c013ca65e98bf917ca1734b334e1194e638bc44a83f7074e0d8406e91130d1a18749fc898f0f12312c7088bfd0f9a3a145bb4e11874e0fdc889934b0cc60fdc1d3836101ba384430e861f131e1e246258bdb1c8a3ac618f8b729c23216c33183f7074e0d8406b835f111238046aa8e11223a102c93291fa9c23216c3318eb11d5a48dc7088bea9d6348dc9d34ead874e4fbc9374e0194de26941fb83a706be3756302815305312b561fb835f06c22b5493280e319df4b6c8fd4b2d857647ea52bcf070a4129561d18aca94a3214442984d28bc335342f08e01022212fc2e44a078cc63bba4f9ceb117ad279ea57859093272114196832f1156394c46d87e90e29243e3e592088507217c854414f8f4e3f6a0a6cced0f7a1e9c1fd8eac813f312c437408d8c3e334a020c011268900ee1298877198229c442293888063218c0b181e5082219d407b8f29121d00761958cee802300447a98a50802b44b43398f6e8023005400980112242004c0088015029e007498f913b013e1f4c6ea86a3263e00440098015029e44ec046809f262619a400e814d008200ec01888750e5e1cc453885212aee395c67c85f514ae281c6db91ce80633754989931f0cd21c34046887514e2375c018408d802a004c008885b13ce01f62ba81fa8063375498990850e1a19a40098011002a053c00e814d13260234018902100fa21d48088a7114de29cc5078e5719f238bc2dc82830e2a320452a8cab206e295c4f98fb510962d14b0d89a701560e0c451902d07120e94465822f277e03245034a57a04201f465590370d46053c00980150022010401d874f14f2148450385e914ae07ec9928b2c85071a8c6ea9313029e053400980150022010401d808d0062408403e86d10dba55dc3a785210bea17a45038a571b6e0a0c52a8cab206d37562ee8dd51112427a6eac0150022004c2bd80412042))) (q (q (ReplayFast.packedGroup 6 0x1c0c2418da91f623ac423f84f9007a2eea758cb8d1c3a29dc45e907516e536a64498bdd11122f8c41d81fb17a656146d488749c1b0a645dd8e1d1b5329cc7178eb110552c667068e1c87370e6c5f0806900d61c7ca6c8da90f5a0a645dd8bd703f62f4c5ec93ed28d61474277886f1112224cac2835717c62f747778857082629c42ee85f50b0a2c644bc80b9049232acb3553ed87362f84034806b0e3e53646d4889517aa0a645dd81fb17a62f645b993ed174a399c4bc8a711a4a22245f153ed874635242fa926a9b531eb444a8bd505322eec0358bd90a021cbc3a88bdd1b52485c7d5829900d201ac38f87ad28d649946ce84eb2546436c44493a927d9485e00d846f24e936a65b9831f15362c8c5d2848128e6399c1c88f3d12f625e41f283e719e22664454828d25c636a27d5c1fb07460d8c93580b51cde161238fc74f19c10e6e5f0806b00d20e6c3a08ce087371eb40358069107e20eca6c8299112a2eec5ea839b0a3a13bc278886f17a6222444983e12b0a2f8c777841314de29dc4c288bd07860a44951871f010202d4121836307120e8c1d392168e3f2f74712871f16e63eac18f8aa524de2e9238fc71f1a9a3eaa1cdc7ad05322eec0358069107e20ec93a946b0f0a1dfc00b839b05221f243fe83e117c6104ca298876a8c71d04a314989907e20ec1e2860b13462622aeec83d0811571637187552b891f062ba833d0f8230f2aedc7030e0a51ac53495d788ce15443c047c18f4e2c54381946b14d2119c2a887c094931d5460f857514925714ae7c2b70e06568423391eeab933a640d190beab8b579c61e540ba816215aae1c01b002e574438f87048fe71fc43f98040aaaf212442a8351001e0d2c19783ef22353fbe39988cf1fde446a9dfc397045e1ccc36888491a2634546fb937d10aa0d44289847710864efaa0bc24904a62ee41d2811107050fae5e78d3f18262f8c0fd8c050c3e1cbc1d28367170e048439e875107d6307c61b9557282e38945684d3f874a3e049378d3f0bc1555e66689ff13b231d44e989a11aa2304c602861f1e5a30a45a58b0b15862fd478794df0b662294898895b167a125c2af83392aae1e5c01551c9802e368c8e485551021072e0e681cb070d56fe2f7889caa771cc43ea953b104556d636886d704bd56a65b28bb317de569e07c85cf1e893ca60448f2888eb229c23a88a8ab4731f46f04f0d8662441478655a18f0215443c24ed78ffe3b5a0a3c14701160ad41eb830b2b3715f42bd95998f021e1c28f84f8828f051c1af836124ca56641ee41478746051c15b9596828f0f5c1ee957703a6051c02086931006214c2e4854d0f0d56662b9961e8c6f18dc6aa55978afe15f404043eb8e9e1d241f58c1ea337109c8cd5595863e1cdc1435593a8fe56461d195e4ab172e1c5d08299179e2dac2e985872b1651fc1d195e52b194ffe04493feab1b0c7c0f785d30d4630147878f2d0d7627fc50489a5117a181453683b725c551fe5fa82990d4651faac5cba1102a1a8ca89c749246e177425380492a261c92a3fd4db0cce3c3a4aac61f18092536368847708f2009c6eb885b1d0e1f4c52d895d2a5221d41068a6f14e626945158e2f0c0a180485c80ad0a7222ac4a689bf09c61e2c7228c951aca327a19fc20d0e621b4442486250c4e0b24467911b06aa1bd4a3f8343067d0b26398961b0f2e0b2219fc20d28fe0ca419f895504b9561644a888917aa198c5f1557fa6ae2d445c98b9103de1aec4ff89fd134a33148b3557d956e2bfc5ff8f2f186d55de1ee83d703a610f2ab8c7d31579559628e92529383181430091b129be1adc0b3853113813cbe194884d10b6349431e91c31cd229c45378f3f08ee03fc67c8f2ea24b03340f791250b25555e454956f11ea287c081944392ce42ca9a3c97713c2510c9a355559a263334b2f554d97222fdc86f8b5a885b10bc2168040aa9720148705549834a01b21c7c329071d52eea5d8c26aa8330a45dc8b871cce2f3aa9fc3a32c7654e48fa8d490b82046aa9cc3a323ea021c0eb826d21b554c62bf9573010209c4aa8552b856e0f72a93c6db134d54961328efd0e4d54865b587cd16c5547e1d690c885bf0b7c12154e396d62d6c00a8b58a2331ff488c8aa8a5b7147c92992da8f8f0b7c3e353ef948e20a29e4cc1f180e198c5fc51cba3962aaa9c4cc3b17e2005460053458e4e10e4408531f8b064c4e2c08080810b2ea430f8baa81073c4c43a4081810202140418040a5b71ddc39247f98ff21fdc02052c18ce6300a94fc4a51de94a0631288caa4832d7c39b8b4ea473301c39b8b78a39f2fe439b8b76a347307439b8b84a313215c9778f06a2f3376c88e513f87423e0289dc2491981448610b826a9e8b447465b912c845308a44258003001e0d340cb8f44a233273c3c350fd84f243f43c0877f24b601ac92950fd84f21ea43d5925324b61e1a870c6950d260102854c035006e493c56d509f90ea0be443c503797722af45d34aed8ce600a45764c858e9e2a1424591e309a61b2464285aa9fb72ecc5d68731175d3d4e21980409bab59e45ee4a9597d259f45e14a1d9112445438682990aee15e47cb8dd5152a28747a98f939cee168c96e4f53809215d42bc829910de2144625910d01c6119404481ff830a07fc0d84a959f2e445414c836101c6168c04f8a1d8e1a) (ReplayFast.packedGroup 6 0x30d4b04809d186a30cc35184851b7e23ac5ff4dbf84f215ec9af48eb8cc6222461b4485813a089c619884918321d3c113809d090a2d942e986a3186a21345cd8c3305322f244248c19111230dc47587f11dde07bc30f8a7114ea2ffc67c8a050d7e156c6df91e3074637ac7ab4dbfa4aa01fa475c09d044e30cc4268b9b186a12145b285d3111207ec5ff861f16ca0a645e48c370fe3482c7774485813a089c4268b9b18662124b1e8c18813b089c424809d1836224c9cf415f907650e49c0409d813a30e444c8c39111e057c9f88c39022607ecb1e920282bf30449f88c39022607ec601874b1076352453c85cb0bba223c5b48bf326f230f40f7869f140227f467c8cc5215a44b204ec09d044e21344498b9c823f03b4057409d912602743d8874d0e050276841823f0dfe047c612815f0fda02720afc7b1047e1bfc4458c3b170608f444b8c2d02be2ed49eb87f118c254d4242858301011fc61c88c0f16062aec5a1883f1076300482386631a4a29c45378979134a4b148a4836f0c02181412781bd0152137c26e8c4682bf089c61d8471181e21341b3807f08d2565c600904701022fc49b18c3f014202ec8168bcb140e4c3c5388a75199a269467c8a050b262cf489694df0d76048c475411f8f62420c11f888b18762e0c44b8c0f047a087c386811f0fe236fc630857b131e057a6dfc227185a1f746078b0315762d0c424883f107a20ec60090470cc63a6c5378985134a180430284d909be13740a9902d1796104c6b2816502c60f0c72983e5042a36fa3f8c6ff047e1ec404e87f1220658c4233946aa2070fdc4c7954507b2149caa4409d8f623b243bf953518c2119c0458569013a20e208fc70d187620fc41d8bb527ae094c1c89149198225e43ee8a71185a3494600828b023d420e3d89082a0fb20f441d878f05361db258cd1d5107a1c4c41d86050c0235940b181650a72137c58c4fe381ba37527e3c31f19153ac606b8dd587420d822d4c5a910dd36fe0ae8f4900b6137c51d879d2bb9356613c8dbe96331db43c7956e8bb703641b244c181b202021cdc7bd2cc5089e5ef822707362f7426093f102264e7a260cbdf0736224c5ee448f91124fc21cdc39b17c659ec5ef439b844e2f7c1cd8bdb0f9a176c5398e2f091e1d045eb89f30981123e5ef8be1044e123c2ed8a77117a0e6c5ed87cd107e20ec5b98b19174a10641c8914519812c6683e8b73112a2f54438881516ae524c97183e10816104c5dd83d72b2e0ac48e4448f97c22f7c44a8227163253645c68bd10bb629dc45e8a7119f22f7c1cd8bdb0f9a2f543348eb117761a345b9831f072e123c24884a10b6a16fc2e5896126ae03b45d28e250b0a10647c480b508a212dc8bf448f96322e342ed94d916e60e5c5ef839b17b61f341138eb117761a345e98be117aa29dc45e8871102a33ac82587290a96123c1248483091250249688ba514f216145ab80bb22064b8a58ccbe10bb629dc45e8bdf10e2089c14c88951ab22f522edcbdf07362f6c3e68227107638746d78877177610643468ba517a619cc3318bd117aa176c44a93f1273e1d046a4448181da0052113cbdf09022f745b98bd907362f6c41f8b19174a56f4510897f044e3f8a58ccbe117be22242408bdd073607ec5e98bdb17c62c645388daf17c2198c44a8bd496332dcc2408bdd063e2f8c5ec873507362f6c6eb8be11bfe12447e3848116322f645b98bdd0e6a0e6c6ea81fb17a62f6cac28cbf0e9e36bc9778a7309a238bcaa94fc797b22dcc2408bdd0e6a0e6c5ed8dd7267233e45f1831f1baa07ec5e98a9b15c6172c2f78bd50cc636bc72285f50bba29cc53a878f16ae2f447178a0503d6404c8b2448183f62f4c5ec839b17b620fc41d8893111e22649f8939f17c657345ea93cf0e96198c74d8a7114ea25e450282271a920e8c2e5963b0d7647d40f780ed16ae00546a68bd0844f2dcc5d28481044d2c665ec8bd717ba1cc41cd89f31baa4e7ca6c8299177607ec5e98bdb15362c8c571883f1076222444a958517c63bbc5ea92931c8a104c58c8a7114de0c5c8a589a5145632547e38d64a813106441f883b198244bc3e48cdb17a14fb6a04835e87370e6c5f0507fa5d21284191854b19d53ec67b480d902ea0f64b1a81b09ed30e9c97c4da98f3e3da26a9c65f2ca90e6e4448893112a2f8c5ee839b0f921f4c5ec874919b61c942488d53206a53626a9cbd517a219a414c923717764d5c6a98eee8737224c5ee888917c60e6c3c487a717ae536414c8bbb1c3a29cc71784c19d0a2dca1cdc89317ba22245f184c1073600f45dd8e1d1b523ac21cdc4c10e5e22245f1839b10762f4cac288751b52536458a87031f62120c2338e0d01161544b134da994ee22f453789a5112a2f544498bdd11120a64af08d5917ae1cc45ec44c1912a2f544498bdd11122f8c1cd8a9b16462b8c41e883b1b5215742af93ed053254d45dd861d1c3a29c45378a7314ee375c4d28e2f117a57845eb8d5903f62f642608bd32b0a2cf430294f302ca058c22e90b120fe55ba6accbe31776104c91b8d5916ad53ce41d94f2abc30e6ca9a861d053220ec3a78b152c6251ac5e984d529e7561430053ed91262f744448be3073653643a78b150e06120c7068eb1177538367d8868d09f21544a794da991262f744448be307363834a6c874f162a)) (q (ReplayFast.packedGroup 6 0x2e74a6a888d1876057c61687cd0d462aec5a1883d107638745378a73145638bc83e8cb10f1233b43b5818717060c7c7268dc18a0614c48534cb1844e04944268b9d187253544738e75091254d2473c227109a04945ce8c3907fa53543de886f0c3a089c4268125173a30e4a6a839b07fa08fc238809d111a30ec0af8c2d0f9a38745388e5712f22e0c3a1957b28c20d94758857f017a523c2c9415f844e04944268b9d187253544468c3b013a1d543d3815f208a18d473a8c01057e08fc1cd8fb90e5e239c6e08bcb19622e0a6e0d4152a3615442334cb1813a0c7c113812515762d0c424883f1076104c70e8a6f14e626147178db51056143c3cd8a3911a60f9c0ae83c491cf1f4c7c1415f824a089c61c884d173a223461d809d107e20ec1f083f707fe2f2c209815f16ce2e0c18f839d0896265c4ca8985198a0f0c70e82910f9231a20afc125044e30e44268b9d29aa223461d886b013a0fdc5e5841300160ffc1fe83e10f4e17c467084890ad61d0c6b9852d1706309411e835706ba13bc18f8f3d0fa602045da8e1d021629dc0a588bd03be113a092c125273e22540928227109253649cf82991786301c6588c1503f62fe44448c1f140e29c44bc930d044e212409294d9273e0a646038cb103f64fe404e8889183e4f240af8b5f17f22f0c41d8a0714de2694302816502c629c46eb8c15102a57c45998aab107a34fc9a58feb16f61c54aa388e682bf21242e9815e9963089c4248125273e32c44448c1e9963089c0928849180e536491b8b5f0ba61d249cf8299013a20542dd83a31a921774af2935d27f2057a2ddcb5f0e92301c5d68dd317d2123e2ee84a700923b6a099cf751ddd0496092848f044e21340928ba11b8204cc2dd8cb116a22db44bf883f107629e48208b89071210646608c71049232a45cb4dc18266089c42681251742027440a8dce8b77089c4268125174204cc53b85bb172637047138e3f8f924122713c227109a04945d085bb172629dc41d88750cc62e4401e95109b83027440a8227109a20ec0fd900f1b822e42658ce27044e21340928ba1026632c42dd8b930cc615ec5c84e27824a4fc4113884d0ba638fa658c8bd044e213409293f1013a389c5c88895172632c45b64e27844e213409293f11c4e187c71fc8951725389e09293f1112a0494113884d174204cc04e881510762e4c0f786bb13fa331443a8dcf8f9241248074133824a4fc404e8227109a2e3c0998b510b9e2db42dd8b93191e22245d0831f03de373c45e8cb125c629b45c8841307c2187cabf8b8a9b9f282453b86bb2536187c3468b9099632e8401e8b8b063e104c8484c8f971e3c743348279174116ee092889527e1151607c83951b6e373c7b0417f9e9a49da099c125044e21345b68227109a04940998a79171104ce113884d024a2e3c09293f1044e213441f883b0e9e22245d081331c7622541c48b930b9a340c3348a711bbe33e41248cb082670274113884d172e1cd4113884d03f62e445cb8367013a205441e883b201e19cc71f94b4824b58f40bf8b85013a20ec0998e0307120e8c5db8125112230f420c854501da4aac4bc8a7110ee1f243e99049184d151620c809d107615144bc8a7110f221dc32e87d30cb2309a2a2c419107e452463882491952309a092c74f026617740bf8e0307462edc113838900922da45c2809d102a20fc41e8c1116323b6c2e981ef184e07ec248873504a64f3c38c8a19143e28846668a05128e25fc3608dc306e2156c092854528a904ce0bf822716d22e1404e881517e6173c0998c1103de16ec44e827918061a7c32f8a01141233e445e85b9246a4b8a2ddc22718222da45f985cf176e4a3413c8c03279e3422099c22702fe173c3a7883f107617bc6a48891176e30f407c84191e56389c4be89790ce6259c5388c030b7621dc09984912105320e07c801482ff05fc14c809d102a1d3cb1e8e030bba22548f183a3111215ec58c8edb0922169c04e8815107a20ecacb823d162a3b2c382870706ca2b543c48471017a4064a2f8e9714e2320c6eb8291191e1c7276dca570a42172404492a6963317743a78deb094e41242a5852092c31aec50089ff1bae26945158b3d163123ae8ee860082ff05fc1d188eb24aa25843a0953923ea02e408d496182fe0e8c4759255112a027440a91e9009208fc38f806907fe0d8406c808120fe54fa475ca7902ff58f44b08871112a0a6404e8227107e20ec9ab8faf0b4e3fc43348d2f14e229d453b8cf9140a22f43b290010b6a46c48ca817f0512124447587410e52092457e8ddf16a6404c0f78e73207523ae4b08faf013a0a6444a93571fe219a441d88710b4e34bc5388cf91db607ec7b588eb16a53fc643885a7102a20ec9708bc11fe225e42488a71269e3874841c7c919d53ebe5d38299177a258420f809d112a2f9c5ac935710e22054113883b1f5e07ec9a78f0f17ca29d430f8a051add3ebe14c8bbd083e1d047d78bed0f4e2c54b188703205b51ac23f84669f5f45f453b88bd25c9258644a809d044e21347d7902d12c222246098a792b16187cac98c04a05b22548164ff196ba4b845d5897d01f23fc27d7c8951f5e40b64448c1326d258f4a3f4faf86ce07ec44a8299013a089c4448bcf18262e1c602861f0e7a36feac68b6a91d72bf47d7448587fe33b204ec09d1866) (q (ReplayFast.packedGroup 6 0xb8409a813919da06d42d48708836b089c092884d173a30e400594d5026a04e4676815f89121c2209cc125044e21345ce81351872547c1ff80dd06c904d60928227015e303c5818abb168621345ce8c3929aa027441f883b043e08fc5c1815f179606d413c8c01208e23345f88c3f0cbe04d43868139176a385c20683910e8633840c383b718a235444d08e6306de16d4300824b01fe2ce21dbc391081a0c7c4fe893d132a44c4a6f855d0abe1dec4618c45008a093c1424139844e21340928b9d29aa04d40578c0f036a09e460088cd17e2197c61f904702be2f2c5c1823f1872027441d831f0e8633841ff8fe316ce07bc35d89ff1412269445e860514da0edc8484135824a089c05788cd187221345ce94d5106604e409a8ced0dfa1c047f180490bee443209cc227024a23345f88c25015e303c0da82791802197c2c7883d109a2e74a6a8b83013a1cd461f8e41092e1264419904702be2f2c11e8b0315762d0c41d835723ea03b485989e113ca33e44d28c7b1402181483b871529be05944539326826b049411380af119a30fc41e858f17e221345ce94d5170602746128735181e06d413c8c010cbe390424b8499092220cc8238c39047a087c55d8b4310de0c7c09a86531fc62d9c0f7839d0d7628044a08cf9050e16e46a79680826b149c29192df07420d848fa81350272132a466c12529aa089c4268b9d047a565a419c1251706027461287350b1e057c5e5883d176a3784510897f2af5163e09287c929aa02742c78c2d0f96309441988cd2242489a466c833036a049404e87c90b1e30b43e58c2529aa233421992d6919b049411380af181e06d413c8c0129aa21345ce823d013a1f242c78c2d0f963094acb8bf10cbe30fc41990470e86026c392886d09222d9c76685b490670494a6a809d0f92163c61687cb184a021c04588330e8600fa419c12529aa02743e4858f185a1f2c61281b5015e021c045888720921a622c7c125187206d413c822702be2f2c4268b9d29aa2e0c11e823f043e027441d87a728d61e0414889cf24b60ae4045831f08ce1c0c3978409176a0e448f883e1208a14749298aa9184a594cabd440998ca565c8df41b5824a02bc04e8815113d057e09280af013a20540af889e8313268c518415f824a089c61c884d173a535411f823d02be1e9c0da83f721ea33b40ba8081015e1eec66790471802054c61686fd0f122e0c607809d1076565c2368bf10e4a197c61286050f96482471789f082bf089c4268125173a30e41fb94d5170608f411f821f015e027440a883d131e318444f831f02be069403685270a3a1c0c3978189036a02ec5508f01110d06d61fb888111064a745964189970653a43c2877f23b21f243fe8803184a53fc0208c8b03a249b20afc125013a205461c8227109a2e74a6a80af113e08fc4c78c61180218741fb8b83047a303c55d8b43107e20ec67b8d31285e4e0c2058883085e2ed489080410efe0e44297959709aa14749298bf1187e2aa432f8c250c0226949a340af824a089c61c884d173a53540578bcb07ee02744468c3b02be30b43e68abb168606244c786351cea300415f823f06be0e245c1831f036a29bc53b8a2b117a4754204844b03260fc2204c3f706ca102c9eb8cf7016651820dac227109a04945ce8c39015e2f2c1fb94d50312263c73a823f06be18d4600864b02be30b44468c3b013a45f401493d717e20e847af4189824a30e4113884d173a53540578bcb07ee02744468c3b02be30b43e6883d10761e243dd87bd03121c041b2880b19ee0f74205829122fa542c3b64189824a30e4113884d173a53540578bcb10ce33b41fb815f185a223461d809d031228bc539917d081633dc0bb95ad18021c1c014823d2b2e2fc20c4c125187253546768187044e21345ce80af17961ef43dd878907ee02744468c3b02be30b43e68abb168620f441d915b0eda102c148917d10660f7453b8c01101622f48ea836107122e0c18f844b058a0fc2057c0af013a089c092884d173a30e4a6a888d1876057c61687cd0d46102438187090e5e163c11f8b831cea45f45378a7314ee26145158e2f117a41f46da878d1b4e027418f812515762d0c41f883b078a112c227839d031206d44664409824a30e44468c3b08260494a6a8b83187233b40c38789013a049461c888d1876057c61687cd0d462aec5a1883d22fa10245378a73145638bc83e831f1b8220a2057c1251872163c057812519623004238809d044e049461c888d1876057c61687cd16062aec5a1883d107638742048a6f0f1e1e344d28a2b0eea0a7c473860b0c1219e433b91bc91cf04940af8c2d107620f404e8c3929aa223461d87cd14561dd414f82a116062aec5a1881502c605747a488cb08c6235c248852f092a3094077c743209502be0928cb1180202bc0af8c2d09b2137c61c88e71cea02744468c3b0f9a2c0c55d8b43107e20ec2c7917d14de2614515907d01de0a847a48da70789163e4468413187503be0928c39107e20ec6d383c2815f04940af8c2d013a30e4a6a888d18761f343c48ced0e0259240c38125044e057c61684d909ba137c04e884d173a30e44468c3b0f9a2c0c55d8b43107e20f441d89a5145641f43b688cb05420a7c4518f4911ae19e4302858f015e03bc07d8b67176a0374a084cb1824a30e404e8227109a) (ReplayFast.packedGroup 6 0x327c3328b3c81cf01fc07348618bd2502a3acc279113916ee74e8c108a8310645d042db97564eac5d340e784f230f203fc57501ce318403f854107fa0b6a2c0d58b182501fe0738c610aea07ec3a087bd292201fa2a0c0e70c6a09e44498575007a53321f4c74107350b6e2c08583233a08e404040e7912a039c449857503f609e401e809d1f5e48dc71d8389074a169c8ae857b299a506c52f86e317822e2c5b88a9715be2ef49ee94952912073c3e68a7314ee0c7c3348f3f1c5e22f44fd40e78b06039a109cbbb16aa2f045d18dd31779073e8be944a81cf15d40fd8279007a039c3a081cf19da51e4437870507d239c20e7c57503f6039c3a082db04f200f404e85bb0036073c2a98439112a186c12482672ba215ec0d081a30b4e0d949ee8a5f1e96337ca728ba2839f224c2ba81fb009201a444a83231bd609e4449857505b6039c0fd85bb112a1d048258491007a0274a659357039e084c0b98041007e5494740823d0b4e41447a58a5f0a8228c45aa96231781073e16d88930aea07ec07385bb003622543a0875926ae09e48258491007a02747d7865d0d323b840e7817329a247240d892270b4e536c82880bd2ba221e43838fa514e11d66449857503f61d0413c81a310d2186c3828ee1042e534491345bb8e8201fa073c2790aea00f444980e7112a5332073c89301ce11ae0348d072a69039e989857501ce012496e806d08d621bc1b085290a4a2942235c57501ce07ec16d92dd00da1d24449857503f609e401e857b013a11ac44a93572b22169c81888612b261d642dd80890aa636b22ddcfaf2096204424884b30e4e357442b8249071216ea3acc279010e3b846d6446b90d211aa2ddcba71fae37d2235c8930aea07ec13c803d0af6012404e88950a5a4d5cac885a720622184ac9846b10ae0e241ab952525d6087412485bb011215246d645bb8eb23ebc82584910b761b4c6ae8ba71beb3c345de475997da2d8c6e98bb088d712e492e904a85b7224c2ba81fb04f21d6423580690a36518c44982790aea07ec3ac846b09d213b4040904b092243e444a886f007a39c42bd93570c32185403483e109aa3ebcac8843726b6414402088610ada099416d95930f92511c6fa8a7114de29dc67c8a2b117a3d5c6cf8afd21191d662ba8758a1f3224c2ba81fb04f2147c3a4846ba1f211ac99550f98aa22044adb808721f13ebe7d78279278245962ba868c9f5f45944448faea2db1afc70a8db69f5f3ebc6175165a85a30c442f8c04a28b25e44ae86d92b622f1a881c30704e142b644a8c34a14f010408785c8a123224cb045083902a3a2c772825316e13a2e3e98e8a80771c345b68ba1201e106401d50678652106497850479e52566a81dc2b72aed3d366098be3180a2dac7a68bb89fe30f7c95b83d69fdb553c6134feb97322e6c9248b949e973d2c95e8b509e970e641ce8b6c9acf4c946688d6683cf3d2c0f38b889f732da46088b4117c13ebe42f8c029d973b2c6054fad97562de4605936718190b6e186821d05b60c9a7c1d5970566566a7bac803100a01027b5d395095a36927a6c32901193b2e7658bda92ab25545f14f1d99b22512780c66303de494266fcbab17260ca47a592f519be5122769c6631d353b2e5b18bfd264a2e62758cb6117f630249928b969cdb05c476383d903ae1722731cbbf17762d549928b8a9c9b4cbca684e2789ba4b3270bc0bd1cd9373e2068f0c91930e5c2c3809d1396274445488c906320114147893f199a345458e92b2836b4a540da4dc197d64dcc5f64da7979e500c5b5463d8c3e18f2677cac11a36419a667c41f18e532c630f8f02965b104c5df4aa1972244745c74a31813a45747f68ba292c3437c5b0492b979e0cac5d048e792562e82466d2ed178e218c5fe45a99762302c6928bfc8b272fac3398bfa8b1f2e245d68b6f045e212c1a645238bba1d24253889d1102215c2e484ab25fe043c1d443b5912a2f02059c3f723020f7405981a119dd0b862e38b9d17160ed41708b90876b171c924841b083a2b5c58b87370f1636d45228859148628ac64a8d9f141e1b4c26e8c4512960ed4b0786f1013a19cc2b98b8e876b08b411182a285c321c48b642278e9a3b4a007c00f10aa4ef41a541b5a1b645cc655415f881e10441f29310827302742d1886e826b0c7c0f7883d10761f2c4878a591486293451588bd0eda0ed497141258f4e35cc4a985a8815f4a64392409d824a089ca6a8c39109a2e7409a809d07fe33b40af800a813b089c4268125173a04e4057809d102a53541709047026a303c5818abb06ca0d7c5c180bd07120e8418f8b67287e587c0f7858f179606d49718453062610441f283e7129e348436084711406148c7178789105a1cbc38341b5844e049404e881529aa21345ce80af027204d41b2835f0742587c2c78bcb287e02f417090471332395c2c98471036a3eb461248338826281c7b690908b1f34c444f41b5824a535409a8227109a2e7461c852319da1c1c39781870f1235cc61680af181e04e41af83a116ce07bca1f809d17060c7c1c4881505c2411c6008b0315761f2c48781b514b22914525866507ca375c50293392c71148e09294d5026a1c220dac09d0f9604940578c0f16ce07bca1f881505c2411c6008b0315762d0c4b04139813a205409294d51872089c4268b9d015e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x11a4236910d099a214c2ad8361017a30445f98ab1013a315c32f8b7717a62fec8bf8fcf0b292ac604e935718221adc5008ab11cae16545ee4ab1813a28045018e5719f238bc2ca966d22fe2dca3ccc23d153e3c149db82708d0320144018779002210bc1eb45498e9e15222edc23d0439152606c88910dfa012420480d902e63ff43d487a70f3e0c8c2a493db0d0217742f48e250bb61c0492c84cc8d0301248fe950109a615cc238809d279e1a045f08599017a52da340c9d318a21a0461345498f3e1ea406c84090a920c8c37e80490f32214c7838ab08bb71c1c2418081280e176a558c853110247f434a8f828f331bf4024840901b24c244438853100a1de48fe950104e20874acb45498dfa012420480d90f521e7c8f3963b0e02565c4488323099a11b42578ef10f310c8e19185490f334f6c98445798af215dc04046fd88123ff43d487a70f3e1e64a038f68881303643d587a907465414b1d953923ea02e4a9f80810f3211bc37e84312652102237ec2b90022200c3c340d99ffa1ea482891eb0f321bf41d1950506c20364a9f46fda0a21ea43cc804923d605cc3d58ffd0f4e1e7c3c4913b2b2e45cc700918708162ac41ec82b5101605c402093fb0e021bf48ce51d58ce610645d351bd90a61b3a8cec5ef0ace134a8c3d285230e30f461387d310ee29cc7178b850e6a51428c3c759186d45fe39a8dc8833f067c0fa94689c03038c32385e51c024fea8b9c7a920a21e643d391eb2276565c2dd513b856e08f474c93b72aed44666118bc517f62df45b08c0921f30c7c41950ad96f2198c5bb50518f4e1e7c8289091877e2272828c3a320a1423661e8bcd176e57a45f95051987a3fb661386811bb63fb23accbdd2b522ffa0b9c7a70f3e05cc3ac501d8ffe14822c1c4c106c105ce80e80138b064c4c00990511ffa05cc2ba81fb0e82186484887ff25e610e2009c7ab283a3ff42ba81fb0e8242b430d84f50eee38dc675908d0bde085c009870703ea37e2856c6830cfe1854848c01105670acc711508d84ca489a3e0c7c1174141468b2901d8f4e30e27d2c3e127f93d6602087ff01353ab62ec92fc98af16b4351865f18ae4d7a74eca7b223137ae1a88597212e407265ec7bb091a19342964c878aee193473b87af289e0ab4ad084f898af09e45ff415182a201b2556c0e128210aee30286010316116462b410b874a17d4088913f23ea10aca7a92fd281500f601e8c351bd62fbc5c0810b1736353415d8889112a2f2469f8c37181a21745d9833107223a7432e8663155a2ffa085cc35112a30344448c371bd62fbc5c08397067a17d401e807d17fe216c3318ead06522ecc08883a514f2042c2b9838107064e3465e8c1908160924021872f045e321c43c4ead986a22546068889186e00f403e8bff0cc6216c6f58bef17020e5c6118e9d02220e9453c83811832102c368958f14de21e274ecc3718462ecca4c94f91bb631c24b5c84b072e351c4b58d6a9bd730d4464c03d15322e6c6f581fb17fe16b45ee809d1d3a308c59f8aff156e222444a8c37181a4d7c42d901111922ecca4c94f906520e2c8c348c9a386187c2fa803d1846048459f8aff156e0e9453c885717023064397822f0da2332423c84771192158c89889ff13fa4efc66290d0953316b42fa803d184658f415d8c191792222444a86d1186e30349af885d1dde29bc9cb8bdd03f655e454c8bfe9d3b17d474e8b9b112a30342e6939717b93a766f58bdd0b9a42426f5c33d0b5a17d401e85871bd630644258e9d074a225442b888917021cbc61b935f045e52540858f59111230dc3978c230aee02047d282b70f1221a42ba8ca307ae282c2058cc51d59042e00b810b23e93e9604082b72b421e0440994f520ad3d661178c371096308c57f8ab71f5e30ac80c936d26e23a0c1268a71065e283c6eb8ca3205e421428980092a393b8642d86369d3b2ecc194803d184616b46f58c190da2212c4448c37293248147704deb807a308c53c8575111222545c08bb3293230dc9af8253297a3ab201ecdeb17de00f42e58c35112a30342e68bdd15963a741d28bb31eb230647a8cfbb1e1b122c738c8671ea233b201ec03d1d3a161c7868fa5183100f604e8bdd007a39c45cd403d986a37ac45f90ad26be00f44e98cc5186e0aec7778bc8807b00f474e503187fe0d8274ed237173500f619e8deb1d3a3064786803d215a2ffc5ee809d18321d0419e8c0d0c3e16442388fe79c4a3e2201ec09d117e30dc01e94949e1b22fc61b8deb0bda338c1d28bb306523c348568c0c9e1b338c1c48bef1fce09248a4897914e23c327f3c7411c6e1ca43e4849118d53a7674e8fa59eb241c45d94f599bd622fc5ee8c35112a4d7c6068b81072e08bc4258c3717de048457f8ab706524abc7d283ef0aea2ffc42d8d25240a39a453886d50dae03fc4b688a31eb20d427ebc0df013d3e96117884b1bfa25a46628f0d9a4a3b862ba8bfe9d3b212c738cc350b0e0cf445f8c371bd62fbc44a8e3b181a4d7c1d2949505022ecc01e8bff0c3e55f26fac329045e3f9a6f5cd1d1c760e241d38bb31bd6148e3a48d2b112222242914deb97360ca42bd8bff186e4abc42d8dd38e92129c69587290f9244ea68ec3a502223474acb41db83b600fa6d6c74919bf129c6d1959694a3129c2674a31935226c44a488d700b6) (ReplayFast.packedGroup 6 0x198c42d87d310ea29c46eb8a731c5e29d450291870c461cc47da8cf915322a5c58f8adf16e256e418f952f20ee15cc3cb882b177a253c46790b3210a21928c3cbc5179e1f4c3988fb5152e2c7c56f86bb0d6e07b40f4855d216220945b887972a5e253a54ccbbb03f62efc8998bcf1e262a645aa91871c422f0430f866303de1aec4fe8cc52ce603a28cec6630c3e1cc4ab88a711cae25342c8518795322d545dd85d3189f38845e04a9983f644cc5e78f13177e02745e28bc30da22a646278e211782198c31b8b71171653046a687511791313e54c913317462f344498895178234fc8418b8a953344cc5e78bc503f62eec7898bbf17862a5c56f8bbd0ce617d454c8ba3074a215c4f58b710e5e2f2407487d3063e2f345388a7314ea22546eb8e2f140a2f04a7d952f2b7220ac3d59195189d2a665e28bc303f62efc8998bcf0ce6027478986d106ce18dc5c58bcd1126581c54c50fda1fa2f32892c5ed10ad1ab61cb83290832094c6388cc112f62104356508397921a8c19e8bc5013a01945df8889179e3c4c8938a71224a2f0c5b88a79072e2e8c8ae9082a24f3c4c33180e8a24b2eec090884b178a2f2439886d10dc62a5c58f8adf141e25044b68ae516e2449c1cb8b4d22161bd47f780cf2aad27de4fb8bcc919b449446649f7912a2f2a317c8d713ee18ba851d0a3179d45ce2ee80490e92129c26785732a293ace23e8eb30ac53bfe77f916d847a15e28afc687021e196273fc41d1cfd44e63ed841b10ed449613c93c0a2170cbc0638350a1fb224c5e4506f9276097a833c737063e35d40c98f1f11ae366c6e450518ede1dcc3e887cf20dd40fe1338578a03f539c2ca4ff19096442a30bc3910c2d3f3e01a92709f6354a4ab749659092259215dc02305750b2602c82c892eb21244ba453b909214ea7b4c6d1207d37d64258df49e3b0d9ca7649f9909a27e2778c87129f135762e68d5c9d3b17448b64e018716419a6f6c6d12a7535c62e991249acf1b446b84ccf813a506a43dc36710f532fe39b915e990f4b9c97a4c658ffa3a72598c331199d1f7e36c87de914b173445247718ba21dc2572c7312c352ac606d8c8685e71cc417941838aea57920c0c7fd0efd036eae3931e8103036c040417582ea02020b7c16f010105e60bc808081af035c040417d82fa020205dc0bb010102d605a8080817302e404040a18142020200cc0190301005e00b81829493005c0c04185802e061208cc0170231046e00b811a8b83008c2c3809d004e165a2bfc39d227103ae2b9857f2b2e15f42e0838307025324ae89395265e03ac86481fd8946177c2e440ebab2e17041c09395149210cc2bf842b0ae6380c0758ead03fa2ac42ef814a956309e46008bdf173a2f2c6078b6707c60cac6b34a498b820e042bf842b0706565ca64932f272a102c2be95d10ae62ac41af8a48956317041c1959729924cbc1c093950856102c2bf857d2ba215cc0d583631493380c5ef8b9d17963ab42518c0f0b9237b42ef8b668b831704acb85730222495465f8117013a15f42bf8b6717be2e745588a4917952ac613c836708562b947f84a498732033413c8c0107c60cac1a78c3912e233649928a11911a303a3e0d3ff08760c2c7c1469596ca2d3c7b38b548d27172434a86931f051eae30f93d88f3f022c043869918c9191e06f864714211bf67a394ba83ff29243e040d983fe03642b986fc81d321d477793e681b302743d587a702e603a494280d91ffa1e7c3c48c35184e300c5c295f327d61cd4a288a41198a2af443b8bf308165724acb4a53807a2d923d5c7a701d230f2390cb77295a2fea328ceb117b116162328a5283ff03a43d381ff08cb1c8461e43238a822e220ffc79f0f4e036452980e981b21e9c3cf80e903fe503a110c1cd036107fe3a781ff01d20c8c44880d902e61e9c3cf878910ae0e241d4803d08ca1c1c23884832a6216140508651004a4f3c04e8b47173e309c5f08c03176e2e14608921b17e60ca439a82210b22274c4ec8c511aa238bc8c285b3229a3bda328d3cf17c2194480f8c268f332fac39a8b748ca302746138bb7170a486c129831f0b223c74143446582e61eac7fe879f0e02090471284651006128c64b90ed0991119600b801b2ae600449d7879883ff0c8c2ee85f50e9e172c3d3817311224f3c04e80d91c4a3e242388be10b22333460889ff1a121a7a074c17306460364074874f0bba38947c48483010202e442991f481d30d9c3d38c5b009205cc19180e91c4a07fc3a7889101b21eac3cf8f8908ca022c4018b310572221c3c390fd21da13420ffc74f01d20c8c44880d902e61e7c2158e251f1211948c4930881d30c8c44880d902e63ff43d487a70f3e565c53c80e908565722074c57f01d219443c4840303fe02248da927925e61f245588d09a6863042558cf4b186a2e7c6138b85179a0c7c39a83e314b10c8e2b986fd06451e660b890be8dfb29e43a785558bd2122c024910c8647224406c81731ffa1ea43cf874f150a17a424583a91f121c1c2b9857701be08642d5805d034a54ac19184c924a612bc2aa8786823b02e408e46818ba234222a4c0df0bda0522236cbc117562d74b2a8be688132fcc608865f1805036606c81731ffa1ea43d3879f0f12102437e80490a9247ac44886810e9e1e64acb857926ae19449e78fb10102)) (q (ReplayFast.packedGroup 6 0x19f491e4a97999a487a4a9c95303a229224a9c0b703a200623f3c23906c91b9e35b86bb0a1e35fa317c7d5102e458c84345839a761f9c8cc4547a02e0dfa1dac0831795084e33c841d10f1036e373914681072f342a383b5174641c40418bbb112a2f0406d8213177d036e5e0895301062eec2a383b5174641c45aa85d30bf2036c5e185832ce62f243178a97163e2b7c1c483a317164f547318b71019a277439b89732aae275a4a9cbc10bf2151c1da8ba320e22d543a488570bba222478780db0a8e0ed45d180831776027431781210ba607bc86f86bb171628041d191731d520fa672b93b881b70ed45d1967301062eec317854714f22d545e68889112a2f3c5e083e91716036c8ba8bbe81b72f3444a80831776254c06d807e8b072a642a38bc717861d041da8ba32ce6020c5dd862f0e1a2c7c56f8a7916aa38845e085d3179a0fa45c58b4118d62ef458c85dd25de215a1f4ca790e820fa41d1871f2c76012403483ff20fe160a5e3cc4f2ce61a8c3698bc70daa1b5c42083b51746020c5dd809d0c5e151c3868a97163e2b7c2478bbd0cd253ec6358595195e28044fe8cf9198a33f480090271a5e427c9004caf81062eec31786a30a8e59cc1da8ba30da62f1c24794fb013a2b7c58f870d177a31ac2ca8caf08f211c433486d5151a1aec2ad8191254a12442da8bcd13c233e453890d1177e036c7024c6b8cd221046354caf8cd221042c88c6b93a633346628d5113fe3f748008d2f0386427c35d81ef14d5123e3a48d1d0bba129c66d804920390ed62a38749179a31ac5aa862f091e2ef485183b4891f31ac1b396730a8e22542474c6b8a8e31ac91b8b8a98d731ac1c58bcd06520d9c2a38889179e169c2bd8f131ba531ae0418bbb0a8e2f3444a94fb06ce2ef45e0833d024218bc54b8adf11122f3c33491c31e5e2efc03f8d8110823a8c58a90350f9220046359121195d3a8e2a38a97177a020c5dd94fb0c5e22245e78bc115be19a47978bbf00fe59cc5e48b71063e0e2c19e809d163e2f0c9ea87371c0233241f6847108f2233c70288c50c7e219c0229563051e4a9449e849123c936060418bbd179a0ca4b398bc9177602743178a97163e2b7c44a888916e22f045e78d030cd2428479f4083a266020c5d18bcd112a449a041cea316e2020c81f85468107020c53b8bcd0a8e1d242b9872711122ef43e48abd179d020e5e688bd22662d5487e8b8b0732224c5e4831f112a22246c08bcf07de020a8ecc7410bd2122c26784d3094a4772899c5472266461e1d28acaa26744cc5e64f8f843e3e3a899c54716e2224c44a888917922f045e785a7063e3d445e191330e6e15743ec8e331a793d462f68f50a2672e8c20c8b7111262f2418f90fd17160e348ae8a97163e2b7c5e193d5109638041f68575177e3c4c692866314e629dc6ef8e2f117a093c83350fd8a8e48dc5e6889521fa2e8c893cb55178218bc8c390a390ca1a0485150fd94aa151a785c3a306fe32ac0eb924c9d530e8c133837f195639f60eb811a8c5f388487e8bc11cfa2eec8998bcf1d5218bc3108ea29d5339f45dd86231d4518be5e08e7d177618bc5b8808397822d540f785470e922b2c54b8adf063e01242b98bbd0ba219a44328ba307462e2c65480830ab61afc8938a010f9233e475485b48107151c2b98bbd178219a42f4874909a212442ba85790b6a099c67c872714e21f240414ca9863e07bc5258a4d140a22f435f8a6d25c60fb4785462f8a8e39f45dd8acb071221c491b83a516e22e2c8ae8ba30b4e0c7c654862f0aba1f6469e8a731c5e449e41588290e6e1e247dd8bc28c5f39f45dd8b71063e2a5c58f8adf0c5e114422586a707da15d44548f13188a093c6ef462f933226544bc8cc522923494127862e9953151c6ba899912f245248c2824919522ef27fac217048139f630e8c4f0c3e18a43158bcd1c0a2efa69cc66f1a7138162a386a3112609e45e78bc90b0e027454b8b1f15be254c5e1857b177a19a41098121246e38ec5c593d516e20e241d2831f0e6e2e8c70090a107c20fb4420886f11521e244618cfb8de201144efce051429084e13c8bcf0a8e15ec5de86690d4653ec3a488931792161c5aa821316e256445c58d1901da4c7c6d18e810922102c2da89df25c5254e2a3874900fe224c5e4904512a658c41f08b8b043e151c3a48279179e161c04e8b71063e0e5c700857b17462ef453c8b551b023fd44cc412d8b0e027407980c10b2e39f409646af8cf633ea2a3c547177607ec5df86af0c3e313a357c54703f62efc87e88151c422f045dd86af16aa174c0f78a992107198c70d91268d5f1abc4fb8bc1210658f45c55083a1fa20542a3908317992f163a78d368a8f38845e286af14f217a4245874f0092134c26785472ce647725e2c6af2ce62f148ec85e9150a122c3a791e323d3134c267854723bb595c69b51d9978a1abc2f28c84978b2f145b8967317922e8c5c59133179e1ab63e987350d592a668998bce8d5f44ccb398a990d5e3a8e2ba8bbe90cb4a1c68185d10cd23a8a357cbcf178a2f3443288951782198c42d85f917921f4c5e1873115322a5c58f8adf224e29c45378a731bae26947178fb516e256e418f952f0ae61e5c3c5882b177a157435790850c02181427189c300b6055c45951878ae62ef2432cbcd076a2f0c5e48bc5179e) (ReplayFast.packedGroup 6 0x1fc47d78c3d170e324c5dc874918524dfca098e518532020a649c587183e30dc3c5872f0e9230a464985e197420a6404183a3170e304c4aa8c050da630dc3c5809d16962b0c5858e85148a29045078f330de21974787821f0bc249aa649cb87183e37dc6898a4319251fc617f8099112219aa04cc7f105fe0264a028bf48b530f847be44ad87a2489a166c08b010e1a647ff40998fe216a425682ff224e1f2407382cd01322224617888920e2342470c8acb0bd20e241d192ef170a2e7c8138c1d101a08bca158a150106251c97d842b2b2a462412481d983b20e1a70ccc1120e22da42e88409013a2f849e7869f1e0628045048b9f1cae22f42ca80bd20420f847be8b8481330bfc07382cd0fe216a42568ea7187a3c3c8388b6b01322f8c4aa8f032b15026617f85a9170e41c45b5839d095a0c7c0248ea718621fc456583a3201a409c750880d045e50ac50a8083128e22f4aca8a6d25c609241f0840b01311d8e4448c02859b0b3444487630fe216a425682ff1f5e30c47538bb91e1e3a845c386d30f161cdc6fa8ba11b9748dc14c8da796d617446d347638fe216a425682ff224e1f24675922709420f444448ea717c625543b1833d27ba2acc7128489017609ac968938291db16d492f89e08ec71604b1e8ba0859b1f2489385a90fe23ebc6178abf160e2edc6018409059a1b8c675922709220f4404e921b17c24f3c2da8dc713c233344d285910c0a180428280a509be1d8c79d833319850f462458579042e1c1a166c4ad185e1f3c3e887f10812300c60891270b523ebc8678dcb15960b342e88b69074e0f42166cbb711da2b2c1c485e90b0e30745a38b07157e30445cf923723c62da46848b85234650943408e9d063e27844f486230c42156c689890512fe22f406a84d308a60b34aac4dcb98062edc60893cf11da2e7c91b868116d123b619e83d081ab03e41c988cf119623b446b90ef03ca0cd406a800c97932fa44258b8e96770e948924ab38e0e085c7c447f19b9616a625682ff228e222481944ada7320bfe43885a914a630d417f8bb3246a2fbc44a88651d4d0bfe2d48c3500fe48044388a532032449c3e48faf112a3a9c0f786631566403457d8bc91c320bfc2058427085221e40208a751676281442b86bb06ee174439584ad17dd0bfe70c85a9186a294c438807f240240643f888951d4e2acc8068afb1792198c0f787c91f5e15cc5f785d10d7628044ff8cf9134a2fbc9108eb901da18142488e8102a6416c17f4e198b52294c4388c3500fe48043f888951d4e2acc806866303de30ac3f187e5167e2adc57f8faf0c46188470c8f191392232c1f68b81063229b44ce8a050ae62fbc2e885630d7d386643885a9186a1fc444a8ea714a638642e88e509c3316a459d8a75140a29c467c8871186a1fc444a8ea700fe48043318a5303de1afc2ad8e191ca315cc5f74e198b5200f40248c3500fe48048938e511d712cee2f487f095f741a45034ab3a24e1fc42f48d488fe3449c2d48c3500fe48044388a531e722acc14c8d49010622542e58ea70c3e198c3f84ab390e240342d48c3500fe480479c8a53112a475c75345a98f9a16a461749399cfe32dc80945a9a24e1f3403f85a9203222544388ea71e2e548480583672b5648043318b3b15662bec3ec87db0e1a3ebc5bf8049063e0e742b985e917da35242e8900d23b23a8439b8939133228045388a6d0d7e07ac73f8e18927308bc4a08cf91a460a1c8bd8938a0172ec4432857317d93c5e03f920110e2406489385a9112a3a9c33187d90fb61f343e48faf224a0e241d283a716fe2ec4806920306523f648058dde8b5301fc90087d90fb61f3480c88711f5e027479c920b112a3a9c91a8bed20e2173430f866316762bec2d48bb1245229c45378a750c7a3d1467c89a5140a52bc84b81011e2e180291acdcb2031482e03f92011e721f344389521112a3a9cad586630c3e174c35d90df1412403445e8299286a4b8c5bf5203872e08bc42586a3063e2cec5598afb0b522ec49148a7314ee380471788bd07da419a900cbff0f9a2ff28b1cd13199a4cb437a5127a24e1d2480c5127a24e22248b14e5f94a62ffc6068e5f17dd47f6a7b8bb0a3d3294c5ff8c0d17de2e6c72fcbb31cbe50928ccc0f7237545d61f192f0a2c730dc3a49147a56230a2899c1911bc5449e3a490329cdf042c7375033984e40cc61a50fd80fe30f2864d5f3184d428e0888f8123ea0adca7a81fd263a153c3c350959756304c7538c48a10f1d04381504788ee1bd26cfc8590f9a367a81dc1530c113c6610988d722de425233ace270c1218040b386771e3119c6338867511b53766ab88dd91d0d409e245874f0bd247a2030c06b0f76018280ec24910f5405e34680829e5f216c01dcb9716da21c45cd873500753af65ff8a53264a2e6a751d03b2b2d399eacb82b7208e3c12731d2851cd100ee5cb8b8921aa00ea710c6ad1841382e3eb93849c132edc6138b850da2568c733430b86165082702c95d21c629142388e09104d36064498c1c942f285c4874d7f95a2432405a930523e534ee5ad80cd17a532be4498bb698d73d6c9d84c4f85220f725e7d3d327d12f1e017857923de0adc86394f500824d047404bc39b6a2f067058abc977b107475e4bbb8e320bdc3894b8b8742444a5b8cddb11752d5619993609533))) (q (q (ReplayFast.packedGroup 6 0x39c3358c370e920fac5d08c1f18262e1c2bc890320e2099c5b58439143a020c1f189db1581287615b8bc718da3512481c1db0af2039c33583eb187a1d2460f8ba11096297c04182b71b9621a49688f5b23de1e04243821d21da123e39192a483b7039c61b83eb17422e1c1cb8749183e08bc3358903094e17742478d2b0af61ca405787ff1e9a09247df9595021e24fc2e48d1503b6075456090bf0105240e5f1866b186e0fac5d08b87072e307c117884b18262d2c5618b0b17ea4da4333812120e22ee419493dd0d1a301478789552386240c72b894112da2c7473595951a8e092c88d4903a3860ca45c3831f072e08bc5618b0b133228046ba86bb2262157c2ae890307da110478f824f1a1e5652481c329170e1cdc18f839716962b0c5858fe91fee25d420a893f11ae2892333cc371742304c5b586670d1a020c1f1890313323df2333cc131e1e2554a0f43eb87d6199c91b91728ccf0fac91b866707462b2c6bf466787d619ac91b8da716d6304c5fa85d10cce30f21f5cc1f18521b443358c13170e0fac5dc8253072228747968b6b1b7e55042d38979187a266444992e3186d3cb62ee83a700fa502c9cb82991e5928765c383eb17720e446148253183e1b4403e8c3d05322874796c083013a3cb46e74a1d8bd20fac614866b11260a6450e83e12971369e5fa8c131e1e369c6dfc29918790fae61e8fff183e19ac6098b8711260a6461b808307d617a42fa8be303f625546df43eb970e224c61b831f0532020c3358bf5074630a46098b4b15862c2c42b83eb272e15d47cb857916d6301410185d103de0e7480581eb0d7e41742ae85b313324b8c0af8a6c8b6717443688733128233e46eb85b32166125c0798ad500c606ea805c5d11402282467c88bd0b6645ec85983132a110fae14c8083112630dc3358c13170e02745f1936903f625541f58dbe9fff0e8c33585dd2816224c14c80e71a7e15ccacb92571956436c08b87c09f5b046caef4f8f83de0e740974c3198622ee20ffcc1f0e8207fa767c5770af20adc79c95a11d9d35fe1d18ea91afd3e1e0e98a489e731e043c2855109f13b3e76c8d449d4f3bf44094ea1a5822fca728c7c905fe490c3924bc1978220aa702c729043602ba6e5c3d719d255dc18387269a8b0f5c66bc429084e0102350c08b010e1a823fdccd70b0e1fec04e8c0303f61a3491b93ea99af039c01e87f114f217d43a7889d08ca30bc5f08c850916391c5cf8a77170a161445e8fbb095a1c1c7679075010635146d9927a99271a8c44e4c5386523a0a618c32912b51feeb1e80e7185e161c04e87f114f21d3c7d78c5b157e2c1c5a38b9f065211941c58e47198229c45378a77049225b44bc8fd112ba269414188bd233e3f046bc86e1184e374c9a28bf305ca461407f8ee511464a0433a473d80fe039c3f88faf0e7a1fec3a78a79072e2ea4134832919821c8412487291ba612446ae8be48ff729e43fd4b37967218023fdc07f0e7a039c37187f11f5e0c5430f86630b0e02747c38a7114de29cc53b896d1bae269471788bd0c0a18043fd82832b7a136426f86d90e6a54a4904832d16362a4c18f83970636063466b47fb8b0e02745578b3715ee2ebc9a68329071a330418f824f1aea467c7e08e26862b17d43a7861f01ce198c19e8587013a01fc3f88faf19c60e243cc8ee510ea020c5388a6f14ee389472b89a51f12181430084711cd60c545d34799894e5434825813b0aa607f218ac15312f242a445e896d0e9e0ca44ae8769062a1e642538dd32b2e1ca420592308f330cf41949487164e0c7c0c68d471aea389a39ec1210b0e027407387f11f5e2a9c5778a79063e0e5c7d68bab18120ca420c8cc11c8e374c1258a7114ee3c3c5f3896d1fa222f47348fc108a255b407f8c528baf1e643fd40e78cd6039c2eb8c3c8bc3012481345d797c617842eb8b87185230c43f88c370e6a1b6418f8c93183e1cf47c78c8a992717b43c590f1272e2e822ebcbe30bc230a43f88c3718622dac5c38c931b96175c0248e051742409c89b4e05985230dc5c38735182630c43f88299010645041ce81ef1a921d3c60f878b026a209452c8a4507c2283c9118d949b9701fc0248b87180a304c32f85e91b962e8414c80830fe22dac60985d1186e1cd461886d91c8212447d78da7073a07bc6a4874f183e1e2c09a882514b2381452183b92ab9372e61b8b870e6a30c43f89027183e1e2ca528df699270c7c61b45e197c61d242f04ad581ee03cc62345e180fe30c43f88c37170e178459d80490ae615e47548ba10b8e476460f45e1986e15cc5c38c1317ea3c3c6e58ba10b8e307c2c0cacb1ea20ea2073c66b1926039c61e85870b02394460f8c31186e1e2c6148b870e6a02743f88ad521e21782728cb870b02161c6098955013a30dc7508f0f15aa29e45b5941f2b1a3942750cb871826161c04e8c370bba0c7c56a8d4914f22e845b58b4113ba565c48288bd21ba29b497180ed07c20f8c20580831d5e0e1a56acc291f5e2b5414c937e8b031fc461b8c310b0e304c4aa8ea1183e160475385f514f238ec79c90491632129c09d904b0aae172279cc5871826255404e8bf526d23c3c7128f891e2f02bc238849111d93a9e60989550092507c58c8f0e9d432e1c2c085c71741160619e92370b01324e87e8c310cd61d3c61b8587013a) (ReplayFast.packedGroup 6 0xea458c866b12562f745ed8b7317b222d46eb895492571d3c44a87651f5e0bfc2ee8e0300922c64335892b215a2db45bb93c7169d24ae3a788950eca3ebc17f85dd1c06012458c866b075224ac72b8dd71d963af475889558db21cd4389849114ae1724268852106f2156c2b292d107ae29a4382878928de456a495ca0114e224ac43a866317fe22d45fe492b96c22fec2e98f00916b29c452289990e6a49a47698e9b21720c6c5758aa317222d6c337831f121e44e47be8c451056143c45a466b8752012404e8c0d165e2bbc6058bf716f22f5463f8c09063e1cd43358a4514e2243c473c82b164244e478c850f217919ae36c8e571bae1c4c2488a570b921344267852106f2156c2b2847110564b442cc8a430c3a28ac8ad886e8c5f0c6c1f6822b148a25b41a543158e6a29c45398dd71c5e4ce418d88d882ff039c3a781cf07d611b43b282ff1f5e2254371809d1e1e0c549ab8f4b0c5e05fc5978aa715de2fdc5bc8bd516ba2f9c5c98c7f157a0054312862714e203cc72b896d19f237ac570910082ff3d2c371809d0cd618a4315861f16562bac5bb8be515462ffc5fe8b9116b634ec18f8ca924ee05fc5388a6f14ee03cc72b896d19f2315451588bd1bd644045fd89fb108a11c48d3840b22b519ae7a58bdd17b62a6c5718b73171a2f445ab8bd31b5e0c7c0f789390c4629d453b8ca9140a22f435f8f7d13f60fb4aaf431587d6225478780e70e9e073c3b282ff1f5e29e401e945914e629dc71788bd062a19ac4738ba516e62e3420c838d063e27ea473c03d0c3e2ddc5fe873d172119ae01e8c0b16f2239c5ea4315912a1d3c0e783eb0eca3ebc53c8f0f01ce516453b88bd14de2694538897912da00f417f83150cd6302c5bc88e78e7a2e4a3b2cb150f4e1d6653487032bae1e1218aca79007a17d41f588951e1e073c3a7809d01ce3ebca2c8a7114de29d453b8e5712da25e467c8dd7134a281445e866b0e3e2e3c5f28b7517da0c542eb471f9cd6173423886b72baa16d2335c09d174a2c8c5ed8a9b15c62dcc5c68bd117a610641c683292372461418f86011a8e093c0c98e268ccf29d45028a7119f2395c73585cd0b8246c4582462f9e1e01243178bf717aa2d745f38b93157a31bc6de462f90ea31bc9ab809d10ea29c453a8cf9140a35bc35d86b70b6a156c24884cd08e2164472c454597022d945d9854517dd11b604e81cf0106225452f43eb839e027444a868d076f297c04141cf8e9e0a640e7963100fd073e3a7839b0e3e0ffc0e78d9505321c1c24185a706ca130405e87050f1211c407381bb05fe020c42e963d0092027444a8e2516323a5ca238a7114e625e48a28e2f2b6656c4198890f16dd073e3a7839b0e3e061c034963d0092087c11e83b7112a41fc0e78d49074654e48fa85dd2499073e44a874f053206ecb1e804907d6039c17f808315fa073a1f5c5dd093e3b6a1dbc2990e9e0e6c0dd823d0e3e0ffc0c3963d09820d848108389047a087c07382ff0532020c44a9597039f169c42e875926ae3c3c0e7846d14e229cc53a8a77198a23fc4bc8cf91c5e281445e90232cd61d941db861f13f60c7c5bb43b79e1e3d0c35d8d6f03de361c5a983b716b506ee58a87a728d61c0c23384890906022c4c68f3881cf2e1c3358c1303761d3c9a48c3701ce076c5f183eb0e061c142448483187a18bcb1e8299047e08f49fa800b00922dac041946b0e3e13044aa958d24a640842ee8eda8c5f2e1c9a48c3703761d3c073831f07d61c1410f87030906122433581db013a2e847068397010624acaed83e325e207ec2d390710af6199a1f5c1bb2692571407341db8e9e22743d38d3683774d240dd8c1f03b630a43688b870e660fac5d080e7187a15d43178a15144237dc3c488e701061b9c5dc8de10f92240e93185788dcf1b9c4378f5b07f615e415b8c692b423a9a473c3eb174219ac9258c1e8c5f2e1c60f83eb1742076c61481bb01ce30f461b8575072e08bc4a389732b2a2b04124825301062ee431786e78c9e39dc43582af1b7118be2f4862f07c24b441a58487017a16aa317c86f0f5e091caa885788377076c0fd866b182625546028be3183e30a43688b870e660fac5d0822f16962b0c5858c3d112630dc07383970376210c9ee88e7011a18bc1b383a521462fd49b48f0f1992470c23c86e71bee2974aaa8a1307da24fc66c8b1d1fdd1b9e18f822f0f2e366c45488f311860114147893f127a25146668d51140a2c7485994df020518be5c3831f1086307c3998ba1045e2d2c5618b0b177250cc1298c8d08f20a1c4b5893f128a344c9df8a051bee162c31741bb970e19ac60f83eb1742076c61e8893186e07ec609895517c630a40dd832f065a1b9c49f8be30da21ccc117884b16962b0c585831f2b2a0a3c4ed89d708f211dc48188a312e245ac6b449db97c6304c9b485d3282e2daa481c4772aae228c8b546e7845e212c5a58ac31616344c68a902f169a2b9423b911b019e003a0ddcb87183e0fac5d081db17c607ec3358c3d112630dc48180e71826255447383a5182625545f188e7170e2e844818c290da21ccc117884b16962b0c58593dd12b6563c8518a0b13fa24f44f08a1917ea4da47878df715ca06ec65c86e6920730a43688733045e212c5dc8c310652094cac78df5127a0a1c50c88191bc1076e9a481db187a)) (q (ReplayFast.packedGroup 6 0x22245a54a5d9126122c50ec88900251f0652e8b0f168e2d0c45a889305322cfc58f8a7d073a293445e953d143a1f02561cb3f1567224c5a34a7d809a01cc0278071009601bc6cc88150fe2025404b882921721e243c5872f0e0a2cca52ed237168528761f091da93f703741cd8ce0916b22d45a349db895a1ff40ed48e7872e114a45ac8e7166622d44aa8b4285172c540dd828b27e92556449888912aa1d942ba801292ab1e9c3818b15053258c481648e7916a2d0c4738389073a215c2fa8b0e91cf2d0c4738b3f0e6e025404989550532225458f8b2f13f611448ed841307c2276c9d649fb916a0254048899913362504717828d14fa42e24edc299163e0254049809713b61e244168a45149a250445e8fe508a2087c3e0c40d0f81276e14c8b1f0126025c437861d1112039c33184130d7a423ca9e4955916a239c59f87370dc6025404b8b17216e24fc67889411a2a266c5228ac123b620b485c8b1f07c21e243e4951b10de1c943bf8c612ac924ae28e878491cf224c5a148b58e922d0a3e0cd9516351eae08b931a8f33300c75c8bf28ebf465c35d475988e216aa39ec5f102951bee3688be88dcb2c0c55d8c4684130b3c98c86e504111b3693791b71f011b262ae86610d6d1b1691695968d1707ac0798fb08cd71c0ca2d87c48c7319943d5453f893614e429f86008c331b5c19b895a8aa722c4467890d115611640e044c3919e231434542ff97223b945df426580363ce208ec2dd035601b2085c89d0216004c91b917300921d2423385ef01ce130c3e482ff0e4e154c346931f086e047413292f31eb2101430c861509a61b340ee455381ce042c009923722e61d242338be116d211945db8bf32b4e300a261c10b002648dc8b9874908ce130a0b7c87502de21da261c0e70807067c5f08b6908ca2edc5f9887701f2173c538801512f2300cacf901682171a8c0cf801301ce07ec5f0810b186a432443a8a7114de29cc6eb89a51c5e2afc5838b47170a30746018c2723463cc418f8db5047620ac3ca87970a6615844e489cb11ae22a431383eb82ae181211dd52f0fd2106c903410b8cba039c0fd8ea10bde004c0738c2729860e8cacb823b0106042c024926b24ae499486d840b29ea130c2b384a3028e132cad0852923d508ee1d18c1d01ce0ec4209944d098612442e48111022e06be92b87c121b5067e942868d284d05ae5ff86631819042675e8c0c80532e1461a8b9f185e4d9c5db40138e9e042400980291c060ea40b58cdf07d505ae0bf8029113a1a8c00981090bba3d2c024874f013a039c7d782ff035e07ec5cf8abf160e2d1c5c28c03186a2f845b48c2f184e0c7c06687350c5e067c6eb816b29d64ce431386250922232c2688f190ab638ca0cfcc35170a1cd418f8b47160e291453888e728a105ae72b8dd70b323f0ca7540298212004c024817f0e9e0274073816b27d61a346018c3517c22fcc5b48c2f0052173c5388e5719f2560ca338eb9279e11c4730416b802604240bf874f033e07ec3468173080605ac8d39153263e29a411d946b09121e0403686190c1e20040d8889d03ea3d620cfc01302fe02749f5817f033e0424009874f1c4a073c7c480d91ffa11c424181750172466c7ac842907be0f643bc81a919d60774248865d17c22e7c5f98b690b9e318c880419f802604240bf83a92121004e084804902fe1d3c073846700260bfc0cf81fb0d1a06bc0418e1d14e225e437d41f796ca2eccacf8bee833f004c3a7817f08ce0424024819f0c7206be3a7950c833f039c00982ff1f5e1d3c0bf84670212300c5db8be117e62da42e78c8282df475413440138e9e05fc2338109009207dc0098b190b75004e3a7817f08ce07dc0848afd0092039c2f7819f284e05bc11e95251eb20224009872919d61cf436285c904921f240768f1d176d004e3a7823d0e0a004c2538e2482df1d3c0bf8467033e020c08480490bde12dc0fb83bf15fa039c98f95030942129c2529253035e19ac1b28553047e01b40b78041100238dc1248bf318062edc198912e8cd70d6c2608ffd0e09154e02484b70aa506be1ab81af0e0e1c142588ffd035246f432e908d16d22f842e78bf28aa70d9411f946b00da540436486cd0361067e3a78109009217bc25b817f08ce07dc073868d23d644eca819597094202d405d819e896f15ac24484d2833f4a148f583f31b964e0c1ec806d04d6102c0cf922703621f243bc861d10ee469c53884711cae02745f08bf316d2173c2c84467ab7e35220fbc0d90e9e1c14381823f047a07dc244806d09063ca423391eb08db05d41ec446782fe3fb407341f783f6119c8fb4109ac7a05fc3fd874f08da227408485670aa611fc25287ff0ab104262368a7902fe19ac3fd874f021238dc559809d27d61a347128467232209aa084c46d0e9e29e40bf87fb0cd6227439e84a10bea0274400804103ee4fac3468e25016a3e2408484b702911cf6a81872919d61d7cae195891c4919ae3fd874f113a336c253915f0ffe4c82236c17f0ff60fae3a780d903f6073e3ac870482ff1d3c04e80e7039e0fac44a846d0eca3ebc0bf866b14f21e6401d873d16fa42b45b78c5316fd1cf63cc803d14f23ebc45a873d1c422ec23ccce030e9e1e6245ace0307122e345d2841906521ab46e98bd88cd7380c2ee874f0eca0bfc7d788950092) (q (ReplayFast.packedGroup 6 0x389a630c04b0066419a15dc03300960aea164c04b05911a46025869082bf00cc0af433f8066012c19f4c5f8096366a62ac0330096555223ac04b006611d2114c04b0451003e0258033001d314e019804b277d311e02580332aad3116019804b21a1264e025803313251fae02580330fd530de019951694d700cc0258a6a986300cc025911a892700cc02584929827012c01990a08c6300cc02586308ef700cc3bd4c058066012c7fc4617809600cc30b4975809600cc4ba4bff80663c7a498c03312612fd6025930097c7012c6a14bbf8066012cb154ba180963f3a5c3c04b1f612dae0198f3a969300cc0258b48944b012c5124b658096435a410c03310412d2e02580331fe12596019804b12c914ee019853a968f00cc02590b0968700cc99b462d809618b259fc04b0066559a599c03300963f2a597c03300963d22595c03322792c9e019804b22dd2c8e025803321990fc602583f0963f012c01992b2963700cc0258f32803f00cc025801e80c700cc0258062951300cc0258a888d37012c019869a838b00cc0e2402b809600cc0154b17809600cc8774b138066012c7cc4b0f80963bda585c04b1f452c1e0199002960b00cc0259006929f00cc4a748af806622ba004c033001122b601988ac914f00cc4534b03809600cc7b848ab806622aa451c03311452bfe019804b1889236e019804b11b5235e025803311ad22ce019804b11652346019804b11a101e6019804b00f122c602588b091a7012c469405b8096016a467c04b119d22a602588a89197012c4654af780663cfa577c04b1ca52bae019804b1ac92ba60258c8095cf012c62f4ae390ca2d42570c5cd23392b6e243852c925708644954385870a306a495c92b04c92b5e8f7851d04c90e1661286d107092b4e7048c1c830b074c0c24acf870639f41bf48fb94a62fbc6a98c0c8fdf32bc5d9471ba8f62f2a343d39506fd13363c3854f2b310dce3f78bcc8287093c12d8b7c80731a143438040806f120c3a184a11abe13240a184cc806700cc5814035ab861ca2019c0331aa20dcc5738035007200dc585827915d62c142df403795c22bbc0198d5106e62ba4573403391f60dcc573871b15ee00dc01a803915a62b6c5708aef00662b3c91b8ad706520e2c1b8897d12ce2c3c58586690b7d00ce019803503de0e4c2e8812e95a72b8457f8ae311f61c6c57b837315ce00cc01a8aef0b9a2c1c56b9237159e3e3c5694b0795fe2b8c47d871b15ee00d486e9071159d2bfe47d871b15ee1d241b98ae7006600d459d8ad3159e2b8457785d11f1d0dce1b9857b15d50dce1b9871b15ee45cc583888916162b84577866310b61c6c57b80351a3a48dc57f8ada86e70dcc38d8af70e82337a1b9cb070af62bac56d88891616216c1b94aff9cd22b5a1b9ce030e362bdc1c48037006a10641b9897914e238fc43b471b8e362c0a56fcc69056e561a38dc71b161e2c2a38dcb0715be2b5c5698037006600e44498aff0fa61cd41cb871b1912370a56fcad3006e00e4583889311120a6457f8b0b15be1f4c39a8e0f1c392c3e4448b06960b19cc32f80e711222bba574c669006a00e42df4ae1912a2c1a561c743094e1ca438382172b2d2ace1998f9494fb0e8c6bf80b123e929765e8861f17cd2366aa68bd28fdf218c601442f885e0f641eb88271d3205e40b88c4b0efe3b1c44688890fde1f2415781d102a64cd413c81b3180221bc6078c251866312c03684550eaa187473b8527013a2f7cacb8bf1187e22d446c86b917692366025865f15762c0c036850111b2306c3688e41093229741798d5b188a32044de85b909c627844d2860294bb012c32f8a19143e375c66689a5140a291430191951262138c4dd8d9a91b31c2410f8b8307220c7c1298c8b050e210449f89a50c0922d639787031881209e15b82af02f205c4277806c8f83021c0448d452aed1ae68c183868b7b2ffc4498c0087a3494c57441db9386138a04bc65f0ba216f204acc1118062edc5b4868117e5024e03589ce8123012c0108f9d008d01ce025802100662362025c04b162501c6acb82170e0901be0ba806c809f08cc37a404d90b221e2025cb43168e2b840498b2f00de01c402680730096013c0488de3168e224c59f873510e21f4c85c8a41198a025459980130aea076c5958faf0cc64dc204ac06f00e20134039804b009e02446f18b4711262cfc3e98735217229046628a451bae250437186d11d0e37841248b1b012a2c5c1cb90b6812b0a6486d8b1f0816217443b4093912a2d1a048cb43116a0134027806f00e201cc025809115e61f0410f8093012a1cdc5614095809a01cc0278071009601bc6cc8095012e3f944a08a45168e224c59f87f10f16209a049c3891c760e7458740918f82024c52e8743043e02540488097168633ac394830904920f448908b230026337c53c887111222c9c58793ad165e0e748988dfb0509024e45a84a714ba29f45a18b23013a2cfc59380950126025c00987f110e222449d68b2f0c3e197c2e686b91402280c72b8e2f0b2211c468b91a694fb297459f84a7164e22d404a80971f761e245a187f10aea20a45958a41198a2af45a58889168d29765598b42901b1d0c256882f1f751f065a18b4711262cfc45a87c1162e0134039804f00e2012c0378d9914fa2914507880d16661d0452e870695c3) (ReplayFast.packedGroup 6 0x259c4cc9425181e225c61983ab063e370c20683e1089204a41e285fd1b6d3cce04e859f06c617ac1d64ea780d602742bc84b92a4a2ae426a8c39043a3ccc3d68ea7057a167c8c04f339e5a1934437898f0a5a4bac2b58181113d3a9e04e864d0b56038429294fc89732ae404e85791872085c11c87270e5239dc25c85ab01c2038c1ae804900da04e429284d28973124404e8579047239dc2b98bf109aa172c2f584b90bc62d9c6c085b513c227946898e2f08b214b4a9a44598f9202742bc82391706087c2b98bf1040636fc60d8abb0626161c3c486f3150211644d488a301e62bec3db8e8518652bee3e4809d1cee15cc2ba883b001601b4861846b0ffa4e2255cc09d0ae62fc42ba8c010af230e46df8c1b062620ec23885a50b424b7457d821f042e1c9c3e48487001654d486187890f861bcc3fe8a0b1876331455c4afb813a169461c8365090e002a48dc09d22da1c123f3c09d1cee21ac3f34313813a0c4c2458afb06263a9c79d87b1186633b47a48991184a21a4799872f0e0e085c10c891b07b60f740b88439007d246e1898ea71e761e9c3d88afb013a1cbc383891b1e92080c6168f33173a2f2c2ba8c0109be13647a1491b95f63d241898b830432085c10f8ea71e761ec46198ced1322309443487a7185a061c3c48f33173a2aec397827918021c9c394831f0f92220c64c83d703662f2c1f1902b18c641f414d8a2912353d262bc809c9e8730cc6168abb187636bc70e8fa914de2cbc515907c9e7f122c04e4f3b813a0c4c3978d369e670c4c6df8ea695c72e245718b8e9e5f2d745f38bab01f250ea72fcb9b28fa397a771d3ef0d7d2bee04e8ea7112a224c18985e1013a3a9c397889506264494410c09d0bda224c2459027028215162d58e772b7615e2189cea70e5e135404e831328ae22542a28c19180e2e545bd85e90e6a222442b80e707121b1c410812115b219d42b98be88ceb106460c8aab09aa027441f883b0cd2340c7348ddf14e229bc53b80ff0202092c1278cf9134a22f459c90751992114422585b50106077c1f083ed0d6215d45fc86750c0a305c0a995d91cee383c04f48219126027444480e70a8a30645ca8895180e2aac5af85750ae62fe47a08bc915f617440418e0d157a29d453b8a05117a20822a2c89310962e6c39b8b6c86273a9c2a283131876222c72e4e4f97e22d9c07c8393107e303c6c08af503de509474e89e90a6224144bf8b171dc50c4e7538545183e2aec26a809d1706393c6198f2d00163cbc30e863b0c9e39dc3228c01057e303c6c08f3317963bbc5378a7514ee269450288bd167a0c4c5b380e106ca08e42bc431386263c72799c00b013a3ccc96185789e670274798c2ab0af13cbe753809d09aa15147278c3318362e0c796800b0e663094397886f013a1ee468880e306ca367486187269e5b19343db84872a6d307e2b9809c8a8b02742b9854495bb307c39b8adc983f2e043998c228a8b02742f48c1f0532020c39788951126222442b8d4901ce0e9c79685452482294a796cb750e6e2fba2a2cf2d181a315c2e885449e5b1cdc91c886516dd307e397889518322fa4763888910ae352460f83a7248235945d64f1f937a2bfa78ecef30a0614c44548b329e3305040244ef79a4a376c8a44ecba3b252c402489db028216aa753c72f013a3a9c6138ecb1dee2e1439a8c350aea3c0604e848b207a30bc61c88991822223c61e8e61173e309c55f8c0309be13747698a7112f215cc8868bf300922d9462d4ef79d8e30e2765cc1d0e662e12753cc39013a3a9c2f493d30e5e352442b91a3074e30d46f2c8991bc93a9e7538c389bcb223c6f24ec78bd20272753c09d0bd202744068ce3170a3a9c397809d091634dca5887071f1229a44ed85ab03fe19ac626852501ca050426941ff8aea300c25687c90ae62fcc69b8c35173e1b8c7fe87fd03fe06ac0d08abd07ba29dca1b94a31799276e69b929713b62bc2753c72f1cc13a5e2188f529cc30274245809d1cb315e411e87069ca751ac3844e3391ae42f2713c48b029d14f641e853d0a723902710c48d0f7614b2707c0df0361383604e87c91fb2382e64b85789c1307a45a34deb8bd616aa6dfceff013936f636c88590fa6489443a8a7114de375c51587130a723baa6d7c7f11ee5369e0e981a3079e48fa6cdc5e918711b961c1838104921b926ccc7d72029361e11c83a12a0e47d26c0cc0f17e24d8c32f8279180135a65f88abb16ce2bd456a93888e3f281438f4d6590ca301a6a9d353185d350e2f68b609a57117429c81db80b6076a68bc8ab11b5164e0738f0f1de229c404e895d007a039c0098c8915661b442c949ad8b7250ec2e6841913592fae0738beb17de2e3c3568b74949f2d1c5274d0f915a2432664c3ef27e532e64498c230da2306237dc6fb17d51b9620586e49953228c4654c199b023062646c8d71195164e04e8aaf17f6164c5ec8b7d10b6304a644cf2f17212ace60a8b7b0d5a2e5250dca71108a286a372d4411ab500ce0198ab28097012c372420980960822345c04b0d15154e019804b0aa5130e02584c2862b00cc02583148ce300cc02586708ccf00cc3334675809600cc33a4c838096402a56ac03300962b522d9c033009616ca06ac04b00660352640c0330096382a518c033009628c2637c04b00664142631c04b0066))))) (q (q (q (ReplayFast.packedGroup 6 0xd9423587891b3a08643c38aa90f923952016cc57013a00b42b98bf0805b315c5b38e510b5a04bc57a802d176a0eb40c28bcb0606567c600897914e2315c72888971866027441d888d15da30ea0c2c09d0c8a36fc1fb898f06be0d8493282df0aea038c8fd81399f0e0f72016cc570b5a04bc5c18e51013a2bd4322889718660c4c26a802d0606263c600888d0f1230ec5e187c91c1636ba097c5290b5a394462b80b3013a20ec0c283f7025e40fc1818c010272550c0d88c3b27123d146d7840b1d3215e20d8c42b259634c209cc3f70b5a027441d861d0c9a39dc3228c0f1b0242cc4f089a50c0a054c1ee813907e504be728818507ee16b462b8b67013a20ec5da812f0c3a18ec73b86451802303c6c0942513c2269430281531e6104be62b8e51030a14a46df8c1b131e1e245da809d025e30ec9eb8f45209904be5b383930b5a0c4c04e8587107e09e44468c01181e3604a1281ef13c227a474e8d13120a25fc298812f162e0dc4727827713522a0437941858b5a315c5b38e5117960c0c6008185176a59546c086732c81061662b8e510606300429485ad16ce0274016861d0c8a303c6c08ecd216500b67288303013a40fc0168185070e0dfc0fa808703960af42bc821d06b60d5c11c85ab10de06c497b41f583ea02720c2c303013a40fc016818503ae07d608d8578830b02cc04e903f1ca2315c26a838305b207d2016c02d030a0e1a294cc5716ce135472880b3013a03b407c8bb5207e0e1c1c182d90fce07d42ba818483eb36fc04e8579043a0d6c1ab82391cee550c43785ab0a5212d403687c318ca06c4711843b03ea227a0c2c09d030a15e23f3c40b18ae2e0c26a8e511b7e306c05983f72a8a0f74215842918760c0c3f38c332492359461647e7813a4714aa187e70af10c0e2ba809c85b3315c2058b831ca236fc60d80b3013a499418182bd07ee460421580e3187604e473b9543013e30cc9248c2c82730fdc09c42bd9b7e499404e8e6106ca038c15e806d02730b6409c42bd813a01ac326809f057939861ac93909cab2f0c61d4e5198ae30e2707c0e1260615e262bc749016512b6754857882531a441e240b3816604a42568c571c1e215c6a4838923c60e9c7288c35013a15d42b98bf3107e20ec60e8b69176e2e1472a889101ce3a84ab58d549cab2da45db80f918062afc189883f182202542048d090ba250943118e9d13c227a42ad85311a2624144bf84d31f1e0dc458b847104ee317c3794e51874e35246f24e0f9d8e02ca62bce61095b04a4059831318ae304460f8bf3170a027444c8c351122039c9e98bc50aea12b43c48c030f922f0a6b2c7ff0f0d315e09493d301661a8c04e8c57091617a47658a8498af203404e4b319736212c60c4ab996f6212c5b648c997921684191888901ce2b8c4258d6516bd202eb08882510961b1a171c86f05c639da34acb9110962fe233acbe916ea49245f6462f98ae2fba2d2c789290107ce60c86c716f6027459d8049179222542d08b5f0ba2224c18984d5107622242ba80e71e1e2fe441980831c1a2f0443a855b1ca904a6094809d01662254449883b0af215cc0f98b3b1d52099c6d18bc90e4e10e424888890f92039c7cb887514e229dc67c88bd0b6a16fc0768e81081653d42d085d10d2a2d422d0cc0710962e4a0f9c09d016617a40f94323975a212c5c441f3813a15cc2ba81290166225444983131112215c0738f97071207cc1918299074e020c2d38f15218a29c453b8979117a4b840fb939b07ab2cc41ea8a8716b62d3c124824f226a0c7c39383e50f922ffc5e044b997f242245d6432390ae0e2404e889511123e5c073857311261c345e483a9007a0c8c5d68b7b172a1b1c33a8c068647224c01e80e7013a15e441d884b06462db443c9249063e29dc5cc88bd1562112c2d583e11fad07ce0598129062613540f9809d0b4221bc1f088570712222407385730aea15e4449883f1076121c0058e5125a22f247ad83a902de020c2d388c92a4a29c45378979130a12e41e182910f0907ce04e85a10b4a11c444a88891f2e039c2b985750af2224c3c4852910d216040418f1514e229cc0f98a0f12f238bc88a92dd06ca07dc6ce821f0e4e1bcc3e493d083e73b540f945819b960adc16c87c283e702742bc952510ae0ea44498573179223244348789071222544448f9701ce15d42bb883f1076020c2d38f1514e229bc5398979130a38bc25c8c4b1eb202240f98e0f02a60f2c14895990f923ea4b0844b9a3fa40749a24449968e2962094c0b31b7e02742c0809d112a224c59d85e0816712e40599457187204a438187b118661e9c616809d28b639dc3dd8ced0e0e2e742bc85750ae6099c10c8c0117e2489c5c187c9072e11242d585eb075e151a25cc0b328ae30e409487030f6230cc3d38c2d013a516c73b87bb19da1e243838b9d06262ed49d085790aea15cc10b821918022fc45c187270f9211242d585eb0bc62d9c60794251b6a38bc4f24449830e027455d8313017a202c08e80df07ba2d9c5e58031205618bc631412981663cfca2b40b3987202742bc84b90166002c1b292d9027201b416c821d04ce0eaa059c4b9157202742b98bf10aea30042bc8c39062620fc41d864d1d4e092410d8267170602cc5da8bcb1e6616ac0708b6701f20e541b8897712f625f44bc898519e2) (ReplayFast.packedGroup 6 0x2cc43f8802d06262ae4405831b204a1e2c5558c1526ea2d7ca63825125c60fbc20e8c62826b122c542874f221a3c642d540c38166224c04e8895018604d442b90271042012209ac74f0165030e04e85e90167135404e80b31872515c1ab8c39049a284461c802d184a09344458c330186375c52281350f12243c5c141358d4602740598c3904ee515c2b98d8117e2122c0618a2112fe287c5028a19130a09345ce83031802135441d886f07c204d42fd8623051a06cc8c281e9176a0d245e5841127c90d2604e886f0d464b44857842b0ab6159435f80410d32172c57a95a506120dc2146c277187221bc1f0802d184a09344458c330f960c4c0618dd7148a3d3c1818c0109b2137450c89851576135441f883b18c62d1c6cc882b0ec2156c1e490af179504d604e8277016630e443783e1005a3094a2b824d111630cc3e583130186375c5228f4f0d4615cc6c0848b143e281450c89a50606300455d84d51076181409a8bcb215e156c41586bd062e07b40f48c62826b20fc0b1815d026a2c0a13bc0c31bae291451088bd128e28644d280b3173a30e41818c01005a309455d8313013a20ec30e8e770c8a0afc6078459185a09dc61987cb17060e5c18f882b06920a3403a866517fe06fc30243498c8a303c0f683ef2646114a146c4d909ba02743228c0f1cee0afc55d8313119e2d1c63188c517060e5c128828d050e01141a48f7c84ef30e4445824c826b103c63140c3826a2f2c1818c01018617ec2fe824d187200b46128abb062620f422c8c2d04ee222c61987cb0f1e2c6c5208f4e826b02cca2b809d08b230b40168c25049a30e44458c330626122c09a92b904921f2c41e8b831bc22ed4939842b075e17ac1b8d43d0b5504d60598c39013a515c433886b005a3094126888b18660c4c22c8c2d0f9620f42458709170629a46f090e71769030e12680b3173a515c61c8303180200b461284d5013a2f2c44681350c3a030c1abce271859030e04e883b018504d612680b3187222345e58b9d060630040168c25013a20ec09a8459185a030e06186050ae6360209ac0b31796093461c888b186622346079457005a30941b8886f208a1e246768c2d173a515c189809d06ae037c5b38f4b026a2e0a1b8c303180209340598c39111a303c3118507111630cc5e58b9d28ae00b46128abb0626027422c8c2d09be1f2c1b884010aee0afc465848b2b7602845c1907711451166059945718721354713809c86e306ac3118abb06260274245857306ae16ac5f88b830f1e17ac99c8b670062318a1abc313013a122c2d58b830bd60e5c09a8b66818727d44c589ef09ba137c55d8313107e20f441d83e327c20f242058411081a103c150829b0ece2ed4631804b0e2a030c46e824901da0e1a13bc4d909be0c4c41e8163165e057463187e1271d09365c18c3b0166515c61c8303180200b4612831309aa0274245814f185a09dc126886f0ae61e243d88bf1072a30ca126c4d909ba137c55d8313013a20ec30e8e770c8a0afcadd8c0f0cc63b4c9b98a6f049a2694302857701422bbc4518157119509de059945718720274a00802d016630e4a2b8b9d1876309426a809d0916053c61687dd170630cc13b864d1c4215ac44f42d99bae4ae2059c371170602740598c3906ae222c619831f072615cc5f885790406306c1818c01005a309455d831309aa002ca9a888d0f12303c6c0845905b220945c58a4514962d9c57a8a05073a07bc29e81eb20ba16ca22cc3932a6a002c3e487cb185a1e1c625926525b10dc661c8357111630cc0168c2509aa0dc43e487cb185a1eb43bf4371813a121c5c180b318720d5c4458c33063e00b43a98c25062620f41b887890a4a20945228dd70e26124426485eb23c10dc65c1809d18720d5c4458c3307260b64243831f0af200b4612831309aa20f4437888d0a5a0f84607855b0aca20ac5228a4d1bae22f438a8f7d04922d9c1d0868686af027461c83930ae62fc45c18303180200b4612831309aa30ec1ab800b06e230cc18f87d3072a2f043c4855b15b50dc661c83570016027426a8f2c86af30ec04e80b318720e4c2b98bf10af2080c5c18c1b060630040168c25062620ec437878904760e5461988970f42303c616837109be13741ab43958fa62f0a1c9cf930af10b7e16f836486e3027441f8b8b22262ed41c4835b84a63bda1abc7dd1ad10b6618f8bb50166306c0168c25062620f46f08c8b1bae1bac5229208857b01ac32b40b39b7e30e2016cc57016600b43a1945684ef4b445e5841326b23d9a0fac84b063e0c4c26a8bc11c1a020ca1c8f671eda281a0c2cb991096305a016c0b30e9200b2097c7890f0a433a016c02d013a17540978b67157600b42e5833d01661c34189809d17e230e46df8c1b0af215d41018c01030a40fc5c187470bc630cc25e8c0f1b020c7c3e481f513ca27a467c8e2f117a28044158fb51b6a4b8c53681eb0f2e057c1f841f58b7216d40798b38830b00b404e85e317e204bc5b38bb501f202742ba8c01187200b42cf857925ba166c2ce84d51b7e172c059883f181e509426389e113ca27a45c18d131c5e25fc1ca8371049212f457d852d08b20eb41b1412f805a17ac04e402d8166315c72884d51b7e00b404e80e10aea300418985790ae64b745f88b831cee16ac3a384b5090e30cc005806d2a6a)) (q (ReplayFast.packedGroup 6 0x1cd45d4826904a61c8450d8876880329a48e3435786ae0a64596889517ee3c4c2008be51a5e29dc45e85bd16ee4b8cb1e8b5a880321c41b8c8930ae6004a1abc35717f621c444a88930026409c7a8804886af21c444a8b91112616f45bb86ad1752004c53c85e086270cc420f8720860716f460142fb8116021c34c428d8fa2318a106c1ad206107d6106821105f507ce46d835504b907ae3d38fba83c72cf482981ea836b0a7c14d8c6282ab4c2c86d4151907e3cac6ed8e1c8167016c4d8405386e2200c74b402d82a202cc016809d0bd20124029874f025f15cc0ed4053813a15e4059815500a62edc04e93d302a204bc86d81b5195504be02980b302aa2edc04e85e927a635243a88c35074630745c2802d184e05445b4831309aa092410b821b1b2a0d8c09783e1035615d42b98c0317e6376407388911a120e7418f8a590f92026464b958681030204a9c924c83b7122c886415580a62e14029802d184e0c4c016805302aa076c05987f103c605441b38af9009220fc41e82531bc228844bf914901ce2244813809c83c720f461a8c27219e16246f041db82aa05441b38af900a602cc0168313111e309c129883f107a039c9a895a322910556059802d09aa05540ed80d90e9636a43c2891b14d1076e0aa815106ce2be402980b3005a0c4c26a809d107e20f49e98c2703b625dc4bd898518f637843e4877f0f4a1e8c76280e3111e039c20c93d303c6020c41f883b03e60f841e182910f0d07ce1b292650f0d078e64b91eb1539076e1299149111e039a0aac053005a13540aa8c3503b6309c3c28789183a359c3e4878683b7014c0aa8c3501660d9c0a8802d013a071ca61857301ce22449e64155816600b40aa809c838f0adc2bc415581b22f120a8c02d0166014c07e809d02a205541d281c7112222642c241c7813a15cc05980530bda00b407e8135013a15d4059802d00a603f42f682bd0e9e2f1406c8f010a55055604e80b3005a014c54280fc82a30e9c70740fda7a60e9c07e89eb186903f604e93d3074e17b40708575102a444c1b18ad105ba085c06185ab2bd64a5c49580fd214a49cc94540fd902a2272061c3a7224a121c262815080a702cc44a80c30166014c0b585a1111202cc4498053007a030c0fa802d02d62ae418f8755062620f407381f301fa2aac5ca8c152be20e5c2008a7114e629dc6eb8e2f117a1c544158db504a248645ff40fd8626027441e883b10962a3c5cb900f047610045388a7314ee375c717871320ee3ed46da853908ba138c3cb857313862f24647800900b622cc07e81e302aa071a0b5c24d0139014e059809d03ea030c449802d09aa20ec44a805316620a64041888901ce104c0b587c903b625e45388573269d076e979809d2676436c6558579036b15cc73e416b816602740fa88930186014c598888901ce0a64041802d1846294c55b8895181a1d54189883d1c3a29c45378a7514ee375c4d28a050e2a1c4c124853908ba2e0414682510aea32ac2de80ed02d607bc8dd8aff137a139c2718b3d00b2141c78e405381662254061805303b606d41e481f3818602cc04e81f508161d54449802d062620f441d8871083a106c20c83230aea1a543318303182a57c443a8a711bae1c54124837f10a2214c2b981f286070c4c41e883b10962e5c807887514e229cc6eb8e2f0e263ed429c845d1e3e138a13bc4130105076e2d081b58532020c444841301cd014e04e80b3112a030c0168313107a20ec13b82991112039c1ab87d310ee29c44bc8dd70e2a0924029857317ce06d49704053860600b405980c303ea09dc44480e710760d5c3e9887714e20c4c41e8dd70e26307c22e853914e638bc53789a50532020c44a87551e1e11645ad8b5f150e014c59e8fb507ca076a22cc0b3112a07d413b8889005a030c0738357183e3c3c14c80830eaa20ec3e9887714ee22f497181ef062620f45388dd70e26117429c8a75140a29cc7178b7b15162ddc5ba8fb500a617448cc83e50d1600521abc299010622546048357140e0c0c5fd435796c2302453b88bd25c62df213bc0b3112a030c016835704ed100641d887680a70c4c41f883d107629c45378dd7130a1c5438983c3078a14e422e82ef041605940b18aff137a229c02984e287932224073435781861684059888901ce1f4c41d887714ee22f45398e2f01860c4c55c880b2c02212c1ab4371a8ca10ea1abc509016607d43aa80c311260c4c41e883b15562e545af83991112225407395f10b4221dc5388a771bae22f43898cc9243234aa1a4c8d314721e6a0fac0b3111207d2146c83d18462ecc5c095a32b6509f658d8a4083eb02cc44a8c1f03e909de60a884b172d07d605980e700fe224c3f880c3005a0c4c04e883d10763c3c9b88a71141e25e46eb81f50532020c12691190e261c5429c845d04ee30345298bef0b7a4cec5c081ef106617441d1839d04e609f450642778106039c13b8bfd16c62dfc18f8833181509de124808301ce09dc7c885a715fa1e2c92491cb2c3a42045748b6e84ef0e8caf190db1e16075c7d6424d8bd24e5a0fac83b0166224c016937114ee22f45398e2f018601fc3f883131662061434a8bc90b4209340908ab910160c6c812878b15562acc60a8f9126ea1b1c56c825103ea0e5c124908b17fd093606185a1016601fc34a81851126) (ReplayFast.packedGroup 6 0x101c8f3880305ae49e43c2415582aa21443a88749184e1d3c60e86d1186a2e14397889118223ebc61790cf0e3e243c5228a43149a283c51588bd1dd600b4378821f1b2a0d8c1f08f7d1cde2da20aac8510e2e565c2be85730eb22204441880302aa0e023acc7490e9e1d44448874b1f56499411c878725921e023a5c42b1e091c5e3a88c350e92309c3a7872f1122304438b87c90faa1f5c3908bcd08563c14acb4721970a2e7c1cb8c1d147a0c7c1d883e315824c1c4b78d15082233c44cb88d7051e3df48554717970a2e7c1cb874f183a28f49e98851109e1d4461a831f0e92309c397889118222afc63387970e2e020c98383e315821044207896f1a2a38bc4cb882b08a607b44a74717863e1b44851927300920924aca893f127a25046898ca5148a1bd438b8e9510551c7e3f886ca8e2709e40178be111224f3c5c28c11173e2afc62d8329071a148c2048bf32436470c38984710b2253c447689d313ba117c3708c511aa226844b991850c0213646a386308e2709e47f3452b9f76122c54290270bd252c402481410a5616aa254c01b095245c2375c7b31ff51b9e3a087fd266a535c6758e371d92494c3bf8a7b0f0e445c92d92fb04d51a9e3178c0c8caf068c4a9464d81b21c122eac40b078516f606380cf195115a601695dc8a5322bc837417382e62f12262c6690cbe039c13c802e88b330246068b7925424f8a192c2d51ced0c4e05e87588557193473b863b25a24b0c15543038c9a39dc31d82ad04c90b8e68986f484d312942b484d0848b217c3e58eeb0f7e3ed44128a31150100be3b1801f980614a40738b77098a2fe400f8bd304d23ebc9428f130b7a224c14c8b91005e2feca6087d3175243c43c486e6805f3c4c14c88931f5e20ec26286990cae39dc433886b055e00bc56b8325048a0b8a134c30304d2300a17fc7d915fd09a607384c5003e2f4c1348ba906260bfc1d882990baa116434cc299178e15e43d782670d2b0adc71c45d5902a2ddc2628bf917fa1fc4170445996ee13145fc829917220ec440a80e717f61f4c87882e10f121b9c5fe431396ee0e741cb8b5b049a2e4217fc0e7165a020c1348ba916ee0c7c26291cf17f22a8c17f8bfb0fa608ec70e8a7314ee38bc45e920910561e5c5ff42ff81ce2cb40418b77063e13145fc82ff06264b3c5c84313803e29545e942ff803e2f4c2628a550d2909a6073801f17a62ddc2628367072211641348695053248dc0418b5b278a0c4a134c0e706ce2ddc1c88459098a2fe420c924917fa0c7c40a801f17a609a473b85d525c6112c5ad83e1246e0bfca8d82af19d117564ca8cc51a060c4e2b98be484d3039c1b38b770722116420c801f17a61a8c1348995198a3e5c43c426996ee039c2628bf924922ff418f8815003e2f4c971844b16b60f8443787ad0af248dc3a4858105fd007e0738b77098a2fe45518849003e2ea460185bd239e0c4c30e862b0cae09a414c8083083e175434c92e3226a2d6c1f083a725f2027a34cc391063e1a1c20f899b132a38bc6628b11227234f435288d718be3722343cbbd1eda35d2134c4c517f2212430e86570b7a473c5d48b7715462e44117838d04d20c7c70083e110de1e2460986a70d4a1df422846578b7a13148e78ba916ee2fe4551884110863c4c14c8b9104d208bc1c6831f1c020f841f6886f0f121bc45058a151a26331462888bd148634f48a68c608627039c60185bd098a473c00f8ba917f221245bb8aa3062621044218faf1e260a645c8822f071a0c7ca608cd31c022fec1f086570b9a2f9466d88011d45195e424831f045e38041f783ed071a275c23c84c3127e24f46668c51163a4b1461845d58b7a2ddc2628bf924922ff2189c01f17522ddc1c8801f1752039c60185d50532020c20f83310b7a161c3518313246e374c5ad935717ca3c3cb2a45d581ce300c2de84c5003e2ea45fc88490d462ddc5518b9106520e3413484591826374c78741c397fe372200fcc03003e1a8c07381c3053234fc14c80830b7a2d6c5bb84c508264b8c4ca8cc522e652845fd41c381ce16f426291cf003e2fe442485870d462ddc5518b910baa2d6c69d81c31b5a2fea0e1c31f0fa6314c87888fd132e2864521879721ba3df4971952f1056070c2f0c3ef129d175644985bd01ce2ddc2628bf91a3a0e945fd87d314be0bfc17090a317f916ce6e490bb1f65167672b8cf90e3d007e3518f0f17ca039c00f8c0317f616f43e9889316ee13145fc87331546166c5c8829907463c4c07494290dc9166e3e991c312ca2d2200fc0e717ca17343518f0f0b0e13145fc8b770e9241c45ad85b307120e8c5c888d90b3a34ec1178629279e03b42de91cf0b36102c1c382492b2a24fc6898ccd1a2a007a2cdc5cd16ee4b8c2cd89948b6741c45ad80e70d463c3c2c38b77098a2fe42ce80ed0b6616f41ce85d505322e441c18381045e092420595951a0a4b8a2eacb7701062cb49b78eee8b673c3c9e7889d159a23622cec6a31e1e2d6c5f28587098a34646bf8b908b3733146a8887d0b133aac2da4565918a236a29eccc51a0514a644a8bf68a0f222478744e7a52221da263d45b0e06134c2638d5f0f89131e38184d3099e1ea482744c586ae543a25ac5790aee573c15b80d925b635943fe959886af0d5c601412f9132004c3a785e9025d11665fd87d316ee))) (q (q (ReplayFast.packedGroup 6 0x30d41b987d70faa1f2460e87311122304407e85e91a9201243908bcd25f615dc78384af14ad03f64488c11003a003406a965b16d22fcc13c80970f3e10249e78be11e062e7c1d182d681ab224413c8bb701fa2da40a385dd0bd203545f94147801a007442b80fd16d2309c5db8c1d186a1cc404b8891182209e40178b85009205541d482531db616a424881470df20f849078a2081fb30740068c27186a1cc400e889101f90dce60e800d184e30d4398801d112211241b98b6901fb17d407e8857074e147a1b9cc3508921c640908891012e00346088c1d184e1cc41b94719976e30740068c270e621b444488c1104f200bc5f9942513ca31ec6f08b8481ab4f3c06a4449983a00346138c350e62025c368801d1122304413c802f08921e5c3ca871908122fccb2d8b690eb217442f48e411a9201247a584910a42295c984840b08564c1a3accbf30812304455f809d279e2f8490d8e410932125c6f38a011cae33e46eb921f1a9e032c0608b868e3300740068c1d184e30d439886d11122304413c8abf19960e241d283a316d22e7c51e8573279e2f847dc85d30a5703344eb89dd12e6311a224c00d183a309c61a87310da214ac2ee84488a5700740068d4918cd11260068c2717e6224413c8409182200bc2e585e90bea390404e93cf17c22da424c8de71402280c72b8cf91c5e487c6a780cb1261025e0068c27183a1b444488c1104f200bc55f8faf012e2da429585cb0bba17a42048bf3013a4f3c5f080d5176e34246f390df14022e7c72b8cf912ba0e8c90f8f230b72353c6598c79111e22fc065812707c21fc4867873108911c5e3988a19148634cc74f8ded0e27229c83c46cb8e621b444d3895912be438c50c8a43145e0ba44d18e9f1bda3d3c122452b801a007444790cf0fe230d460e8c270d9635247b44097803a17d444788570fe20e9c365400d801a48dc447801d20e2148c7d78c2f0e3e025c04e87128a4709e43fe87270e4a1294250959907730c0462c4097801a48dc44788910a561c7a006c88f186a00744488c1104f200bc5b48d09012e08742048bf3077217442f48acb170a01246a48389176e4f34a128e9d13d2156c48288bd09a600349718f7d090e122c05e840b07c226bc9fd43b9912200744478097043a2fcc6848c3504f24f3c70c8094843b45cc66591e31631025e447852316d2224413c8bf3043a4f3c1dc87fd012d0ee64488279043a4f3c56583a91596223c44892ef23b21c7a04bcb9f003a22446088279005e1c9c39282490922025c81f8bb6843b22446088b6917e6174413c84091a12223c61a801d0d7602545008e1912822e140249027183a1c7c8d18a3d0ffa22dc2bf40d59122304413c8681005d00763a7875101aa433c3a48c27183a30d400e8f6881ab2e143a48c27003a2edc1298751186a1d3c60e872f1122304413c802f157e0e4410e840917e60ee45b48d09012a509407c85d11d3a187c311850d13ca27a42ae8cf118f624144bf8d6b05e6493c06a43b984f200bc10e8bf3112210244288b85003a2edc1c88751186a0c7c3a48c2704a61d3c60e86d10e5e304455f80fd0a3e0ee43ea87d70aca1c6424b8717133226544a08cf92b2a298c10f82231182230c1b188a711ae02f407d833502c2235238bc749184e1d4461a889118221cbc3a78c1d170a00745db8279043a10245f980fd0a3e0ee43eb87d50e2e16a4090885107220c7c1298f211aea102c46b8f0511822b4402280bd01c2370c5f0921b152e24fa2b2c391143e28844b38947117a298c6ba856487730e4418f86d11bc2287c5108dd712ce251c45e8a4514c63c846ba83b88e2f09e410e8bf3112210245c28751186a0c7c00e8bb70e92309c3a78c1d0da21cbc60887c9100a200c6f08041143e28846eb81b312ce251c45e8a4514c63c841dcc82b118210542ae88d6843b21445c28751186a0c7c00e8bb70e92309c3a78c1d0da21cbc4488c1104f20ee407e851f0b5215cc10e93cf17c21f246f08d6719162864376821f199a29922d4cbb70722094c04194ab2399087613c959700360adc7828c972b321e0488184eb27964e4c10e451f970a2edc1c88c35063e309c1298c1d0da2304455f8b9f147a0ca4645959512d61f5449f893d19e24dec6898d15194a31444cd8df71bfa0d4438c924f1aea1e541f7845701462e1a1dccb85003a2edc1c88751186a0c7c3a48c2704a61d3c60e872f1122304413c802f16d234241b987c907ea0ee45cf8a3d065202342b98be087eb2edc04191cd081a27b21dcc14707ea2b7cacb437396d22e1418f8bb7184e30743688de115a6322c5108bcd147a22f42d4814682ab2fcc2048b85176e0e441298c11157e2da41d48d09012a50942e8833d1d3a187c311850d13ca27a42ae8cf118f624144bf8d6b05e6035200ec749184e1d3c60e86d10ea230d45c2872f063e214400e8faf185e1fc4867871f121e29145218a41149a283c6eb8a2b117a317477587bf049200b486d927312b61bc42058083077240e200ec749184e055413c8851170a1d3c60e875111221e7c16b8b9f0a3e020c1b9801c8a3f22443cf8279085649cc1368e251d5e42fc76781a31bb90b5e13c851f1b2a0d8c16b81ab085649cc679826d12a642fa28fd265080e436c44187870f02147c3e34407842e09b216bc2791b2a0d8c0d593b32b0e) (ReplayFast.packedGroup 6 0xd6e61a8c3d157e57cc1648dd886af11e484e41f594de26945388e570c4e16540c58604824f26d45f9800d003e30f45388cf9225a03b43cc8a77117a29cc7508095186a067c5f0809d003a307455f88cb024e2da41ab8bb708ca03fc0808b2b168e05a44ae8ee107e20da422541279196395c49c80f3168e2bfc59587db083625740fa8c310b2e049c091845086af283c0068095186a067c5f0809d003a30741d28357184e127491b84770daa28f48d186f486af30d461e95f30e621b92134c213213e2bfa0e3c59113a633146a889a10426427c896860501522fd20aac15503e103563ed824f198102560e380fd1d1a003461e8357012a2da413485d101a909a606a85e9001a30f433486a3003a30741348c270da203f440a809516d22afc6848b850e6608ec1ce835b077e28044fe89411bae33148f2954720e634bc73f88750e2230bc57f87511ad6252c6a48b9f286e33141d88b0d0aee02841538915161d0efe04a86a3001a342461e86690d7e156c04a8049170a09a461380fd003a30743a8910f1a9211c49e98a3d205d0d6e3348a0b142633145028e7f06b509a607e809516d2007460e800d187a1d1444c8c11170a01242f48269159637941d18573173e2fcc67785d1179a0d5c2ba8579003e099ca7a87271d021f242404373964e232a1adc6bf20ba0af21abc57525050af647081ff91ae54ca0e3c0fd012a379207ec57301f90556468892481fb055404a81c7095a03f20e3cb85186a0c7c0068155003a4a243a4800d08ca2edc04a8b69170a0e745f98c3d03fe15d40e38ea11b9648741f08995089507fe0068465176e02545b480832b3e25e45388575257d073e5b88f6082ab2e14006801d183a30f46138575250a08ec61a831f003e1cc436890c9012a2da455f815520ee15cc5f98ea12ae22f041ca9547210a29dc2878ad5002a17442b089c911ae228c0b081e52455055661e8c27250a08ec61a831f0e62432463d8dd714e6291437e8b2104263a1441588d70f2a42f20a3c193025f158402d89d0812b15d400e8c1d018628f45cf812f012a2cec2c38573001a007c6138b8517e6007460e800d187a2afc3a88c352ae22d2c53840c3801a02541d285ed003a03845568ad10472218406192970b5504be8c3809481fb00740068c3d179e1c7c5e393cb1bba15e48b282b71b71025607e8095003a003461e87512985044e794959881fb1d2404ac09501ab15cc5f94095976e44941d38b9f065200749e98389001a11945c28c3d012a30d444c8c1101aa15d460140d586b6481477b8c272952092486540958b5a2edc5cf8329003a307451e93d3001a119461e8b85157e205418f85851c020fbc2ba801f1d424a1495f912f240a39a45388a7304961b5407f8979086a38bc45187c918be3a12032c00d187a01945f0401d803a15cc00680950025025e1019596812b003400e874f19962264608809514f20e8c5b48b9f012e2f8406a84710af64f3c7a38d7081ab003404b819f003a1d3c44c809514f2342466592ef182230f456193531faa07ec9a8855b279e3d1c69440978ae6007204ac01d113200345db84651bca15ccb1e8b9f06522e140068c3d182200743a78ccb071202740cf8a5f179a1a341ab835b1ba6309a00ec0fd1132007407e811301aa0254371800d26f230445db8b9f0652067c5f0809d187a2fcc55f8d0314be025c57b40fd801a004c06ac095003a1d3c00685e9101a2b2c245889d29621c1c5c28c85252e29a41d485ab03fe1fea04ac01d0e9e003404a92ef07462e1406a85e9101a122c44e94b10e0e12dc94b8a690cd607fc2d540d5812a0e8c5cf800d14f22da45f9809d17c2004c44c8c1126f23c0c52f8097a79e1a345e64095801a007453c8b6917e630f456583bf17c22274608937902262e7c78193cf00cb1a34af68082803b00740068065077e4bbc0974065803a29e45b48c2717e61d3c0068c3d18224de468485d100ca17a404e81fb17c21a7c0a390df140227f45cf8e57198a119c2c8907308e2354a032c00d26f2304400e8a7916d22fcc3a7940b1a924bbc5cf81db03f62f840a38f02803b309c0068c3d176e0074b1e9041170a16145cf838904a622641948c111dee300c2ba806480531ed499e401d976e2fcc5b480f9001a30f42dd85ef113243242018c850aea2e7c7508e62801b09e4448800d012e03f40a380d5003a223c04a963d173e5034014889104f204d425a82bd15e234da0a3c61d279e04d62f4813481fb15cc04b888f001a007413c80fd2c7a00a601480d9039d00a604e80d5001a309c7d7802881fb223c61a8b85063e03545db800d184e094c448801d19960e242ee8d0900920ea41fa8edb0946170c04b800d111e0074acb823d275e193455a888681ab025c00e8891182209e40178a7916d234244478c3501aa332c1c492ef07462e145cf902717c2174c99280cd13ba565c48288bd02564b8c7be80ed08160f841f183871d5e2f3206ac09714f2003400e85551122304404b8a7916d22fcc2e8800d04f2102468493cf17c21a7c86f8a01173e33e41d185b924aa03b48fa4097911e025c60e800d184e00744488c1104f230d439883730f921f543eb80d506ce03f466585dd25de0e8c3908bcd08561d2c97d8f091e0e295c15a918d093e439c0ba8ed91bba13e43c140fd803a003406a965b184e)) (q (ReplayFast.packedGroup 6 0x274141414384b610541b640f5889606e422940218042009414740db9b16305406d8c2518462b7411783971096187400e8c090d4a1acca3a8c2901ea1e2440b8c2710de0f84a468999132a25b466291b3069903d6359850d063e08bc1cb8aaf01ea066c1f6805b1362050c4cc8a4508a23a1417c841d129d050e11783971096283c4b68e891f66163462340f5a91a38ac4cc40db98460c7c60a8add045e0e5c30e814301b625bc7178cf11056372417687890a2a1e5c6128c2710de485444483e1185252343ec841d032a378a06dc14301ea308c18f8c1515ba08bc1cb884b0c3a2abc0c8882d0b6629142388511141e38ac378819b07da211436b86d501b63094467835111562f6405e80bf1a8616aa0c8c22f072e212c30e87890a2a1e5c6138199148a2504aca886f07c246a40c84199863e08bc1cb861d1056372428a8797033230920c8caaf291a0d2c8d5819105ef09841aa88ce83331e24437921511120f8417c8c29291a0d2c3ec841d2265050e611831f182a2b741178397109618744cc899b132a25044b68e2f198a5654147882b1b920bdc61287890a2a1e5c00e8c27181221bc44483e118520d341a587d9108606645de807281eb305456e8c23045e212c30e8c2501ea050c4cc899b12da38bc6fe85371b91050e6118c25182a2b7400e80f518120c7c1cb861d1aea050c4b78e2f1056372461392151112106461441439846309460a8add003a03d46048329063e08bc425861d1a8e37f41f0819b184e21bc3c48889105a16cc6148a410a2210640a18cc51a7a378a2c1cb2b26f903d6557831f072e00746048583133638bc4cc896d0c3a08bc42580f51bfa3a1429bc3e11b1a309a07ac8170a6e212c117850d06520e5c18f8aaf141e25044b689791c561bc47d9828f05da0d446a3819b0daa036c8b589ab129e130c07a8b168b071acc229819b186d050e1cb822f028610542b7d5951a1a46e22aac32921a5150e3a6848b0bc615bca7e451f81ba326a25cc4d90c4a180225ac32f02cd12ae15b8e991db20992240ccb71d71119e0f2841d2ad111961098b2111ad09c645589be8147028c1b7426f84de09c488183091e09112601380230b3110d6b0f952a8813161c9ab86b71ade156c6c1440389722fa208ac11521c10fd640384ab1d2e3a04acb438d8ffa4cd41adcf6b2b2d06fe2e685b50b823c9489841a79bce294a0cfc0a50316059a085c90915fd025666289a122cd01ee3318e1b162101960d38200803f137c26c829b1951007644a800d8216226400e8c11001a3d1c2bd9378803b01945b485f5001a30f4608810b012a01ec5668b9f0e1a1d440cf8be1013a007460e81bf17e60a045e6868d003e4f3c09341bf80ca2da40068c3d0216025403d8acd173e067c04e801d20123474a548637176d049e2e6836906b62af484f8a991aaa150c5354065801a3044085809500f62b345cf8be100ca4f3c7a390de80f7042c44c809517c200340fd801f02161d440cf809d003a307461e8c11279e3d1c0938bf324fe06fc5cf836907ea01ec69780ed081633cc23241bf812a2f84093927f17e607ec0068c111e8e4f3c00f801d183a309c368810b0ea2067c04e8c3d067a2e1451e873313ae11dc0df8ee106d20fd45db807b1a5e0e948d741bf98222f8404e8abf16d23ee406689f913a6371c6528d510932404c4c94127970a0e3419e809503f600346088f47279e2f8400e8c1d184e1b440cf809d187a4eec093895d13f23a0c5388b69185e21e423283a52145049e00e8c1d071a08bc6138733012a07ec0068c111e8e4f3c5f0801f033e027461e8abf024e274c4ec8cc5194a268463a926910f2181481781bf08ee264a1c6c5dd02161d445cf8d491a9a3792093c10b0ea202547dc83292cb62eda085c00d113a02540068127186a067c04e801d183a2e1408591a3173e100c5db838d0652102461390c90da23372204cbb7001a02540cf8c3d08ca374a201c1271b5a0254006810b173e007460e8a3d186a468c5c28be1024e15ec00f86a3033e027461e8abf184e43241498d13168a53145728b4d08ee16f462942938da228645218a6f0b0654bc43a867911ae3a1418f89c90525049e04a81270d1a003404e810b27d50fd653a8a0514e202545f0809d06b61aec2fa8eed16d10da64f08cf9199a29c42c8859508ee31121adca710b3a29d2093c00d187a3a845f9809517c2027400e8c1d157e0d6c5388a6f024e283c1b48c27170a042c51e8b9f07a340bc2c58c5286d3003461e8ea117e60d6c538809517c2049c2e78b69128248dc5cf8749001a30f404a8c35033e2f8404e801d183a2afc5c28a3d18260e5c5db9595074a09242a3435b801a007c61e8095033e00746aa8eef157a21e45db8bcd0f9243243f8840b161a1d2408583bf23fe12841e8809b1db205e41ec4127986a003400e8c3d14e229cc67c8e2f0f32049c3ec8533170a468c7bc4127803a307404a809d17c22fcc006801f14e2395c1ab819f187a3a840fa8cf90f3212445398e2f141e30d455f812711521e5c18e835b184e1d241b4849d136627241df8829192615821dfc7c90e490da6507809517c2027400e83691839049e00e8c1d012a02745f08bf3001a007c5388e5706ae067c61e8ea103ea33e43cc8a731c5e283c61a89b5024e1e5c1ad849d06d311dc36a91a30ddd) (q (ReplayFast.packedGroup 6 0xaae32782aa87b7312c43492d883ab3a6485f81d503462922191c55728ca1a72017c02f18010c4eacb8267056e3b5c6a24305855e39d2176c1a123010a0636a8ba0839b0e8467b961f2301066e117959482a3351432b83de80df0ad41578827008213ac279806e827f105c57f413d87ae0f7c1fd8952826f0c14184919b07ae195c1c3411d862e06e207ec00d187100fe24594b10e8600fc40680fd0a8a16ac4ed8c3881fb03f424594b10e861c1c1408ff50e5212442b985cb0bd2178c2f5945d1b362ed45f88d81173a2d9c2da832901f227a44bf8c7308160f6c1908bca81fb2034176803f0e860a0407e8049023a17a41d7411d891652c43a185450b564a5c26340fd807e122c3a18b3b0bd6151461c403f891652c43a1870705023fd49138edf1a6e167c08e803f01fa037ca1e8ffd1d2e36ca07ec7431a6e122ca58870705023fd4913859f023a00fc1768edf0092134c8ee80fd112a0eba07ec0fd1871047624587b51062037ca7e403f8b3e122ca5887430e0e0a047fa92270f9229a42b98d37023a39c43dd819b00924154894803f07be22349d28bb518762fc45b38151179504762cf87430916047426380490282410461c411d8e860a0469b8c3911222a1408e83a9028204fc09b85491ff904762cf848b29621d0c38382811fea489c76f85730aea15e469b8811189a19ac35080e5096e04f4321403f8b3e122ca5887430e0e0a047fa92271dbe34dc01f811d09a601247388c38823b07340e9830b14d2357c08e83dd208610da176c743207e151a140c48b1cb109d63c2878128ca15447df41b980f24cca057cbb5010b2edc14081b9175e2dbc1768bad176e224c5d9801d175621c41898ba9274e29c46eb952f14ee22f453a8a05292e02140578b5315260c8c30e8e77057e09d49718f7d1de60a6420e894f07de2e22191c1b9176e224c5d9801d175621c41898ba9274e29dc45e8a731c5e2ebc3e98b6f05da2eb439980af16a636d48a88f7c862715d404242ed976e0214057804905b700744499026810b02145db821d91262872042cbad03722e945db8893015e2d4c00e8bab0ba607ec0428ba903de087414c9083050322245dc421d815e2bf40dc8baf0da22dbc5d28bb711262ecc39a8b53003a2eac2e981fb010a2a4c5c4959d045e14aa0dcccaf015e1d240dc8ccb0752007410e41b9803a53bc3f78bb703720b6c5d38ba5175602bc5a9827505321a345c480851e0509d65dc8b6f015e09d45a941b9976e2ee43f782db17562dbc0578b5303720a6413acba310ba169c9b78ee8837302bc0cdc3a9159502be057819b171102be057824d176d066e0cd8851015e2a140cd81b9176d066e05785ed0336215a0dcc85116de2eb4117833d0646224c5d9831f11122ee444a8bab224602bc2f68e3b175e06649d38575005d066636887d30e6e29c45398a0f1282375c71786f5051e296c415847100863a4a057c199175a2e945db8893176600745d5809d152622245dc80af175e07ec7ed87d30da22ea4042949710b64e9c5388a6f14e629dc5b78a0f1cae375c4a689a51c5e22f418f90771f1643fc37a85991d0e296c30286011f6a20ac3cb80a504ea14cc22e818d158d02be0578e3a83334104057cbb7111202ba093c47908ee344c6298ae50b7902be5d281b9175200740428bb711262ecc5b7831f074e2e241c48bab013a04845498bb9292e216c2fa817f175a08bc39b828103320ec488580af07da0fbc093835105da162c23c88cb0986241c49f8945134a2814302863902cd0bb65d28bb7112600741c483a703722ee4a4b817f175a143436b8121175202142fa809d17662dbc18f8b89045e0a040cc80af07c20bb439b831326f914361c483a717122ee45b78ba5176e224c00e81b9292e05fc5d6822f03320274549808517522ecc39b81210bea0c7c14080af07da0fbc093835107c2442c1768c3106262d3437a86d50b790c4e5d48bb910b62e9400e9497010a2eac04e8a0b1426268466c86051cd6054c5d3952b2b2d049e885832d068a30c42cc8cd51e2102be5c48b6f174a2edc449817f175a08bc04e910b17720bb442d8bb3003a2eac2c7834b065a0c4c9d38b0d0e1a1d240578127094e2e9a189c737045e29c45378a0f23a638ac4d28b4d0f2e0aea0cccba5003a06e4a4b808516de0e245db809d12d233140cc428197122e8c2d3915d22e906e600e83a705022e220cdcbb70aea066c1d38b8916de224c4448bb9175a0bb45d98895292e06e418987c90fa62ebc39383b90f010c4e44a85ed11260e9c5c48b6f11122ee45d682ed292e06e45d48bb30e6e08bc1c4850d07c221ac2b9903714e225b48e98313069514364448bb9074e2e245b78893175a0bb4181c86f060615e2176cbb3176236bc2e341b990d20e9c19185ed11121eb42b985790372160452f8ba2833717b47868889195e066a140c09d04f21a345dc8281174506e6449801d1756215c44483a7171206e403e802e83732e9c5d78bb316de1cd45dc87d315264e9c5e18a710f12066c5d6822f0b362d2a0cdcd37002506665d48bab10e2224c5d993a712de33c43a4870d10b604840cc8ba502fe17d45d69595024e092465a8ba683332ea45d5887111262ecc9d381991ea22eb20ccc89317662ea45d58871274e216caca82490ae61c9c3e4816e832b217c4ae8b028323) (ReplayFast.packedGroup 6 0x33d4123413d801a224c61187f105c2308209cc0db001a0a64073802f10b6224c18d81391eb655441918a6f1a2629cc7178a2b134a0634101801d002a161c09e8b6d17022ae45bd8a8b16f22b945bf878b1b7a163c1228dd0827329cc7178a6f14560054155829910de04e43d7869486470fec1e78953070d0c6e5869370827b036c0068299027a54ac7ad9550827b003414c8893003a00bc073885b0fe24dc42e18a6f14e629dc5158e2f117a04e41f083fb027a0f7c2058feb1dba0e5c7c28a52827b00542b985b282734dac00a82ab112621bc683813881b7003414c8893003a00bc073885b002a0924133821b1f2e15cc09e818d031e2c3413a8a6f14e61e2463689a51c5e3a64a95837d06ee054c302860b09aa1e1c3e480db0dca4f4460c40db972e036c5be418f831a003444980e710b61fc49b8937526da37045398dd91c5e464a0c6c00d11262b7460c8c150e6a2dea09ec015001a15cc13382ab026904de0168600813347ac8d04015801a224c14c801d002a026409b88890026170a09bc0151126007404c8299026e08748bb4137826e005409e8893003a02647d782990d1a00bc04e861f031a22240738f0f10ea063c191812106360ef4b0b432394ea281430f80e7013a4d5c6b7831b80262b843338b94831b005434688890b76039a09ec68d003a0a64449802f17ba294c5cd8c0d0c5e4f1a00ac68d026e007414c8893005e063409e80152cb622240738f0f06362f745298b9b181a32c45f7431b80924d5c19183cd15362f645e8831b14e255c21e6c61f079a403c3e98960879b216c43a8d2702f10c8e42d8c0717262f54553923916f230247d38c7f18a60a4a0bcc4090c3e35ba00ac13d0d1a04dc00e8299005e3894191888901ce3c3c34b885b20e24d5c0bc87c9079a03b400a94e317ce19345e843cd803a04f434681371c4a0c8c444869720e205e43ff804911260e041c3872310a614820bcd1ff0e4a026c250817901720f640ee83fb04010dc642d8a0113fa33e46628eb91d5621d2191c13d0852109c7ac41618902447209ec7490d1a04dc712813d10a247d2084c10917b904f634681371c4a0584428868d027a0dfc15a826c82c31a34017888901ce216c09b801d1e1e389405c845501da224c0c6872f0eaa0a6404e840b0852109c9a7924d008229c45378a7314ee00f42978a0f19f226947178a7f06e21f4c18d832302c2181430590630c4e29749fc84e3178626ec62f4161813a0c6c19187d30a5e102c42d875502a6112414883cd02c2180430e8a5d10de1e245e14449ab4231b41ee43719812533c5ec41619bae027418d816106472dec5bc8ae116e9058618f90771b6a142427189c3137a00240b08aff04a224a218dcb73171a2f5c5e8822f1695063609b82990d1a38943b287a710a21d048c18383017211bc234814e826f22241b885ad003a0a64449868d005e02746d681371f5e02649b5888901ce170c3319597040645dc30f818f10ea29c45378a7314ee395c6eb895d134a38bc45e84491d7a181430080ad031a2b74699853908ba1c4a0c6cb95182e2dec36383970e6a0c6c0c6859c826f17746d6801d0532224c3468323112612dcacb926329ea04dc444881286471ebc63682472b2e15f415b95511d3253d4873837d0946172419184cc8c872c8413445bb801a0a6400e802f0b0e16ec83887491b5a3c3c321464d971e297486f4643801a224c3f8801d0092170c80284098c3e161c9ab809d157a29c453a8e5719f228142c884710811170e6068c071726302c2e38b788b77224c0bf418f801a224c3f8801d18122e5c61086630c3e437c5b08a79001a224c6118c150b8e2df20c2c33d00fe00bc2d68a2b134a4dac44987f11f5e00742dd802d109616840c2876b1e821e343ba878f0c1618040c788cb120e190c2e186b10d8e239c5bd46438e6a2ae22e1ce4109322bcc14f82ef02ce317471e901a8b7701fc01785ad26d6224c3f88faf003a269c194832d065e22242cf8f0f26e229c467c85bb0b9600542da84970a6e229c20d831711ea112c1cc81028b7716b403f801d1f5e4dac4d3832906560ed44448f0f1126167c9b88a711bae0cb451587f10b76190c22585c308160fec68383d9034a21ba321cfaf07120e5c42b872f2a8e1c540f982ef16f632545bf45c39f5e01fc9b589a70652021419583b51112167c2d6801d1e1e224c9b88a711bae0cb42dd85c3089616cc20d853714b6301c9fc866717ad17be0f4841d0899170e444859f26d6224c3f88faf00fe16ec225840b083604f429b8ed1070d16ee18b831f0a6e296c5bd45b3a6d601fc00e88891e1e224c7d7859f26e229bc5158a731c5e16ec14c857902724b4410d83cd06fe214c1d285b3271504e644987f11f5e01fc437878902720a443b68c2b1172308209cc13907ad16ee15585788b6703942bc45a9968e0e2c2298e3107da32322cfc0e71875167626f84d91951166e10f8d728aa353a43c287812aee15446a2458f8fa240522c2c3ef069d12fe1f092d108a614040f688ca829312fc0a445818706495c8fa45499152484229bcb0f065e269a051c0a7014514ae1d0800b1fc64fb2288c74313f61b1205bc57d016d14361d0842b1fc634c44a9838089e7458c30c84771685134e076832084e309c427044c7865e22aa261cae7249d12deacb82b72b41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c9ac416f8022020c00e8b9307c62d745bc800d1126294c0b7808502fe16843a08955111242547b6913482ff007400680110106222452f416f8bda004404183a519c622242d08a5e80631b640f785d10cbe0f8c7be80311332266c4ce8cf91bae38bc50290851e9e42cc82e868a81b7004404192e3082604d206cc0110106021419891071ec23f14840405d84c600e2009c5e90025005610c8dee802304e402e832300221fc40d180d901b6373437180151f5e021456e801d02de433c14c90250652212c66e81d3170105be06c80db15ba00443f881a31b9a00540b78faf010a11640bf8bef0d4e2e0452994dd1bc2174407c8279005e510c50f417f801a004406d81a3002a02146b38a8b16fe161c3718faf00fe0a640178b6d157205fa0d1c13501b2036c0088c210646308c00a8085083249245be41858bd21d3c0ed40db81b604d609c859e81b7036400a816f00223ebc04288710832003400e889300fe0a649a78f0f14e2395c4bc8cf9026a2fac4d681850b26036c7588ea4830b003414c801100fe224c06c8015010a0ca4644413582de03640088faf003a00540428419001a224c9a78a711bae0a6403f91e90fe2175c00a8085001a00740e4816f01b200447d7841911264d3c53789a500fe21c4787802f0762068c30e818502de036409a8c14830b0ec400a808500223ebc006807f005e03640b7801d0832224c9a78a6f134a21c478781c90346187419487f1030a075409a8c1683ab15a414141c98532004403f889301b2005464441858532004403f889301b200546448789002201fc017816f01b23ebc00a80850832224c9a78a77117a29bc4d28a7112f20a648f488711e1e0ec46bc918503460a2430e886f07c204d40c2417f86521b2a084c9a50b3a180206cc1c901b205fc3c4831b00223ebc00a80850762003400e889300fe21bc3f89025005e187444485c301ce198c43a8a6f134a068a06cc749002205fc0e4800d01b20054042888901ce3ebc44987f100fe00bc00e831b0b86198c43a8a77117a0f842b98109007a44941c4841908961b1c18f81d38f162dfa0bfc17f039300fc06c417f86460034444817e83471804016817082ff05bc00a801d0022003403f8f0f1f5e1fc4073887514e638bc18d8085021200f4b0883290832039c00887f1063603647d78015010a2b2c3a483891982092421c9345010e15b42bc8c6b1b9505be2b980d8827b2d3ca128b74822733e40894109802a02140f3888901ce004444987f100fe3ebc0b78a7112f23cbc5718329229229dc45e8a6f145633e44b6802f1192100c0848113a84a25743698b6282130ca47bb8bed17de2d6464a8d9f0832467c664842305de318a06cc00d1112017602e800d1126005404280e700221fc414c868d005e02747d783b1083221dc53880d90c3e198c0b88b6d00263faa06cc68d001a224c14c801d1cae0424507801102fe522a02ec011001a224c14c81390fe2004c8bb4011803a003406c959700220a64449805d0d1a00bc00a8085022604f430e886f07c22224073885b083235548f48a77117a4354225831f16f2187c5b9413d911204f4089805d0d1a00bc04e8015010a0ec4073817190b60ca41c58d551cd23b846ef8a7114de0a24107896d134a181430080a9037a1184455890b033e16140b3413d822601743468299112600bc04e8755002a02141d88b8d171e2e4c5cd85cd1112039c2a0885b154205847a2863d14de29d40fa80ff08ae269450289c082270174346850681b71c34017809d01ce044c42d952714de3bc2008c88918da0054008877919d1004606c8c6d1896565c44487a70532224c02e868d002a00440458f29027a11b2008c86718961e9c63680d900ba036c15a801102e2068c1ec80b50441068e444829911261a3400a9597027b1154073802f013a021409e81130652484c5c68b8f17262e5c5708b9a827b12848b841139e1e00bc073885b010a164c778935703ce29c472b88ff12f233e4328902317d645242dc901115d1036e02e868d2b3211bc3c340d980ba1a3400a801b056e03646368c4b1d3254ac0b8888901b6044a06cc05d0d1a389414c802f002a021493187c91112039c42d80d90cc62e4c19484190716374c9568cc081b30174346802f056e2224073885b23de1354ad092631c4a224c5868a6f134a182c0a990bf27524c7418588130bba339202ec01501b2074c3e485730aea00bc2bc8e99217e068c0a9805d001a222462580e71f2e47bc42d816f09aa4184537405d81b215e485f85751d32068c52481c900ba07542f288950d9e04f48f585250a3247ba09ed0bf1d32068c09e43778aae152c3674265aba616e20e9c0d91e0a15e206cc57904ca0f4c2ba85771f0e01a479c81d3002a036cacc84cd1e52223c44480d884cb15d418d8579056e54ac02e837704ca47bc93193a92b42146c28c93af1db2224c4099087091e091a1bbc5792a5631b400640d9a7961b9c06c405d856e017456b43239126003218dc2990019036e7ba918e802b00542ba80da82a301fc006413d9bba12aa06dc0db0273222400640db802a15e400680150556036c2b9803f0269036e00a800d02721a6406d88930e92472421c84270ada0544a42413981b6005400682ab0532224c00e80e7005e0ec412387f10b86198c09c8c15027a2df2123d5511eb6) (ReplayFast.packedGroup 6 0x2dcca11958080f705e4009805303f601f406c800d02de02140088083005e218c04e813500f6174c5b08b5f2c662d3c3688f3680f7004c02981fb005e05e403e80d9001a05bc04e81350c3e004404180850662218c44480e70b4e198c0b4807b10f232e45388a751cae25e4502859519ce164443d8f61036e1b24051812308b62b9c5b0417980fa2bf406cc01300a607ec03e800d01b205bc0fd8e2514f905be008874f0375036603e805300260e8c00680111c0622242c08117035e02c2029c07d002600442f480490ae6061406c83a31a9202043a88acf042e086c13183631b2a038c634805319e6046ca32888905ad0366006807d15fa15cc009801d0022020c449888901ce169c42e934f1bb603620b5d0431ee901f609c807c829707b4704407dac7a0e9c009801102de052c03e800d049a044c7128c4b230654e49da90da8297003400885a7010a004c0b7808301ce217400e83a7026a224c0b5824d007a4d3c0fd8a7114ea00bc7878e57140a05a40bc86fb0b9a187c7a285950d7603b405e81df0bea052a0b7c0110106039c42e801d074e004c09a8d3f0646227404285a7007a093419881fb005e198c7748a6f130a26940898c4b02f2187c30084d502de1e120bcd05f17b105be14892651b0a0f0a089c0dd2061004e009800d11260074a894013801a004c1e440f98eda06d43b5401380262dd409a800d11262fbc00e8011010621c420980f9074648dc5ac8ea903064b8c0178f0f133a28142bc8bd114ba379a07cc013001a2dd48a1813511262fbc0088083010a0e44209887125c626644ca8979198a21ec62482490f92447a009c00d0226224c0b7874101f22224009416f8b5a044c00e923726ae224c0b7802f013a04d42628011010605e45ee88fb0c3e02140d383a31d520fa45004179822648dc0b7802f026a0044041817916ae222407390f916e505e63a49237034601240bc41a382de00bc09a861f0b5a044c00e923726ae13145af8de706e20f220bcc16f005e16b4089801d246e4d5c04e83c9026a187c3a484c50b5a00741b483710b1205e207cc89310ae222407c416fa46e044c13c8acd01f2039c00e8135098a16b40088083030636c40b78a7119f23d5a0b7ca75140a29bc4c28a7119f225e472b85ad022600749ab827901ce17e404e8135098a004404180852cd617042dc918b23624654006816901fe0a0403f8b5f0e820a2a07cc0e7003a027409a84c50b5a00440418389074e0e8c9ab80850b4e36c419881cf14e229d453b82891d4a03e40808e5712f233e450288bd0b6a294c5a7915502d246c4962913508be0f9431841138aea044c191816f0e822554006416f82de02140089237026a16b4041800d1112039c2d388bb14e225e40fb802f02de021409a8011010622ec5388cf9284a29dc45e8979246e16b43a48afd24820f520b7d2370b5a12b2089d237005e04d40b785d116c62d3c1918acb007e294c1d18b5f022602120b7c5ad095a05bc0178135098a16b400e80110106021407c8b63064623ec0068eff152a2d3c089c01101060cc443188150f161fc47428a4514860724089416f8b5a12b40178135216627a44bf80110106021457e8320826b003444481db03460e8c042801d06460044041816f024204d45f392e112f229c44be896701f238a4073885d162231249a78f0f10a215d41df93571af9068e00e8135064630345bc801101062e4c09c80e702fe304452f9099181202742d081eb00fe3c3a09ac00d03ca04d400e8323181a2de4008808303462e4a0f2c16f024204d400e8b9316f20c8c6068011010607940739075133225b42b98c8683cb076c0b78121026a0ea40f0c11507ea0d6c4434135826a076c1d1801d02de2de41ce8323181a02140088083066221740f08e291ba5078660492ad1d15076e00e923b003a04e407381db0022020c209885d02de2de4090881503ca387443c934f0f923c3c0f0899920ea2e4c3a48acb0e4e495c98f41e183b6007409c80e70022020c42e841317ce079443c8f0f16f207846038815269e05bc090896d12f22b049708b930aea35fa0f2c1e1003a48e45bc8011010604e4073831f180e076c5f3841302de0e740908a7114ee25044b68979117a2b04970844b17260f848108d95043e0a1c1248cab1e162b3ca3841e18272039c00e81db17ce0044041841310ba05bc5bc839d154e1b8c0f08c09064630347d3934f063e1cd45388a7314ee375c71788bd241220ac22881932432143c0f283490db2551c18a41e1803a48ec6718139102a004a0edce030022020c00e813901ce104c42e816f16f20e745538c0703b63024399823b064630347d3831f1c3a29c45398a771bae38bc45e8a5b241220ac228819318be14cc0f288d683b705bc090917281032b4404091f4839300b4aad416f801a222400e81c902de075604e81d380220eda0e4c01d16ba48dc0e44155933229c40c9845119fe084c0aa41c982de003410e801d02de2f540fd802f0022020c431800d1126294c5bc8c090e6a2d741d3809d063e2a9c60388890da2039cb0284130fa63874924823b1a7e29c45378a7517ce3c3c6eb895d134a2f041ca8da10dca421483b95470672143c3cb80ed165e2c4c5878ac703c2244a0b7c00d003a2d74126801d16f200344498a530022020c5c9816f034730241e4817fa0ea)) (q (ReplayFast.packedGroup 6 0xb0617382c0824f212416440558ce60da2013c027024d014602a805080030cb400043958e6a0e521fac54f07e904b62e7812c89f301ac95a403ba4c600ea25cc85f09710f4e40383d289ef17e432940178bf2005a27ac5f9149100662fc801889e317e471244ed8bf213f2274c5f909f113362fc84fe82fb17e434b402f82fa00ba262c60d005d12b6320802e8957184c017417782ee00ba0bdc17b005d12a630a802e89271844017448f8c1e00ba240c63b005d11d6276802e88db18fc01744698d0600ba232c67f005d117e31a802e88b713d401744598d1200ba224c4e9005d10ee27b802e887313c40174429a63e00ba213c57b005d071e33981c688470e4463041bf8c3e06fa011c0230aa50b061608a3085931cc44a642298d6a5382093c84d024d014602882c88043008451240f990be03e2000c001045110264ba8fe884d3216c1344403804e311a170c7cd05c10fd62f894b287e7216c32143e990b6119213cc2790a190f562858eb2871b04541c643d3811612a21e7c0230b790f361d086cc8793240456a421390b6084a1dfc02708e90ef60138c30876f01ac1f94209804e2daa012c02504110ebe426910a875b17ac3234309861239321d5c7f7253d0ea642f87de874f1d0c97443a590962b9209bc83b026d01be15b806e87471fd4917438b956215e21c2c0d50b3d0df630d802e86e3068c04181c90e6a0a021b1c85d10f10d6e1f19452801b003444d4323801a517218dc00d28ad0c560068e5c861700346c042db801a1c6a025c00d00950b6600688b485af00348354299801a2642144c00d287d0a0600692b884ef00348f0424d801a55ea110c00d27ad0876006909a83f700349f241f7801a4f0a0f5c00d291d079e00683aa83cb00349d241db801a2c020ebc00d15e907560068d6083a700341d641cf801a0eba0e4c00d170506ee0068aba836b003444f41af801a17da0d3c00d1859068e0068c32831f0034450418d801a2fc20c2c00d187d060e0068bde82f300345ce4173801a2d9a0b7c00d183505460068752827b00346204139977a427c46b4135a13e2fd2091c5b90156406c4af89a30c09046e006838481d3040c24b88ad11f1039e2518e97070d036e0068c0e81b343844428eb481ab0034a18408589aa181a041c00d184902065078df680ff003416c407b88d21c22029cd312c3e48b201ec32f0b3900ee3c0806f0efd007642d860a8027003455d8bcb185a05940ae859c80230cc48828320801b0204009801100f645740428323026a020c09c80e70b4e036442e800d00a62f2455c803d098a22ec1c8831f01aa42645398a770d0e2a3c5ca8e2f117a1cdc89a819307ca253c71a8c60801b0044041813901ce217406d801300f60c8c006803f0075003606d808100f60c8c009801d0022020c006807f005e03a472f407f82e601fa074c01101060f8c009807b010a435409c80d9005a039c42e80810b4e457409a8663140e3bdc7349099131229c45378a77051202a45ba816319f226144d288bd078618046b691a904161ac45f1849281b7027409c80d9802600740e94081827215cc008801d0026020c04e8a5e80f7004c00e8011010601ec2c3809d0272297a03dc0810ae601ea040c3230026004409c8cce80f70034444801d0026075409c807b01020c8c01e8b3b00260074008808301ce297c53c801101062174191801d08264d3c5398e2f14de26945388dd712da00b43978013026a2f2455c9233098a0c7c84c87d3104a2a3c5ca8fb5210a41dc3cb80b1018715d401740b1965e182a040c04900f604e40c280538022004c073813500a6020a03dc13901ce004c09a8011010641c401f805380a62e3c5ac8b7519de2fa2029c0110106039c42e801d0646004c09a84c514be2ae413b8b31213221e49b78b5080270c8c03d8013049a030a009c07b00260e9c820805326d600f47d78135003a0044041809d03f600bc040800d1112039c3318169010a34fc0c79371049229c465590db19f203b420590010ce9020600981fb005e01ec1d3904100a61fc401e81350022020c5f08bd713e62dcc44480e70cc6358a03ec279005d01ee191804900f6003416d8a1c80f7004c03d8b6100263054006801316fa014c610813511261fc461180d9222101ee009805326d63ebc09a801101060204017807d0b0e187c04e800d11261fc403d83a30b020634058820324ae436c567840b03ae2224665843b01ce0b9433180e923f229c453783391c92283c4d28a7f0c0a18040b1845d0a72345a03dc081005e01f42c3809d00a63ebc042801326d600440418331108e25fc4af896712b231ec4ad8a0b12ba291400688930fe204d4024818d00f656c499d930d21ca04f43c588230dde12442ee8e908103014c0a8407d80fa036c2f48d490e5e1d4409c80530fe20e8c009936b1f5e04d400880e70cc603a45388dd70e2a092465590db03ae15cc08d808081b7014c09a8bdb16ae2f5c5b9800d11261fc45ee878b1d0a03666f880da80fb004404180850662014c7d7813500fa2a2c5bd8b7f06461fc45c0878b001a1b2c3c580530fe202140088083081a15a41e4407d810a0044041840d15fa004404180850662014c0098c7112f631ec006807ba6d6224c3f8818d1bc1014e00981350022020c03e805301b20034449817900f62f645ab8bdd28e6) (ReplayFast.packedGroup 6 0xbd6371800103ee069c29f859f10b2149436980db0e1a0dcc33182f50e8e129c77a8cdf0f9208848fc42f581b6187c2cf86630dc607dc2c388590f261b4c0dd818d030a330c132895d134e256c42394f113de29c44f089d30dda180430281230b2a1d6c3b08b39037a062c43f891705ea318a1b9c6e3000207dc2c381a70a7e167c42c87930f221b4c06d81bb084e0634185818512ba28045388e7f232a0dcc43a4557839e0dfa2a5c17910b206ec43b8cff083e1f941f588cb0aa6548a20fc859177a2c9c43b403d8a7e167c06d803d06160d4e3318426807b1e240d387910f261b8c07e853f000200f40fb86d306a50d6e30f91c11bcd0d4e2cf841310b22574538836285d71d1c66f40d3815e107c1d8835b1dd100f60d380d30b3e003419b83390dc607dc0d386d301b606ec70e803d14ea281405882ea864b18ac84942eb8b3e104c04181a710b207fe213858701b606ec0c681851aba465424b8ca881a70cac0bc83b105b61b8c0fb85870b3e1b4c06d81bb007a034c5388a7514ee33e450288bd016207fc1d08427085206340c282672a3216e20ffc59f02e6379c30e886f07c23fcc1ce81c881a73bbc058c427061500f6331861f140e150453740018306030c07e8183034e14fc2cf87930f22036c3c4866301620bac069841b10fa29d45028353007a152c17280410b3e198c20d887d14de26940c18353026e29dc45e8a71076a069c42c86d302e600042b6898f07ee498473b82d50f8100060b98137076a060c0d381bb000100f606d859f0cc6106c43e8a6f134a04dc53b88bd14ea281453883b50306216436981bb0aae05cc19280018aea05e42a7896d0da6000466488b1121a00f40ff457587ee2e2a192c1730306167c794856d131e0fdc930832523f515b605786630c6e05e22abc0db0a9704840f786bb096b15cc0eb43538b3e198c20d887d14de269453883b5034e216437181bb0c3a188c4c788b102f20c6c48686230da607fc691803d807a25720ffc0750c1612d44ae40d385d61b8c07e818301620ed406d853f0b3e198c0d388590f261e4436981bb0f1207fc26e887514e229bc4b68a2b0eea152c30e862310de263c45888d307c205e418d88ef12a20a8c001832d040e0d341a9839901a5152e0d384dd0cc62164475887483ff0bac0ff818287d707b40f48c8c83ff03f405883b501b614fc2cf8663034e21643c987910f161e242a5855703da07fc20e88b313a2036c2cf85631a5107fe06d81ed0b3e198c43e8a6f14ea269450286bd03fe036c2cf866307d5155e3c4854b0cc606ec4548aff083a21f453a8a051665152e33181bb0c3a188c437898f11520f8457f841d03d221f42a9899e85d7060c06d853f0b3e198c0d387930f221e2c3ad82eb0a9600744d28a6f223a151a2a5c75b0b3e1f9406d866310b206ec20e8b271196188c0f68607134a27fc53782bd0d790bae0d3875b0a7e167c3f287e301fa060c05883b501b6198c42c87930f221e2c0dd81530a96102c20e8cf7164e05e42a989631196188c0f683ef031618044f789f512da22f46e282ea8a97036c2cf86630f1221e45378a77134a22f42a58cad131d152e0dd81790a96154e0bc854f872e07222a5c663199222a457f85ef20f61802058c0db0a7e167c0588a6f140d0f1e1e183cb0d22153a058c53f0b3e104c1d880db0cc603f40d388590f261b4c3c48985134a02c40168761078e18142a18013240a080cacb818c878f18742fd886f07c20f1a058c53f0b3e036c33181bb034e1e443c98553145626941d886e301fa216429286d30f121dd4300829f0542187431180b10c1621bc454845502c62bfc2a5852f001613347964553934a198c3f187e50eb6155c31185528aaf21643f187e50eb6181c0b1815d1919154e00e88a90a9f058c57f454b8b3e0ed420986d30dc605e418d832b240a151e2b9818c8a7f1b8c06a8524825314fc59781291369150e1da83370025150642f89a509d6137c3004521892e11dc47644eb934a269c3028337165d080606a820108621492219c0c1077910c6043808b100a3e0a100c0d5012605e407e87890a4a005e2b9888d00fa10c44018f75110646d443681170702101c13681cd0036086c3c284e900d2080400b816a8863438444392fb1d2e5684acb877f131a0ab4275806d283254d2049c09301fa148444581a703463a5c403843308621e2c96b816e8a4303f40498521111614960d381a30f1605ba290c1790a420e8443694bf07024bfc96b452181fa05e43c48115111a3bfc0c2809d234e122423895350c3a05cc0c1830b01b60e362c889d51bcd063e6fd8dc283032b3c05c8382822b045486c9247262e0102049c1790f121ff406a8521011e10ac01d8cf7031d023e3fe87810302035403e818f071a11bc2928e97011e13a404991be8a4b1ff43c081810a9e4c2427590c724b654d42bc80671ab1148644680fc8a33027401f831a89fb188427e450d8e86129c93e95968a17126c4da89b9114e4e8c45940298a860eb40144507ab2e12dc2168e9889ff29a438444fd8c462d1a160c85f1bfe36ac50c8dd71a2626945158a450de21dac64a83a91f6a2094540820705810e4637086df199a26942ca859109721814052820886d302bc1c881c8860f099c2a342e7904a143c41542c9a4de0c1c89f41c790b6071a0dfc65f037d))) (q (q (ReplayFast.packedGroup 6 0xf3416d43d58b3e211441f8843034e102c110841b083a3e04088913f071207241c3817904923fd4196832f20da020c00683d513a624f42c88425050d0f566628ca5145249a4685877508ba012a1e0c83f01b6143c2898591199a27fc1a986b6873f0a4496883d683ef167c06d839f03ee06ec3ce820d146a28e40f6841f138e29d4502875e8283167c06d81bb06560cbc0da8815028208345388e571aad0e7e2cf80db0376102c20982210836107489f817903ee0cbc196884510861e741068a351aae25244518b2711ae274c15184db14521dd208ac0db00fa187c0198587107e210c000816f034e1e2407e839f02f20cac194832d065e0ed4057842b0222222c08a83870392068c04182490f1e1e3439a837100fe28644f78ccd1aae16540118590873f082c16d8331874203aa105c07d131e15f410580dd01ae13dc293947684170fdc36240338242211441f8843000205bc06d8789031a0c2c07e820b02f20f542cf807d0c3e00cc72b8cf90b2216e409184710a26425c0769477066202bc199820886630e8404991f4806701f430f81790242210c0d381bb133227bc50086050c02465431c80ad0eb61d8426f84dd00660ed416d854306620cdc1e080930596486402588a70106249c4c08251073d00ce05681bb07620fdc0b38279121600cc05743d58242082c0bc800101fa0c2c0c6884302de036c0d3878907aa29c46818eef24ee21d405783b503460034295898f0e7e1baa1eac87101fa0c2c0c68121107e210c06d878919f216e40558493131e0f5430e8a8d13fa14f409a449390e203f40b782db0a5607dc0b7822703450f5667c85b50a66395c4c7861d036a164440a909707a9082e00080fd0616063441f884302de036c0d381bb0f12470c10589c90732068c445859f0806124c25a8a7119f216d42998562896b2ef484f82bc89270ca4197832b076a222c2cf81350616036c35b861d10de115611392d0826b06344218a0113fa33e46628cfd153204d2201c50f0a2a144c54689d51cd50e663c7878d1195082e194830b031a036c8e1832f065a03f44218001034e06ec451820b07da0b2c3c781a30732222c2cf439987322654201841d03d2113a201c8f302062c9c7b790008733331467e813884170cbc196830b031a20fc06d81bb041601f42cf81f7041a143c28a8fe113aa2a32106c05b14761e72105c83f1086187c2ce860113de395c67c90970b2107de40a81b4826b210c0c6830b026a16e20cec86f01f90516397873f0ad9017e2568429262a48b201ec4b505110066421866323be21d2000c20b007a00040d3853f0b3e2164371852501fa1e4c3c886d301b606ec02f801906520cb4197814114e229bc53b8e5712da33e451588bd028a0d141a080cf019a0f3c2f7844b1162234c4658b2711f225440818c9f20021dd40c684df084d051637181f70b0e036c0a2861f0c560ef42cb816d884e06120a2c6e303ee1664376854f0805050619e88590376391c5de8cff10f2107c1cc87e507d6198c46589091616152c06783ef02da06744cb40198f12069c3c887930dc603f4292853f000200f4105805f0b0e0ed42cf8179131e00641069181283205048f99315016905068c080bd0f12263c30e83f70b0e216437180db074205140a080af03920ccc19a8455003615c42498a711a5e34942c0c4270319124e37181f70b0e395c6eb85950b3206143748f7b01061d1c5284455817a1b8c0fb858701b606ec06b8455114e0e645388e570af616521ccc8591c8e1f941cc420d876a05e41fb85870dc6021c2c281a5041a090c03584f7092508360d284f50472042e236806c803300f41da86e301fa1e244c7861d07ee069c3c887930a4a14fc000820b00be161c2cf835f06c2083404385852c3e042c2c0806d08da006427a80d68b0b0f749c180148b0302bc19a833306c20d7c2c3859f10b2036c0dd82d5047255dc06b82e508aa229c1cc8a711cae31e42bdd597030915b67bd808287332ef467f8afe821708341fb835f10b2042c236806d047210a2085c35f0c3a161c06d866309ee21e40358a711cae31e40c28d9d24dd021e04380150f81017e1da859f0dc6069c205822100be042c0bc83f707424e1c8fd410b883a106c205858710b2036c0dd832d065e0e640c281111f020e1c0e48389049208bc2b687e30cda21d45388a6f1cae25b4515810b0aeb1b8c0fb862b019e100c2cc456d845e048437181f711ae012c4608477008a0bac69680828733107420d839907d6235c4688aff119624345858d57019e0fbc6668e5711be27fc0b6866323290e6642c87e30cda21d45388a6f1cae28ac6ab810b91a6232c4a888a30546136c648405f883a106c2058587076a1b8c0fb885901b606ec0b9828906e605e4066832d065e01cc585862b15fe0ef43f1866d00bd01ce20e841b21be01cc331866d021605b2039c0cd073207bc20e841b21be2d0480f866d13ba01cc1f788e486e70fdc8fd8cf72c3e49941b242f5839a49aa105c53f0b3e0bd404186e3007a00040fb81a710b21e4c369895d14e22c942cf80db034e020c006856d0cda19bc33486d310b21b8c0fb89a71432257451683730832106c57f88db129626dc2ba82a30416001c24d8d0a8aeb2bfc4de88590da632446bb800708ba2ca4685873303e515b637181f71d050dce06d86631d05) (ReplayFast.packedGroup 6 0x274c2ca80b388fa062c05941f780fe0e120a0c07d0c3e217c32e90e10c0a180459e82e502c6318a064c18529e1019e064800102de01fc2cf878901fa05043a1870500fa019c10b8da3060e1c9c64c81cf1106572a033c2410af201ac03384f728f10506057807f0b3e03f40648179000205bc03e80db0f1200fc3a191a70a32060c106870508e2187c10f859113ba25cc6fe83e107c621bc0ce83b482631cfc7db83a30fea1c0c11e826b15060bf42588838819301fc2cf833d012600040b7807d01fa036c77f81830c3e1e24106809d019207dcacb818d0e863c5c8d340c98f1204c203fc00102de1e24064814102f201fc098c23d0e861c1203fc0010066069c03f8183019205040bc82bf0f1205bc106809d03ee1e240988471234d04c62c8813113a50afe438816f01b61e2430f81b51f6e09fe11e8428841b00d40c2420b87ee263c2c286eb034a13da0e2c87103690506438814103690676382870314d2149c43584f7034a0f720a0c0c90002069c019807f0392067406d8353039206740c1809d10b2036c0988969038a29c4537895d134a1d7410585150c560502105c601084d07160b788591c7e21d20cec183013a036c0c6830b030a100c09889d312d2355c0a0c8150376351c106413190b233144ad875710e9042eacb8da30b8a3a02084c30b1d0503260d3803300fe027404186d910b2036c4ae8a711da602c474d407f800205bc438820a80e714041cf8fbc806700040398033021205ba019c073039201fc2cf80db006605cc0f78845107e210c0d381bb0f1205e452f832d065e0ed408581410c3a00f40988083032e3e5c064419787c20672098c00102de00fc03940c9873a1f7474d956908ce29c45378a77083623fc4b68a2b117a381c22981310192233c46588ab1292235c15184db0ee904c6098827f069505060d380db108600cc0b981ef00fe167c039883f14be0ed4085817900920724000816f037605042ad803f036a020c40a81c5032e172c65d41c587da0fbc1064197873a07bcab484670836065c4fe89950d76381c0e289c50f39065e66282bc828305cc06d81ef0b3e036c01f800d1f2e34a2085c7890a02143c28a850901fa4b4443784810cc61af4829860080e700cc0b981c9073a01fc06d81ef107e00040d381830512042c0bc8a5f019a0504039850f0a2a144c6904141859e0b447038d1b069501ce0da88150b3e036c197883f0376083431580730281042e03f81b5000205bc0198289030605cc3c48197047a042c39f870308e220fc06d81f7071a187c21441f7ab2e0c2a085c81500660a240c1817303920e7403f859f01b607bc41f8001034e06ec041810b2ad22c941688a7114ea395c5028dbb064a0832085c07f0b3e0034000816f032e08fc06d87890816104c1da80fd131e33dc30e8153034a00640854197800205bc019828900fe036c41f81a70f123edc3a68083030605cc0e4839d0b3e07bc3c4870b08e203f40cb9569164a0f845388f9f10dd065e2cf840b0826088417a83b480ff000403f80af065205e416d803302de074c07e81079dfe0fdc075c36106be587c2c2407f83ee15cc03e80db057e198433281f7006605cc0008183051203ac049808300fa187c0e4839d06ce16b40f7883f034e06ec07e888b03461e3c3c6807f04a2235c468839911f2032c2ca89dd120a04ac055810680ff020c0e481a30e6a20fc0dd837100fe28644cc8ccd25c63df42ca83b3032e0fc2075c16f067a073c07542bf83ee15cc03e80db006605cc0f7883f1086060c144835b0c3e379c06689ff141205e44d288bd0c0a18040e48153073a381c2a180fd085633da0fbc07d006605cc41f800102de036c0dd8789031a0c2c0eb81f7030606bc1ad861f1bce03340538681140202bc72b8cf91bae024c735917b0b6a0724024808308e2425c248849915de0dc43a684ce83ef03f40fb8eff02f20ca405781158af24b5400d8217039e0602019c00102de1e240198183022a0afc07e81f7058f01f4215857925aa0aac10b821910de0e1c1ef83fb021a13d215fc033030600040b7820b8f124cf40da41f7876a0cac77f8178822b00cc0c1800102de02bc194817902133bfc07e4033800205bc3c485870066061401a8109022a02bc16d832902f2082c07e411581b6161c0c28111022a0cc40bc41158392020c0d3832b072e0ed407e842b11160e1c0d182490e6a0c7c3e5837100fe28844cc8a45128e20ac14386b50686114a084c0330b0e0614acb859f0f1200040b780330b0e061406d80350106069c0848249042e1c14397835326e50426000816f0f1200cc2c38185006a045404181a702121d340da41098406167c41f884301b606eca4887030e0a122411e806d02f2297c0c38329065e0ed40578111070e102ca7a8b2503fa1164537865d0c3e042201ac7432b2e41242538034822b167c0198587030a00040b781a70f121e3c0d1811503ee14347db41f78f1e068c3a6878901062c9453b88bd24320e241b4811100e20e0a08ac74d030a102c110811100e20e1a019c0db0066045430f8426822b000407e81150b3e00cc421816f01b6069c3c483c103ee0afc16582cf058e1e3c0d183d507ae274c662835310f10f5e3c781a3107e1e242c884711c3e20fc2c884710b2a1e240418b2514ee22f490c8389068205e4a3b8c7907ee)) (q (ReplayFast.packedGroup 6 0x2743c683670376022c66b83b501de045c437408b8f120004012827b0a4a03f40d381a300520174043888d0b3e19543c683670116117c4378117076a4b4413983f9091215ac296847504c713fc1ef817b005e010413183270619045e42c80830f961b640c68587013a1a8c0dd8e1d14e229bc5398dd712ba28ac79a8e2f06720cdc0bc800b091215ac14c852d1b264214aa384d5001222bc3ba89d112760a7c2b08f7904b9022e3c4800104f6149407e81a703461e3c014818d00ba021c446859f01061f2c36c8587013a06ec3398abd1d0629c45378dd7134a022c4378117076a01fc19c83370c4e0e6445182992109045e968898f091215ac29684cd00360182045c8590b0e02740dd861d0c9201fc30283b502a651b2043c7890002009413d852501fa00a402e8587013a22343a191a720961c1424484830922021c0458429111a161c1da859f031a0274209816103d614ac0f2408b847a0792043ccd725a221bc1ec808708be192c27a80ba80bb09ec29280fd004a00043c4808b00ba045c76f8743234e099c38284890906005415183b525a202ec1ee42a387621e242c3809d03ca0e6c0058e7510dd045e13d805d0b3e36bc0d380290346149407e80010106195408b82a2856322ac4e642a390b2159c0c682a30c3a117c3618673157a29c45378dd7134a180426a855909220a6459442a3876a1b6442c8587013a1e3c0dd878910de263c9688179091242bc26a84490ce62af47418a6f065a0cbc4d28a2b0c02182c3ba86270732241c4a4816700ea0a8a08bc1a701061b6413d805d0b3e36bc42c80290002159c0c68587013a068c3c780fd0a4a06ec3c481171c3a29c45378dd712ba2694b3a833702f254d424482990a5a421426a84490ce62c4a08bc1a701061b6413d805d0b3e36bc014818d0b0e02740d1878f01fa00040dd80ef8c3a117c339807e80bb03f4446800080530004012827b0a4a03f401484a30d0a159c2ec8ead0222565c21380490036132c26884890e86223427693648053069c13d81a30f1a149407e80010f120afc0148491111a167c6d781a7094e020c02e84a701061244351872f0392167c5948dd7148a31ec539885903460c7c89c914b1d3620ac20e85351c6501762cf87050e06122402e914b08260ed49688ebb2b2d017614c81a28053000413d80fd111a1494077827b000203f44468655004a09ec29280010bb20afc07e888d0b0e027402e8117008200a42cf83b508260ac202ec3870b920174acb42bf84f6000401280fd111a161c04e840b19ae36cc158c27b0b3e36bc0d381a30f1a1e3c292802500021a8c0dd904901062c945388a7314ee375c71788bd05320a0459482490392079418f926f105605cc2998561073a272c0c988a88053565c158948504c6415c088802881371cfc3fc91ff013501fe42c841310fe29bc4d284b90a8100ce1d0870e8053176c0e74025800200cc057807f02f20ca4191802500fa08840d3859f10b200a40c1809d000206ec3c486e301fa117c44b8197034636bc8be878f0f1a3304538896d1fa23f0415f407f804a01fc000878901fa09ce22f898e804b01fc0148183013a02bc00086a3034e06ec3c480fd04f614940d1888d0b3e08848be8a711cae00940bc898f0c3a39d4324823f27f602f47ef8598804b45f453b88bd10be29bc5aa8a7112f225b43c6878f0652448c9338d79134e2cd47e083cf073222a41a888a31246009413980fb01e2196a0a2c14503910afe8d58bbe84f703f444b800081bf1b64b16407f800201fc05783b5081a0b6c4668029013a000435181a7034603f43c7878d111a167c8be8a7114ee25e47e888bd015e0ed420682db037607241b4831f258a4aa4552819308a21a444658923114603c4ab6407f912e03f2033c5ab017a3bfc384886f02f20c8c7d24029815e0004014803381fa225c29240298002069c3c4803f0052020c0d186d90f96095a000c1a70f1200040b7807f0b3e019c04186d903ee068c07e87cb0066037c05782578916068c041870905b2072410f8fc681bf069c018c48b0ae600c42f58eff0a8a037c16385a32b5d062e4d0896880630634185808303921cd43e586d901b6075c720849902e6063404181c90e6a1f2c03e81bb1dfe04540bc80310769032602d811121c25324acb40979bce036a02dc1112b2e07f4a64880f1d2e221a019c07f0b3e0004019807d034e217c03380830db207dc0d1878f0f1a03242d680db0306187c04e80fd02de06ec3c4819112b6257c4ae8a191486274c4d18a2d00b6166405e80970cca1984acb818b0732033c0bc9477245a0906244800a83171f2c36c885f120e26cc46b818b0c12137c120418b90be17f48e8819e812f01f430f885f0376180430280a50316025c2ce405b834e020c0d185ad057e1b6442f895f1346256c4b4861f0f9605bc0dd84710b1609ec300860509be137423e89a9136226cc02d849b02ae056c38e88d704ae082213dc1a70106068c3e586a92b2e51dc16c870902f207241b8882b043e09ec1a842bf90be1b644ae8a2d12be268c4ad89d30c3e1f2c0dd94f10b2a02cc3328661057e001400384df08ae18243ba871d03160bbc58242bf88fa26a44d9824189360a646ff40b390be180430284df0165032606d81830c3e027404181bb031a0c2c4ae81850192526c4f7895b0c0a) (q (ReplayFast.packedGroup 6 0x191404285e30af2058424585ab2b7603941d68e712b5e01b496a856b042e32f4a1e83f529e903962f1864502c2122c2d5803f0af2019c04281cf20aa039456781ab04360f742cf81a302f2020c0e4817f076905862bc80c3010a0c6c2cf818d03ca05bc04281790346191403381c502c2020c6ec8249048d07160b781a3034e36bc0c0c5c7039105860428267048d04de28d92d081ef05dc6764067911a225c2b98085015e167c0d1817900ce00fc04180e38d5a0722033c067010a05e40578329031a167c19186450636030c2bc912f0492091c0f24067810a05e405783290346167c11080e30bce19140d38daf22fa29c44b680f709160eb4676806681ef069c000856910b245f453882d712b9038e04280af0442167c2a3817906520bd40b940e1885e3dd4a8d409990861822042c2dd010a026407183e107ee002c4358eff10d20ed42b98487031a038407b807d1116223406d830b03ae023c2bc8203010605cc0f781a3037607247be8c8313321afc67c855b0b6a124413b40f7801621ac07081730ae6063424383f7076a21a41fe83e10b3e03dc06d88970bc615e42d5921706b206044e7826704e903de209885d288a34ba070c0e105dd038e04c808501c6191444b888d10de41140d1859f0af21e243d6801b018615cc1ed81c9062a49940c68bc3072a1f240418787218e13a2071c08501320b7407b8eff0716038a00bc431002d038e0b785771116068c03e8b8b02e6036c0f781bb10de027c3c487af0f5a038c1b283610ae6087c874830b03920c546ce926503ce0c7c0d8855b076a058497189991336283c71786f31b6a11c43e485ab0f0e12f4274854d04ed03de04c81b50f420c0a04cc393013203dc0d181a7111a167c77f816f026e05f61da841305f904de0b7888d0b3e36bc0d388590346072487992491486102c515956123f503de44b8099810a026407082af1715026606d8001034e06ec0b981ef0132068c09b83e107ee0ed40e285730b3e063418581d700fa3bfc0b781e303920c5465f8f7d03ce266c4ca82f7123e253c0b180f7122104de04c81a301b605cc0f78001034e02140dd82dd036a01f477f886f02de15cc0c6830b03ae04dc1da81e303920c5465f817d017a079c17b92e31332266c47f891f025603dc4a742f78822057c4a78f7d123e266a0f3c6bf148e37220beccbf063e0c54437857303de0d9c27c83650f86090c10f8d9d0a02080c0b092e31332266c4a08e2f123e15fc48782f682c3102c8df88870f9229640af8ee2826f06c4873842b1d5e0c04760409982e6036c0d382dd1116167c42c809907c20fdc1da857308263fccb1f818c81333bfc0b7888b0b3e205406d817303de069c04281bb10de1ee468887b7030e038c1b281c90486499400d8573031a0c2c0eb8137076a430c41b8098826f3bbc5388a7314ea33e448f8a0520ba1afc7398548813335141ee91fb02ee102c276817d18ee0582042c2dd1dfe05bc04281a301321914446859f044204dc07085e70ae616ac06181c9062a0634238911d063e29c453b8a0f117a112c1f0886f0b4a498209bc13701322234110859f0c8a02bc0b981e707ee0b6c1da90c505eb030c8bc8f2a83cf027c07182fe8133021409b8eff05ba06d404c838b01c2079c157c2ef0015079e070887101b6068c3aa816f015e21bc3c485eb24c216ac0e48315043e11c418f86f3142a344c4a388bd148656546ba8dc91d0a093c129855d0fd5026609b838b026e02bc04c83b50ae605cc0c681d70616595204cc98f0f5a074c04c4085826e02bc44b888b0f42036c2cf830701c20bd430e84811cee193c435885b1a4a198c0e48a7114de25e44d28085076a09343f692a305aa079a042c2af076e33a40a9808525750c1e445859f112e036c0b980af10ca151a09bc1370b3e22341c981370b3e222c77f846b060e038417784f900d90c1e09b859f01b601f405781730ae6063418581d7284a27a4b2a8905076a1dc41fb80bd05ff074c1b04137834e3bfc0b780af083204dc0d182fda492072209bc897034e216405784191dfe0b5c06d82fd0c3a120473b8d250cc629bc4d281370ae60634432920502e6181416d80e102a60eda17ec1a710b202bc06d8573031a340c5388a0f10ca05cc07080011dfe05bc17e883510d220bc2f5857924c216ac0e4821f042e11c437987270e66020a17ec0af01b615cc0c6886502e60bd6070953505df121c6f542dd86d207241ce8173155a03845c585eb05ba002c73b938a85a3199457f413f882a04fa160d36b0376036c0b781a70002020c3e582c0803f217c3aa800103761dac00f876c80ff104c42c887f00fe29bc14d8a2b0f7d071635181c48597093c04342c783aa1e0215fc7730eda1f8c27042b588721e12017c17705663be401742b388761dfa12dc4210fd2096c27342a3856a20143c0427ba3de10a208bc7db05fd00a63ff802881df03bc3bf41158efe18cc077c43900d9022e1598040810f040407f804a80bb1b443e98f5c8053116c3bf40259146317a000c7890002009413d852501fa00a40c181a3007e020c322886f111a167c6d781c90e6a0c7c2b9818d0af23bfc061801b02f22f040bf855b076a4b4408a848d197a179c2d583f5099900a63c48001004a09ec29280fd034e068c3c78029031a0174043888d0b3e020c3e586d90b0e) (ReplayFast.packedGroup 6 0x10748c28d4f03920c7c1178b4d03265654010893504c10abe0bc8a6f10b6068c3ed87d90306027408b827584ea0ba2134c17d031a1f240d187d30fb21f6c041817b2a3639d403c8a731c5e29bc4d28a7119f225e472b8a0f0ce600b40c1816f03760ec4351809d07ee0ad404f8789030e0c5413482af1a9e0e240898172855f061c1fb867303760ec4134841d1a9e05cc7f180dd015e4604080821f06de2114378426990b61f6c3ec811711ae24240fd84790c4a418c0cf859880f319cc42d802d030605bc0d1809d042644746aa826900f2235c2058221127623041578179062a072418f822f072e0ba449f8f7f2b2a011412481210aad0ba60dd8d131a2a2d141d78b07208e012a170c4390a590436086885b10ee102c20c8ec3206e39d4157414790560b9c0a3417788ee4582086c3f708be09cc086809f0ef205dc1ee410d84e61ebc086417d8b3e0b840d381a302fa05ba170c2e905c10bd621f91aa85c30ec40d3859f034605bc17081c885d30fdc016859f034605bc174840b04420bc68fd837324ca4f7a174c2fd034d07ee4e481fa856b0fdc4c783050aa1022e1da845f005203c4a9a83e107fe0ff421c82b524ea022c148846923e20df405791091b4e3a0211cd59710de39d432582391ebd0ade1fb82e91cce565c15b8ce885031b5436b83b504ae331462881e72272236c04383552b6a0dd20bdc45f050205ec23484652a3603bc02083fb02ee4e0a177c8f311ae105408142e987ee0c4a157c3f706e63f8c04f417b90021ffc157817a85bb235c16ccb4718be2092160cc5f12610abe23480408557387443b885b01ee27da141c12f10550a0622f817b2a3604320bdc8010ffe01040bd837d08721ddc969425790ba27da0fdcc5f0ac22d1c41641e78cfa3bbc4fb40ef989603ba0acc6910ef605641e2410d821a10e4968806d085205dca95410d992e10a207bc7a701e209ec21c92d081e3117c4374085815206f46374073a27e0dca033cced10d205dc1ec403f8852117c676886902ee0f64a7a8465218e0df201ed01302e500c607b8272805b0214033807302f2036c0f3888b091600fc01687a71ae613fc10f878103921f247ba880511060e5c0d98407006202bc1bf810d070d00c60d181c9063e00fc24582d9010606ec194825704a620f4143893f127a250468a8c51148a43ac6a381430bc220aa016c03f0106068c03e80db037600040d3885f0db21f2c0e48299121e29145218a4d19f2375c51588bd2b7a3bac3b680af005a00c40788173007a15cc971818d05e245ec6ff90770a6d079e0398067280206d20ecc41307c60cac1a692f112d20c3c662914f107104ae9a0838681e3122c2f58e70817f02fc078812a81870cb426340738186222c0b781d901061b4404280c302f201cc1da83e3065601f4431806701b606ec18d813d034615cc0c6830b134e257c4ae89591432290c4d1898718ea2cf413783a503ce103c5dd87d7274607ec24b8fb5165d079e36889a71432079a13bc1bb0002069c3e580f884df218c0b19628848b020c36883e30656218c06d81bb031a0c2c4d3895f12b2265c50c89a318ea3f241238b3d074a079e4a781e70f2a317c45488d71902126469941e78da2257c4d189a7148628648718ded105a13f45a385050c01076604281790a9e030c4458067010a030c0bc8073076a079c4cb893f02de068c122857304de09d40e48f672b2a102c12493351a82076213ac22f039109be0b781a3034e50ac0e44247881e4302122c08502f201cc1da81e7132e0f8c05791350391079e042817900e60ed40b78d15158207220ebc2910ba907461da815d02ca058c51581bb0002069c009829f003e253c3e78aff077e22a4310851683031b542944073810a030c033888b0ae615e4039816f0346075c0e8818083af05e43fe85530e963c1464b80af081610b42a68aa903920924117856e83a30adc00d888b010a10ac3a590e7217e3dd440192d118da0744257848723de0e0487681cf02a23d520c0c2ab04de091a039c5730186222c04281790636019c2c3818d00e6030c44583150ae6019c06182cd00fa069c42f82d7000205bc2bc808502f206040eb81e70856099c74092c7293d06062b9806701860b3403e81a710be0b5c000830b1116068c0b78579010a05e418d8181092212942168041048a099c7409273021b04340e74245831a02bc1948cc28303217c0f38da50f9206020f3c0af1bea07220e2c2f318fa050a0d5cd99079101ce0b780830da204f403e81a301b606ec00081a70582217c3e58499092e01cc141895912ba438c50c8a4318ea28bc17489ef05023d3c51f824480e7069c0d180830f96171c03e885f00021b440dd8329065a0cbc05788a3114e10ac4d4893700e6286452182810b1e0972039cd1314563b9c039847a82ff1aec35b86c90abe0faa061c0c3010a0c6c03380e48187167c0338f970af2030c042831b10b605e40b781ab161a0adc0da8a6f0f4205fc4d291ef2b4202bc26a94f50c16054c85f41ab810a019c7cb816f02f200040d381ab01063a6c5388a0f1bee07220d5c08500ce0c6c7cb81790186216c16b8637015e15e4155801b04ce06ac1d58747099a1c9c79692d1218506ae0e2817882ff1e8431b81d51205058626f84dd0095039652f83b4805f00bc0bd87f280cf223444b857300ce))))) (q (q (q (ReplayFast.packedGroup 6 0x29c4124897909a6045a079c4a705b60ed42cf8257015e068c2ec86a30f921f6c0868249077207246ef8e65084e0c7c32e89790b920554acb959b0242022408c4025815e08840b7802d0306068c2cf81bb02fa00f418a85ad013a109c42d812d10ee29c45378a7314ee283c6eb89a51c5e22f40a380830da2530412d8a5b1d0e3a7c4ae91a5067e014419480f3009e19e43008605024e11740ab80250ddd013e36888d70a1624b423b804e828f08842cf817d007a109c42d8315034605bc057812d10ee29dc45e8a7112f225b4016818303761a8c04e82b7039205e41178c1306523f04933838f0cee19e430b412d8b3e1f243e98083056e04340e4817904920c7c117965124cd022e079808b0cf2058c30240f390b619dc29c860081170ce419b81f30a160c5c22e828302ba026201cc08b007203ca08bc659021a00e64008038821b129c39640f381161eac32c408b894e3694acb4079845e0f4201ec03d0b3d01de46b82f700b207ea01ec17d0d4600b404e807704ae06ec0d1816f031a0ed401e8e1d14e229bc5398dd71c5e01e41c4831503ca072418f839d1b6a20ac17381730f12022c04186d1210a41dcaa389a70ac20ce4158408b8392022c2788ad101ae485c23783fd28d60d7a03cc077007a06340d183b51c3a29dc45e8a731c5e29bc4d2841302de06ec12b86a3062a072418f8db51056112c0c987890f2e0f8414180f110de19ec2988cac808f0c5c71881932ad900f60c681a300ee095c0be86a3005a1f243e987d90fb6020c0238a7114e629dc71788bd007a0e242a7817906d2072418f839d02e6044c62592a30efe022c932846f09e2035ca08403d99f2395c1da8413031a00b40c1816f034606ec04e8079062a07940e4831f08a2112c0c983e101e600f41d0811306be499495140f391ae07ec4908c5f03e220b42e7915680f325e416d80af12ba4aa436b8078808f05f43e483b50826447422f80470a9e05e403583ff06d23f8c0e48057873a05ca023c1a30fb61f640f388d71242236c1aa88c5076a3bbc32e8117082644743e987c9005a060c0b781bb04ae05f4351809d021a02bc0798057132a076c40d845103261dec02381f108f204b458395f6821b117c0be808302de068c016809d06ce07940e4806b063e10a41ff82031b4a099c1308727097a12ec36781df03964914228821f13322504aca405783461f6c3ec81e711ae24841da8413223a117c08b8eef0fa6020c3e4802d030606ec12b86a3013a015c18f81e500d6022c0c3878901e6274c520899503f6372422891570b9e07c2079c0af05b60ed4628861912b64aa403cc6d5010d015e05782db124224bc1da84130376095c35180791416274c4ca80f30b9e16c47b0801112ee1b5c583898502b2016402b84790f2a07c43798d6d046503ce497915518be1dec02c84790dde165c37986d7160e031c1194079815e0b6c12b828112b501ae62580ef00d654d203bc17d0d4600b404e81bb034605bc0c68079021a05e41028a7114de29cc53b89791bae38bc45e8077027a020c3688e87210a551c5b285530582051c42d8b4512ba03cc19785f1114e24dc12e831f045e06620a3c1bb031a375c04181790da2551c0d18a0f074a25b401681830eaa1a8c04e814710863f04141831f039100f60c681eb0079051e0dd8dd7031a020c3689547058242144bc8b651d0e283c1d28b4504d2257420e832f114e24dc12e831f028d01de0c68079021a08140bc802d02de05f4351817b062a060c0c68a6f10b62d142a780f3024219cc3868a7112f225040d1809d04ea01dc0c0836703920c7c1179595051e098402288c7127503ce0c6867310b629c467c896d1cae060c04e81eb02e644b40fa80cd220203cc42a83bc830306ec11080af1af246e4609863701fe060213aca77117a29cc717818d034606ec13a841d03920c7c5e18193055d09d60dd81a314e638bc53b88bd0582216c5378183013a09d2160c41b062e064c41282af8f2e0a0a13ac27515fd08160bc802d030605bc0d1817d013a2af40bd813d0a9e2af40bd80830da22a440dd87550d460abc42182050cf64564aa38499251e286450f8dd71c82344c6668d1512ce29142e783a50b7e0bfc7e088a90c5a23d408183af018e0d3c2cc843f0dda2092102c75503762af40bd8083055e210c35182fd12ee265c50c8a431a663a1c8428b65040a106c18b91a903260fb4141420590862a4455e86a311ae0b0443e840b1d86081450a89731f82317c904882505ea07ca102c8d713921b4422f86a3074a0bdc02b81870ac2312c036882b0ad610e4296831f08e207cc10286f48583235c42188730b5e0c0c0fd82c100b2276463a82f686073f04668915485fb1b445488abd1a26333468a83a51f820bdc18b920d050629146eb8d33210a16bc17e82ff88f21e5437742fd8c5a2c745c3428385ce0a0a17bcaff11ae22a462f847921fd0abe3688a91157a21d489c86af11ae236c1348a19148634cc84285af0186256c4e989691f820b02134caff137a236c3688d13168a269c29b80c308ee118c377850909c9043603c802d02de05f40868a731c5e068c15a87891d0a072203cc02d031a05bc0d1817d0f921f4c3ec87db010605eca8d8e7500f209a40bc854f062a060c0c68a7110b605e46918a77117a33e44bc8941141e068c3e987db055e) (ReplayFast.packedGroup 6 0x1f248fd87c1267e1caa04fc01d0161022e0bc859f10b2088405783230652269c4ad899714de274c4b4919f1e46152a02ec8591aaa02bc777804d076a102c02e40618da61e4c03040898d6e029c26e856301a223c44e84073934a16540cf860480e3228c474859680cf400407681cf0701018611686f080bb0fdc1784047803a06d201fc0db0306187c04e8185031a437c02a8a6a807b465446586291ec9007644b801c803f069c36c841310b200040dd807f23f221fc3138337067229bc515801e8063344c66689a722d21bda013c477077a22ac59786270ce21812012c62706210076016809d004a00742cf81a3004e00c402387a700ba079401e94652b2e12dca7a803e808f00c404187d30376027400081a710b21b640238179084e072414c831f1b6a36f47228a45148619e46eb895d1456264c26f8eea80a3137c0254047834e216400087d303920a646da8a43148228ac66287bf1c8e3874148840b23f60ed2013c1a30b3e02bc0138083008e038c0bc40478346167c01380830fa6088401280470f4e0aac15a8a71076a25e40394047804e020c05782210346167c0d3917d14e2375cade81c8804f0074012802700a2011a02ec03100ae565c11c824128ed015e29583cd0f761224a3b40518f4e41243a18ac30ffe2c542be8427091213a4a3540478bb241243a184a70e52412cacb807101123ab408c87bd19da39d40fc8376807f03dc01c8e992b2d00e696883fb0912018427a90be80631d0c66f4027803a0094561848925a21d0c2538e051b950076012802d013a009c018801d007201442cf81a3076a020c12b84130fa621dc5398a771c5e22f40f287a707120a2c39781c9073a0c7c0b9882b0a56156c03486490912027c6b994770a5a0f841ae84ef089e541c0ef873c807300b404e859f034600046d783b51c3a29cc71781e503920e746da81730e5e0e6c295806919c100c601380250d4600b404e859f0346063400e83b50062014404187d31c3a29cc53b8e2f117a00e404587d30eaa0ed420981bb0dc60a2c39781c9063e0e540c982e724320d2201cc7a700ad00c62cf83b50826068c00081a71b5e45f45398e2f0062017404140318b3e0ed420981a3034e45f453b88bd14e638bc5388cf91cae36bc000818d005a060c0dd809d0e860794023839b0392338418f818707fe3f8c414844b03d60f9475c853300cd0076016818d0346167c0dd8027004a1b8c351809d00721d543d380f700620ad4339808303920a640bc803d0fa655c418f839514e229bc5e0896d1bae2694287908501e215842978531102600740a9919a807300b40c681a30b3e009c01280011b5e00e432a8083007e0e540e4403f834e00b40d18daf0072020c42c8001007e29cc717805da412072201cc001031a1d0c01c8abd09e229cc71781c9063e20a42ad805d1f12122424192d101760f749c180151d821c1202ec74307ee0e6ca178ce102ea3f8c02483a680a3017402840f1939627344e280c31a8e1e6a033d157025d01763d38743234e2c54244848328d611fc274405188be1e9c02880f10e86469c58a947928d606a421484a91b4612cc6fc40478e8610a411e9525239100fe01c845f28be102c033898f01e20fe4968856b091214b423a844904c500e601f8038804f0da401286a3005a02742cf81a3031a08840578027076a0b6c12b8047034e017488e8a7112f201dc045cee502f101de1da828b0e8601ce12681c880bb00943d3802d013a015e22f80f100a2002c0f240518ad612241704047837645f45388a6f14ee25e47e88b55117a0c84acf810101fe228c4908de90391009e0168183015e08842cf81bb004a02741d880270f4e03dc01882b510b64474339808302f229c453b8e6902e218dc36e86db065225b445e80ff0c4e18948cf8ca8804f0ec40578221005a060c0d1859f03760094351809d0002069c6d7885922fa29c45378a7712f233e44d28a2b117a011c0bc80270ce612e48c581c9063e064c225845107e20b143b6876f108a137489781b70c2d011e8be8a77117a21645378b5514e225e44b68329230a35e49338e5b1f1a25747e080ff114622bc36c89211276011c0f88e4b04bd00f63d3951b0f0239d427f93f7208900c601287a7056a1d0c8d38b1509124b445348550804f117c1fb803104e60f649c1802721e900e607893f7234d009e3dd8d011e52006c27d837c804b1a8c016809d02fa00f42d683150376167c0d1818302de009401383670072020c3e986d10a9e05e4213807310b60ed470e8a7114e6283c6eb895d1c5e3a1c124805124de015c02e402786d200960b7802d0306068c2cf81bb02fa00f418a85d90b5a1a8c04e802506ce00e404187d30da2009c12b83b51c3a29c45378a73141e375c7178a5b1d0e12441248051084e3cd44ae817924de017418f815100923a3c415405d86721f4c70e8a711bae3a1c52d8a77117a29cc7178a6f134a283c19f808a804f05bc01c80830da2060c0d181bb062a1a8c04e842710b601cc0bc802712ba01744ad8a4514e219dc33c8a0b12d244e47e08076804f216c36887d30d460cb40e48293004e08bc171407387ee01cc66b8ead02220de4acb843506c100960b7802d0346167c01e817d013a0884057802504ae0ed416d80f301061b447938fa081e70b6c1da859f04ae02bc07988771982)) (q (ReplayFast.packedGroup 6 0xd9c0b7859f102a0074016804d01061b4405880190a02109c209836314ea2814538808310ba060c06d81bb013a06140c6895d1aba404419c8337092e00244e885631a721afc0f7836314e233e4041885d0306036c0dd809d030a06344ae8d5d0b720ce419b80e88033167c023800d001e013401983b5003a104c1b18a75140a00b40c187a1001654d430e84ad012e01b40b983a106be361c21d946a801f05bc01681830b3e011c00687a10eaa027411080af001e05e41918329013e00641da885d07c60d8c0698a7114de29dc148896d130a22f41638dfd1f82467c56491a5194d0066023800d0f4200c400680470f4200bc014400f8b3e011c0068019076a05bc00780830da202bc016809d013e05a2026c7a10fda1dfc247953500d201aa01fc7a10fda1dfc52f8439091e54d2019c7a1005e00a4018c43904f500a6968952b0851007e0f683e7089900663d0802f07ee263c1ee84ad08da54b2007c047001a1e8400e87ed005244ac15987810872002ca9a84ad098a12ac0778115055a0b54154843706ca010406b947100ca0772006c047102a0074016809d001e1b8c3d881bb01b6167c0c181f7034e216400f820d05120614041800d0db200c4331861f1da600fc03f8e8314e229bc53a80191cae26945158a0500ae02b430084b907521db40bc84df0422030c10488a7121616645998075033d00c600e802d02da007e0d38047003a00b40fb81830b3e036c0dd800f013a00c4331861f009a05e40198083001a3b4c00f8e8314de29d4039805d940a18e2019c01d01b600b40c180310c3e167c3318047001e07dc04e87b1006601340bc90df06ce069c42c906d0e7e387c10f84710b22274c66689a113fe180435b84dd0ab6071c0c68d1f03920e5c0ec83b519ae042a026c18301b6187c2cf8663034e216404e804d0106003436c8ed3003e3a0c00c8a6f076a054c51583f7189e1db2026c18301b6187c3d8809d20da1cfc70f820b08e20ed42c889d3198a281a019c61f0b3e198c0d3885903760884057804d0c7a29c45378a7508e2395c4d28a2b16aa281470f85950c0a12e430086390106003405282bb09ba137c36c876d114e0a5457f4031808e007401681f7001e027401883b514be167c1da8413034e21640198083001a1b645928a7114de29d45158a050eda0a8414d80b11cae00cc04184130306036c04e895d067207fc02ac62913cd00ce13f906c806301540d3859f10b2011c00e802d03ee060c06d81bb001e1b8c04e803302f200c4041800d084e1b640c6830b021241cc5388a6f2022395c67c8a2b0b6a1dac24b8c9d018639ac4df862909c100ce02a8047005a003c3d883f7131e11b4019805e80ab0074016809d00aa0ed452f81a70b3e21640168183010229c404e805505b63f441da800f008e02bc53b88bd19f225e472b8221003a06ec3d8833d03920da412692c50642387c2138471031a0c2c8aa8db701fe01c202ac00f008e069c057859f010229c44bc896d1cae29bc42c802d0306027402e81790646499c19481c904a6020c02a89a680bb003c02381a7015e167c0408a711bae051402e81d3020d020605781a70b3e216400e80db1a061602039c9a510be180403384df0186242a033cccd00e501763d8898f095a11b4036823f0a3e4602018c03120d901563d8906d1c3e087c23890eb20f61642018c73f0852099c10c8da30e4e026c73c812a801f011c00e802d03ee069c16b816f001e00c41448185003a036c2cf8663008e00fc0e482eb01061ccc02a8ed302f202045384055a27e49bc205824926ee013201fc01d01b600b40c1861f0b3e198c42c81bb008e205404e8221015e01340b4863714de29d41da8179134a28ac8d28b55140a0fdc25c86050c02054c26f84dd07ba229c1488b330fca1db2018c01d01b600b40c1800f0b3e069c0b782d7008e07dc40a809d0062187c33181a710b206ec041800d1da63a0c00c8a7114de29d40fa80ad1cae28ac5028f230b220ea43df86390d6e11dc2a48211052a012a018c02d013a007406d818302de00c41b3861f0b3e198c42c81bb008e1c3402e817905d6063402a85b5024600fc5388a6f1a46269459b403f81b6198c42c8bbd10ea427c3f1803e80bb007406d802d0306187c2cf866310b205bc0238815013a0cf402e8a7114de29d40fa8e5712ba26945028f230b2a180404b80888063187c2cf866310b206ec11080af009a05a45388a6f14ea395c29d89a5140a165448586050c72067a007c01d005a05b42cf800f001a020c0b782d7034e011c00e802d03ee060c04e842710b2036c0dd818d0616042419d9073202202ac5388a6f1cae33e45158f230b6a1efc3b58497042209c2007c02d003a05b404f82d7034e011c00e81f7084e1c342cf885902de00b40c1801d01b6011c40a809d031a029c0bc808b0c6e003c4f08a6f153221d4026909f0fc6102c033812114d5003e0c680db2386216431b81bb1a26333468a8a2b134e2d140188f23065e11dc54483bd0186002445788a3114e1bc44df8a2712761cec15f839706320a5400782610b1a03348b58135050a2ccc67e893c814f06342cf8859005a011c04e805d14e229bc67c895d145616d424880a70e8e368c21440a78922167c00e80db005a060c80080ab0e1a21640dd8047015e0b6c19983f716721d1c3b9876b0522) (ReplayFast.packedGroup 6 0x15459786048063037c0e44011834e002403e818d00ea009c01783b510c60b6c37180db005a060c30f80af0616027444581a306d2072400886df0dc20e444bb89ff1cca0c8436482ca8023520c008895f29e2373c22b80ff140a52bc1258208805f036c004807d005a060c30f80af06160fdc00e81a306d2072418f802f0f4e10bc092806b1eea087c041877f0076094c14c84d519ee0a1c205893f127a26946288e130c0100be05781c9003a068c00081a7005e28dc041402f81b6002403e802d0306187c057818d061638440b9804d008e13c406e80b5006e13da013c18d00ea036c004807d005a060c30f80af061638440dd809d02de0da40e480d503460c5401380830da2094c2908031005e0b6a018c08304a6187c0dd81c500621e5c0bf8a011cae25042c886ed2b2900c604181c5031a187c29082530da20c7c7088d670faa15940188b090202021c46b8223118233ea018c18d0c3e020c29086d10376257459189a712b60994a788a01082e24fc50580ff08f2465434d402f866a0ccc04088a30f2e230401e8045031d009e0e48009004e03540d1831f06d205bc03e802d0306063403a80db0c3e0c2c05781bb013a1ff401783b505b6218c2068ca1133227bc5009135003e35d44a1860122620f944a781650a06232c1278b2b1b9d00be00480db00fa00b40c1861f015e06341858e1102e600c42789181005e128406b402783920da40b7800900fa00b40c1818d00ea036c30f80af037602740d382d710be01841da82db1b9e00444af895929e2092c12780ff1346247c23c802680c3002403e81a710be0b5c00081c906d2063403a816f01b600b40c1861f015e0c2c70881bb013a00740d18315043a11dc04089a712b6257c13289ff1486282c4d18101232a163c0308c630c01020618f83350666229c45188c3008a01fc10f822d230200f405e91c080ff277c378400b95861224005851080eb2234004407180e21bfc244800b024901c6729949d08de0ae405c878111060e1a029c3f704f206c200ac009111a00b41fb842b04f2439c6988053020e073400a929d06020bec05b838680db0fdc283406b8ffa1e041dc922680cb1ec4098405f805a02742c8859508e202f4acb922d090a51da023c88d07ee0b348c0922d0b0a005405d804723f5017642f86090ed20f2a01fc009005a0fdc01f95970d8a219c0d694770a4e3562026c009111a01f401683f7131e0b343de8ced09e250bc0a68175008f0f4c216403f87ee263cacb8ced0f761b1411e91ed01ba074a019c0090f3e006403e802d0ffa023c27888690f5e312c15c878708de130416f403187ee002403e802d01c213c4121402987ee10bc06c929d008200a46258506805f01f41668aa909e209aa014c3f71dae565c10b82ed2a55007644580088033002401683f7085609e41b9400f864a10ca006c58f0c72236a004c02d013a0074023800d0f420024007801901b6167c0c181790cc6187c86f8173005e061408890090106297c0e483b5072e00c4014816e806306ec117803114e229bc50783d080631ccc117885b0476084c43c8b2107e60fa420582e911820e1c49f80451a9500be06d81830c3e167c42d8663013a00c40b7803310b6198c503802f076900ce5388a6f1cae26942c8860108e213540a7402f8f4221d443c87c90816089c01740318b3e05e406d81bb102a039430f885b0cc60ec40198a6f14ea017401840338762187c42d86630426427c43c8031132e27fc7ee86bb0d6e04e422282bd00b20d5c4e98095088612fa018cccd163a00c2014c74d033a00a2018cccd0b2211dc5a28d0f00cd00be01d946c805311548224019801e0024023800d0f42007401680db0b3e198c42d801905120614937913f0492102c8048083079a072402b8879043605bc53882c70f021ccc6eb8d90803300340148009005a060c2cf885b003a036c30f8663008e00641da828b140e34d453784d51f3500a60b78009005a060c2cf885b003a036c30f8663067a00343aa809d00320ed4503813314e229bc53a81f51cae269450285950b223c8c3028601012e11dc052853109c6034447889c2803300240168183003a036c30f859f0cc6003c04e83f7012a274c4fe8595012e02f46ea8172801f002400e802d013a0064371800f064606ec06d859f030602bc0bc86630c3e349442d832921be39a431b8a6f15ee3bdc10789a50c02181423080a9037a22b447c8104801f003400c8009008e1e8400e802d013a0cf41b480db0b3e060c11080af0392198c30f8d2510b629c45378a7512f226945028601012e13543c2912b1a6a0ee43f687f305162a7c12681b30af6003a00cc009008e00343d0801d005a0274017801910c6036c2cf818302de02bc331861f140e05a40148a6e805f027406d859f030605bc05781791a4a198c30f885b14de18dc014c9a503aa416430040198012003400e802d013a0cf406d859f0306088405783b50cc6187c42d8d2507ee29c45378a751cae26945028605012e054c67b952b270610f40d9857b0b2a003c05e838906c1003e53889791cae29bc0fa859500ce028c7b14009801a011c00e802d013a002401980e50e9a0a2a004c00d008e0074016809d02de00240bc809f00660ed4195859f08262174007808306c61b44793400f806600fc1da4009808e00340078033076a))) (q (q (ReplayFast.packedGroup 6 0x614090800b0392020c02b80af06d2094c00880d50f4e068c0368299063e0ed403b8a6710c625ec1f2962d19e21b746e18287008a08dc49788c280230024007802d000a223414481850016020c0e48057015e094c00081a7003a068c50b8370800b003c0168009000a01d41448185022244fc1648e9721c207f2002c16f001e002403e802d030606ec19e809d015e00443aa80d5111a068c0c280db0b5a187c0098083027a1b4400a83b505b6218c206962d12b6257c4ac895d141627f44ca89a318f6261c17980170f2a1e5c00c8e9f1a66006c002849508ba013c33286008037218c09440198faa206440b83eb0d7a113c3488032802f1b44431895d130e256463d895b1482282c87186f11bda11e41e382a50586081ca6940158026003c0168009002222340c280d50b960fdc2178f7501b24a74acb8041192e128c876840502a21322009c00f005a0024008888d030a0a2406a85cb00521ff4253810d18ca1a4c1dc90ed080a4a8c265813b0225004605780110106069c000816f003a00da008c0af001e00b40c18009013a004416d8075030a036c2538369111607241da840d05ae069c000816f037601f40d1831500560c7c65f83e707ca004c4cb8a430385004e2e5807d1a26269437786f11b1205042c584770446018c2e48b2f023d0046007802d001222340138184801f0024008800f0026078400a87a7002d005601680090022003c00981c903c2020c44581a300fa060c44680db0c3e06ec04e8001034e005442f86d90f96243c1da8a45148600bc72b8a2b0cc219942ca876d0ed609dc150829f09be03140254013801201f40168183001e223406d861f013a02bc00c83b505b6103400980830036035414581a30e5e0da40e48c7104a60c7c4bb897b199a33c42c88287003f11c42cd401b8026020c004807d00320ed443180af005a027401881a68027003c00480130f4e01aa009c009001e01940d1801905b602bc03e802d0306223406d861f0022017c4e989dd199a28a46288983134222f44ff8369039218e41da840d003e069c0008863037644d41f2801b0dc2017419083bb0026021200dc1bb1c7e03e200cc00f007e0042007c011001201f4016818303760cf404e816f00ea036c30f801b111607841008019034604f404183b50076005c6258869030e3f8c0b981c9008e28044ff8a0f1cae390c5308ca30b2a088c0074047873a0c7c0f7861f0c721b040238db514b229340af939c808f157c3eb8c81129e1a4453093551ef900ee03e80db01061b440d181bb034e1f2c7e9803b03da0f9c02381730592438402d403b8c3e00ec4ff89fd14562c6c33280f88077187c31c86c90075011e30f815d064a032c021ce5711bd00ee07c8b472b81006e004807d005a027400d803b076a218c08d403b8036002401d80d5027a068c0b780830da201f4016818300ea036c30f8011013a0fdc2178f7501b24a74443804108160da40e4815122060c7c2be84a3008e177cacb90650a0e5544021821f0f1201fa023c1c902e6074c97183611c2e266201dc0090036020c0b78001034e02bc445803783461f2c6b381c8803702bc004807d005a060c03a80db0c3e05bc00881bb006e035401487fd03460ed4431840d06d2072418a831f094e0434632824907721354951878100d21e2400d93350cba438430082e513de27c44fa89411c5e22f46b581c280374f6c998801b09d100de004888b05ae069c00080af001201f4016818300ea036c30f816f002206ec0d18027076a0b6c20681c9062a32fc7e9802b07ca1a44019817f140627f45048e2f163622f43e7842280671984168402b863e0ed420681a710be44d48f8899705420a6c0e89028804f129c004802d07ee009c01590e110123becacb402b8bbe0fdc253807d253a565c2e4810f25fe1cb41dc912107ba46040d084f4804f074c0754011805a002403e801100ea009c01580330f4e1e7c278826d00a601c41454033810600b40c1830b001201f406d861f039206ec00a8001034e0ed4017888b034500be36c87cb04fa243a015c01d00120044016818300ea01f406d861f004e02740c1830b01b61d0c1cd8ce100d214ac0b981af00920e342389128804f002403e802d030601d406d861f061600440c681bb013a05bc00c83b510c6009c04185210da20724399802f0eaa03540d1803302e60e8401b863922624654364855f00561e5c40b817f09d6094487d402b8da200ec5078cf9024600aa01dc9ef148a180474284e3137a3202017c0270106004400c83b500ea0c2c06d8009031a00b40c1888b005d00de431861f067a28044ff89fd1cae33e44d284f30b2a048c59e88e880671b4430f852110c60e346f38479140227fc50189fd19f213ac7178619216622943cb81aa805f069c000816f00fa187c36881bb03460c543e58fd31c822c6c24c89fd148218e48ca858f05b9009e0088019076a0024016807501b60c2c01981a705ae222c0e4833d012605bc03e81830c3e06ec04e81a3062a32fc7e9802702e60e842788ad1017a16544ec8ccd123e27fc0bf40278c3e0e3423b861f06b6078c6f380c100c642d45004011831a002403e802d030606ec04e80af00ea036c185861f004e00bc1da82db10c6103400880d50f4e068c035808329360da403b81c9164625dc4be8f3d0dba33344d28a0507ca) (ReplayFast.packedGroup 6 0x2403e802d09fe053cad0851d085a2b1427b400d801200140bc807d005a060c0578329064600ac30f800f034606ec04e81a7001a0ed41f1840d1fd23f34063803f12ee265c4ff8fc9048e112c36488db11ae0c7447b803d0cbe04146c7403f87c6217c30f8ccd130a269413783c305360a8414f8aeb0cc23012006c009000a05e403e802d030602bc191802b0346002c04e83b1001900de0018329115216a447a813f15fe07bc082825506d500ce2ce80290066157c2398fe11cae255a019c85f115222c457f890d0fa2059c3b581890c1100a60d38001037622ac02588cf062e1f442af8828804733342ca8591163a269442f80371fc2008a006c1a710be0ca430f800f03761b8c0068fe9019a031c01486df0dc222ac453890b006625dc4ff86390d92067c00c85ad005d00ce19481bb1a2a00dc018cd47039100be30f86a3037606341858943006227bc4f089ff1cae06fa014c3290c3e069c0068fe9018e217c00081bb12b22574423802f145e266450089730c721b246fe919f0586089420a805118dd003642f83290c3e003c0dd83ed005e1b7c37080330b5a00dc47e8977132e27fc31c86c9001a00a458e89d313ba26844b983af0076157c26c86c10c121104054836e807722a4469813f15fe24cc1b6824f046900de42f8ccd134a2c742ca88ab0b3a242c0e040338652187c00786a30376063418580330c72385434740338c3e0ca4018897713c227fc318855f226100c66668067163a343a017c85f0652187c00781bb12ba257c42394f113f227bc5008cd912fe18e43648b1d0b2a00bc2d68019121222a426c81c0805f187c2ca86a303760c2c02a80b28057002444680da8053229c00c4027801635cc3d38009085601ec0138e99026e47ba013c0b90d7100763e48c428037002c00280090ffa40d200cc8f515fe04142aa4017801600243fe9048801b07bc05f8e311156229c46d80330aba1afa005c009000a00b403a800d1116002a00ac195132e1aac6b6400b81b6060c2e685d3030a0a242e5816f02f202740d18015010604f400b893f1486002c08881c9072e08bc18f8287003609240738020801727fc4cb80830da201f430f81bb02f202bc1918329001607b406783ef1f82114c4b4897112b6336447185990bfe056c23b86bd103e207438b400b80160ca40e28a43143227fc4bb807d0c3e06ec00e894f003219843ea8ded0d7a34cc4158001088a12441b780ed00431a4caa585c8803b0ca450c89ff132e25dc30f866503d2105c6ba86bd06de207440f81bd01f634cc38b8b3f08ba282c4d086028033187c17b894f15fe235c46d8a13141e22a462f88f719b211e44ab859909ae031c73d84c2802f020c0c181bb02f202746898079039100560d185d302de06ec0f0854f094e02bc0e48315065208bc18f8015127e265c5218287051e35d4124824f008a2aa4460800111ae15746e44015845e344c6668d15169a15d46a38351075e232c2c58582801b0024445800c8023020c05783290321003600281790a9e00b4004807d000a05e40b7807501b600340d1813d00220d9c0c1861f10e2027400a893f132e27844ff8a19148618e43648017003207b466483ef001e114c195811c8033036c0d1807d0c3e1b2431c8083004e06ec00c8b470042007446788c5008a0724117828e804f1e5423c837b06ad00861d2823107da37ca00ec61f03de0334046901f1af608bc048401b800246b40d3401980fa1b241b381bb10e20cac1da801925f6197487086b705ca157c0dc8a4f02fd00660dd87c91ab63ed41248b47236a20947ba8000802f036c03e861f0d9218e40dd818d061609148e190b322620ed4076855f08560e1c5a38249039208bc1434015801200b403e800502f205bc03a80db001a068c09e80110106060c30f81bb013a344c6668d15074a00941ab8b1d0b22233c62a8a8908ee030c3c48001069a0f841f183b5002734c4873842f00de3dd43bf40118106060c30f81bb013a02bc1918329038a003c00889ff0c721b2446b800b11960bdc66a835680170e94663800a8023060c194800f038a1b440dd809d1a2633340c8840918aa0e9458e859107c6317c1de8a89129209641538214801b00140bc854f001201d4016800502f2222c03e80db030605bc04e8011127e25dc4cb89e113fe290c00681e1031a0c2c8e1831501b6068c30f86c90c7206ec0c6830b1e0644c435d855f02960724117828f00420a1c02288d72352230c1f688a8801b01f406d81830c3e02bc194800f062a0032007c0cf07de3fa2006c0af01b6068c03e81830c3e1b2431c816f001a003c3fe810d0492066c0e4400f837600040d38fd30b1e2d1c2d488d703de00840e4400d815e0ca406d81a300fa060c30f86c90c721c340b781bb10e20634185918b226242cc2da855f01fe124400687551552003c12482d905de46e2006c1830c3e068c364816f0002069c10e8177001900460d1870d00fa036c30f816f0376333468a802506ae4c9458e8591151211dc008836703920c5418f8b1f118623d44da81e1008a0634185828f127a25146a88a050c721b24081849d0b6d00460b78a891a2a344c057832900160ef436b8011062a1bc2008c78900021ff43c08291042a092c0e4400f9d7e1faa005c23107da37f2002c00900fa00b404e833d001e0014371888d0512)) (q (ReplayFast.packedGroup 6 0x1c0477e88070612429a000c003005a00240c28289000a0c8c2e5800b02f201f41d8800700021e9c15190e12b2e12dc283842d00820fe41fd90bf021e33846cb94a702921722000c083015e0ca40c181bb013a00040d3885f00221b643e5897712b6256400f814312d228bc7e08eeb001a0fb41618dfc801b136463188cb082e252487b836c800f0024001802d00ea06142e5800b094e00d43a190490e5233b44038fbf07f639b2001c009111600b40c1800b0dc600240028179013a068c0018075000e1e9c00d800d002624fc4cb89e113fe290c007801d059e153c18e80db00fa187c1da83e30656218c0418fe9048e112c229808d13c6031c205817312d2006436e895a803b068c0168009000a002c371800300ea001c3d3801b01b60034009899713c227fc521800f00fa060c49f8179076a020c04e854f063a187c1f1832b1fd2091c2258453019a031c205817300320a5c112891913c5006618e81bb00320634088838703920a64124822b050d00661149130801f027403e81790306036c1da801907c60cac43187550c3e068c0dd800f0692157c28985091b7644c435b859103be07bc0c6865d13a605cc0888983134218240a9816b0f02075c443400f813a060c06d83b50032020c0d1854f01b6003c1f181bb048e253c8bf81c880330f8c30f81ed004a033c0ae8042802700240028179000601d406d8007001a0ed41f1807d001600b40c1861f013a333468a859108e235cc10f854f13c50036004800b0f4e004c2158ec30036009c002807d005a100401c8ff5236a13c2003c00900fa00b40c1807501b6187c0d181bb000a05e404e8001034e001c1da832b07c6003c006831d053600644cb89ff0aa61b247f4824715fe031c00e88a7044a24641a6401d80fa069c42f80010dbe137c2f9877280330a6c18e83e30656217c0dd8ccd130a28ac48e8b1d07860894207816118dd003e31c826f130627f2006c009000a05e400383b507c60cac0d3800100fa00b40c1800300ea036c30f81a303760274006899713fe154c7f48247019a05fc0b9865d0616078402d400d865601f442f80db0c3e06ec66689a51456009458e803f081e318c7758601010607841854007801201f40d3885f000200b40c1800300ea036c30f83670346002c371800502f221c404e83b1000e00344cb89ff0c721b2400e8553001e0c7422581b905f20a5400c8fe9018e007c37083b100fa069c42f80010376007c36c86df010622b40f0890d02ce00ba00fc5f30ed90066422876d145a28cc72b962f05a5003e007802d013a002403e800502f2060c0d1800300ea036c1d8800b001a290c4ff86390c3e1b243718007003a007c0d3800103761b8442f801912b6081c716400f805a0274004807d000a05e40c181a3000601d406d83b10016003452189ff0c72187c36486e3000e007400f800f018e154c7f4400f834e00a436f800e803f2114197832d001d007603e81a710be000406d861f03da0094067919513a627741858a2911ca07842fe8eeb0105003e0d380010c3e06ec019400d813a1b8c0c1800700fa187c6668595001a0c7400e8341001e03d48478638801f0cb41d881a700fa187c0dd80730cc2003a00ecd15013a00c2007c07d199a165458e8a2b0762069c42f8001037621141a38073123a197414a92fb00961f2426f876a801b01f430f8ccd0b2a16440128a2b134a10ac1d881a7000206ec011800d0cca12e4059400d8dc201f442f800f05220a741ef8c632075001e03e81a70002187c0dd83e107de0fb469890e702a60a4400389ff0c72003400e400f90be003a00ec3b100fa069c42f80010376006436c86df0dc2020c0f0802e8033217c4ac8a2f001f1db41468772801b0cbc19683450b3a165478d8098800f0ec403e885f134a28ac01186050dc21974aba876c8007068c004807d005a060c0dd800502f202bc19183290056187c0068003076a0f8c2068fe9000e3f344bb899713fe0c847e4824708961b2446d88d7063a23dc01e865f1cf5000e006800b001200140bc807d005a060c0578329064600ac30f800f034606ec04e83b100063fa406680c7000e25dc4cb89e113fe290c31c86c90032016418e85a90896105409f88db121226f447b8167003a16b400b81050106493c12981c8803b016403e861f0d921d5435180af0376063418591310b6a00740418229092e08942718dfd0316180a00ec7430a450066004807d005a060c30f86c90c721d5400281790652003c0dd800b0dc6011c2d68019115214049688048800f00b40c1800b000a05e404e8ccd1a2a164400f8dfc800700340158005064602bc0d1804512ee265c4f089ff1486002403e802d0306187c3648639000a05e41f687550652003c0dd800b0dc600740018007008e16b400b80370106157c57386c1088246e200ec00900fa00b40c1861f0d9218e4005800502f21e9c0cb83ed07c20ca400786a303761b8c0248b1d13ba25cc1d7821f007635cc58a85010abe1cbc27b86c1034a111ca95882b003a0282024c00900fa00b40c1861f00161e9c3aa800502f20ca400786e30a0e011e30f86c90c721a8c0dd818d061638448599131007a05fc177855f1d6e3afc0a1836d11520d24412824f14461ce2022c00b001200343d3819700fa00b40c1802b0c3e1a8c04e8ccd0b2211c400587a7000a) (q (ReplayFast.packedGroup 2 0x614000800903c20322002c021093e039c25191830436085c3c28d730a3613a2000c003001600240028179005a068c0578075030a00041da83e3000e005c0418f3d0391001e057840d07c601f40c180db0c3e0ca40dd809d034e001c04180110db20052003c1850512172c10684a71586565c3a190490e52) (ReplayFast.packedGroup 1 0x7e80091116000c2e5800b001201f4016800100ea0a240c281e10222001c3d38004800f000c01680750512))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h59 h60 h62 h84 h100 h105 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2845,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z791 u96 96),Z3760,(R Z791 u96 96),(R Z791 u96 96)⟩,⟨(R Z1528 u96 96),(R Z4137 u60 60),(R Z1528 u96 96),(R Z1528 u96 96)⟩,(R Z2297 u41 41)⟩,⟨⟨(R u71 Z308 71),(R u128 Z3245 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z964,Z3900,Z964,Z964⟩,(R u100 Z1721 100),Z2411⟩,⟨⟨Z493,Z3436,Z493,Z493⟩,⟨(R u71 Z1148 71),Z3972,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1905,Z2586⟩,⟨⟨(R Z628 u69 69),Z3582,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4044 u84 84),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u121 (R u105 Z2107 105) 121),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2878,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z847,Z3792,Z847,Z847⟩,⟨Z1552,Z4153,Z1552,Z1552⟩,Z2331⟩,⟨⟨Z368,(R u128 (R Z3316 u96 96) 128),Z368,Z368⟩,⟨Z1022,Z3920,Z1022,Z1022⟩,(R u100 Z1775 100),Z2434⟩,⟨⟨Z527,Z3469,Z527,Z527⟩,⟨Z1186,Z3988,Z1186,Z1186⟩,(R u70 Z1944 70),Z2630⟩,⟨⟨(R u70 Z664 70),Z3620,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1404,Z4062,Z1404,Z1404⟩,(R u105 Z2148 105),Z2781⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2923 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z892 u84 84),Z3826,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u32 Z1590 32),Z2365⟩,⟨⟨Z425,Z3351,Z425,Z425⟩,⟨(R u6 Z1060 6),(R Z3936 u62 62),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1837 100),(R Z2461 u64 64)⟩,⟨⟨Z567,Z3510,Z567,Z567⟩,⟨Z1272,Z4008,Z1272,Z1272⟩,(R u7 Z1977 7),Z2675⟩,⟨⟨(R u7 Z701 7),Z3666,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1440,Z4082,Z1440,Z1440⟩,(R u105 Z2200 105),Z2801⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3123 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z924,Z3866,Z924,Z924⟩,(R u1 Z1659 1),Z2384⟩,⟨⟨Z463,Z3390,Z463,Z463⟩,⟨(R u70 Z1103 70),Z3952,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1874 u5 5),(R u57 Z2506 57)⟩,⟨⟨Z593,Z3543,Z593,Z593⟩,⟨(R (R Z1318 u89 89) u122 122),Z4026,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z2033 u36 36),Z2710⟩,⟨⟨(R u32 Z742 32),Z3718,(R u32 Z742 32),(R u32 Z742 32)⟩,⟨Z1481,(R Z4121 u62 62),Z1481,Z1481⟩,Z2259,Z2819⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2850,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z802 1),Z3764,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1533 u96 96),Z4141,(R Z1533 u96 96),(R Z1533 u96 96)⟩,(R Z2301 u41 41)⟩,⟨⟨(R u71 Z312 71),(R u128 Z3291 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z974,Z3904,Z974,Z974⟩,(R u100 Z1731 100),Z2419⟩,⟨⟨Z501,Z3443,Z501,Z501⟩,⟨(R u71 Z1155 71),(R Z3976 u62 62),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1915 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3595,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1375,Z4048,Z1375,Z1375⟩,Z2130,Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2883 u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z854,Z3801,Z854,Z854⟩,⟨Z1572,Z4157,Z1572,Z1572⟩,Z2340⟩,⟨⟨(R u1 Z379 1),Z3320,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1034,Z3924,Z1034,Z1034⟩,Z1784,Z2440⟩,⟨⟨Z545,Z3479,Z545,Z545⟩,⟨(R u57 Z1220 57),Z3996,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1950 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3632,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1422 u84 84) u96 96),Z4068,(R (R Z1422 u84 84) u96 96),(R (R Z1422 u84 84) u96 96)⟩,Z2161,Z2785⟩⟩,⟨⟨⟨(R Z188 u84 84),(R u57 Z2954 57),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z898,Z3830,Z898,Z898⟩,(R u32 Z1608 32),Z2369⟩,⟨⟨Z433,Z3359,Z433,Z433⟩,⟨(R u6 Z1069 6),Z3940,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1846 100),(R u128 Z2475 128)⟩,⟨⟨Z575,Z3517,Z575,Z575⟩,⟨Z1287,(R Z4012 u62 62),Z1287,Z1287⟩,(R u71 Z1993 71),(R u100 Z2681 100)⟩,⟨⟨(R u71 Z714 71),Z3689,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1453,Z4086,Z1453,Z1453⟩,(R Z2221 u123 123),Z2806⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3199 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z942,Z3875,Z942,Z942⟩,(R u105 (R u65 Z1675 65) 105),Z2388⟩,⟨⟨Z471,Z3412,Z471,Z471⟩,⟨(R u7 Z1116 7),Z3960,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1880,Z2553⟩,⟨⟨(R Z602 u5 5),Z3563,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1325,(R Z4030 u62 62),Z1325,Z1325⟩,(R u100 Z2043 100),Z2719⟩,⟨⟨(R u32 Z749 32),Z3724,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨Z1486,Z4125,Z1486,Z1486⟩,(R u100 Z2263 100),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2856,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z809 1),Z3780,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R u32 Z1537 32),(R Z4145 u62 62),(R u32 Z1537 32),(R u32 Z1537 32)⟩,(R u105 Z2309 105)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 Z3296 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1004,Z3908,Z1004,Z1004⟩,Z1746,Z2424⟩,⟨⟨Z510,Z3454,Z510,Z510⟩,⟨Z1164,Z3980,Z1164,Z1164⟩,(R u6 Z1923 6),Z2613⟩,⟨⟨(R u6 Z644 6),Z3611,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u32 Z1380 32),Z4054,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R Z2138 u41 41),Z2759⟩⟩,⟨⟨⟨Z88,Z2888,Z88,Z88⟩,⟨Z863,Z3808,Z863,Z863⟩,⟨Z1578,Z4161,Z1578,Z1578⟩,Z2356⟩,⟨⟨(R u65 Z396 65),Z3327,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,Z3928,Z1041,Z1041⟩,(R u100 Z1826 100),Z2448⟩,⟨⟨Z553,Z3491,Z553,Z553⟩,⟨(R u57 Z1229 57),Z4000,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1962 7),Z2648⟩,⟨⟨Z682,Z3641,Z682,Z682⟩,⟨Z1428,Z4072,Z1428,Z1428⟩,Z2177,Z2790⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u128 Z3096 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z905,Z3835,Z905,Z905⟩,(R (R u32 Z1612 32) u64 64),Z2376⟩,⟨⟨Z442,Z3376,Z442,Z442⟩,⟨(R u6 Z1077 6),Z3944,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1850 100),(R u57 Z2490 57)⟩,⟨⟨Z579,Z3524,Z579,Z579⟩,⟨Z1293,Z4016,Z1293,Z1293⟩,(R u71 Z2000 71),(R u100 Z2690 100)⟩,⟨⟨(R u71 Z723 71),Z3696,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1462,Z4113,Z1462,Z1462⟩,Z2230,Z2810⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3211,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z949 u84 84),Z3883,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1693,Z2393⟩,⟨⟨Z477,Z3420,Z477,Z477⟩,⟨(R u7 Z1124 7),Z3964,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1886,Z2563⟩,⟨⟨Z609,Z3569,Z609,Z609⟩,⟨(R Z1346 u59 59),(R Z4034 u84 84),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2061,Z2724⟩,⟨⟨Z761,Z3738,Z761,Z761⟩,⟨(R Z1506 u62 62),(R Z4129 u60 60),(R Z1506 u62 62),(R Z1506 u62 62)⟩,(R u100 Z2267 100),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z824 65),Z3786,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u32 Z1541 32),Z4149,(R u32 Z1541 32),(R u32 Z1541 32)⟩,(R u105 Z2320 105)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 Z3307 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1011,Z3912,Z1011,Z1011⟩,Z1763,Z2430⟩,⟨⟨Z521,Z3462,Z521,Z521⟩,⟨(R u32 Z1174 32),Z3984,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1935 70),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z651 6),Z3616,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u32 Z1387 32),Z4058,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R Z2142 u41 41),(R Z2777 u62 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z876,Z3816,Z876,Z876⟩,⟨(R Z1583 u96 96),(R (R Z4165 u60 60) u62 62),(R Z1583 u96 96),(R Z1583 u96 96)⟩,Z2360⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3335,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R Z1051 u69 69),Z3932,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1830 100),Z2457⟩,⟨⟨Z557,Z3501,Z557,Z557⟩,⟨(R u57 Z1235 57),Z4004,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1971 7),(R (R Z2671 u36 36) u60 60)⟩,⟨⟨(R u7 Z694 7),Z3651,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1433,Z4076,Z1433,Z1433⟩,(R (R Z2193 u41 41) u59 59),Z2794⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3116 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z913,Z3841,Z913,Z913⟩,(R u1 Z1647 1),Z2380⟩,⟨⟨Z453,Z3384,Z453,Z453⟩,⟨(R u70 Z1093 70),Z3948,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1860,(R u57 Z2499 57)⟩,⟨⟨Z586,Z3531,Z586,Z586⟩,⟨Z1307,Z4022,Z1307,Z1307⟩,Z2005,Z2702⟩,⟨⟨(R u71 Z730 71),Z3712,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4117,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u100 Z2254 100),Z2814⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3234 u59 59) u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z955,Z3895,Z955,Z955⟩,Z1710,Z2398⟩,⟨⟨Z484,Z3427,Z484,Z484⟩,⟨(R u7 Z1130 7),Z3968,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1900 u69 69),Z2567⟩,⟨⟨Z618,Z3575,Z618,Z618⟩,⟨Z1354,(R Z4040 u84 84),Z1354,Z1354⟩,(R u121 (R u105 Z2100 105) 121),Z2730⟩,⟨⟨Z778,Z3749,Z778,Z778⟩,⟨Z1516,Z4133,Z1516,Z1516⟩,Z2276,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2846,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z792,Z3761,Z792,Z792⟩,⟨(R Z1529 u96 96),(R Z4138 u62 62),(R Z1529 u96 96),(R Z1529 u96 96)⟩,(R Z2298 u41 41)⟩,⟨⟨(R u71 Z309 71),(R u128 Z3246 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z967,Z3901,Z967,Z967⟩,(R u100 Z1722 100),Z2412⟩,⟨⟨Z495,Z3437,Z495,Z495⟩,⟨(R u71 Z1150 71),(R Z3973 u60 60),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1909 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z631 u69 69),Z3589,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),(R (R Z4045 u60 60) u84 84),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u121 (R u105 Z2109 105) 121),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2880 u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z849,Z3794,Z849,Z849⟩,⟨Z1553,Z4154,Z1553,Z1553⟩,Z2333⟩,⟨⟨(R u1 Z370 1),Z3317,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1025 u5 5),Z3921,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1777 100),Z2435⟩,⟨⟨Z528,Z3470,Z528,Z528⟩,⟨(R (R Z1210 u84 84) u96 96),Z3993,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R u70 Z1946 70),Z2639⟩,⟨⟨(R u70 Z667 70),Z3623,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1405,Z4063,Z1405,Z1405⟩,(R u105 Z2150 105),Z2782⟩⟩,⟨⟨⟨Z141,(R u57 Z2925 57),Z141,Z141⟩,⟨(R Z894 u84 84),Z3827,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u32 Z1593 32),Z2366⟩,⟨⟨Z427,Z3352,Z427,Z427⟩,⟨(R u6 Z1063 6),Z3937,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1839 100),(R u128 Z2464 128)⟩,⟨⟨Z568,Z3512,Z568,Z568⟩,⟨Z1274,(R Z4009 u60 60),Z1274,Z1274⟩,(R u7 Z1978 7),(R u100 Z2676 100)⟩,⟨⟨(R u7 Z703 7),Z3670,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1450,Z4083,Z1450,Z1450⟩,(R u105 Z2207 105),Z2802⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z3124 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z935,Z3867,Z935,Z935⟩,(R Z1661 u41 41),Z2385⟩,⟨⟨Z466,Z3401,Z466,Z466⟩,⟨Z1105,Z3957,Z1105,Z1105⟩,(R Z1875 u5 5),Z2541⟩,⟨⟨Z596,Z3545,Z596,Z596⟩,⟨(R (R Z1319 u89 89) u122 122),Z4027,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z2034 u36 36),Z2712⟩,⟨⟨Z743,Z3719,Z743,Z743⟩,⟨(R u32 Z1482 32),Z4122,(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R u100 Z2260 100),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2853,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z804 1),Z3775,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1534,Z4142,Z1534,Z1534⟩,(R Z2302 u41 41)⟩,⟨⟨(R u71 Z313 71),(R u128 Z3292 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z975,(R Z3905 u84 84),Z975,Z975⟩,(R u100 Z1733 100),Z2420⟩,⟨⟨Z503,Z3445,Z503,Z503⟩,⟨(R u71 Z1156 71),Z3977,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3596,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u32 Z1376 32),Z4049,(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2132,Z2754⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2884 u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z856,Z3803,Z856,Z856⟩,⟨Z1573,Z4158,Z1573,Z1573⟩,Z2342⟩,⟨⟨(R u1 Z382 1),Z3321,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1035,Z3925,Z1035,Z1035⟩,Z1786,Z2442⟩,⟨⟨Z550,Z3486,Z550,Z550⟩,⟨(R u57 Z1223 57),Z3997,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1951 70),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3633,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1423 u84 84) u96 96),Z4069,(R (R Z1423 u84 84) u96 96),(R (R Z1423 u84 84) u96 96)⟩,(R Z2169 u122 122),Z2786⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2955 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z900,Z3831,Z900,Z900⟩,(R (R u32 Z1609 32) u64 64),Z2371⟩,⟨⟨Z434,Z3372,Z434,Z434⟩,⟨(R u6 Z1073 6),Z3941,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1847 100),(R u128 Z2477 128)⟩,⟨⟨Z576,Z3519,Z576,Z576⟩,⟨Z1290,Z4013,Z1290,Z1290⟩,(R u71 Z1994 71),Z2684⟩,⟨⟨(R u71 Z717 71),Z3690,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1454,(R Z4087 u60 60),Z1454,Z1454⟩,Z2223,Z2807⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3200 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z945 u84 84),Z3880,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u65 Z1679 65),Z2389⟩,⟨⟨Z472,Z3413,Z472,Z472⟩,⟨(R u7 Z1118 7),Z3961,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1881,Z2559⟩,⟨⟨(R Z604 u5 5),Z3564,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1343,Z4031,Z1343,Z1343⟩,(R u100 Z2048 100),Z2721⟩,⟨⟨Z752,Z3733,Z752,Z752⟩,⟨Z1487,Z4126,Z1487,Z1487⟩,(R u100 Z2264 100),Z2832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2857,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z811 1),Z3782,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u32 Z1538 32),Z4146,(R u32 Z1538 32),(R u32 Z1538 32)⟩,Z2311⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u128 Z3301 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1006,Z3909,Z1006,Z1006⟩,Z1757,Z2425⟩,⟨⟨Z512,Z3456,Z512,Z512⟩,⟨(R u32 Z1168 32),(R Z3981 u84 84),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1924 6),(R Z2615 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3613,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u32 Z1381 32),Z4055,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R Z2139 u41 41),Z2760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z2890 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z866,Z3809,Z866,Z866⟩,⟨Z1579,(R Z4162 u60 60),Z1579,Z1579⟩,Z2357⟩,⟨⟨(R u65 Z399 65),Z3328,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1043,Z3929,Z1043,Z1043⟩,(R u100 Z1827 100),Z2450⟩,⟨⟨Z554,Z3495,Z554,Z554⟩,⟨(R u57 Z1231 57),Z4001,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1965 7),Z2651⟩,⟨⟨Z686,Z3642,Z686,Z686⟩,⟨Z1429,Z4073,Z1429,Z1429⟩,Z2188,Z2791⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u128 Z3097 128),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z907,Z3837,Z907,Z907⟩,(R (R u32 Z1613 32) u64 64),Z2377⟩,⟨⟨Z443,Z3378,Z443,Z443⟩,⟨Z1079,(R Z3945 u84 84),Z1079,Z1079⟩,(R u100 Z1851 100),(R u57 Z2493 57)⟩,⟨⟨Z580,Z3527,Z580,Z580⟩,⟨Z1294,Z4017,Z1294,Z1294⟩,(R u71 Z2002 71),(R Z2695 u84 84)⟩,⟨⟨(R u71 Z726 71),Z3707,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1468,Z4114,Z1468,Z1468⟩,Z2236,Z2811⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3227,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z952,Z3884,Z952,Z952⟩,Z1698,Z2394⟩,⟨⟨Z478,Z3422,Z478,Z478⟩,⟨(R u7 Z1126 7),Z3965,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1890,Z2564⟩,⟨⟨Z610,Z3570,Z610,Z610⟩,⟨(R Z1347 u59 59),(R Z4037 u84 84),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u121 (R u105 Z2093 105) 121),Z2725⟩,⟨⟨Z766,Z3739,Z766,Z766⟩,⟨Z1512,(R Z4130 u62 62),Z1512,Z1512⟩,Z2268,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z830 65),Z3787,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u32 Z1543 32),(R Z4150 u60 60),(R u32 Z1543 32),(R u32 Z1543 32)⟩,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 (R Z3313 u96 96) 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1013,Z3917,Z1013,Z1013⟩,(R Z1768 u36 36),Z2431⟩,⟨⟨Z522,Z3463,Z522,Z522⟩,⟨Z1176,Z3985,Z1176,Z1176⟩,(R u70 Z1938 70),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z653 6),Z3617,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1389,Z4059,Z1389,Z1389⟩,(R u105 Z2144 105),(R Z2778 u62 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2915 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z878,Z3817,Z878,Z878⟩,⟨(R Z1584 u96 96),(R Z4166 u60 60),(R Z1584 u96 96),(R Z1584 u96 96)⟩,Z2361⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3337,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R Z1053 u69 69),(R Z3933 u60 60),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1831 100),(R Z2458 u64 64)⟩,⟨⟨Z561,Z3505,Z561,Z561⟩,⟨Z1237,Z4005,Z1237,Z1237⟩,(R u7 Z1973 7),(R (R Z2672 u36 36) u60 60)⟩,⟨⟨(R u7 Z695 7),Z3661,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1436,Z4079,Z1436,Z1436⟩,(R (R Z2194 u41 41) u59 59),Z2796⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3117 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z916,Z3854,Z916,Z916⟩,(R u1 Z1650 1),Z2381⟩,⟨⟨Z457,Z3385,Z457,Z457⟩,⟨(R u70 Z1095 70),Z3949,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1864,(R u57 Z2502 57)⟩,⟨⟨Z587,Z3534,Z587,Z587⟩,⟨Z1309,Z4023,Z1309,Z1309⟩,Z2011,Z2703⟩,⟨⟨(R u71 Z732 71),Z3713,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1478 u125 125),Z4118,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2255,Z2815⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3235 u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z956,Z3896,Z956,Z956⟩,(R Z1715 u36 36),Z2399⟩,⟨⟨Z486,Z3432,Z486,Z486⟩,⟨Z1132,Z3969,Z1132,Z1132⟩,(R Z1901 u69 69),Z2579⟩,⟨⟨Z622,Z3577,Z622,Z622⟩,⟨Z1356,(R Z4041 u84 84),Z1356,Z1356⟩,(R u121 (R u105 Z2102 105) 121),Z2736⟩,⟨⟨(R Z786 u96 96),Z3756,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨Z1517,Z4134,Z1517,Z1517⟩,Z2285,Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2847,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z795 1),Z3762,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1530 u96 96),Z4139,(R Z1530 u96 96),(R Z1530 u96 96)⟩,(R Z2299 u41 41)⟩,⟨⟨(R u71 Z310 71),(R u128 Z3247 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z972,Z3902,Z972,Z972⟩,Z1725,Z2413⟩,⟨⟨Z496,Z3439,Z496,Z496⟩,⟨(R u71 Z1152 71),(R Z3974 u60 60),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1912 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z632 u69 69),Z3591,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1373 u123 123),(R (R Z4046 u62 62) u84 84),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u105 Z2112 105),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2881 u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z850,Z3799,Z850,Z850⟩,⟨Z1560,(R Z4155 u60 60),Z1560,Z1560⟩,Z2334⟩,⟨⟨(R u1 Z373 1),Z3318,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1027 u5 5),Z3922,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1778 100),Z2437⟩,⟨⟨Z529,Z3472,Z529,Z529⟩,⟨(R (R Z1214 u84 84) u96 96),Z3994,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,(R u70 Z1947 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3625,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1411,Z4066,Z1411,Z1411⟩,(R u105 Z2152 105),Z2783⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u57 Z2927 57),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z895 u84 84),Z3828,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u32 Z1595 32),Z2367⟩,⟨⟨Z428,Z3353,Z428,Z428⟩,⟨(R u6 Z1065 6),Z3938,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1841 100),(R u128 Z2469 128)⟩,⟨⟨Z569,Z3514,Z569,Z569⟩,⟨Z1275,(R Z4010 u60 60),Z1275,Z1275⟩,(R u71 Z1988 71),Z2678⟩,⟨⟨(R u7 Z706 7),Z3672,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1451,Z4084,Z1451,Z1451⟩,(R u105 Z2211 105),Z2803⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3129 u62 62),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z937,Z3868,Z937,Z937⟩,(R u65 Z1670 65),Z2386⟩,⟨⟨Z468,Z3403,Z468,Z468⟩,⟨Z1110,Z3958,Z1110,Z1110⟩,(R Z1876 u5 5),Z2548⟩,⟨⟨Z599,Z3557,Z599,Z599⟩,⟨(R (R Z1320 u89 89) u122 122),Z4028,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u100 Z2038 100),Z2713⟩,⟨⟨(R u32 Z745 32),Z3721,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R u32 Z1483 32),Z4123,(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2261,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z806 1),Z3776,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R u32 Z1535 32),Z4143,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2304⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 Z3293 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z976,(R Z3906 u84 84),Z976,Z976⟩,Z1736,Z2421⟩,⟨⟨Z506,Z3446,Z506,Z506⟩,⟨Z1158,Z3978,Z1158,Z1158⟩,(R u6 Z1920 6),Z2594⟩,⟨⟨(R u6 Z641 6),Z3599,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1377,Z4052,Z1377,Z1377⟩,Z2135,Z2756⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2885 u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z858,Z3805,Z858,Z858⟩,⟨Z1575,(R Z4159 u60 60),Z1575,Z1575⟩,(R Z2353 u62 62)⟩,⟨⟨(R u1 Z385 1),Z3323,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1037,Z3926,Z1037,Z1037⟩,Z1789,Z2444⟩,⟨⟨Z551,Z3488,Z551,Z551⟩,⟨(R u57 Z1225 57),Z3998,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1952,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3635,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1426 u84 84) u96 96),Z4070,(R (R Z1426 u84 84) u96 96),(R (R Z1426 u84 84) u96 96)⟩,Z2170,Z2787⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2956 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z902,Z3832,Z902,Z902⟩,(R (R u32 Z1610 32) u64 64),Z2372⟩,⟨⟨Z437,Z3373,Z437,Z437⟩,⟨(R u6 Z1074 6),Z3942,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1848 100),(R u128 Z2481 128)⟩,⟨⟨Z577,Z3521,Z577,Z577⟩,⟨Z1291,Z4014,Z1291,Z1291⟩,(R u71 Z1997 71),(R u100 Z2685 100)⟩,⟨⟨(R u71 Z720 71),Z3691,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1456,(R Z4088 u62 62),Z1456,Z1456⟩,Z2224,Z2808⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3204,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z947 u84 84),Z3881,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u105 (R u65 Z1681 65) 105),Z2390⟩,⟨⟨Z474,Z3415,Z474,Z474⟩,⟨(R u7 Z1120 7),Z3962,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1883,Z2560⟩,⟨⟨(R Z606 u5 5),Z3566,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R Z1344 u59 59),(R Z4032 u84 84),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u100 Z2049 100),Z2722⟩,⟨⟨(R u32 Z755 32),Z3735,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨(R u32 Z1492 32),Z4127,(R u32 Z1492 32),(R u32 Z1492 32)⟩,Z2265,Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z814,Z3783,Z814,Z814⟩,⟨(R u32 Z1539 32),Z4147,(R u32 Z1539 32),(R u32 Z1539 32)⟩,(R u105 Z2313 105)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 Z3302 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1008,Z3910,Z1008,Z1008⟩,Z1758,Z2427⟩,⟨⟨Z516,Z3458,Z516,Z516⟩,⟨Z1170,(R Z3982 u84 84),Z1170,Z1170⟩,(R u6 Z1925 6),(R Z2616 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3614,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1383,Z4056,Z1383,Z1383⟩,(R Z2140 u41 41),Z2765⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z2896 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z868,Z3810,Z868,Z868⟩,⟨(R Z1581 u96 96),(R Z4163 u62 62),(R Z1581 u96 96),(R Z1581 u96 96)⟩,Z2358⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3331,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1045,Z3930,Z1045,Z1045⟩,(R u100 Z1828 100),Z2453⟩,⟨⟨Z555,Z3498,Z555,Z555⟩,⟨(R u57 Z1232 57),Z4002,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1967 7),Z2654⟩,⟨⟨(R u7 Z688 7),Z3644,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1430,(R Z4074 u60 60),Z1430,Z1430⟩,(R (R Z2191 u41 41) u59 59),Z2792⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3098,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z909,Z3839,Z909,Z909⟩,Z1640,Z2378⟩,⟨⟨Z446,Z3380,Z446,Z446⟩,⟨(R u70 Z1089 70),(R Z3946 u84 84),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1852,(R u57 Z2496 57)⟩,⟨⟨Z581,Z3528,Z581,Z581⟩,⟨Z1295,Z4018,Z1295,Z1295⟩,(R u71 Z2003 71),Z2700⟩,⟨⟨(R u71 Z727 71),Z3708,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1475 u89 89),Z4115,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u100 Z2251 100),Z2812⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3232 u59 59) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z953,Z3885,Z953,Z953⟩,Z1699,Z2395⟩,⟨⟨Z480,Z3424,Z480,Z480⟩,⟨(R u7 Z1127 7),Z3966,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1892,Z2565⟩,⟨⟨Z612,Z3572,Z612,Z612⟩,⟨(R Z1348 u59 59),(R Z4038 u84 84),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u121 (R u105 Z2096 105) 121),Z2726⟩,⟨⟨Z769,Z3741,Z769,Z769⟩,⟨Z1513,Z4131,Z1513,Z1513⟩,(R u100 Z2269 100),Z2837⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2869,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z840 u89 89) u113 113),Z3789,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R u32 Z1544 32),(R Z4151 u62 62),(R u32 Z1544 32),(R u32 Z1544 32)⟩,Z2329⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 (R Z3314 u96 96) 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1017,Z3918,Z1017,Z1017⟩,(R Z1769 u36 36),Z2432⟩,⟨⟨Z524,Z3465,Z524,Z524⟩,⟨(R u32 Z1178 32),Z3986,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1940 70),(R Z2620 u59 59)⟩,⟨⟨Z656,Z3618,Z656,Z656⟩,⟨(R u32 Z1392 32),(R Z4060 u60 60),(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u105 Z2145 105),(R Z2779 u62 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2916 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z880,Z3823,Z880,Z880⟩,⟨(R Z1585 u96 96),(R Z4167 u62 62),(R Z1585 u96 96),(R Z1585 u96 96)⟩,Z2362⟩,⟨⟨Z421,Z3339,Z421,Z421⟩,⟨(R Z1054 u69 69),(R Z3934 u60 60),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1833 100),(R Z2459 u64 64)⟩,⟨⟨Z564,Z3508,Z564,Z564⟩,⟨Z1269,Z4006,Z1269,Z1269⟩,(R u7 Z1974 7),(R (R Z2673 u36 36) u60 60)⟩,⟨⟨(R u7 Z697 7),Z3663,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1437,Z4080,Z1437,Z1437⟩,(R Z2195 u59 59),Z2797⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3118 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z919,Z3861,Z919,Z919⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨Z459,Z3386,Z459,Z459⟩,⟨(R u70 Z1100 70),Z3950,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1866,(R u57 Z2503 57)⟩,⟨⟨Z590,Z3539,Z590,Z590⟩,⟨Z1312,Z4024,Z1312,Z1312⟩,Z2019,Z2706⟩,⟨⟨Z735,Z3715,Z735,Z735⟩,⟨(R (R Z1479 u89 89) u125 125),Z4119,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u100 Z2257 100),Z2817⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3236 u59 59) u64 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z957,Z3897,Z957,Z957⟩,(R Z1716 u36 36),Z2401⟩,⟨⟨Z487,Z3433,Z487,Z487⟩,⟨(R u71 Z1142 71),Z3970,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1903 u69 69),Z2580⟩,⟨⟨Z625,Z3578,Z625,Z625⟩,⟨Z1365,(R Z4042 u84 84),Z1365,Z1365⟩,(R u121 (R u105 Z2104 105) 121),Z2742⟩,⟨⟨(R Z789 u96 96),Z3758,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨Z1525,Z4135,Z1525,Z1525⟩,Z2291,Z2843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2849,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z798 1),Z3763,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1531 u96 96),Z4140,(R Z1531 u96 96),(R Z1531 u96 96)⟩,Z2300⟩,⟨⟨(R u71 Z311 71),(R (R Z3263 u123 123) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z973,Z3903,Z973,Z973⟩,(R u100 Z1730 100),Z2415⟩,⟨⟨Z500,Z3441,Z500,Z500⟩,⟨(R u71 Z1153 71),(R Z3975 u62 62),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1914 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z633,Z3593,Z633,Z633⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4047 u84 84),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2117,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2882,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z852,Z3800,Z852,Z852⟩,⟨Z1571,(R Z4156 u62 62),Z1571,Z1571⟩,Z2336⟩,⟨⟨(R u1 Z376 1),Z3319,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1028 u5 5),Z3923,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1780 100),Z2439⟩,⟨⟨Z530,Z3477,Z530,Z530⟩,⟨(R (R Z1215 u84 84) u96 96),Z3995,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,(R u70 Z1949 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3629,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1417,Z4067,Z1417,Z1417⟩,Z2154,Z2784⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R u57 (R Z2929 u41 41) 57) u59 59),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z897 u84 84),Z3829,(R Z897 u84 84),(R Z897 u84 84)⟩,(R u32 Z1601 32),Z2368⟩,⟨⟨Z431,Z3357,Z431,Z431⟩,⟨(R u6 Z1067 6),Z3939,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1842 100),(R u128 Z2471 128)⟩,⟨⟨Z574,Z3515,Z574,Z574⟩,⟨Z1277,(R Z4011 u62 62),Z1277,Z1277⟩,(R u71 Z1991 71),(R u100 Z2679 100)⟩,⟨⟨Z709,Z3674,Z709,Z709⟩,⟨Z1452,Z4085,Z1452,Z1452⟩,Z2214,Z2805⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3198 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z939,Z3872,Z939,Z939⟩,(R u65 Z1673 65),Z2387⟩,⟨⟨Z469,Z3405,Z469,Z469⟩,⟨(R u7 Z1113 7),Z3959,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1878 u5 5),Z2551⟩,⟨⟨(R Z601 u5 5),Z3559,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,(R Z4029 u60 60),Z1322,Z1322⟩,(R u100 Z2042 100),Z2716⟩,⟨⟨Z746,Z3722,Z746,Z746⟩,⟨(R u32 Z1484 32),Z4124,(R u32 Z1484 32),(R u32 Z1484 32)⟩,Z2262,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2855,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z808 1),Z3778,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u32 Z1536 32),(R Z4144 u60 60),(R u32 Z1536 32),(R u32 Z1536 32)⟩,(R u105 Z2307 105)⟩,⟨⟨Z315,(R u128 Z3295 128),Z315,Z315⟩,⟨Z977,Z3907,Z977,Z977⟩,Z1744,Z2422⟩,⟨⟨Z507,Z3452,Z507,Z507⟩,⟨Z1163,Z3979,Z1163,Z1163⟩,(R u6 Z1921 6),Z2606⟩,⟨⟨(R u6 Z642 6),Z3602,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1378,Z4053,Z1378,Z1378⟩,Z2136,Z2757⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z2887 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z860,Z3806,Z860,Z860⟩,⟨Z1576,(R Z4160 u62 62),Z1576,Z1576⟩,(R Z2354 u62 62)⟩,⟨⟨(R Z391 u41 41),Z3325,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1039,Z3927,Z1039,Z1039⟩,Z1798,Z2446⟩,⟨⟨Z552,Z3489,Z552,Z552⟩,⟨(R u57 Z1226 57),Z3999,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1958,Z2647⟩,⟨⟨(R u70 Z679 70),Z3639,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1427 u84 84) u96 96),Z4071,(R (R Z1427 u84 84) u96 96),(R (R Z1427 u84 84) u96 96)⟩,Z2175,Z2788⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u128 Z3095 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z903,Z3833,Z903,Z903⟩,(R (R u32 Z1611 32) u64 64),Z2374⟩,⟨⟨Z440,Z3375,Z440,Z440⟩,⟨(R u6 Z1076 6),Z3943,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1849 100),Z2483⟩,⟨⟨Z578,Z3522,Z578,Z578⟩,⟨Z1292,(R Z4015 u84 84),Z1292,Z1292⟩,(R u71 Z1999 71),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z721 71),Z3694,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1457,Z4089,Z1457,Z1457⟩,Z2227,Z2809⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3209 u122 122) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z948 u84 84),Z3882,(R Z948 u84 84),(R Z948 u84 84)⟩,(R u105 (R u65 Z1684 65) 105),Z2392⟩,⟨⟨Z475,Z3417,Z475,Z475⟩,⟨(R u7 Z1122 7),Z3963,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1884,Z2562⟩,⟨⟨Z607,Z3568,Z607,Z607⟩,⟨(R Z1345 u59 59),(R Z4033 u84 84),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u100 Z2054 100),Z2723⟩,⟨⟨(R u32 Z758 32),Z3737,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨(R u32 Z1493 32),Z4128,(R u32 Z1493 32),(R u32 Z1493 32)⟩,(R u100 Z2266 100),Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z821 65),Z3784,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u32 Z1540 32),Z4148,(R u32 Z1540 32),(R u32 Z1540 32)⟩,(R u105 Z2315 105)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u128 Z3304 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1009,Z3911,Z1009,Z1009⟩,Z1760,Z2429⟩,⟨⟨Z519,Z3460,Z519,Z519⟩,⟨(R u32 Z1172 32),Z3983,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1926,Z2617⟩,⟨⟨(R u6 Z650 6),Z3615,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u32 Z1386 32),Z4057,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R Z2141 u41 41),Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 Z2899 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z870,Z3811,Z870,Z870⟩,⟨(R Z1582 u96 96),Z4164,(R Z1582 u96 96),(R Z1582 u96 96)⟩,Z2359⟩,⟨⟨(R u65 Z405 65),Z3333,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1048,Z3931,Z1048,Z1048⟩,(R u100 Z1829 100),(R Z2456 u64 64)⟩,⟨⟨Z556,Z3500,Z556,Z556⟩,⟨(R u57 Z1234 57),Z4003,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1968 7),Z2660⟩,⟨⟨(R u7 Z691 7),Z3645,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1431,(R Z4075 u62 62),Z1431,Z1431⟩,(R Z2192 u41 41),Z2793⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3102 u122 122) u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z911,Z3840,Z911,Z911⟩,(R u1 Z1644 1),Z2379⟩,⟨⟨Z450,Z3382,Z450,Z450⟩,⟨(R u70 Z1091 70),Z3947,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1857,(R u57 Z2497 57)⟩,⟨⟨Z584,Z3530,Z584,Z584⟩,⟨Z1306,Z4021,Z1306,Z1306⟩,(R u71 Z2004 71),Z2701⟩,⟨⟨(R u71 Z729 71),Z3710,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4116,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2252,Z2813⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3233 u59 59) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z954,Z3886,Z954,Z954⟩,Z1701,Z2396⟩,⟨⟨Z481,Z3425,Z481,Z481⟩,⟨(R u7 Z1129 7),Z3967,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1895,Z2566⟩,⟨⟨Z616,Z3574,Z616,Z616⟩,⟨Z1353,(R Z4039 u84 84),Z1353,Z1353⟩,(R u121 (R u105 Z2098 105) 121),Z2729⟩,⟨⟨Z772,Z3742,Z772,Z772⟩,⟨Z1514,Z4132,Z1514,Z1514⟩,Z2272,Z2838⟩⟩⟩,⟨⟨⟨⟨Z35,Z2875,Z35,Z35⟩,⟨Z845,Z3791,Z845,Z845⟩,⟨Z1547,Z4152,Z1547,Z1547⟩,Z2330⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 (R Z3315 u96 96) 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1019,Z3919,Z1019,Z1019⟩,(R u100 Z1774 100),Z2433⟩,⟨⟨Z526,Z3467,Z526,Z526⟩,⟨(R u32 Z1181 32),Z3987,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1941 70),Z2627⟩,⟨⟨(R u70 Z661 70),Z3619,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1399 u60 60),(R Z4061 u62 62),(R Z1399 u60 60),(R Z1399 u60 60)⟩,(R u105 Z2147 105),Z2780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2918 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z889,Z3825,Z889,Z889⟩,(R u32 Z1589 32),Z2363⟩,⟨⟨Z424,Z3341,Z424,Z424⟩,⟨Z1057,(R Z3935 u62 62),Z1057,Z1057⟩,(R u100 Z1835 100),(R Z2460 u64 64)⟩,⟨⟨Z565,Z3509,Z565,Z565⟩,⟨Z1271,Z4007,Z1271,Z1271⟩,(R u7 Z1976 7),Z2674⟩,⟨⟨(R u7 Z700 7),Z3665,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1439,Z4081,Z1439,Z1439⟩,(R (R Z2196 u41 41) u59 59),Z2800⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z3122 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z921,Z3865,Z921,Z921⟩,(R u1 Z1656 1),Z2383⟩,⟨⟨Z460,Z3388,Z460,Z460⟩,⟨(R u70 Z1102 70),Z3951,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1869,(R u57 Z2505 57)⟩,⟨⟨Z592,Z3540,Z592,Z592⟩,⟨(R (R Z1317 u89 89) u122 122),Z4025,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2025,Z2709⟩,⟨⟨Z739,Z3716,Z739,Z739⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4120 u60 60),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u100 Z2258 100),Z2818⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3237 u59 59),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z963,Z3899,Z963,Z963⟩,(R u100 Z1720 100),Z2410⟩,⟨⟨Z490,Z3434,Z490,Z490⟩,⟨(R u71 Z1146 71),Z3971,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1904 u69 69),Z2583⟩,⟨⟨(R Z627 u69 69),Z3579,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4043 u84 84),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u121 (R u105 Z2106 105) 121),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z790 u96 96),Z3759,(R Z790 u96 96),(R Z790 u96 96)⟩,⟨Z1526,Z4136,Z1526,Z1526⟩,Z2292,Z2844⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
